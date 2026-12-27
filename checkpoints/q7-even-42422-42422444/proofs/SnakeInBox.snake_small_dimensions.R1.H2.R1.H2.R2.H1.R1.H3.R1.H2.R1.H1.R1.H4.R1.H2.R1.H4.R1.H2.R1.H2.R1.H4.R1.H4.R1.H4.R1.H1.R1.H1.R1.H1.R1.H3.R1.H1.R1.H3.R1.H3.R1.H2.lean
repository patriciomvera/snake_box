import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s40326 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 7010438369321756573716) (lf 90117)) (node (lf 15235113123) (lf 16644104312) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 123151745187880) (lf 15503777987) (lf 15503777987)) (node (lf 66527500738601) (lf 9371900858127027437632) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9740061023700435124228) (lf 3408241) (lf 8191147092427720228900) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 1008892084880637976) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 1035922479140732972) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452463) (lf 139654620758136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456909) (lf 981870486713761803) (lf 8781695128555888640080) (lf 11879456909)) (node (lf 1080969475564880044) (lf 119853479051288) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1794139) (lf 1035922479141126188) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 1103503963892465676) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407194837147) (lf 116557561364532) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216672799) (lf 8486367050803601473564) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321425) (lf 1117012562409111604) (lf 15101321425) (lf 15101321425)) (node (lf 3227925) (lf 7969669054559328321544) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597573) (lf 3342673) (lf 8560036929110215540756) (lf 1597573)) (node (lf 11544076420) (lf 1008922871206674443) (lf 11544076420) (lf 11544076420)) (node (lf 8634058124478159274122) (lf 622632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630361895557480490) (lf 8855491103254022799424) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1663115) (lf 3539321) (lf 7969786164642314584102) (lf 1663115)) (node (lf 792728653582860428) (lf 954857684640038936) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 864785691555921964) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107185) (lf 8634058127770183745620) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161191059) (lf 5100601355) (lf 14161191059) (lf 14161191059)) (node (lf 3557072917) (lf 954848888546983964) (lf 3557072917) (lf 3557072917)) (node (lf 999920078253867210) (lf 1035927976698888244) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2089087) (lf 1103475377529241626) (lf 2089087) (lf 2089087))) (node (node (lf 86322065875085) (lf 100060658843659) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325167) (lf 85768618475548) (lf 17114325167) (lf 17114325167)) (node (lf 15772442819) (lf 1117021358502264884) (lf 15772442819) (lf 15772442819)) (node (lf 3195173) (lf 7969786148149640167432) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3244383) (lf 8560199058696801173524) (lf 4630585349)) (node (lf 1035927981531652230) (lf 123152013983751) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989319) (lf 139646433067048) (lf 6375989319) (lf 6375989319)) (node (lf 15906726061) (lf 126458065109076) (lf 15906726061) (lf 15906726061))) (node (node (lf 647185) (lf 9328459800) (lf 8560081977201117233194) (lf 647185)) (node (lf 11879702699) (lf 136347495333912) (lf 11879702699) (lf 11879702699)) (node (lf 14564352151) (lf 128654404042796) (lf 14564352151) (lf 14564352151)) (node (lf 811091) (lf 1053962166686482522) (lf 811091) (lf 811091))) (node (node (lf 83417800140907063963435012) (lf 864785690750451723) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802505322647) (lf 8486276978811053899804) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701903) (lf 622644) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195139) (lf 134703463465030) (lf 3195139) (lf 3195139))) (node (node (lf 1826975) (lf 954868679756480523) (lf 1826975) (lf 1826975)) (node (lf 13356277955) (lf 8486511165991677591580) (lf 13356277955) (lf 13356277955)) (node (lf 108203214755541699262988326) (lf 128655075131446) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211569) (lf 5682263784414951669772) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7674728322658879438870) (lf 7231862348606289805445)) (node (lf 10994466657705893576714) (lf 1117021359777448042) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192781) (lf 131948912345128) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332299202606) (lf 136354475212896) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302663) (lf 139647037456408) (lf 1071971072872398928) (lf 1302663)) (node (lf 62125695672361) (lf 16107044888) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108004269683425430) (lf 8634031084182186917932) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2007253) (lf 1144046255204073572) (lf 2007253) (lf 2007253))) (node (node (lf 10256632915856606773254) (lf 1116987273641295883) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12013887643) (lf 1144000075715215388) (lf 12013887643) (lf 12013887643)) (node (lf 14967070879) (lf 131948912148532) (lf 14967070879) (lf 14967070879)) (node (lf 3293449) (lf 6051198663690790535176) (lf 3293449) (lf 3293449))) (node (node (lf 123158188507292) (lf 14630838362) (lf 123158188507292) (lf 123158188507292)) (node (lf 55531042021381) (lf 94563100622888) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805189808295) (lf 116561118134336) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277119) (lf 7231799293808627335180) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 155655) (lf 3342667) (lf 6493992585651732906004) (lf 155655)) (node (lf 55528894275619) (lf 17046790270) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 131948911951912) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355549880550) (lf 8855419045659984740416) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 79174032212100) (lf 3506545) (lf 936849888569327652) (lf 79174032212100)) (node (lf 3288702989) (lf 1080949679992307736) (lf 3288702989) (lf 3288702989)) (node (lf 1745107) (lf 1144008871808237612) (lf 1745107) (lf 1745107)) (node (lf 9372026984762365821102) (lf 1008926169741606988) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14026940553) (lf 1116978478555529244) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564863632) (lf 128649974808600) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558297154224275482) (lf 8634112148975479734316) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 206716307161192) (lf 134702523645972) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698143899) (lf 6711312395) (lf 14698143899) (lf 14698143899)) (node (lf 11732696719070564040734) (lf 10469605404) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101272273) (lf 1053965465221333044) (lf 15101272273) (lf 15101272273)) (node (lf 3277079) (lf 7674584199774221926408) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3473749) (lf 936849887495585812) (lf 1597575)) (node (lf 30239724216359) (lf 1117009264881107028) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388872717) (lf 819240) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900334251) (lf 14227767372) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 891813892429758502) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 1035922479140667416) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522401300) (lf 864785693166534700) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507057856721) (lf 8855446078252865290324) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013756563) (lf 123151745089547) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 1053928081825529884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 1144014369366392884) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1720444884563509310) (lf 1103486373316771876) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14832345229) (lf 100064618643510) (lf 14832345229) (lf 14832345229)) (node (lf 4362592305) (lf 1116978477548535836) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339076) (lf 1144050653250650164) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3260711) (lf 891813890416492552) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 8560262109091584475156) (lf 4630683653)) (node (lf 57727112241189) (lf 1117015860944044043) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448519) (lf 1053958868151468072) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929895) (lf 139652204838996) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385055) (lf 9328558104) (lf 1044936280431722544) (lf 385055)) (node (lf 11745452199) (lf 12885426200) (lf 11745452199) (lf 11745452199)) (node (lf 16577667271) (lf 954857684640301100) (lf 16577667271) (lf 16577667271)) (node (lf 2023669) (lf 1053965465221365856) (lf 2023669) (lf 2023669))) (node (node (lf 85771907383428) (lf 94563100622859) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 819740897712701468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153249393756454942) (lf 819252) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293443) (lf 134705074077790) (lf 3293443) (lf 3293443))) (node (node (lf 12819095703) (lf 105559827677195) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1080949679992897564) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 981884780365316150) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375413) (lf 6493920523659648335884) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3359083) (lf 828753601236353050) (lf 319495)) (node (lf 11745468587) (lf 1117024658312331376) (lf 11745468587) (lf 11745468587)) (node (lf 12396716465226540220432) (lf 1117021358502264872) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192090831) (lf 16107044964) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695903) (lf 85765396856843) (lf 7969903274725300846660) (lf 1695903)) (node (lf 91882494582086001678942224) (lf 123151745384472) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769429) (lf 8265123224305089069100) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147447) (lf 9150666053121420951658) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 100064618266676) (lf 13745439023113) (lf 13745439023113)) (node (lf 11946770586) (lf 7822239228152575868956) (lf 11946770586) (lf 11946770586)) (node (lf 17114587295) (lf 1008922871206674484) (lf 17114587295) (lf 17114587295)) (node (lf 3244301) (lf 7010429355525432049672) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 1106020) (lf 1335331) (lf 1335331)) (node (lf 116561454579844) (lf 94564711235624) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076843046387410583718) (lf 126456722931776) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408193) (lf 7453178237092054122508) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 6494001592850987663380) (lf 286739)) (node (lf 55528894341157) (lf 9328951372) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385788735498) (lf 12214255656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16644964585) (lf 8634085138372831739968) (lf 16644964585) (lf 16644964585))) (node (node (lf 1138699) (lf 3506547) (lf 8191237164420267802660) (lf 1138699)) (node (lf 130304007577771) (lf 3489988632) (lf 130304007577771) (lf 130304007577771)) (node (lf 1794259) (lf 8043600165833586163756) (lf 1794259) (lf 1794259)) (node (lf 62129856913489) (lf 1144037459110920268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 9060122664) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 1144042956669141016) (lf 3691405331) (lf 3691405331)) (node (lf 122610379350219) (lf 9371999926323713490988) (lf 122610379350219) (lf 122610379350219)) (node (lf 1121531563521933528) (lf 1103512760522489876) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15944730714125) (lf 136347495333899) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114341567) (lf 10469802012) (lf 17114341567) (lf 17114341567)) (node (lf 7181475939) (lf 126450683117620) (lf 7181475939) (lf 7181475939)) (node (lf 3162395) (lf 8781388844198808289288) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3277145) (lf 7453367392674450538516) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1008926169741606923) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 16643981352) (lf 1695823) (lf 1695823)) (node (lf 131407411765419) (lf 15435874380) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 3473791) (lf 999900283486847014) (lf 95118293049477)) (node (lf 4228259887) (lf 105557411659800) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237781) (lf 9150449846254446313516) (lf 121510599237781) (lf 121510599237781)) (node (lf 1085498367919587536) (lf 1080980466318475348) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 29138736029715) (lf 128652189450280) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107957911) (lf 774704901304713244) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 981890277923356724) (lf 15101305045) (lf 15101305045)) (node (lf 140203773386943) (lf 1103490771497566246) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112411) (lf 1116992772206690358) (lf 4228112411) (lf 4228112411)) (node (lf 12953575601) (lf 954848889621086236) (lf 12953575601) (lf 12953575601)) (node (lf 1892455) (lf 8633941017687197483062) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 7969849198544423469064) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 828753600967917590) (lf 11074084997)) (node (lf 26940786647049) (lf 131948912345099) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 119853479051304) (lf 14966972619) (lf 14966972619)) (node (lf 62129856897071) (lf 128657491050586) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187979) (lf 116557292929048) (lf 8560226095687728234544) (lf 1187979)) (node (lf 16040452263) (lf 1144019866924613656) (lf 16040452263) (lf 16040452263)) (node (lf 14967005335) (lf 1035922479140929580) (lf 14967005335) (lf 14967005335)) (node (lf 2023651) (lf 8855491120846208843872) (lf 2023651) (lf 2023651))) (node (node (lf 116558702747780) (lf 981879285827190828) (lf 116558702747780) (lf 116558702747780)) (node (lf 12886417590) (lf 954848888547082268) (lf 12886417590) (lf 12886417590)) (node (lf 140202833862875) (lf 16643981364) (lf 140202833862875) (lf 140202833862875)) (node (lf 3482023) (lf 1103512763743715396) (lf 3482023) (lf 3482023))) (node (node (lf 15100797085) (lf 1116998268757737483) (lf 15100797085) (lf 15100797085)) (node (lf 15235375299) (lf 8855491083462813499420) (lf 15235375299) (lf 15235375299)) (node (lf 135805324288167) (lf 8634031089679745056822) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506485) (lf 7305577262904345001996) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1368199) (lf 3506539) (lf 7674593222366639472676) (lf 1368199)) (node (lf 15772016811) (lf 1144050654123114616) (lf 15772016811) (lf 15772016811)) (node (lf 132506252353681) (lf 819749693805723692) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735759) (lf 131956831289446) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1140957193) (lf 864776894657298443) (lf 8781623064364780814404) (lf 1140957193)) (node (lf 106114751783085) (lf 139646433067032) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549291054346960920) (lf 8855419034664868462636) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 17114800375) (lf 134702523547656) (lf 17114800375) (lf 17114800375))) (node (node (lf 1261056275853246472) (lf 1105972) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 532509) (lf 8855256896282189807644) (lf 532509) (lf 532509)) (node (lf 1585320401457315920) (lf 1080980466318344244) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162383) (lf 7674512142180183867400) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 15435874315) (lf 11208532131) (lf 11208532131)) (node (lf 14228693124) (lf 1116987273641295912) (lf 14228693124) (lf 14228693124)) (node (lf 62129454243941) (lf 139650862661696) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195205) (lf 8560054939110678544396) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 7453232284685629177876) (lf 1106053)) (node (lf 11544076450) (lf 136348770959436) (lf 11544076450) (lf 11544076450)) (node (lf 981897982089117834) (lf 105559827677224) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 58830516477995) (lf 1053947873035321408) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 614411) (lf 3424633) (lf 8560226089090658467876) (lf 614411)) (node (lf 97318390243469) (lf 139646432772120) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 8855256905078282829868) (lf 14698569875) (lf 14698569875)) (node (lf 1657386792662138960) (lf 1144040757645852748) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5570224147) (lf 105562444922920) (lf 5570224147) (lf 5570224147)) (node (lf 1466531) (lf 85765396955164) (lf 1466531) (lf 1466531)) (node (lf 122610245066955) (lf 12214255668) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007277) (lf 1103489670912180246) (lf 2007277) (lf 2007277))) (node (node (lf 1279038238836817932) (lf 864791188308672523) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117023) (lf 136349911810076) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181459491) (lf 139646433263668) (lf 7181459491) (lf 7181459491)) (node (lf 3293467) (lf 7969741112153366380552) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3473755) (lf 8191246162823429537812) (lf 1089541)) (node (lf 127005338427555) (lf 1117012563415990362) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 126450682921000) (lf 7449747535) (lf 7449747535)) (node (lf 1071986469458493610) (lf 17046683724) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 774704907479523466) (lf 85770966892568) (lf 8560199068592405823526) (lf 774704907479523466)) (node (lf 7449468971) (lf 123151745187864) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 119858310889516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085497268139327664) (lf 8855491114249139077204) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 29138736029701) (lf 94567060111404) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802102669479) (lf 774704902915325980) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 1053947873035026484) (lf 1826911) (lf 1826911)) (node (lf 140203706269886) (lf 1103496269324222506) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375858207) (lf 12886007872) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 9150539909450900865052) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 119858981978166) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244331) (lf 7969930263337716285448) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 891813891356016662) (lf 13221601413)) (node (lf 10920940892388331929636) (lf 1117019160485757030) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040845519) (lf 1053965465221333032) (lf 16040845519) (lf 16040845519)) (node (lf 69826438324303) (lf 15033204832) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695889) (lf 123151744958475) (lf 936857586492899398) (lf 1695889)) (node (lf 26941189365801) (lf 15033171992) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577716375) (lf 8043735273822407524396) (lf 16577716375) (lf 16577716375)) (node (lf 1859763) (lf 1117019159478976612) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 94564711235595) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644571321) (lf 1035913683047710748) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862863) (lf 123151745384500) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178761) (lf 7231754255613330292744) (lf 3178761) (lf 3178761))) (node (node (lf 15101075613) (lf 1105996) (lf 15101075613) (lf 15101075613)) (node (lf 55531042021443) (lf 94561490010152) (lf 55531042021443) (lf 55531042021443)) (node (lf 127008828350631) (lf 1053942375477182518) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473719) (lf 8191020978444014092300) (lf 3473719) (lf 3473719)))) (node (node (node (lf 22541666164741) (lf 3285391) (lf 8781397866791225835556) (lf 22541666164741)) (node (lf 26941055131685) (lf 10469212184) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 954857684640104492) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 131407411994799) (lf 136355146301546) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5435957257) (lf 85767007469579) (lf 8781560015069509140550) (lf 5435957257)) (node (lf 132504104607917) (lf 1053958868151468056) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885013) (lf 8486511174787770613804) (lf 16711885013) (lf 16711885013)) (node (lf 17114783975) (lf 134702523580428) (lf 17114783975) (lf 17114783975))) (node (node (lf 10404368996933625331722) (lf 5100699659) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1564735) (lf 7822284264148849655836) (lf 1564735) (lf 1564735)) (node (lf 123710025212121) (lf 119853479051316) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293455) (lf 6124994647185017716744) (lf 3293455) (lf 3293455))) (node (node (lf 11476983971) (lf 16107233392) (lf 11476983971) (lf 11476983971)) (node (lf 1468229558381068294) (lf 426024) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 62129454243881) (lf 8043735284817523802176) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211591) (lf 8560226075896518934540) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 6125012668180596998164) (lf 155653)) (node (lf 1351717) (lf 16644137080) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 6711312424) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642281) (lf 8265123235300205346880) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9740061028098481635332) (lf 3441009) (lf 8560081973902582349860) (lf 9740061028098481635332)) (node (lf 3020251149) (lf 85768618082328) (lf 3020251149) (lf 3020251149)) (node (lf 5704933395) (lf 1053936877918650412) (lf 5704933395) (lf 5704933395)) (node (lf 9372026984762366017742) (lf 116554944118860) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14026940557) (lf 85768618082315) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 123152013983768) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909905995) (lf 1053936877919043628) (lf 52232909905995) (lf 52232909905995)) (node (lf 2023607) (lf 1103509461450686476) (lf 2023607) (lf 2023607))) (node (node (lf 10537361555) (lf 119855827861556) (lf 10537361555) (lf 10537361555)) (node (lf 11732417495893667069982) (lf 8633941003393546321948) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709890961617) (lf 1144034160575987764) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162391) (lf 6125057697579801018376) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1138823) (lf 3375445) (lf 7231916391796985692180) (lf 1138823)) (node (lf 1368103) (lf 116554944118795) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 14227767336) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164155175485482) (lf 9150639008433912496192) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1155085) (lf 3187075) (lf 8560081975002093977638) (lf 1155085)) (node (lf 1062946280693907620) (lf 981879282806915096) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531272257522516036) (lf 7822284272944942678060) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507192074449) (lf 1008922871475208276) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403111059) (lf 9328754728) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 1008892084880736284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253867162) (lf 1053942375476805684) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 69826438225983) (lf 134702523695130) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572230797) (lf 954863182198259723) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 1035913683047907356) (lf 17114325151) (lf 17114325151)) (node (lf 15772442787) (lf 1144042956669141044) (lf 15772442787) (lf 15772442787)) (node (lf 3162407) (lf 8560081958509419560968) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 7969930269934786052116) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 123152013983755) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 981901273039798312) (lf 7449731143) (lf 7449731143)) (node (lf 16175177901) (lf 128657088397396) (lf 16175177901) (lf 16175177901))) (node (node (lf 385035) (lf 94567060045848) (lf 8560226092389193351210) (lf 385035)) (node (lf 11879702695) (lf 139646432870424) (lf 11879702695) (lf 11879702695)) (node (lf 14967054535) (lf 131952938975276) (lf 14967054535) (lf 14967054535)) (node (lf 811059) (lf 1080983764853358682) (lf 811059) (lf 811059))) (node (node (lf 83418980732527781374738436) (lf 11543085063) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 8633850931400998748188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701855) (lf 14227767348) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227907) (lf 134703731900490) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 981890277923356683) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 8634085118581622439964) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777123) (lf 131953610063926) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244337) (lf 6051198665889813790732) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3408231) (lf 7674755344256643710998) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1144042956669140999) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418129) (lf 136347495727144) (lf 62127843418129) (lf 62127843418129)) (node (lf 110621361574202983892762670) (lf 139653010145376) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433735) (lf 85771235426332) (lf 1044953873154637912) (lf 1433735)) (node (lf 62126769446953) (lf 16643981336) (lf 62126769446953) (lf 62126769446953)) (node (lf 1108007568620961942) (lf 8855392013067104190508) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2023543) (lf 9150639029324633423974) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 1116987274916986924) (lf 12282159251) (lf 12282159251)) (node (lf 12752142506) (lf 7084369465202851627036) (lf 12752142506) (lf 12752142506)) (node (lf 140202699612367) (lf 136347495530548) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326217) (lf 6124985639985762959368) (lf 3326217) (lf 3326217))) (node (node (lf 1008911880251736208) (lf 14630469643) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 11953868503918561476612) (lf 954857684640038952) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266394310) (lf 119859653066816) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309887) (lf 7453160222693544607756) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 828752501322055700) (lf 155659)) (node (lf 29140078370853) (lf 119852807847947) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 136347495333928) (lf 58829979639883) (lf 58829979639883)) (node (lf 16108036326) (lf 9150566950839874437184) (lf 16108036326) (lf 16108036326))) (node (node (lf 79174032212100) (lf 3359091) (lf 972878685588357156) (lf 79174032212100)) (node (lf 3020201997) (lf 1116978477548142616) (lf 3020201997) (lf 3020201997)) (node (lf 14698586323) (lf 7084369473998944649260) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762097385646) (lf 119853479051340) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1450129) (lf 1116978477548142603) (lf 1450129) (lf 1450129)) (node (lf 1466419) (lf 136347495727128) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 9150620983040286703660) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 206716307161176) (lf 1103486372243030036) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14698111123) (lf 9328951348) (lf 14698111123) (lf 14698111123)) (node (lf 12953575607) (lf 116558702215196) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976714764496) (lf 1080987063388209204) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293463) (lf 7969732104954111623176) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3490133) (lf 972878684514615316) (lf 1204363)) (node (lf 56628003282983) (lf 1117009263874179083) (lf 56628003282983) (lf 56628003282983)) (node (lf 1495239061920104516) (lf 15435874344) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130307900137643) (lf 14630469708) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 909828290939273254) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1116987273641295896) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 8486367059599694495788) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507057856689) (lf 9150593983432754987092) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161240211) (lf 6711214091) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 1080949679992406044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 12885426228) (lf 15101305051) (lf 15101305051)) (node (lf 1720444884026638398) (lf 1103503965503078436) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 990878240020267148) (lf 100062269456395) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 175926223028272) (lf 1144000075715411996) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603338648727339044) (lf 105565330604086) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3309863) (lf 936849886690279432) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 828752501456273430) (lf 4630814725)) (node (lf 26940786663433) (lf 1117015862219309152) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 1080980466318344232) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574827) (lf 123159932829786) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647199) (lf 1105944) (lf 7969876242132420296752) (lf 647199)) (node (lf 12819226795) (lf 1008911876090232856) (lf 12819226795) (lf 12819226795)) (node (lf 14564253847) (lf 981879282807177260) (lf 14564253847) (lf 14564253847)) (node (lf 2007267) (lf 1080987063388242016) (lf 2007267) (lf 2007267))) (node (node (lf 116558702747794) (lf 954857684640038919) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651826838) (lf 864776894657495068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357932668928030) (lf 15435874356) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3318163) (lf 134705745166440) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 105562445217856) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 1144000075715608604) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 1053942375476985910) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391797) (lf 828743704692031500) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3391851) (lf 7453250302382673575962) (lf 581639)) (node (lf 129204361732267) (lf 1144046255204073483) (lf 129204361732267) (lf 129204361732267)) (node (lf 101553901350691461298487312) (lf 1117024657037197352) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192090799) (lf 16643981412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695919) (lf 85771235524636) (lf 7969930296323065118788) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 6711509016) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287332377) (lf 981879283478380588) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523800679) (lf 9372026982006338224234) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346069) (lf 100059182432267) (lf 48929945346069) (lf 48929945346069)) (node (lf 104465551409306) (lf 8264961085922410414108) (lf 104465551409306) (lf 104465551409306)) (node (lf 9371954918371161129118) (lf 116554944118836) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260685) (lf 7231790284410349322248) (lf 3260685) (lf 3260685))) (node (node (lf 2617548835) (lf 819211) (lf 2617548835) (lf 2617548835)) (node (lf 13222035588) (lf 1035922479140667432) (lf 13222035588) (lf 13222035588)) (node (lf 9076870068535266164902) (lf 128655746220096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522881) (lf 7231862344203410636812) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 828753600833699860) (lf 548883)) (node (lf 55528894275589) (lf 128649974611979) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410416439491) (lf 12885426216) (lf 120410416439491) (lf 120410416439491)) (node (lf 1925227) (lf 9150593972437638709312) (lf 1925227) (lf 1925227))) (node (node (lf 106507) (lf 3252619) (lf 8560172045895129923620) (lf 106507)) (node (lf 95119232770189) (lf 327704) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 8264961094718503436332) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 128649974808652) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 9328558120) (lf 1543675923) (lf 1543675923)) (node (lf 1499315) (lf 1117024657037197336) (lf 1499315) (lf 1499315)) (node (lf 122610379350171) (lf 9150666019036560490540) (lf 122610379350171) (lf 122610379350171)) (node (lf 1121531563521933496) (lf 1103473178237517846) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1946378261) (lf 136348770959412) (lf 1946378261) (lf 1946378261)) (node (lf 106115691372719) (lf 126454307012636) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806339) (lf 128649974808628) (lf 6778806339) (lf 6778806339)) (node (lf 3195163) (lf 6494001586253917896712) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3359067) (lf 7674728321559367811092) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 119853479051275) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 17046683688) (lf 5436465227) (lf 5436465227)) (node (lf 129207851638955) (lf 15704342604) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 1044936279760633894) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 426008) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 9371810775139363586092) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587504) (lf 1117009263874310228) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46732801122323) (lf 136348770959400) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091751) (lf 6715389547731715719196) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 1008911876090232884) (lf 15101304989) (lf 15101304989)) (node (lf 140204243271902) (lf 1103496269055787046) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375596059) (lf 1116992772475125814) (lf 6375596059) (lf 6375596059)) (node (lf 12953526449) (lf 8486457122796149047324) (lf 12953526449) (lf 12953526449)) (node (lf 61029942616135) (lf 9371810780636921724982) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522857) (lf 7453367386077380771848) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 7969741119849947774998) (lf 13221568645)) (node (lf 57727649128485) (lf 136348770959460) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714443) (lf 1117012562409111592) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574799) (lf 131956025983066) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187975) (lf 116557561364504) (lf 8781695110963702595632) (lf 1187975)) (node (lf 16040583343) (lf 622616) (lf 16040583343) (lf 16040583343)) (node (lf 14161600663) (lf 1053936877918847020) (lf 14161600663) (lf 14161600663)) (node (lf 2023635) (lf 9150639026026098540640) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 981879282806915083) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 981870486713958428) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321423) (lf 17046683700) (lf 15101321423) (lf 15101321423)) (node (lf 3514795) (lf 1103512763877933126) (lf 3514795) (lf 3514795))) (node (node (lf 15101075615) (lf 1116998270033264704) (lf 15101075615) (lf 15101075615)) (node (lf 8338874188302428700867) (lf 9150638988642703196188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 9371900852629469298742) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522869) (lf 7453151215494289850380) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3162479) (lf 7969741127546529169444) (lf 1630343)) (node (lf 15771984035) (lf 774704900767711256) (lf 15771984035) (lf 15771984035)) (node (lf 131956429430990) (lf 864785690750517292) (lf 131956429430990) (lf 131956429430990)) (node (lf 140203907735727) (lf 136354877866086) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473613) (lf 10470088732) (lf 7674755370644922777670) (lf 3288473613)) (node (lf 132503030849709) (lf 981901273039798296) (lf 132503030849709) (lf 132503030849709)) (node (lf 1549304248486494232) (lf 9150566939844758159404) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 16712130791) (lf 1103463281961631756) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 425995) (lf 1269787) (lf 1269787)) (node (lf 434221) (lf 9371765730346996776988) (lf 434221) (lf 434221)) (node (lf 193520556818520) (lf 1117009263874179124) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211535) (lf 7969660047360073564168) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 15704580202) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1144008871808172072) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 981890277923455040) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227973) (lf 8560081960708442816524) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 7674593213570546450452) (lf 1138821)) (node (lf 94569074278532) (lf 139646433067019) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053955576127045770) (lf 1053947873035026472) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1630363545429098570) (lf 1116998268758032448) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155211) (lf 3449251) (lf 8781695104366632828964) (lf 1155211)) (node (lf 130304007577765) (lf 94561490010136) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 9150404810258172526636) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138928) (lf 1080992560946430028) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10134659219) (lf 1105960) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 864776894657396764) (lf 1466515) (lf 1466515)) (node (lf 122610245066907) (lf 100060658843700) (lf 122610245066907) (lf 122610245066907)) (node (lf 2007261) (lf 1103490770423824406) (lf 2007261) (lf 2007261))) (node (node (lf 10537361557) (lf 12214255623) (lf 10537361557) (lf 10537361557)) (node (lf 12819292335) (lf 139648446742556) (lf 12819292335) (lf 12819292335)) (node (lf 15772475619) (lf 1053968763756265524) (lf 15772475619) (lf 15772475619)) (node (lf 3326235) (lf 8560036922513145774088) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3490139) (lf 8560181044298291658772) (lf 872488965)) (node (lf 819750800901554310) (lf 1117012562409111563) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 128649974612008) (lf 5302214727) (lf 5302214727)) (node (lf 1062978719843958954) (lf 119860995244116) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 774704907278172292) (lf 85763786211339) (lf 8781559997477323096102) (lf 774704907278172292)) (node (lf 4228243495) (lf 6711312408) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 123156845821996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974947) (lf 9371999948313946046548) (lf 974947) (lf 974947))) (node (node (lf 46732801155093) (lf 94561490010123) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 7822194192156302082076) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690034767) (lf 1080969471201902644) (lf 53332690034767) (lf 53332690034767)) (node (lf 1148553160883421374) (lf 1103512761998884906) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302683) (lf 12885426187) (lf 1302683) (lf 1302683)) (node (lf 5033730115) (lf 9371900838335818137628) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780423) (lf 123157516910646) (lf 65428391780423) (lf 65428391780423)) (node (lf 3309867) (lf 8560226073697495678984) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 972878684648833046) (lf 11074183301)) (node (lf 10920940888539839889416) (lf 1117019160754192486) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1712209) (lf 1117015860944044072) (lf 1712209) (lf 1712209)) (node (lf 69826438324271) (lf 126458870415456) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1302667) (lf 9328951320) (lf 1044943977549987910) (lf 1302667)) (node (lf 62125695688745) (lf 819224) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568621060294) (lf 8265096202707324796972) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1728691) (lf 1080992560946430052) (lf 1728691) (lf 1728691))) (node (node (lf 10256524826167014998022) (lf 94567328940076) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819259563) (lf 1053928081825628188) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862815) (lf 6711509044) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211529) (lf 7453115184498247565320) (lf 3211529) (lf 3211529))) (node (node (lf 15101075601) (lf 1138764) (lf 15101075601) (lf 15101075601)) (node (lf 55531042086981) (lf 819749693805658152) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 9371981917422762115126) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522871) (lf 8559955859918876213260) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666230281) (lf 3309935) (lf 8560054952304818077732) (lf 22541666230281)) (node (lf 3288703019) (lf 85767007469592) (lf 3288703019) (lf 3288703019)) (node (lf 1080987069898670224) (lf 981879282806980652) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203773485263) (lf 139653681234026) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5436219409) (lf 954848891969896476) (lf 8191291228506517274698) (lf 5436219409)) (node (lf 132503030833297) (lf 1080980466318344216) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950553) (lf 8634085127377715462188) (lf 16711950553) (lf 16711950553)) (node (lf 2089207) (lf 1103486371706159116) (lf 2089207) (lf 2089207))) (node (node (lf 10404368998033136959498) (lf 9328754740) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956087) (lf 8043645193033766928412) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321437) (lf 1035947767908483124) (lf 15101321437) (lf 15101321437)) (node (lf 3326223) (lf 6493929528659879837704) (lf 3326223) (lf 3326223))) (node (node (lf 12013854883) (lf 16107044875) (lf 12013854883) (lf 12013854883)) (node (lf 1468229558850871302) (lf 5100699688) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 66527500754985) (lf 954868680830386240) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227975) (lf 6124994653782087483412) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 8191048004439824875540) (lf 286725)) (node (lf 29139809902627) (lf 17046757502) (lf 29139809902627) (lf 29139809902627)) (node (lf 1035941177349128326) (lf 126450682724392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 981890278594658368) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9740061028098951421958) (lf 3457393) (lf 8781442902787499622436) (lf 9740061028098951421958)) (node (lf 3288703013) (lf 1035913683047514136) (lf 3288703013) (lf 3288703013)) (node (lf 6107586627) (lf 1080958476085526572) (lf 6107586627) (lf 6107586627)) (node (lf 9372026984762366017710) (lf 1053958868151468108) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1187977) (lf 85771235917852) (lf 1187977) (lf 1187977)) (node (lf 8855301943827497320592) (lf 1035951066443415576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232909840411) (lf 1116987273641754668) (lf 52232909840411) (lf 52232909840411)) (node (lf 2039929) (lf 1103512759985618956) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603027) (lf 119852807651339) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732696719620923834398) (lf 9150449837458353291292) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101305049) (lf 123152013983796) (lf 15101305049) (lf 15101305049)) (node (lf 3211543) (lf 6493992579054663139336) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3391829) (lf 7969786154746709934100) (lf 1204359)) (node (lf 30239321546787) (lf 1053958868151468039) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921869) (lf 14630469672) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407546245323) (lf 9371999937318829768768) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 42334217805837) (lf 3219847) (lf 855785095410728998) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 1008900880973791256) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531272257522515988) (lf 8043645201829859950636) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507192074417) (lf 8486511196778003169364) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013723795) (lf 116557292929064) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 85768618180636) (lf 1499191) (lf 1499191)) (node (lf 999920078253801626) (lf 1080963973643681844) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1720444884563640414) (lf 1103492969715548186) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10537312397) (lf 981884780365135883) (lf 10537312397) (lf 10537312397)) (node (lf 9371810785588483047582) (lf 1053928081825824796) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1053968771877191842) (lf 1117024657037197364) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3211559) (lf 8781442887394336833544) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 8560226080294565445652) (lf 2483134469)) (node (lf 26940786663461) (lf 1053965465221333003) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 1008922871206674472) (lf 7449862223) (lf 7449862223)) (node (lf 131957302050988) (lf 131955623329876) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 647179) (lf 94560952975371) (lf 936849889374634032) (lf 647179)) (node (lf 12819243183) (lf 12214255640) (lf 12819243183) (lf 12819243183)) (node (lf 16577716441) (lf 136350985551916) (lf 16577716441) (lf 16577716441)) (node (lf 679987) (lf 1144034160576069722) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 11543830572) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 9150359765465805717532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451359) (lf 14630469684) (lf 69825364451359) (lf 69825364451359)) (node (lf 3252619) (lf 134704134553680) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 1008911876090232843) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 9371954881531346681884) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643271) (lf 136351656640566) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309873) (lf 6124985642184786214924) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3424615) (lf 7969930271034297679894) (lf 73735)) (node (lf 10994736874783114616842) (lf 1144042956669141003) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 62128917192721) (lf 1080990361923141672) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090855) (lf 15435874404) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695879) (lf 774704900767711243) (lf 1071984267011932264) (lf 1695879)) (node (lf 62125695639569) (lf 17046683672) (lf 62125695639569) (lf 62125695639569)) (node (lf 1108007568218308758) (lf 9150539918246993887276) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8523817079) (lf 9150666050922397696102) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282224791) (lf 1144008872412823596) (lf 12282224791) (lf 12282224791)) (node (lf 12752142490) (lf 100066027552796) (lf 12752142490) (lf 12752142490)) (node (lf 140202699612319) (lf 139646433067060) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178765) (lf 6493920521460625080328) (lf 3178765) (lf 3178765))) (node (node (lf 123158188507280) (lf 15033491552) (lf 123158188507280) (lf 123158188507280)) (node (lf 11953940565910645915652) (lf 981879282806915112) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266394278) (lf 123158187999296) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326271) (lf 7674521151578461880332) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 8560027921910960783380) (lf 286731)) (node (lf 55528357437477) (lf 123151745384459) (lf 55528357437477) (lf 55528357437477)) (node (lf 99739700883462732043010058) (lf 139646432870440) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16644907238) (lf 9371927879724791709760) (lf 16644907238) (lf 16644907238))) (node (node (lf 9664798854) (lf 3391859) (lf 1044936279626416164) (lf 9664798854)) (node (lf 97318390292645) (lf 1144000075715018776) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 100067101294636) (lf 14295916739) (lf 14295916739)) (node (lf 9372022478413690945710) (lf 1053962166686400588) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1712273) (lf 1116978478823964700) (lf 1712273) (lf 1712273)) (node (lf 3691421747) (lf 139646433263640) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 9371981911925203976236) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 206716307046488) (lf 1103503964429336596) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 8043492070650799079562) (lf 128649974415371) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 119857237147676) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 1117015860944044084) (lf 1859683) (lf 1859683)) (node (lf 3326231) (lf 8191093033839028895752) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3539285) (lf 1044936278552674324) (lf 1335435)) (node (lf 56628540153895) (lf 1144030862645379156) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920104460) (lf 15704342568) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411962059) (lf 15033172044) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95117487743109) (lf 3408255) (lf 936849888703545382) (lf 95117487743109)) (node (lf 3288719403) (lf 1144008871808172056) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 8633941012189639344172) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057660081) (lf 9371954912317672259668) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 126452897726504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 1116978477548240924) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 105558217064500) (lf 14832853205) (lf 14832853205)) (node (lf 140204310388927) (lf 1103509463061299236) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302559) (lf 1053942375476805643) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 8043735265026314502172) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603336999258325028) (lf 8043645207327418089526) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326247) (lf 972878683709308936) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 8191093041535610290198) (lf 9463472261)) (node (lf 57727649128487) (lf 1144037459110920203) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040730831) (lf 1117009263874179112) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574823) (lf 14630551642) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647215) (lf 196619) (lf 7969903263730184568880) (lf 647215)) (node (lf 16040452267) (lf 105559827677208) (lf 16040452267) (lf 16040452267)) (node (lf 16577667223) (lf 1008900880974053420) (lf 16577667223) (lf 16577667223)) (node (lf 2007251) (lf 1144037459110953056) (lf 2007251) (lf 2007251))) (node (node (lf 116558232961156) (lf 954857688062918700) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 10469408796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321435) (lf 15704342580) (lf 15101321435) (lf 15101321435)) (node (lf 3326211) (lf 134706147819630) (lf 3326211) (lf 3326211))) (node (node (lf 14966841503) (lf 1053947873035026443) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 8634112140179386712092) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 1144014369366573110) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424565) (lf 7010429357724455305228) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122439) (lf 3441003) (lf 6494001601647080685604) (lf 1122439)) (node (lf 11611234467) (lf 1144050653854679160) (lf 11611234467) (lf 11611234467)) (node (lf 12396716473473078771728) (lf 1144046255204073512) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203907735783) (lf 17046683748) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7600842271574581133446) (lf 819740897712504843) (lf 8560226106682844512324) (lf 7600842271574581133446)) (node (lf 91882494649641645491159056) (lf 128649974611992) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526426865689) (lf 8486484153190006341676) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800631) (lf 9372063010803357253738) (lf 8523800631) (lf 8523800631))) (node (node (lf 48929945346057) (lf 105562176487476) (lf 48929945346057) (lf 48929945346057)) (node (lf 532533) (lf 8486322014807327686684) (lf 532533) (lf 532533)) (node (lf 1843297) (lf 1035944469373550644) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 7305577260705321746440) (lf 3293453) (lf 3293453))) (node (node (lf 2885984291) (lf 1138788) (lf 2885984291) (lf 2885984291)) (node (lf 116561454579844) (lf 1053936877918584872) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870067985174806694) (lf 131954281152576) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3547567) (lf 8560027917512914272268) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3539277) (lf 7231871355800711905300) (lf 548899)) (node (lf 88253503491431971867082756) (lf 131948912148491) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129207314800843) (lf 954868679756480552) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076801099) (lf 9371954901322555981888) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 221195) (lf 3375481) (lf 8191246171619522560036) (lf 221195)) (node (lf 130303739125925) (lf 131948911853592) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728659) (lf 819749696892747820) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 131948912345164) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 100059182333963) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 1144050653250650136) (lf 12282388643) (lf 12282388643)) (node (lf 121510733439179) (lf 9372062976718496792620) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121531563521802424) (lf 1103478675795738646) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1946378253) (lf 139647037456436) (lf 1946378253) (lf 1946378253)) (node (lf 140200686117047) (lf 128653330300956) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778806307) (lf 131948912345140) (lf 6778806307) (lf 6778806307)) (node (lf 3244315) (lf 828753600028393480) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3391835) (lf 7969876226739257507860) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 1053962166686400523) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 119852807847976) (lf 5436465223) (lf 5436465223)) (node (lf 1071986469458690250) (lf 16107044940) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 702640716170477700) (lf 9060024331) (lf 1071957877524906022) (lf 702640716170477700)) (node (lf 3154468903) (lf 5100699672) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 11543347244) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919390896) (lf 1144030862041186388) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 29139004497941) (lf 139646432772107) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091735) (lf 7084324429206577840156) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 105559827677236) (lf 14832803997) (lf 14832803997)) (node (lf 140204243271870) (lf 1103512761730449446) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 4228112407) (lf 1144014369366392843) (lf 4228112407) (lf 4228112407)) (node (lf 106115624272048) (lf 8634031075386093895708) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029942616103) (lf 12214435894) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162411) (lf 7674728314962298044424) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 828759098526138390) (lf 10000375941)) (node (lf 57727112224777) (lf 139646433263627) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 123152013983784) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574767) (lf 136354072559706) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302673) (lf 119852807421963) (lf 936856486981271620) (lf 1302673)) (node (lf 8781505959783715651750) (lf 14227767320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16577716423) (lf 1116987273641558060) (lf 16577716423) (lf 16577716423)) (node (lf 2023603) (lf 9371999954911015813216) (lf 2023603) (lf 2023603))) (node (node (lf 30238247673875) (lf 1008900880973791243) (lf 30238247673875) (lf 30238247673875)) (node (lf 16644513974) (lf 1008892084880834588) (lf 16644513974) (lf 16644513974)) (node (lf 17114603743) (lf 116553870311476) (lf 17114603743) (lf 17114603743)) (node (lf 3547567) (lf 1103509466014089296) (lf 3547567) (lf 3547567))) (node (node (lf 12953297041) (lf 1144019866924613643) (lf 12953297041) (lf 12953297041)) (node (lf 1613893) (lf 9371999917527620468764) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 8634085132875273601078) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359031) (lf 7674512144379207122956) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3244399) (lf 8191102056431446442020) (lf 1122313)) (node (lf 8633859947400709554314) (lf 85765396856856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123159329751184) (lf 11543150636) (lf 123159329751184) (lf 123159329751184)) (node (lf 140203773485287) (lf 139653412798566) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5435957261) (lf 10469212171) (lf 8191264204709729747014) (lf 5435957261)) (node (lf 132504104607919) (lf 116554944118808) (lf 132504104607919) (lf 132504104607919)) (node (lf 1549304248956297240) (lf 9371927868729675431980) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2040055) (lf 1103466580496564236) (lf 2040055) (lf 2040055))) (node (node (lf 10404098780955983101962) (lf 1138740) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 434205) (lf 105563585773596) (lf 434205) (lf 434205)) (node (lf 193520556818512) (lf 1144030862041055284) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244303) (lf 8559955857719852957704) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 15704342539) (lf 12013838499) (lf 12013838499)) (node (lf 1468216364241534982) (lf 100059182432296) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 57731273498665) (lf 1116998268757835840) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342661) (lf 936849886958714892) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 7969741118750436147220) (lf 1204357)) (node (lf 11074289796) (lf 139647305891916) (lf 11074289796) (lf 11074289796)) (node (lf 1053962173398212746) (lf 1116998268757737512) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1630363545429098538) (lf 1144019866924908608) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1269899) (lf 3473785) (lf 828755801064947750) (lf 1269899)) (node (lf 130304007577741) (lf 864785690750451736) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369429) (lf 9371765739143089799212) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657386792259289136) (lf 1144042956669141068) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10403094675) (lf 1138728) (lf 10403094675) (lf 10403094675)) (node (lf 3557187621) (lf 10469310492) (lf 3557187621) (lf 3557187621)) (node (lf 122610245001371) (lf 954863182198259764) (lf 122610245001371) (lf 122610245001371)) (node (lf 1941725) (lf 1103496267982045206) (lf 1941725) (lf 1941725))) (node (node (lf 10537361549) (lf 12214919222) (lf 10537361549) (lf 10537361549)) (node (lf 12819292319) (lf 954848888547278876) (lf 12819292319) (lf 12819292319)) (node (lf 15504007363) (lf 1117019159478976564) (lf 15504007363) (lf 15504007363)) (node (lf 3473693) (lf 8781397851398063046664) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3162463) (lf 7674755343157132083220) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1117012563684425818) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 131948912148520) (lf 6375989323) (lf 6375989323)) (node (lf 1071985919098699946) (lf 123159530176596) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 139275) (lf 85771235328024) (lf 8560226090190170095654) (lf 139275)) (node (lf 7449468967) (lf 126450682724376) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 11543543852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974931) (lf 1008926170010091610) (lf 974931) (lf 974931))) (node (node (lf 46732801187861) (lf 819749699241558060) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 8043555121041219354652) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 1116998268757737524) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162371) (lf 134702926594110) (lf 3162371) (lf 3162371))) (node (node (lf 1302679) (lf 12886040640) (lf 1302679) (lf 1302679)) (node (lf 5033746499) (lf 8634058096983858167836) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 12214632502) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326251) (lf 8781695088973470040072) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 7969849206241004863510) (lf 13221666949)) (node (lf 10920940892388331913224) (lf 1080992560946429963) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 62127843434573) (lf 1144037459110920232) (lf 62127843434573) (lf 62127843434573)) (node (lf 110620845065368920025317422) (lf 128657893703776) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433739) (lf 136348502523928) (lf 1071965575314260038) (lf 1433739)) (node (lf 62126769446959) (lf 15435874328) (lf 62126769446959) (lf 62126769446959)) (node (lf 999917878626533526) (lf 954857685714108460) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1108019663920054450) (lf 1117021358502264932) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256632912558071889926) (lf 1053936877918584843) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819259547) (lf 1080949679992504348) (lf 12819259547) (lf 12819259547)) (node (lf 14967070927) (lf 126450682921012) (lf 14967070927) (lf 14967070927)) (node (lf 3227913) (lf 7674476113383164837896) (lf 3227913) (lf 3227913))) (node (node (lf 105563720745104) (lf 14228185172) (lf 105563720745104) (lf 105563720745104)) (node (lf 46734412128261) (lf 864785690750451752) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726941351) (lf 9371999931821271629878) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211583) (lf 8781316788803793485836) (lf 3211583) (lf 3211583)))) (node (node (node (lf 79790579942186610048679940) (lf 3342703) (lf 828759099465662500) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 954848888546885656) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430928) (lf 1008900880973856812) (lf 131956429430928) (lf 131956429430928)) (node (lf 140203773485231) (lf 136355548954736) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731940489) (lf 954848888546885643) (lf 8781695125257353756746) (lf 9731940489)) (node (lf 132504104607889) (lf 1117009263874179096) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930389) (lf 9150593961442522431532) (lf 136904298930389) (lf 136904298930389)) (node (lf 17114783927) (lf 1103492968776024076) (lf 17114783927) (lf 17114783927))) (node (node (lf 87421711769747) (lf 116557292929076) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956063) (lf 8265006121918684200988) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025179345) (lf 1053962166686400564) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178773) (lf 828744803935240200) (lf 3178773) (lf 3178773))) (node (node (lf 15235080355) (lf 16107266160) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 116553870114856) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642341) (lf 8634031095177303195712) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260743) (lf 6493929535256949604372) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 6125057704176870785044) (lf 548869)) (node (lf 55528088969251) (lf 17046683659) (lf 55528088969251) (lf 55528088969251)) (node (lf 1663051) (lf 128649974415400) (lf 1663051) (lf 1663051)) (node (lf 136355549880550) (lf 8634058116775067467840) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 79174032212100) (lf 3482023) (lf 882806693040783396) (lf 79174032212100)) (node (lf 26941055082509) (lf 1053928081825431576) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 1116987273641361452) (lf 6107586579) (lf 6107586579)) (node (lf 8855513644349823500462) (lf 1144030862041055308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11879456905) (lf 1053928081825431563) (lf 11879456905) (lf 11879456905)) (node (lf 1080969475564880016) (lf 1144037459110920216) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1558297154224275530) (lf 1144008871808630828) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1693419988264484952) (lf 1103472078591655956) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14698127515) (lf 123154362794036) (lf 14698127515) (lf 14698127515)) (node (lf 96114251527134608588390430) (lf 9371810766343270563868) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305041) (lf 1035951066443415604) (lf 15101305041) (lf 15101305041)) (node (lf 3227927) (lf 828752500516749320) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3424597) (lf 8560081965106489327636) (lf 1335431)) (node (lf 56627600613411) (lf 1053958868151468043) (lf 56627600613411) (lf 56627600613411)) (node (lf 42336231399437) (lf 15033172008) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245291) (lf 9372062987713613070400) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 882806693175001126) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 94564711235608) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531270608053633044) (lf 8265006130714777223212) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507191877809) (lf 8634085149367948017748) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 119852807553035) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1035913683047612444) (lf 34638307581975) (lf 34638307581975)) (node (lf 990912328639266970) (lf 1116992771199516724) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1720444884563640382) (lf 134702523777060) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14832345237) (lf 1008906378532012043) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 1080949679992700956) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 1144046255204073524) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 882806691161735176) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 8191327227616722354196) (lf 4630618117)) (node (lf 22542605918217) (lf 1080987063388209163) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 116554944118824) (lf 14027448523) (lf 14027448523)) (node (lf 1957999) (lf 136353669906516) (lf 1957999) (lf 1957999))) (node (node (lf 385031) (lf 9060122648) (lf 972878686393663536) (lf 385031)) (node (lf 16040468655) (lf 954863182198259736) (lf 16040468655) (lf 16040468655)) (node (lf 14967054487) (lf 139649520484396) (lf 14967054487) (lf 14967054487)) (node (lf 1666396739890462770) (lf 9371999951612480929882) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670533) (lf 11543085067) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 9371720694350722990108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12913288357932669026382) (lf 15033172020) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3260675) (lf 134704671424600) (lf 3260675) (lf 3260675))) (node (node (lf 14966579355) (lf 105559827677191) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1053928081826021404) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 139650191573046) (lf 128108608643239) (lf 128108608643239)) (node (lf 3326257) (lf 6272559594774731063308) (lf 3326257) (lf 3326257)))) (node (node (node (lf 188423) (lf 3457383) (lf 8560226081394077073430) (lf 188423)) (node (lf 10994736874783047434250) (lf 1117024657037197323) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396644407632502292496) (lf 1117019159478976552) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140203907735787) (lf 15704342628) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433759) (lf 85770967089180) (lf 7674755369545411149892) (lf 1433759)) (node (lf 91880723694654925561987088) (lf 116553870311448) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1777753) (lf 9371900847131911159852) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 9372063008604333998182) (lf 8121147495) (lf 8121147495))) (node (node (lf 819742003734659206) (lf 1144008871808172043) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752076954) (lf 819740899189112860) (lf 12752076954) (lf 12752076954)) (node (lf 17114587343) (lf 981901273039798324) (lf 17114587343) (lf 17114587343)) (node (lf 3195149) (lf 828743704423596040) (lf 3195149) (lf 3195149))) (node (node (lf 123158188490896) (lf 15033171979) (lf 123158188490896) (lf 123158188490896)) (node (lf 14228693186) (lf 1008900880973791272) (lf 14228693186) (lf 14228693186)) (node (lf 8781695141208057757862) (lf 12885721152) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3350935) (lf 6272586616372495335436) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3440973) (lf 8781388850795878055956) (lf 548875)) (node (lf 55528894308389) (lf 6711509003) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291179273090748661770) (lf 864791188308672552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880550) (lf 1008911876358930496) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 9664798852) (lf 3424627) (lf 7969876235535350530084) (lf 9664798852)) (node (lf 97318390292621) (lf 94560953106456) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 7822239236948668891180) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 123152013983820) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 94567328481320) (lf 14027202705) (lf 14027202705)) (node (lf 3691405347) (lf 1117021358502264856) (lf 3691405347) (lf 3691405347)) (node (lf 12765570287405265141786) (lf 9150638997438796218412) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 136904835801273) (lf 1103509461987557396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1286173) (lf 136348502523956) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 123155772080156) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 1144037459110920244) (lf 6913040483) (lf 6913040483)) (node (lf 3522841) (lf 8560027915313891016712) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3178841) (lf 7969849205141493235732) (lf 1597579)) (node (lf 56628540203047) (lf 1144030862041055243) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495237412451287052) (lf 16107044904) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411962027) (lf 819276) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293082253) (lf 3441023) (lf 972878685722574886) (lf 95118293082253)) (node (lf 3288719399) (lf 100059182432280) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 8855301941074556616748) (lf 121510599237829) (lf 121510599237829)) (node (lf 132506789224625) (lf 1053958868151599188) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 126453166161960) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1144000075715117084) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 954868679756480564) (lf 14832853149) (lf 14832853149)) (node (lf 140204310257855) (lf 134702523793446) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2080595991) (lf 1080963973643681803) (lf 2080595991) (lf 2080595991)) (node (lf 12953575609) (lf 8265096193911231774748) (lf 12953575609) (lf 12953575609)) (node (lf 1603338648727093284) (lf 864791190724673590) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408169) (lf 1044936277747367944) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 8560027923010472411158) (lf 10000343173)) (node (lf 57727112241161) (lf 128649974808587) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893198023) (lf 1144030862041055272) (lf 13893198023) (lf 13893198023)) (node (lf 62129856897103) (lf 126458467762266) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81605370723245044590002182) (lf 1138712) (lf 7969930285327948841008) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1053947873035026456) (lf 12819226791) (lf 12819226791)) (node (lf 14967005383) (lf 94564711497772) (lf 14967005383) (lf 14967005383)) (node (lf 2007219) (lf 9371981940512506298464) (lf 2007219) (lf 2007219))) (node (node (lf 954848892909928580) (lf 954857684640038923) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 85767007666204) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195727) (lf 16107044916) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 1103512763341062206) (lf 3350935) (lf 3350935))) (node (node (lf 12953313437) (lf 1080969471201902603) (lf 12953313437) (lf 12953313437)) (node (lf 14161633475) (lf 9150620974244193681436) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 8265096208204882935862) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473717) (lf 7231790286609372577804) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3457387) (lf 828753601907441700) (lf 1237127)) (node (lf 15772000427) (lf 1144050653250650123) (lf 15772000427) (lf 15772000427)) (node (lf 132506252353743) (lf 1144050653250650152) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058031) (lf 128658296356966) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187857) (lf 864776899422322716) (lf 8560262135479863541828) (lf 1187857)) (node (lf 91882494649641645356941328) (lf 136347495530520) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 66526963769369) (lf 8634058105779951190060) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986798647) (lf 9372063014101892137072) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945329673) (lf 105557411659787) (lf 48929945329673) (lf 48929945329673)) (node (lf 532525) (lf 8633895967397272535068) (lf 532525) (lf 532525)) (node (lf 53332690018385) (lf 1053958868151468084) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326221) (lf 7453151213295266594824) (lf 3326221) (lf 3326221))) (node (node (lf 2886000675) (lf 15436144742) (lf 2886000675) (lf 2886000675)) (node (lf 116561454579844) (lf 1080958476085461032) (lf 116561454579844) (lf 116561454579844)) (node (lf 1908841) (lf 136352327729216) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 828753600296828940) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 7305658332095684329492) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 136347495530507) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 981890277923356712) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 1035933474257403968) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 3408249) (lf 8191264186018032074788) (lf 352267)) (node (lf 130303739125901) (lf 136347495235608) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569923) (lf 8486322023603420708908) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 139646433263692) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 105557411561483) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 774704900767809564) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 864791188308672564) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121530463204868280) (lf 134702523662358) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1946329101) (lf 139646432870411) (lf 1946329101) (lf 1946329101)) (node (lf 140200686117039) (lf 131951865233436) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181492323) (lf 136347495727156) (lf 7181492323) (lf 7181492323)) (node (lf 3277083) (lf 7674593206973476683784) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 8560172037099036901396) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1080983764853276683) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 123151745384488) (lf 6376005711) (lf 6376005711)) (node (lf 1071986469458690218) (lf 16643981388) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 774698310208405636) (lf 1105931) (lf 7453376409769309945894) (lf 774698310208405636)) (node (lf 4228243499) (lf 119852807651352) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 116559775957036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367650955440) (lf 9371981933915436531796) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46731190542357) (lf 94561490010119) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 94568469331996) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008927827197329564) (lf 1035933474257109044) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 140204243140798) (lf 134702523826218) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6375596055) (lf 12885426183) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 8855392004271011168284) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 116560447045686) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195179) (lf 7674755336560062316552) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 7969786155846221561878) (lf 11074117765)) (node (lf 57727649128457) (lf 139647305891940) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714439) (lf 1035951066443415592) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324327) (lf 139652607492186) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 119856096296984) (lf 1044942878038360132) (lf 1433745)) (node (lf 1450033) (lf 14630469656) (lf 1450033) (lf 1450033)) (node (lf 14966907031) (lf 1144008871808434220) (lf 14966907031) (lf 14966907031)) (node (lf 1859795) (lf 1080990361923141732) (lf 1859795) (lf 1859795))) (node (node (lf 30238650343447) (lf 94564711235591) (lf 30238650343447) (lf 30238650343447)) (node (lf 136352328261814) (lf 85768618278940) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321375) (lf 119852807847988) (lf 15101321375) (lf 15101321375)) (node (lf 3383707) (lf 5460866824533992112136) (lf 3383707) (lf 3383707))) (node (node (lf 15100780689) (lf 622599) (lf 15100780689) (lf 15100780689)) (node (lf 46734412128323) (lf 9372026939125384740892) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143526567) (lf 9371954895824997842998) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424567) (lf 7969660049559096819724) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541129293829) (lf 3260783) (lf 8560036937906308562980) (lf 22541129293829)) (node (lf 1417261) (lf 819740897712504856) (lf 1417261) (lf 1417261)) (node (lf 131955422773392) (lf 94563100688428) (lf 131955422773392) (lf 131955422773392)) (node (lf 131407411994831) (lf 131957099724906) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473609) (lf 10470121500) (lf 8560199086184591867974) (lf 3288473609)) (node (lf 106114751766673) (lf 1035944469373550616) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 1008900881242652716) (lf 15101272277) (lf 15101272277)) (node (lf 16712130743) (lf 1103475376589717516) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590831888008332066826) (lf 5100699655) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 368669) (lf 864776895462899740) (lf 368669) (lf 368669)) (node (lf 193520556769360) (lf 1008926169741606964) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260687) (lf 6051207670890045292552) (lf 3260687) (lf 3260687))) (node (node (lf 15235063971) (lf 15704612970) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 105557411659816) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 1144019866924712000) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162439) (lf 7969876222341210996748) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 8191102047635353419796) (lf 1335429)) (node (lf 94569074278532) (lf 1008922871206674439) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173196812426) (lf 1144019866924613672) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1630363545428901930) (lf 9150620994035402981440) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1400971) (lf 3506553) (lf 828759099599880230) (lf 1400971)) (node (lf 130303739076749) (lf 11543085080) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 105564659515436) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107241) (lf 981901273710936148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 5100601351) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 85767007567900) (lf 3557187605) (lf 3557187605)) (node (lf 120410684874907) (lf 100062269456436) (lf 120410684874907) (lf 120410684874907)) (node (lf 16376496348) (lf 1103512760656707606) (lf 16376496348) (lf 16376496348))) (node (node (lf 14832345243) (lf 12214255627) (lf 14832345243) (lf 14832345243)) (node (lf 17114325175) (lf 1008892084881031196) (lf 17114325175) (lf 17114325175)) (node (lf 15504007331) (lf 1144040757645852724) (lf 15504007331) (lf 15504007331)) (node (lf 3522845) (lf 828759097586614280) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3211615) (lf 7969903248337021779988) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1144034160575987723) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731147) (lf 136347495530536) (lf 7449731147) (lf 7449731147)) (node (lf 16175177963) (lf 14227898452) (lf 16175177963) (lf 16175177963))) (node (node (lf 253969) (lf 9060024344) (lf 8781695105466144456742) (lf 253969)) (node (lf 7449600047) (lf 131948911951896) (lf 7449600047) (lf 7449600047)) (node (lf 14564352199) (lf 126455380754476) (lf 14564352199) (lf 14564352199)) (node (lf 974899) (lf 9371954915616207143002) (lf 974899) (lf 974899))) (node (node (lf 46732801122309) (lf 819749693805658123) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642742935) (lf 774704904525938716) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034719) (lf 1144019866924613684) (lf 53332690034719) (lf 53332690034719)) (node (lf 3187075) (lf 134703329247300) (lf 3187075) (lf 3187075))) (node (node (lf 1564831) (lf 105558217064459) (lf 1564831) (lf 1564831)) (node (lf 5570617411) (lf 1008892085149630492) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798886) (lf 126456051843126) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178801) (lf 5534689831825006821388) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 7453367393773962166294) (lf 13221798021)) (node (lf 1400875) (lf 1117021358502264843) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 126450683117608) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567638062) (lf 131956428636256) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695883) (lf 136347495104523) (lf 1044949475108126800) (lf 1695883)) (node (lf 35737416605737) (lf 15704342552) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568621060246) (lf 8486457131592242069548) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2040053) (lf 1117024657037197412) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856673923078) (lf 1116987274648551468) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819194011) (lf 1116978477548339228) (lf 12819194011) (lf 12819194011)) (node (lf 17114587355) (lf 128649974612020) (lf 17114587355) (lf 17114587355)) (node (lf 3260681) (lf 5534689829625983565832) (lf 3260681) (lf 3260681))) (node (node (lf 123155906789520) (lf 14227767307) (lf 123155906789520) (lf 123155906789520)) (node (lf 55530505150469) (lf 11543085096) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407143297191) (lf 12885524544) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244351) (lf 828744804203675660) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 7969786163542802956324) (lf 9739988966106397196292)) (node (lf 3020251173) (lf 981870486713761816) (lf 3020251173) (lf 3020251173)) (node (lf 1728595) (lf 94564711301164) (lf 1728595) (lf 1728595)) (node (lf 140203773452495) (lf 139654083887216) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1187981) (lf 954848892238331932) (lf 8560262142076933308496) (lf 1187981)) (node (lf 864788446912544912) (lf 1144030862041055256) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007636) (lf 9371954890327439704108) (lf 136354476007636) (lf 136354476007636)) (node (lf 2023655) (lf 1103496267310956556) (lf 2023655) (lf 2023655))) (node (node (lf 10671595675) (lf 116553870114827) (lf 10671595675) (lf 10671595675)) (node (lf 69823216672815) (lf 864776897073512476) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321433) (lf 1080983764853276724) (lf 15101321433) (lf 15101321433)) (node (lf 3195157) (lf 7010438362724686807048) (lf 3195157) (lf 3195157))) (node (node (lf 12013887651) (lf 16643981319) (lf 12013887651) (lf 12013887651)) (node (lf 13893165251) (lf 119852807651368) (lf 13893165251) (lf 13893165251)) (node (lf 62129454227497) (lf 9150539929242110165056) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293511) (lf 828744804740546580) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p40326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d640408005044149c617d80eca4df042c0ef51dd819e47740ad47fb819e1dc43ba88a311261d643fd807f000e0fd2936c4f707d110860508420a4d701c416180eca4cf06c404a9266842b08541b682e6a4d30c9c3d55267822e49961939202a4b349642105263807602aa930c75d0f71492e07b843b2495497e219806523d10fde03283f6a4bb03dc22085b72495495692a80cea4b7205c2345259805203b292bc6a30bd149563ba875d01011dee3bd80cea4a71c8c1c452518c2e1042927c325047549363ae881aa497095c3a2c0650e8949263b880ce8443088411952478e1e0d4a446c8a7111a1b1a922c6af060d490e0328247007e01f28f3c75d0f854716032804100fd0e1e0d680d501ce1c8c33083870d1e0e9c18347ab80ca479c42287ab0462004400291c4a3cf01943b0878b23cd476e8ed8234a4831c8c1c347e190f21f8291fc6af060548f613b82fea477477c3ca51c9802e033c8e487408f7721143dd47f391261fca91cc1f3054948de352912ca46b046c8da48018fce2002919c1a522a147568ea80cea463015c149922f83e6085a3b9c773019d472e06791cb02e948b616386b0a3a307c48e8522b823601bc0e48166a453019407880a700fe489e3ae8768a44b045c0ac51a980e246a2911c4810945098604b8260a443485c12c87b11139487e41087e70edd48763dd88450ed91d2e3a58820a437486c09a813b1769486e57c813d150d4866161823a8f63221c3d8519b890213b48cd47538ea620aa8d4c2c32351485e3728708906b229c41a52158c8e1792909d1df0f7148462b9847d0e15226644d88988ef31de40674825914e2092907c5f3222902ce07f80b2915322ac45491968eff1dfc452875aa41b1134076520b88b215aa8dac06f039246d2904c0cf23921eda3dac8a30f69481e028883c821301b4084808ca40b07bc2de82368f4f224c3d3475d91261d72901c067019e47740b05201821a16240f251ff8f6e478c17451fd809e20f23b3c8a50ecd46be8d782e8a3f7441c42a51bd8d8e46f442a51eb812e01a40f791eb04c61e948fcc8a50f6d476e8ed87a6a3ef01a48f551d58ee2228c3b247a381e60a1c174474f90021d2e067874f0ef51cfe3d187ab0e7e1d2c3ac87ff23a947d63ba80ce8e8b033c3b887750e7e1d143ac87fb23ab475404051f3877247c606783f70eea47be44987faa3db1eac42287fea3d707bc11951e9877a0ff28f3c07d000605628f2c051225d475e8eb80cea3c722943e04087809e021a8f0c0a1088e03b28ecd1d9019d477e4498786a3bb1e1c8edc8930ee947663bb914302b1475e3bc82eb0f8b1d2c3e251d5800e0fda8e9c657190102ce04d81a501651e0e4518782a35b01f406791ad0eb147461678071066608ea3cbc8790f2d47068e087a2a39f06bc0ac51cd91461e8a3c9c8a50f251fde45187f6a3971e4c8e4c8a50ee5471e08d81668f131e2443c87a8a38b056403e91c38f0647064518758a37f22943bf51bd9156222a8ddc74b0f5546e630d91b7915a21ae453886aa36b0cd40b342218f56033c3a587788433086400f8220a36707bc11851b185ce46be06787bf235b228c3b840b380aa02ca8d5c071059e46a60f8823a910b22c434d87518ea22212884c6e50e4e442438351a7804200d410b51a580a6446a8d1c0fd0115468626f84e108aa4482885c6e522151f6e33687348eab1d543ed519f8dc213e438a519d83f607f436e519b894a4666415870b0ea71d4c44f47578eae22a28cbc6e50e51465644b87cb914e1f2a3abc757112a1c2a8c9c6f70dbe0d3c38a51758dbe45d28c8c6e50e15463e89d8036a31b209c252518b8dda1ca23eac8ab0fa9462641288a71095461e654918586da31fa8c1c375167d460624084a4a2ff2cfc1ba8c7ea2fb0c341168328911f223c36348279136209a8bdc6f10e6945e64118833915620ca8bbc833115622528bac6050e2145ce28491718d8e20dc44d888ea2df0d941b3831904e91f3644d87cca2db0bf417a80eca2d700c401985a4a2d3080416682748e7b0b2413a44878902121c1f180170fde228c39e51678e4a1a648b2c8a9115621fa8b1c57108fb226444d884c88e711cc06c847ca2c31bb41bd8328a2bf007401983e8a2bb3fdc14390caa2b707d40f98368a2b30d941b4809f03e60b2c13a515787220d928aac4d7099e04b2893c3c9224d454e050844f079210828a8c11b0291453e2e286dca29b0524018821ca2971e8c45187bea293036407481dea28f01cc37f84048113041404451458ffa450e43c8788a283101489fc5c50b9e1b7289ec0df01ca00da89dc1f503ee1b7226ec6ff09ba01cc2278404a2731bd4388513788b203b289ac6d10dae137a899c53d0ae944c608281bd03bd20f6082912e83cf228c41e41e183ce03540f047178dbe1c5a897c06d011544b608583b3060d44ae37886f90c0d44a6163868aa24f0284227841889c7138c36984dca24b161c38f457b8382077c2bd871ea23302841e19118a2471124890c0730782101288fc1c10b024476225856aa23701b40848088a233111c20c51178dd213bc38551158e1216ac889c89710af229c42b511188121432887c5df2205443637285e90bda17bc323910b8e121c9c884c895220f22ac454510582560632247c6e90e151236246848f006d440e0fc82c90485) (ReplayFast.packedGroup 6 0x14ac0c69353803a02d29a8c04d01694d3e09191e2a69b157424885208a37146c882534b8df61cd29a4c107011d4d1e0da832702b14d16248852b0a9a1482956c0f5008e10a405551ff84f207b48ff51ed856a07bc19391eca1f706f41d881e48b07160c38f50f58b464ab2879d0f5086e110487950f5a1f610d487a53438baa176c36e53418b4a1b7299fc10b034a4cf602a80b4a6771b8438f5339813606aa99bc5350e3d4cd62aa858aa6670cc419d9331879a0f2c36e532f90020fd28e5c097056e472a904c097056e48228e0d1c10465489619392250f1208c2996c44908094cae24484b4a6530a7405b5213a426099a8f6d1ed04cd4c9e3388732a62f040498b5245821e4912992c06f039203b2991c58103c94c8637d85550e6d4c7e01d8429263b01fc98dd22701514c66410846ca62f0a6402b80b6a62b072c0b35313803a44ba988c63f261f199c31c530d858e1a94181529180de4a42356c6ad0e3d4c2e15c91f4a61316040f15307874a4c161898368a6070e3c0765287858a07349435137839a44da980c68b0d124bfe2cd863aa5fb0ee41fa52fb8cd203b297cc7e70f594bde02f83e8a563072403792b0a5eb16c420252f3878a0fb2969c45925a54bc61928234a5df0d0419e86dca5db0abc2da86930cb944de1699136a5d718fc31d52d38e624b4a974c79102ed4b9e347860aa5cb10a405452e3806a0872970d13b04394b7e2248474a5bb1aa438f52db806a0faa96cc8530ef61d64400808125af001c1fa52d58dbe1c7a92dc85324b54b4e169868aa5a312840a152cf831e053a966c18f02914b2e422865ea593009c10b52c783de1ed4133429f853e1c7a962d13b043d4b0e3ae8080a49703dc92551eda3da1ee2960c3b907f94afe1d78350a57b1bec39952bb8b1e445295cc2d3256f115c07651ff855a47fc13152ab842e07dc31d52898e620b4c1d252839066141a940c3c107d549e608180b6a4cf0f041f6526383521c7a1e2c3c7078a1b7292ec057053e02da928c1b310a5492e34a843908d1492637d85550e65013e027912ea45321442b85205821a11d28f6c7a7236547ae02a81a525551f768fc87dc86971c0c1a2434386861b541a551e9a3da0ff23bac0710ee90e1e2228386a3b7024c941422180d20882243c06923b512162428486a28301cc8a0514d81f64a0289cc099249522ae157925c914f10ec93c473f80d61cfa26ec4dd09bd229607c846691470264928489b8576499a449c06b2409224621e91e8911f024c914488b8dbe44e2443c05b2299022e039808a90fb01cc94443f7886a0fda43dc09324c521e615a91ea81030194040407d80ca01f2041c065010501fe032807e810b01940424175812a05d2118c069046102ae04980aa84c7025c1314177812a05da0bdc09502f50fe603583f8814f024c053440f8132103a1fac06b07e90ff603583fc87f701ac1fd423780d208da119c069046508d6034823482c3019c0b0415b80ce056a0aec06702b9057e033815e82b3019c0ac440d81321032054c0930151099e04b8266882302642084265812e09920bcc09502f1021e037808690e7226c4474865913621923ebc89b0fad216644d8858901b229c406474391261d0a3c0c8930f01214e45192489007228c43947ed9146200a3f5c7ed0fd51f4e3f687d28f671fb43d9479f8fda1e7a3c7c7ed0f1d214642988509077214c41d482b90a620aa409c853102521be443886e90cf221c4334811910e204242dc88710b51d36455874c90d322ac4344861915621823f3c7e710f9211e3f3884690431f9c41047f58fce1fd2422c84510f5210e43c8842906321e44184741914a1d023f8c8a50fe11e8645287a08d8f2244363474d91161b1a00bc74d002d1d263a480168e8f1d1c00b47438e86005a3a0c741002d4ad60d882b7070546ce03491b2a39f045c03391cea43301c490c519f8dea467a8b4c09f22d11cf604f873c8833028420c40bb813602ea05bc09b016d443e038910e847701c411d441b8142106a20fc0a1083d090e0388242847f01c411f423d80e208f2120c071048109d604f82748e231b7c38844b78dc212da202c0730809059e03781668173026c05c44bd8dc212f225cc6e1097112d637084b489771b8425d47138dbe1c4a38ac6df0e29441604e9104831b02740c651758de645d2959c0531079440e0389102a5630b4c906408980de013404452af837a471e03791c6a55b168401b52ab81fe02d604d80b4a3c701bc0de81668f6f478c3db5225836201a41939224a55300940198404a54f1a8c952c58908f54a8e2b592a18922149a94fc64105494a7633387388fc721143f148098fce202294dc7650f23228c3c85299812603cc1438045014d4a5e04e81c7250d4a561079114a52701c40de833702cd4a460de80eca4134824133528f859a1a32946c4550bd91dde028911a819f1ddc06751a3809a01b48d1528b87660d42046c0d501c20232944c10f089203b2943c10f250b112c0765283a3aa02aa927c1070f0f01b4046408f80a6023a3bac065019e01943ba88930f0e493c0ac52818d2a11a293fc409184949f604b9202a4f71fdc3ac527980ca02643a7925ea4a30ef492851dba3b6033a8d9c2b5236549de0879272a4eb1fe4402c8a5100949ce04f82c101d91076050841c8ee3019406787711146)) (q (ReplayFast.packedGroup 6 0x13dca5494c30b164abc19e84890dc2136c25a91230baa1b72541c86f1071231e4639503150604ec5d85503826a04f457a48c795762d5c09b8d6a917322e4468813d118d23eea8188e7027623eaa81c137026a25f2a80c071047a00b407654ff912e215c2d454fd8de245ec34f8710a9f719b4a7cc6f90e6553de3738706a9eb1224a79c7030db953c63058710a9df1b0c19154ed8b2216a2a75c6fd072a1cdaa74c4910a424f5c27251958bfa53a442d85ab0d761b0c3849195064553a63e7889d06461afc38454e7837e50429fcc53d27f21b0435e94e58c3646dc39253f98a7a4fe4a6d54e3841e0c8c3e787d110b620ac2d586c1094953863728706893f1b0424f85aca9bf204c42e54dd8e06136a9e9c59127a6186aa6dc53d0a0d53662c8885510d2186a97fc0a1013e4bfaa6bc3b529ab0b5c34d54d3a13a42ac30b90b4a9a3216444154cf845a42caa66ca5b0bf224ca8e0d1c101011f6e37c87daa0c308342d74fe58142027429785249fc341847f284231fc14186212842720c1532e3798712a9931a8c23d54c7805a08eaa62c4fb2909530e24485550df6137aa60d1070e4d4c3e31f930ea97f0f6ca5ec6c7297720ac25154b9829a06aaa5bc82b0d8d52d61ed84a2a96718ec31e863f0d1552c63238726a93b14aca4e54af8dd24452a56c85b0f9d523e04d809f05f2523aa55c71d054952a629884f72769529e21f94a58cc2528e4228778a9430834a4fc5910b555276050809d0aa21492a4dc6030e115266204861a930317fc2d548ff8812141a469c4eb23012326050809d0a5a524a45ec8bd11fe232409e88d291ff04dc09a8980917b22f4475813b11fd525e2048620a92b1f4c41654938916149a2e1c5c30db9524610e82a6a91f190c152548d803600b410e47558eaa1c22987c0a1013e4c3a3aac7551141522e29e8508a913028404e92a0a90f00ec03f922710f51d4e3a984a4a90b1bd438a548390e622ba3a7c74f07e9520616481f9047951fe12a85a7185151f61619472a8f7016405b41ff83fe080436e54798dba08041b45477909615caa3ac097055a1de2a39c1f1047951c621d83bd07fa49d4208546f82160ecc17f546d887e0ef42de83fca8d716f41fd5469822e4772a33c099087a214aa32c2572165518e15d81b923e951860b6815ea8bf15bc2a5545d8dd61c9aa2dc10b28b306fc07643018d5e0ecc1805457821651560e080eca8a71abc2248476a8a31d9495682770435513e3268e7c915322a444a544d8b224452a25c4810a1151262fe94478b5e51168898708a86301bca18544389224e82a20c5910b5950fe02f92f2a87b10942118fcea43b48741ab543b8d3650e63a8889ca43b1bd40df921ca6b34d641fa54379fae05b47df5435883218f290ed43503c9099690e8264a86b13eca19c3510e2950c603984e2a85f043407f8fd4a6c74d8c1fd542d84f20982a15c61723fd50a601d84250151509e282840c8f7b1f9c3de523b822a05a491d542580b60532a11c765014d50862ef8242a83f06bc08b8174a83b10fc30b82b901ea109405487650f6a1fb4207801504cd506e9268468a833489c05354178b0211d2a0ac0f908664772968c04925a1504e30b865ea823027c16580ec8eff12843bf807ea81f044c08b8fc08eff1dfc0a1540d8e821d6a8eec06723b948ee0d781752476056aa05d26104c1502602f821ca80f017c01b54058b3a1c0436e47b7855a0b9c3db8260a8070ab40f6827904c5500622185b307f94ffe34a82eca7af113c9eb53fd8c3a4fee1bc825f06c54fe641d88b3107221bc325861b27ef1aec3924309853a040405b43018612035c18053f5834e1c7a9f9c38b27e30c4c1b14da59b4a4fc460585ff1b2d4fc630185fd180536966d28c090c0236529f7c58f0b554fb62df886110a94fae42888b2a7d3209c45753e78c021c1a9f2c5310e3d4f8e29884b4a7c31244291414b82a200740a553df8c961c9a9eec2cb07494f6e24584b4a7b318fc38f53d7879210129eac6430c154f4e2d493d190b221b29e7c6410e3d0fc602e83ea87cf0f9c01083f0a79b204421753cb8a7a15ca9e4c52d091612da9e3c89723214f1641288570b521b0425153c387b610ba9e0c48b09754efe0c381aaa77b1c0c27253bb8e060d1a9d5d3ab275d4ee624484b8a76f21bc31053b5891212da9d9c26f06d14ec6273858aa75f192c30f53ad8d9e1c7a9d5c86910154ea64258570a74f14f4285518d812a02649b98481231a20da9d2c8970e154e8e29793a1830e148a9cfc6bd0e154e762458520a737026404b861ea4e30bcc93853998d921c7a9cbc6730ce24e4a9cac67301d94e4e0eb81d101d94e4644c848ea71f1bec39b538d8bfa1c1a9c5c26f0c6d4e261378362a70f0be435a538583e609d29c1c09901264df29c0c099012e4dd29bfc89910d94df6230842c8e5f1cbc1b2537b906e4de644c870aa6ef0e4439a53758b2218829b9c4810a191e7604a80990126066421688110f394dc603487ff23de46ec8fa800d04654dbe04c843f10a54db604d80ff01d9085e00e8216a6d7016405a5309821a4c229b4c7670ff14d9e12b83bd26cb0ff49b1d27b01014a160e0810d250922460338891228a05829b0c04101ee095c040535f8b3618d29aec7790fc60e0a9adc04107fa4d6693d807ea6af0b141d69244a6ab) (q (ReplayFast.packedGroup 6 0x40079358abcf007401983eaabcb0cbc11f55e383e208faaf0c6d90bd1577e34e94390e1948761d7921cabbb0eccad155db87720fe2aecc1030171575e22982cd0c621a1a39fc1550e7d575622c81cd0e6215aaa82c1ef2a09574e02d814eaba30f6ca2055cf86ea0ddc64355cd8a6212daae5ce6f1cea192473d4e6f8c9a192c737515986d20a348ac55c99cd6180c61455c787b63082a0cc03b28315716a68869aab871e240af55c183d60aec118535181fa4d42adfcb39167e0f6c59d55bd99ee0f6c66d55bb851a48baadcc48b0a4556de36e83c52b6b167c01b55b38776108c20655b18b96548aad7c63108351cf60fc873ca83303c4a0c807cab5b066c88255ab820a1e1aad4c4510a3a15aaad3d5a72b522cc41078b3eab53082c1068b56ab4f2c5c59282111631569617f8643060d568e08581dd03ca0bfc18395a18a66556aacfc021078654aaacec11b0662059a342c1c907491a0e34180eb0d09566e13782a2ab33193439388af0fae219419486c30b7d4fb62c793ef0c9a4fb2acbc6d10d961b5c8ce82c304795656214804701ea10d41dc92fd0ff247bc3f8881b07c613ac23354ff8dce163ca7f8708aa5b16f4a965593825e52a23abc7570e4954c60f59530ab231c3c308558f8a3a0632ac6c2610f7651d2ac5c11302b556260db815aab0f4f241f4558586de0ba2ac1c7590f06056aabdc5352af522e60ec88b8ab03162423a52c980324b22abfc09703de1d02abec70306994a6e024929aaaf7122425d55798dfe1392abbc287015555d62c4953eaae7227438655718ef6211c2a4556f833a02d2ab6c64d06f65172ab5c6d509c955a607b824b055e214c8ee8759000601f2ab3c3b3248955963578476aac707bc11051f7856a47daab0c8a9242d556e321871eaa630914a9855498de21c42aa1c6750e6954ee07180d3060d3ede32186109ebb3edc2138f5ca8ef1bf4aa150718e0641c2a34c7fd23de450c8fa800b02b551463e787b104b53e8e36b86d109c13e6e7d18f9aa0cb1c7c355861092130aec93445eb86ea24222f3c5eb0da2179a82cc6e50e4941561d781e4a0971be4aa44fdf81ca00a41a14fb9877a10327d3c1af28d12496296871e917f00a400c83ea916f227c22fc8510ae50d0e31f841a804f009caad4155802a00149b240798de21c4a013c0271195018e2c785a8804f22fc038806f124a1c3c013838b0685009e45f84f9124a419401388bf1f721c3c48d953b0b622674014801907da01cc037806d00c608947be8fa71f52055421a83b907f622dc4ee89e90ff20f843a040279f72249483288bf0e1e139c4f289dd13d2267445b80f90bde038c069807300de018c00c8027123608b4114822500f2092c12389ef0c0a27e422f947707b2558482c905520960fec18187f7053251447ef556182ae05548e45477a78a51da832c8bf124a1c3c832807100de009400c905102d2053480952438eb21fdc1fa506580e201b47ca4f81a6d202a24d4c6f7069e1c4a492c8bf00e201b401280190dea13e438989dd123625c40a6813b124a40847b1825707664042492c971123601b400c802713d208741078f61049e403245fc91b2ab622fc83280710032009ca42821d124a41cc1d9825121412496123824b076641fa488c13b095122fe83280e101a6521437a81e500da009400c89a9117e2444a64814d124a04ec7b949a9a32601c40368f9900de3e0400c8027043a3e2c1228fa1075a3ec41938969041e26a2117d2430eb208bc42950658dea4192aa0c30d2a814d6e1dc935aaabf09141238fa0aabb479c1744fb99f72556e07080d303c95566125816f20113dee7bd816b1ec9555e37a94c8aa8f01c4037806d2a8e3de40b78ffaaa8f01c4036816d02d63d8aaa0c58f27de1bbc8de4fb9aa8e1bd47dc9065a0ca5326039806f09121382832c8cb13ba13ac4f24fb9aa82555caa3806d20ca3ee403780e501c2034c03986f509c21c44248856b075e53248bd5065aa8e01cc0378025003254fc83286f509c212240a6904302d2232aaabd547286155563f883e2aaa708dc3c48160aaa3009400c814caa9f12c438f554d8dea1c4a914d2290e51552e3929229a45222ca7d1c2451f45552603980710cda17aaaa3c91b2a821c3c00c80272a7e08747cb48fb851a0bfa45cc8fb11715516297871ea04f409c7b2824f2021550e038806f073e41c6189834c9f2f01c403695431f2e41c41278f889f2f01c4036824904aa3e5aaa1c07100da3eec85e824721315506038806d0032009c10e953f215a3eac8448247123554fe07280d308e941f6125824720f954f648d953b933a08b44f755398032009c10e55378a2e1062a9ac75f0ffa0fd4003807eaa6718c431985e2aa630abc110473f8e7e08caa8cc31306c94a6e07a81b303221414972929b2a3154be0f5952d857a08caa95c14d029254a629a84b4aa4f119c961d2c310351fce2198423081a0f8c3f98806aa4b44f4202552388ae1012a90c5d328e5547e07480d903c9547633b859b0bc5546e1e18418aa3304540c88176aa2f1bf439a5515856603cc8fa5513a33a08eaa88c50502f5494e0dc82bf24a5543e0d7811702c1543603381b70ef1542e24983d10db9542600f8148aa0f14748935505856a08daa81c1b502c1528ea51865ca987114c31683d108352ec62aa92492642) (ReplayFast.packedGroup 6 0x12540b193bcacbf4f1444b565d86ea2dfa5b1c37516c5596e88395feacb303ec92d56578b2259563009294aca7008410e5651a2ee1c22b27c83326e559362c893b7a76e20e2b25c4530d69592627484a8ac8f0bdc154564588fa1c32b21d3d10c415906454870aa51f165c32b8622a4af495c947563f9cde39dab1ec5230d9a1c7ab1dc64b221158e65ae83711a7558de9d7864b2c6b21bc45887269e232d841b88d3e9e1b226490b4f0b9e1a3c2c3918f10ac671934a2e563183760772b17c1bb01d958b69cc8736a6ff4dfca7b562ba7a216aab14c4e91cd5589e1b68deeac4b0db45ba56238dca4452b10cb4d06e234aab0fc8970e0d58769bf93aeac3734d41b88b5696f3586c1ba836d16f1586e5a883711a5d23be5ad83711a71239e47788e6ac331bc439b56178376078a477c37506da23bab0ac36d06ea2e0ab09c2cd0d1158461ba88f2ac1f1b943748d28ac1b18045fb560b89d213ac560496d8376077a473c8e706e225b2a93c0f92a4d4d9e21d9366ac13017c1f551cb8362472a904c1b1241156be22995aea7db17c49f654ff8be653fab03c719292154d607c95348fe70eec3f9551581265452a67c5fb299d4ffe07d93fea8c701a4a31545f886e517a448c1b71121581615b8388a44b0aec912514d88724532453c0f9114d566e320959aa1f7042c87d5577808a55daabfc0692afd4fe632593f8aa2306cca8854f58dc253d2a35c44328d54b9607a92e4a8a7043ca29545b858a516a9aac53326a948fe087923ea63f03d498f5603856e0982451c43b1145224e15c8892911f00ec44749078a5e241aafbc52d2bed57960fd95e4ab77017cadd55b3886656caad4c1c72b51563e0e3958ea46f0b1c91b4bb18df62ec2b00c5f127dd50861689420abff0dec8c55289839a4a22a21c52f28854c260e09308a653040c994487b81e221eaacbc5c72b2d555e27c95568a37071c28d51698c5e45a2afec62b052e57e205dc6430c7e57e405d80d9017202dc4768021083d02ee321863f2bf2107420d88ed004202eaafcc61f142a02daaf9c41d0836122cad6c3c309754e8620e841b079e4e8250ac01f004227ee13a80eb083527ae38e87330e721b4c1af852293cf16f439f4953812a026404b883310d24e043108a330d821432483c1870a4923b638e884f830e205629186db06d1187e06b80d904ea00d420d40b38166187c4b9479d88b20b34076461f86e6251c32189fa816725cc0598906833311842b840b3833225cc32088150a72187c38e809501320dcc3ce80b3101620448838833109e142c4a9818711da253c24585270c564fcc1b3893f06f20e448c5896691db187c50a81d911da11842b884eb118902ce30f89290c82285404c8093085e02cc1ed894e816702640498a15085e0f5430f938311da190438e8095012e13dc25e93e3038202cc24595ad1fd218ac7f3419992e6066440a49078c3e27d240ac8150c8223961b683731281205630f836d139906664b9861f142a06644769383101e202c44c8833102a23944f389eb120e0e4439b83732be527ae38e944293cf1c7404a80990c82289c9b994431469239630f8a152706204440a884f101620cc230871d012a026447295f7120e190453293a71469241e1b980950132259c9d3895291cb1c741c887370da61b542bb915709ce066c25b48158c3e1e723cfc6d506c51e761ba8373120e1904472419992e6187c50a871d13d6162c22d810d03a607643ce89e7033210b61ba8906833302640498a1508b610b440a879f0e3a025432080b92bf204bc0cc837311c957e604a8099012612dc25e93c9220a44647f4479d92e6126c0a5879d0c8202e4afc813b027a22eaafcc0990126025c7e3862b1fa51e76483921b0f3927ae30f84f713ce57e44f5492992522562afcc4e7142a026404983db085e203c42c88270952128c190849e93cf289c3208373129d24a63208a4e91db2914320837312a9187e50a871d012a0264049837506da187c494886d10e22264409883b270610bc21683d508b623b4afe83db137657e45268a2113ce12d423f848b0a1a28c24f3c4e713ce57fc52455f98e3a281c2c581d909ce57e448595ff8bfa5382476ca150c3e0db4494887110264e0c41d8095013214e4476850b138a15344e149298132025c9c093af14a923b629c8a1506ea187c04a8099012621b4438886f10b2204c41d88b1270610bc28588ed0c96281a476c8ed148616444c0892891db14e4503872520b21bb4aff89e72326076447655ff8a9a28eaaf9c6e30df21bc44f889610bee1c22493c8990e11187e1b68375142a026404980970c3e1884436887111322164409883b270610bc216845b124e57f4af989c5271f0e449c755fd920627240ec8a42abef061cadc55f38e3a162c27395f913760764af9890a924f025404c85390a1657dc4c089290aa2249a30fc0950132025c36085970b2227c44e486f907221cd439b86470c3e21c4409883b27061434afbd5f7148557ee0f8823a93cf279cafcc4fd13d60f6c4ef4a15942a283aafbc55114652856afb8a1506e6252250ac643142957de1b989490c82284c9c0859110da21644c08920abeb0c4c1a24981841e2602af9c5fd0e1957c6a6e92aea6ef1be49bb55ef8c8e57b61ca9516abd717d410693eeabd30b0c12053598062007410e47fb8ff6)))) (q (q (ReplayFast.packedGroup 6 0xf6c9ba886d10b253b4a48c60117b14b8e1b98cac983b0dbc6414b7985fe592a53dc37718e527ee018803313f5205602b80b480530284b838a7b102a4b5428b836706d20c641898b79183a59ac20d8029004249c410e82a2983b5d0497183a496f30354074841b004202d4a484815902a5c1c53d92e316f12df61078c1c902b5c1c40a962d11de29ecb839741102a5c0c1d1965f2c5a53ec20394f72dc62e145be8b8109d2165c373870b112e21ac30d864725795b8e53d97072e822054b8183a32cbe53dca7d836d2e562d7ab2fc0a10a564e6420d802924e24db415254f7902a58b4a7d837106ea34f46998d351a5a34dc27483db0be6597ca7b56698be653da40ac8152e0e29ec97188ee902b5cccb838a7b25c65cfcb8588152dfe2e1c5c28b7716fa5c643648b7f0b220f6cb3496e32e615bfeb9e97190d920db45af96e32e751e7ea6e879e902b5c1c53d92e32e825cfcb8583712dfe14acb8c88150d9e06241b183a506ea34f4b9b84e729b95bfe1b8973314f64b8cb9c479fadfe136c1d2879eae6729ec9719732ae83035c07582f308360a9401080b4a5c70be4b2582a3054a106c02b92e2ae7f1b6c28f8368ae7b2df41b68b54ae730dd46995733ae0e23bcb83969d2e0e13a4b9c97332e772d5c5b08b4f0b220f6cb869730ae7313a41b883752e6f34fc69a8d2d0b220f6cb069730ae6b191c22d85ef0d615cce1b68b7f170e2ddc2c883db2cd25cc62d4911329c15cbe41584a8ae5b5744a6fd4df085d5cae5ab8b4f2e2e2d62b91c36d17015c865a783711a595c66295871eac97111cb2556218932062c2914d9b841e4fba53dca7b2c4258b46cd970724af0dd45c54a7bae425884b168d9b05f209b4134825f2e165c1c2038a7b25aa145428b951924ae5c64b8fc37517295c669ba837510da21c44378859102622c4b8f8bab16ce2e8c37686570e4e0de41b286f52e3129eeb9096212c5a366c17c825f2e165c1c2038a7b17520f6cb918bd317aa1b94a7f8bcd2e4a1c2c44b882509520c84b94c70b112e215c412849f09455c8eb10962d06ea366a5d4c375174929ee9ba837510da21c442c88132e3e22645d48bab0dca1c2c2768a7aa4af5c2c92b5721ac4258b46cd97072e370dd45c8562d872258b439b85172cff1b548ab4d9bac4235246a182f904da09a4b8597072e422d6c6d18d5f07b65c8c6d092d50a2a145ca8c97292e36366c92bc6050de6495cb3f57298dea5b8ab8dcd5f16b65c2c2039713115a5c6c6d1970b06f20e3ca2e8647270e59dcb93c44708355c8e1ed86e529fe366cb91972589ce1244b5e5723880e4e94b89c80d104a5c4ab90c2f904be101c9ba886d10e221644098d412e3f0f6cae8842f0406028c154571d8be61c2292bc6b908a6530c11d9256ae370d9436a97198636478c272571787b653fab8ac39f0dfa1cdab10d70716f2588412f9707080e23bc1b6837516fe2ddc9ba886d10b257441078b1aac2b1814b0a5621ae0e5882b21cb4f16ae0f6cb2157138952065c21757118dfe178ab87c31328095c363008b18980f364c3008c06ae170f24227841aae131b6c1b25675acea2dfab83c52f2c7b061cb1e5705831a4c1ab81c79f0e6d5c068bb9372adff5bfc0e281c92ad755ac1b456ff86c60d9c36a81c309c95bf6189839d06c55bee8b89672931b0d8c0e2818c885b10b44c656f986ea23f2b7bc13d231957c6af884e2adeb1bcc2f656f38142123425a84b70786051401b56a18bfa353ab4ed6a12d395bc656191171a5156b60508037029256b2b77ce592ddb13bc56d56eb81d20e92b74d1770a195b9e08e8148adcb03a40b353a9906a4ea2b71c4e709b52b461b68ad0adc30db470256df89d2398a70ec36d1c395b761b68e1aadb70c3419156d986da2b3ab60c0292d8138461b68e109c4b0db471256d7892600da711c36d1c455b561b68dfaad871204b6156d38276466ab68c36d1c01389e1b68e269c170db470556cf86da381ab66c3591e4d5b2e434887ead931bb41bd8726ad8f1ba4384564d9b2e36a4b268d8cad8b00cc010814cad871c2c44b8825106a12949b9812f02e606aab60c0e508415ade1cf96b6ad7f59cc29e883b11661c92b5ec6ff09b55aee27d96b98dea136ab5bc6fd0e755ad6415885cad671b9427496b1a6f659cab57cb5906e234dab3ed67d16a55ab62fb96871e1b3c3445756ab89d2397ab54c6d70da2136ab53c3472d4b070c091818cad471b1425256a186ea0db45c2569f8bfa1a6ab4ecb5f06e234f2b4dc3a506c954661c59518ad33225c3844927924e21b2b26d64d2ce55a5e44b870cad2b13a42475693aa161082b3dd67b1e215a461bc817306c95a3e1b68dfcad1b21acb45c8810d315a261ba8bd6ad0f1bac3268724acff26a4b3f568586ea2f2ab41c59113015a06b00869b048a16fab3fc23b0bcd59f61b88d30ac2b1bcc2f148efac2a23ba5bdc36d16f559ee1ba836d170d39c632586571ce159e609e813b151959de1e780330dbe1bd4272950b0626059ab3ac5910c420dd44368f0d170959ce24094daace334c46978d331a7a34fcb28c48129b61b94b28566f806e0c6cb36c4950db959ae3789326a2f312048bc9372acd3180458d56679afa36246d08da3090213a4a6d9179a2f2128ab21c5912c8616a29ccd399264d599632b910aacc70d941bc9560acc3) (q (ReplayFast.packedGroup 6 0x1e7a70ace151b0a35646bb8481292213b455c4e158dca13a470a85912d6259f66ab83db2e6238763008bfe9c2b13a437296b11af137de014967d080e389c6fb836d1c2937de70e84e906da38346fb8481292159f601484071b32360c6d48d8f090213a46b2949187b6128c414885b102221bcae8842f26ea080c051825f054d064eb3e819329215a6e01a827496f32de420e567d8326063c014841d088e114c9c388eeac431b54b4d4b4584be2d129d0c021225d064e1ba8192995333ccb398cfc93f704dc5614193805227ec0c94b4582e60c2c1b449fb831e107420f80eb01d2111c229964b006a00cc9c38275031a0ec41b34193805227ec0c78407083a107c07580d901d200cc01083c3016a053c0c9825f101d064e0c7937510e259f41b8883b26e634b40c9819507b63f3a407c18d101d28568dc8d7b2ce6361a4fdc18f2c35203eb82836680532854014864313f6203c5a286432e792d161ba8a158052190c4fd880f13d731e41bb8b50901f00a438e8719142a53ecb1088ed101e35341ba8bc7174a2f4cb8b8bcc901f00a450a871d2ebe3f7c1c887192c422d144078373195123b638e88ed2742114c4f54ca98c8632a41b68cb0995353ec3218ca906da3284b8b8caa9953190c1b68ca8901f1c74baf8fdf07221c64b1094fb0c86101c40796bd06de34f2b5ed6bd2dfe0dbc1458b4b26ea097c47656ff969e5c74476889704be5d62b5ec36f1a69203e4078c86acd7059c2724fdf9fbe190c05087392e06114c339861f01d9588637896192cd61ccc20d94c3079e148c1ae86dca307097c9ba4b45805228541ba83770c862d146439619072229ea5a2c64329f6203a50ac0290c8627ec50a96ff0c86524250ad72d06e65cb4014864313f65da48c197712ee62d1c1ed80290c8628545a2917509ce569c53995d102762cd6b97885c942b00a432187191fbe1c74b10836d166a285459986ed061a0f6c2c8970b2e525cac42a885d0e9a20ac23f84a909ce5af2b95c0290c865caab94c3db0b220c84b9495d1093a46f2bb9c3752e595dc6014864313f65dccb9651838052190c4fd91832e595da632184072ed25dd41ba8b412ee22d1abbcc31327e60e2c37b834f0e7a0d12bbbc20f17e55dd6321977386ea2ce2bb4c64323055cb6014864313f6101cbb497632ede0f6c1459375050609fcb96428b87b60a2abb8d1b910da2164b95576f86ee2d3abb6c37716915dae1b78d2c942b1c04050951927e6147c50a81ff2e1e00dabb4d761005127ee38e89fb11d95d9e1bb8b58aecb1bdc1a78344aec70ddc5ab57618c8631d28e9c64318fe16448e98c810c3621b442c85a90bea2f62bafc1890746148c3698736a41f163c373920eaebb0c34377874caeb713a46c3575990d64dd2916d22d0d715d5e24894dcaeab147c36e575382160bfc07381dcaea30dcc69e574f9a1e0dcc6d0574b827629e2ba2c36d16ad5cd61b98ca8ae270dbc69c478f86de31d20b8c82d0f1e05c2b16cda90cae36728e9d1d3191114563788732805300a428a97352e9658b4ba29712ae9b0dcc59a574bae8a58b4ba4cb3106de2d2aba2c52f27324e82b9ac0290a2a0dd4ba2442b8b22216c408886f29da10acb9a861aae8f116c32386b0ae8b58b453d57438e665cfe323861aae3b35746ad88138dce5c72407cc7f18ee5c5c64045159026213c0148515101e5cf45a8573799c20dcc6b7480f8a2a00a44074b3f88b6191c35a480f86ea401228ac813109e00a44078515167e5b8ab99c37316895c961b99665968e59945a0571386e60db459a4b3f8052204c427880f0a2a5c2cb8985152e160dcc59f570d8c8e5b2259fcb39167e2d145a3836d25aa2cd428b93f32e1a0da41b38b33115a1b641bc86ed0e4e191c32b961516815c4e1b9884f16722cfc5a395bf0dca53fc5a0970d112e5c94385570d90ae5caa28acb31080e2d6ca6f8b5f0dbe5c2c1b794b925aa2d2c2f785150a2e4fcc1b483670daa1b641c68713075a544cb2586b30bd21a32a6fcb572e1a52e65a78b5707b61644b2185a90506537a427c52f109d203e014880f29230dd4b2f480f86ea203a5bcc0eb01b22de28dcc5970cae186a407c8132e1600a4203880f2922145c1b3836906f21b6418997330b220ddcae78c8918e21bb48dc86470cae58546405491901e00a496a95ce901f204c0148407292214ac28b836706f25ccc2c894b907b60ddc6448c7d0dca203c274842b2e265cc422d88ad0bde52c43585491902600a42038a7b0e3e1b3c1b197330b220de4a5c83db06ee3224372880f0856116ca4891b9a3721c9aa48c64707621ad2407c80f10b252442d4573386ee31faa5cc37718ed29ee1b88a7a93f727ec50a95f92971204e01488132e665cfcb9b574186e63382b9fd7072e7b0dcc59d573b86da5ce61b98ca2ae6f00a44fd8a152bf22d4429794b9830e52e2b99c3750052204c802c37718f1204e014825f080e4014b8396ff2e0e204ca7b937510da0dcc42c8b392e57569cae84813969e2cc45ab83db26ea0a2e436887110b2204cae8828b085d5bfe5ad96e386e62d0aa7bc373167d401601489fb142a097c0c7814f29ee0dd4b2f840706ee573c63f8c7725aa4dd41ed852b0a2e21b44388c7d104e204c217842b032a065c802856f095153de12f840706ea53dcb2fc377190553de1bb8c7f18ee) (ReplayFast.packedGroup 6 0xa0c7f54df59c3a5dd267acc7d2f0231ea5c2d7691b2d2de62038b85083a03ac20f803504ea2de4b8293f319ea5dc4bb9874709d20dcc64e86e92d852e166d48d651b32363c6448d8307b613a4251c48109460a2c414937510b609fcae84b7986ea0ddc644413f805204fc18fd153083a107c074967683270f6c719413f832604fc18f8029170a2de26d1c13b09492de65e98b7903b25b8a5e9cb5b19060764b894b858052064c09f831f0f3e2e146d18da117a607647114da38052254c3728da32da6254c20e8453270e5b626d1c48116b6364c299858b09ce1c2c44b8825296a357a5c2cd7d177a0764b67479f9b462f540ec8e24863f04fc014831f080e33446f9879f1bea2e147694df59bea1b94b39853d09d2594441d88350bde22cc42587252e8e15c23cfc79f1be538565c28df586e633ea6f9ccef06e635f2668cda319630dcc6884b85ad662dee1b98d0e863f00a409f841d088e114c9c38407063e2decb678e11063e2decb598e2296f735f43cfcda12d66362218fce251b4504fe09f802922a61e7c18f841f079e5aea18fd153080e107420f80eb088e114c01a83d12c2a1ac413a85ef063e2dec2c88373198e2e141ed85a910aa21a48dc8cbe970b332c5a28cd096f739b47268e65168b12042cb86570dd646e45a2886d115a21ccb5e87268f3f04fc36f81930052101c38f841d083e03ac074844708a600cc9c386b10f3e17bc299962521b128561b68b7e8f3f454c203841d083e111c22983d1270e585435885ef063e4a3c3cf8591142a0f6c1b685a910aa21a48dc8de8942b0db46ef479f9c9a5ac4b39883910de0db48dc8e16863f354c6a4831f10aa53b42ccc3db1a810c7e4198869142904fe014879f12a6064c18f813f0b31254e223841c827f454c203841d083e03ac06c80e908a6592c01a8033076e0f4413a86b112a604fc59e81d92e652cf61b68cb0827f17bc59e813f27e648640ec818d06d20d9c36a83790bda5c9209fc13f09ce162c299880e967b0bfc0ec8b3c92a71d1c0ec96e08e8f0dcc5a34599863e1e7c0c98029080e107420f80d9088e114c01980210d6202dc2f785990e8e254c4e3cb5f190e0dbc0ec8d3c92a7254c299858b029a139c0d594e102e65c024a9d4df16611d1e5a981d92e3916665b081d92db90c7e3cf81930052385418f8fa88857164410785aa863f101c20e841f01d603a4223845300660edc35885ef270e0c7c705848106da386c6fa8b85085614cc9d8431f96f604fc273858b0a66203c12f836d2ce904fe24086e506da53849bc8897112a20dc41289530a0e4dcc2528545027e04cc18f8175111a1e5c2cc8591138e1d1a5bdcdf309ce162c2998b7a9f5338543cf81930052454c203841d083e03ac06c80e90862111c229803300420edc9c386b10bde4364299858b09ce3ea46cb8d811ac612042154fa98ada1a3c7d49490a1b3203c12f96429f53120437294e1112e209441a8b45094a141c9b981150a8a05d43ca879b23de20841fe912f06b23ea486c80f908d952466bc8b530b2214cc9d8967c9c2b1e7c70a8029083a111c2299387251f0db46f84e15832600a45b08d990a66360c2408407083a359422393b129212cf61b98b3c9c070dcc5b04623880e5cbc3118e0b2c1a3852311c4072e5e188c70183730dca33e45a28897242e17ec5f34b458b2e120441a886b111a4dcc5a2928e99db097c1b44623ad6613a41b986e5194a33b42cb86570e16225c44a886b220e188cb64872704be32441bc93f0ae5f5c74b9596730a7a5acc41d8d9d11662df2b95d72b1a655836b39853d107622cc5be836d1c3d2df632b86eb0e491e7e01484070f3e5834b978b7d2f165e3c363d79109021b1c1b98ca88d8f164441c883b10de4dd41b9825f27e6326c18686ed0d8d5e461b98cf2af1f0dcc682578b880e1b94bc197872f025e2abc6c30d111a4e92bc5c591083a111c22986b10bde0dcc94a8be6af130dcc674578786e632e2bc2c3db27895e0ebbe96b306e633dabbec37319d52df6b9784072efa365c6c08d8d2c9a164424096730a7a097c41b883b27e622cc693918b0dda0de45be8872af0312042c886e52ce614f441b8839107621cc43788b306164dd49fd9196aeff1644a70889710ae21ac2d5827f26e95df63728407083a111c22986b10bde5da42c897752ca231f4600977b841a4452bbacd771aae13a41ed9730aed335e4b598d84ae5f5cbc67a97692ee70dcc68a576989025da2bb8c37319fd5da6203975906e633fc66b84e908555d661b98d0699eb0dcc67a572f880e36646c18da91b1e12042748d6508570f6c2158829094558363cf80292c1932c61b98cb0ac1b101cb82960d2ce20db41b98ca72d6632c2b38c36d06e63292b06d71d2e5e34d4b38960d1a795cbeb9596b32e5b0dbc643572b86de31f2b8ecd3106de31eab82d6dd2dc30db4b7056ffa60e45bab70c37319655b766448df786de34fa3cfc0290f3e0be4565d64b08391e7e0148df715961e7ab5ec37916fb0c2c1b14acb880e2b2c5be8e1586da384a5bed6dd1c1659cc41b885906da37d45be95d095971b9470a8e032da60db456556b186da383a701c36d1c05385637284e92d6237ceb70859106da37cc1ed9731182f180460b479f9bee00a48a98407083a107c07583cf1c2a365c6b18d8109025934a48825f09ce))) (q (ReplayFast.packedGroup 6 0x107422980e901d6454c203818d1e22249cb57970f2c4233d223ec1190e8e107c1e18021006a5b040148c1f0a6a5bcc2738d531af2361429e857308fa52e260fc1192c35285639e83628f3f196c36a85ed19ea1cf416783668cb70da41b282cb04e904663a396c10052285420e841f088e114c01a803300420f3c4a982130f3e0462109c53103b256b208cc41f006a1074075844708a6254c13a93f307860f441e783b700425b048a986e1080e307c29a96f309761c7c273812f0166254c680859112a60dcc6d986e5124e1c2cb2a8897112a22643e5886b0faa4dd430d865b23720c3444683230412084c13087b90f4e47dc196806702321d0a8dccc971922324c6faccf50daa128a6d9c95319393406bac86e50e160dcc44b889919d633dc43584a323721b5467a8d00983f1074223845312a6107c01a80eb04ea0f441e78021006603a4b609153014206348b7951906d20de436a8cf5088e114c4a995ad0e3a1ac42f7837306ea599250ac747083a0a0c50a4b1b8a624e1c25d819b0e3e190c13a96fe942b1d1c20f83d1079e008401a841d08a603a407583752d82454c01486e1080e28542c88b1b0a6a5bcc273836d183e1b9449393a5006a1b84435937504be37d46f44c1f983e1b8c37486dd062636ca60fd655183d28561ba80290dc2285429a836d2ab65cd27d5d0ad04963eaaab5c373193d53de1088be4963716441b68b1b170d537e18994f4a9770de41b3538781d24e1aa5cc6e50e16139c99554b5a6b2203a9d8c6d906c51d1e01486e10a5a57dc38f86430e8e4ec4a48d5cf16bd4ec63a380290a5a1b8438f86432bee4dfe1ba97328e8f00a4afb8747169a1d1c1bb80290dc214b4bb0871ea3a70f547d44fdf8c86474c64083d526fe387253dc20d18191d1e53d80290dc214b438f86432bee0dd43a386e529ee16441b99655162d1d1e245852d0a460624370871f1fbe190cafb8746993b3274374965517e53f7e1c88fdea3371bfc36e4b458416315253dd19b005257dc5a2919b005257dc53d538781b2077258dc6e516354dfe27384b49637595458d52958e0256da8cdc02922e31b843218924a1b314b42458e0180be016c25d44a38a7a20dc45793a701775a448cb40298176128cb9b80290176128c20e8453088e35bc32193872d1d334e7009005237221b442c8cd2a00b0dcc66f4edd8cae46e48db945c9c030dcc67344a38052107425180e9083e454cb3b4dff8dbe0c4c37b86dc99a70dcc66e842b17c5128e2518cd3017600a48a98407083a107c075844708a600d41e8895304ea4fcc6ff8e0112a6386e1b98ce49c03101c075844708a64fcc6ff844708a64fcc07584071946254c1b98cdd19ce249c66f4dff92a6359c6ba900516a207646b4853d1c2e35b4651c6ff19e9254e32193868947128c4a94c158a7a385a4a9c0290176386c76e90d91c0237fc372859112a6107422983731946190c35885ef252a305286cc36d1c3542461078f26924f1b942f9892723713fae30d91b720b13ea6a2294ec9dbb02ecb6a8e1a9da7191c9244e1da37217cc9bf4e1b8176350a70bd1b9236e2df270ad7131905360ea768d37a976217267cc18d06d1334e01483910e72114c20e4bd3968a29ea5c2c211041e2f7253dca7b2e912d161b683752e99271e1ba94f68f3f0e4439c970308a619ccb4d8420817702ec251c029083a0a0e37d9326827f068c15340bb8052454c20f83cf05065aec09f8029083a111c38e82830c86107c01080330176101c25189c70f3e2d145a1c37306ea2d0a5a2c58b09ce2e146f9814d035605cc8bc83db16892e167608edd0dca5b4c584479f938e0dd43cf49c7acbe2f4a251c9c7005204fc38e864301760a0c20e84470b16139c075841f006a09d401083cf006603a48a9840709462e140ec93f3031a059cab54b85901e05340d5817306e659c48bc83db06da3282251c9c7005204fc38e86430506128c1b98d0519d61b94b698aa6938f101c014813f0c861074229841f01d600d413a84470e3a0a0c2c584e70176128c38c83cf19a631d42c8803301d202844e381d9031a45bc1d886b70bde5dbc1ed97312b9e52e24e3ccd30b220084019880f2e3a2e140c784812e1e271c0a683a50dca06ac1b18173061645c49b94cd398fe365c6bc86e506de34d40ec88c723362aea251c41d088e162c273840709460dcc1b68375196607645a344a39aca36646448d8307b6128a141c13f0c860a0c6a68b7986e633025a2c37319a50a0e014813f083e0f4420e845322a60a0cb0a864301d600d413a840716f234dc70a85911c2e5de41b98cb909022d1464b8cf9061a1bb4b7d4e17ace22d141b9836d195538567268b451abf0dcc6804d379a8a2d146a54b85ae3a2d1469b836f19012de632186c79aa6188e1b98cc6850700a409f8643080e0a0c6688df31c2a364cb3383db1abd0a0e2038029027e190c05d841d08a6107c1e18021006a087c07582750e3a2de414180e90e322e1431193f30d8e1b9470b84812f020dcc2c88ccd19260f6c186874d2e52208c2534e17af120dcc27486e5199632441ed830d0e165ca444b88252c91188e01a827507a20f3c8a986231beb5c3c1d283630daa33d611d85ec970b5e0cbc74283970a0a0c6c68d63190e3604b26853d07b609fc84842838b2233d46fa97811ab20f6c145937504fe) (q (ReplayFast.packedGroup 6 0x5ed62c8861caf671b7c0c3852f0dea510c248855d0a4e51e420d831b00420f0cb708db3029951e6a3c865aaf630dcc657579b845a16faba0d17b08b2586295bd37315072a0c30d517980e64ada477c6f12f3a4e641c88e2502e6061c29c97a922f23534ba0979b11de5e840c98e66a2f345e4bd7cd492f5b0dcc65e5179a2f2350cbd5c373196d5ea636f853509f21c7ca7e8644af435ceca255179af525eacbc383db081245e41b997a0af570dcc65a57a99a82351455983db081213ac8bc57a79a920db46f354938a6a061ca4957a5a30a5cd6b9a8d34af470db463d579daf3e5e72bd0c4eb153d5e7e1b6878e9a73305469c579daad634aab10c1872c415e6e2758adea30710241ed922322f220a40b9886f23060da2bccc3c507d5385660a8e14af2f37f41b78ce0ae735ce4697518586de4612bcac3db24465e4eb5a85aeaf230f6c6c1578f89be138422a856aa79b007c0189728a19f4f3441c50cd9f42432c86690cf00821fcabc5c0e908e95e0e32385390a295dfe41b8839113221bc38486bb0c395dd6166934aaee3180c17195deaedf13bcbac57478d362204ba3887ea7534ea4283576b88a21072bb4c2e10d355d8624986dcaeb3118430182e12bbd5d363258ddcae9346fc3fc574790d6441c705573f88c2330ab9dc837104e488ab9bc4eb15c15cce2308e44ae6301640d5572f8c965b22b96c41b00425ca60a696e0a7bb0da49ee8364ae4b192c3768724a7330e449cc5713874a45bab87c45108355c0629c9442a2d3227443385be92f713a44bd8d1b22d21ba40b9870b112e20d4b06944aadff0dbc68b567f8276234a8b4d67f22d15beeb698a9c8a1b0e4441a886b0a1a4d2c360973eac1b14e49c7450d8a0e583428656e58a7a4ea4a6d51998dd246649115163a2c61c2ab71c13b15c55b860d580ff016d5b7623096d98c961a62b6ac4092d655b3e240948aad87157ca2156bdad7a2b8a493cb3d124d5a6eb9d969a9c37386c6b956c186e63312b5ec4eb1cc15ae675684ef15fd5ade1708ddcab331bb4acc56b1861a1ba4194569b98f20dbc697560b9a8e582c6a14d9d81b636724dcc9b912e15a4604e80232c355a3e9fe836293730db44dc567d813a00b432d4ddb8dca1ba43738ddaaceb1144711567189de2acab35c4611a81599e20e966588a2114c28a565f86de31c2b28d76b18ed58360b9960cac9b165c324861cac9331d41b78d2aac8714d46d94b5b88122d6ab12cc8506de34eab10d1b9037e0d92b0dc36506ce027c9fe560d8a724b8aae7c09d013e0d9aad6c0d101b60792a5cd3fd006e50560c1865aa7fb0c6418d8036a673027499c53a5813250529ccc36706ca027c36a9168a70f03ac06c8302a6f3454c20e96e509c94b8eb3f8e24a37306ac07f81e4994310246505169872245bc1b38fdf859a1cd2788c313073e1bf450a834c9dbb0c4cb5b839f0dfa389e1b191690db938961c887369c470f0c20d4e1f8c96416270ec40927f1384e2308e529c23118473b4e0b8b2e195c9fe945c9beb13bc56f4ddda876485a6d9c48909f212d26cec0e7039a45ba69ec25f2975329e1b9836d194d3406189839f06c92de6189839f06c52d0e01b83192b6d23be1b98cee8507122414142139cee17f473341198dca1ba46ee4029814200a43708b432d82084c08c8d4d168610742298447023200a45bc864312a6340469e88ef25a934f620e8453088e254c7114d0196861074229844716f2254c321811900523844680939911df14d44774d0182322d0c20e8453088e254cb67811916861074229844712a638945a1841d08a6111c4a9841f079e0084019803501d25b048a981190052101c37288ef0a6a5bcc273870b1132128c36a83132cd52de608c8b7899470db46f54c1586da4b8a5add37909452d0e014852d2bee0464370871f0c862d0cb2f8b5a96871b84296871f0c8657dc5a14119823200a460a9153083e0f3c1414c158052122c08c970b05051d1e108820f17cd0a0e27c96b8823300a437080a10e8e5b0408c82138a62107420f80eb01d200d40198021079e0f0c10995ad0976066c38f864304ea196c8b793070daa4c9a08cc747083a0a0c3a3841f07a20f3c01a841d08a603ac08c915300521b842038c151b0236346d4853d1c2e36cc6ce4c158e8e046420f83d1079e00d420e8453088e03ac8a980290dc2101c65189531a02389c6d9836d182934064a98e0a982b384c60a8e1e99471d1c08c80291a02107c1e783c30a6a12ec01a841d01d609d41e8845322a602842038b3d27e634f41bc8ca306e6345476e8d0a9a7b066c8b74d0182324dfa493d72d1a7911f6108820f17e104663a3841d05061d1c20f83d1079e00840198035083a114c22380eb02325b048a980290dc2101c23e8953042609d49f989270a6a5bcc38f84e71a02354c70e8ca31fbe5dfc3008c049a0336146bc8d991a3e2aec29e91171c2e22646fa8d90924f1074075841f006a114c223895304ea4fcc1e8803301d2454c0508407031a45bc3cf8379124e3b7458dd7671901249e644837716c111f63a3841f07860f3c01a841d01d203ac01486e101422c6c08c8747083e0f441e78021006a107422980eb2d82454c01486e1080e11f449385352de6139c6a98e1d1a0236ceb878ca29a031b946c38d7b183f14f49084927883e0f441e78033006a) (ReplayFast.packedGroup 6 0x324ebb98da899230a0c49c8bf299070e4437d8e2726952fce9bd8cf2942b0e7c37e8a1494f714d47888489276a131c76e495f85ba0a2c4af8cd109d229ec4bdc97b2eee444a53dc4e917e60dcc53d911297e718041b98c0c967b30341b98bf292bf0a2c4af4aab8c025dea4bdc60117e5257e67388a186e635d216ec2dd050633f41418e1b051614fc4508d15190e343c2c8897b0db61b5436c83131936257c679848110e620dc6548987881233524afc2831a1e258c68a81870a5e4e8c29385391b3a15742038e171a16257c8b78367059a1cf4b8585ec92bf258c4af838d2b7925ee1418d15127233cc240853d12f605ccb678837104e59fc5554873861a1bb4439497baa320d9464d8379061a1bb4a41918a9273061c32d8187006a14bca218491126f157420d852691430dcc1418d508d8f061c363865a8a7f0a0cab98d6e8a7714bc0c3828b0db60c4c9d1948907b31584b8980d703c90c4623f93a285170a2c9e6831105160f649cc8173030e14ec49b88a1192a1ba4b06853e926f5dd41ec48a18df6389429c853f0dd21fae1b98d1e8a7f13a44a58d988a770a2c242ccdd06e635aa1ecc28b230e0a2c1b783d887c30db468f43d986e634d2188c28b05bb0a0c68283731b2d0a2e37d96c305ba2cf4242831127320e44712934b013a05cc0bf85390ace5dd41458cfb18fa33a4649859109021ba41f0428b87b20a2a1f0c30d22e50f663238d132e565de41b989868623538c16ed6c30df6121459e84e912f60b7418893991c4a5dd49a5809d02e605fc29c856707b20824a258837113259a4385870d0dd217f464b42098c8e0e9c677895119221644bbc86e919e2595438585fd112e2274bc4886b0ea20824bda86990d3603ec3db43d989d231ec49c8c7128965de43748837190a22649c643118df60c441b684e90df632b4652830f090234045bc8a9d02e6097cb6997b70dce225c655870d0fb617f4657431189d231ec6418481062231c46808b7902e6097cbdb88972cd21c3464085fd0fb63212188c5910dd2123c44b888d06160d941b1817304be5eda16ec4e906f20e441cf82dd06da0c3e6568ca519161644240978c85bb13a463d8c83127624dc6398c7109021644374848f112e227c4508825111a21443f59223061e0c441ed83d907c21d0c40d83ab0ae615dc29f853b01f611a416e91f492f75e746718485167a5b0c37d8e252eea4d2c29c856706e64e640bf8173013a13a495b97a107b625ea95bc647130635f4bbc8d7f1a2717f413d4ce386de0dcc1c88d2a967b12141418ce3256e321c59e8d0f0b22258c4af96c319e61bec9cc8e25269605cc0bf85390ace512cbbc88371a2621644c08bf0a56f4adcab9c36f2ea14ade2428ce32ae60a0c9cc934b02e6191c1b98da10b224adcbd4c4091ac55d461419750aae70a0cb61937b86e63602671c2830722338c6b7cb3d190d338e141836f07225d4264cc66d29f61acc94386b0992f32643ed8c9699c31fb43b24c8f90b655ca4a5d37b2895143613c97b4890b5b0c37d8e1b2d364e641c88e25013a05cc0bf87350ace5dd46b78c8f19c2253c4a6894b18f2336437485912ef2338c2fe87091f52445444b804b04121434bd48409090952be1088591295d5dd637d8e250ace0e449cc817f013a4fcca3b97752b7935be32383732f8617f46b7827b84f6220442b886b293e5f1613f97b4af8725f4bbc8d70af830dbcb9c5113a2261c32bdbc83510d61424bda85390c8e1ceaac6c2ad2b19315e2f9860118ad5ece300978899fb33f41b98d8caf1b1ba4bc657a9906a21ac4468509061614e41b1873904be191c30e4e1b8506386abc4c7072227444ca4f57878de6181438957798ce656f60ea80eca9830f6c71a528387b638b218ed28310a90a0e18e8283279b33dc6d9c3731b092a96a60887e85070c741418cfb05170dcc6c44283863a16449e68db32ef20a2c1418d7718fa33fc6748ccd2b7a336c5528c93090204ec376830d296e129a6bbc3731a8d0a2e6d986f5279a164418e9399072238940b9917b2f5214e4323828b19d2333466d8409256d0a2e6bb83731ad21204145572b86e6362a50ac313142a57d2b94c5ff05c65714a4f428b98fa35646b4840907b6141c145883726ea216413f94409aef5e246bb54f786e6363aa0ac0312829329e6538d32a9c7329cb955259814249629e6d4430dbe12440c386f528f20c6c189855d2d8614bc2b09729254536ce18e8ca7063a5caa141d7790505234e10794f68d8f14bc9e6431daf5e5eccbce97790d8e36cc14183732f0e33041b98cb7153e16441b9813b063a234c414885b2ba232d25edc5ff29c50c7609d8373041e0c745f28bdb0902234c37694b69b671b1cbd9979d2ef20a0c6a697b71a850a0e37a8535091213e46d984b700ba0fac0a283c105064c5427057b79a8a2acc27584810b22350468c97b707b61bb418594bc91df14f46a246c791de1b1abbec4f927695ca60b386f52e16106c270802109f25ca26ccd77d1af1341e68383731b315efe32585ff0e4a5ef68fd949eaf775ddc1b98a7aaeef5ddc64457b9a79a196a8dbd7b5236e1caa9fbd3f70c395ede2759182af632204456869b07521caab15c2e32f6109ee2c8869b04f60a14b1597b4af6317fc34d4d3f86e634fa82bc16920ad58961b696249a775ec469d5635ac6a))))) (q (q (q (ReplayFast.packedGroup 6 0x4646cc83d9023225ec109831304021b5471285390ae60a0c9c8884c8413082429a821306321b5436d897b0232061ca2196c30a4e14e42ae82dd028e25a45558d068413084c185897b02320a2c683848f04123664242853d090209fa247c97b0232082408c897b0516341ca218539155509fe372870b2d66225c44a886b111a441c30c861527ed084e4bd8119042604644bd820104fe24e46cc86e10912320c1eccc8f1a0d0a0e3f58c9484ff24e4145897b0232341c1048d990a7a1b944a58484842713bc553837315750826274848484035e9408cc119040204646a3420186e632ea08cc283041204646fa8e788233080410483d9091e09fc189821302320dcc6778c1f1a21084e100820907b2123c36a8c1507224e647128735013a05fc29c84590ae621344f988992ef2084c386427f86261b6c0c393a30a7209fc9cc8c14891f0f64104828316f50f661048d4c84ff0464908420984020c4c36a897b07b2123c13f820909de22de1b98a9e841308241b988b70dca1c2c2858cb8916f164464e420987224e647128735013a05cc0bf85390ace0dcc10485731096213441a8899273e14223cfc6e52caa2f8a13fc97b2ce20804189897b091e09fc3cf8c7b191231c429e88b68f3f09fc247897b04020c4c4698aab0f3d22de45b896491a723bc3cf427f91a60f644bd82010daa1b6c1c893991c4a4d2c29c967118ea191c29a8591033615cc25d884b07aa215c435944104fe1872469c97b05162aa427488d318f12aa6145848f12f60804189830b155231ec6448c792f02102463b4aa98b221e7c3728c9117fe2ff4240888d278d1e7e69486e91546303229dd76b26f1123e4bd820106321b5436d81870a5e510c293855d0a760b740a3848f0f3e25a627394c92de51e7e0c3852f0a4e101ca2185392d860dcc5548cc6891f1b6ca21855d030e14bc29382dd080e14e4a4496c30b22354c7f58e17091e191c3cf8965a22e2aca3cfc31312d21e7c690453b8a5e0804a21855d0ac214e4a4496c307b225ec29d896509de13a456a4965830e14bc36d8527080e07541b9857310962124435910726ea097c1b38379071a465c4b280ec95531b94247870a8a77061c29782010db6149c20394430a725b0c4bd83130a76322463c8c71091e5a5229dd6c312f614ec27488d39aea1b94649453b84020c4c4bd81870a5e5b0ca2185390db6149c203853a891f225c44a886b220e123c9ba453b8ae6212c426884910d6226488393752de2123e69e919687b325ec100831307b2123c1b98cab0b221ba4b2a836d17b9123e1899671091e5c7429d8c73191231c41bd853d11a514ee6fb86e519220dbc5fb448f8b220c4c36a830b0a7631ec638848f0dd2225c44f886b111a214465685728a775c7418996ff0b220c2c374836f1562445c44b889f10d6223442885730b221b5465643d987b214ea3cfc31306360c6436c8147006e10040cd879e92f70a0cb608d5087b356b418995f7030e5b0c1ec42dd8a6a57ca100c20119760dcc16e495f8dfe1b74461c59d2b690b7610082dd1b11128e0c3836485bb080463e82dd09461b945518c008947080425186e10912230c6418d8e91870804a7144a384020a2c6c742dd84020a0c6c6420185ba080427484ef09ce2d6c1b984a28a7f17f47868e1e89475054b3e88c315421b8429a8489276a12d40a383d529fe2aa437f95b684032d6c29f82dd0402128c1b9853d0dca1c2c05d86c12caa2fb2251c20116b6257c3708489182a320c658420196b614fc16e859104021b94b2a83730dca1c2c44c84a308122f82285c53d116d08065ad82dd12be1b84244820119060dcc4bd4201ae0a257c24486e116b614fc16e86fb040251e40b9837319560dcc2c886e92f1a0db43858897106a21ac6578ca10a1532be37d8591195b14e4281974299570db46454b5b85ba59c45ad4c9395462ff2603c64b1a252d6e29f82dd16b6301c6494c9b890202ea603c53d116e301ca7040bb912e225441a9107017614225adcb5b0a7e0b7464d86e518ee1024251889927ce2f62654d1772895326eb24895f19121b842448c8296b714fc16e8c930dca32445ad8bfa9927324c37096490912320c6a94c9784be21acbda4c938a7e0b74647895e99230834bd94c8f8a7a2aae372921095471644555494b91a60de41b281731295234e37296408a7f0b7449c853f11a613bc1b98aa291a724e46f9853f12720b742c888d314f618046124a7b991e16aa29fc93905ba31ec6be8ab709de14fa4c3c2b101f646c229fcbff041a18048894201a8ee53d424485350dc21c0cb3e8b791e2229ec76e8201098e051c25a83c529710b7614182dd0dc2324428084890a7e320c4c393f32a321c0c10c873d02fe07fc13a80d701d60b042b59693192614f464b837317e2083c83a908104961e1c7c64c979b42321c605820d2f52425a649c2831925261e37084891906324c29e8c97195205cc1b9853d1a1e326c2c886ed1956097c1b183790e5222b441a8987274d32ae66a8409276e4e9a654c36506d251e41bc825f0dc61bfc39488ad06e621ac6878d0b0cae5ed264bc6e10912320c649853d1b42349c3768ca902e6325c12f836306f21ca445688351955325e6d08c9710e220ec655cd6308124e9a654cda106ca0da4a3c837904be1bfcb1691b6992f36842c897a90c41) (q (ReplayFast.packedGroup 6 0x515a1cbc399072e03b282dd02b1f5a05a482d48a991525382874c53d231543560579646a19b035c06c8688a197039c0748688a19302740508526a12f058c1a44d03862a340a849c66f0d6d423e36a978ea103027404f80db01ba4c1cb4840fd81fa02da625c52f189541f66f486571bd540be297902e8bbb177436e50758902129a625cc4b0a4e4d340e380eca0bb111c23a502fa91224dc01b4ff7806e060cb0d4feb8e065d8205dc53d01753f7eb9d96729f6319ac31b4f9f8a9a4f827c6c6650c6d3c4637f966c9e1b027404f83689be702846f94edd8ad656a4769c1cd06c93afe18a8e1a982f061460b4e1b892253ca70bd2a30a49381e0758e069c270b0416386369c1b0db4b2f4e0981aa5e2a685cd0b19e1381e06c82fe9bf3011c97242178062085a6fbc833274d37ce1e180369b5b106422884e29b5331141168ea49b43197c3f387e49b3b0be41544d93887a43ca659c3731965363630b82629b130f3c20c4d839bde35f61b68d509adf2b2469fc36d15652516167823c8d1b0b4c34649399272251269ec455080905f60be81bd025934ee27384e2926f14bc49b4d31892a04b249bc499030a24dc2978c4b0a46106c0c2913c830306042914d2d992e246a678ccf10d71327664e902e9a531c0418a86dc9a4f304c691c36d17f1348601e807e9a2b4a3c6a94c97992e3e1c83e906e9a071c0cb364315862a340a689c3310db9344607484049a1f130436e4d0b81ae03643464cb39296334264bccb3192d340e18b80369a03112c23a4cfd85a208f267dccfb15aa13bc71e4cfb89da13a456c4cf188ea11343594cef86da354a3abc6e50ead33a6034956899c707048dc4cd382ce138a668d6bd1c8d332674884091d7d32ce12882451f2932c67d790c9049642ca657ce812dbe5ae2656cca119570db4b054ca5a9ba1c0c36d8344994337bc6f084e91bc9327682e81691f61325e84f907d1f3d1fee03587fa992701740a64c918a664b52647c11f02421b72641c64125a93036606909f049e3e7a625c52f0a41307e1169160983b1c3c86a4c178932148a60ac2c7060d303612682571f2916e62dc874c980f384c7154bf386da378a568cf0d20b12b0e5688ac297bb0e349814b7b82fe0d9a5adc641155714cc38f4aa9815e0bdc152497ba746241c24b841a92d3192c8b3496585820c0a1d4c3a922152546b2a8c4a929b0dcc6a7494b996e13b454f493986e625c2493c6ff0bc9064e0c981d183b204620c9c1d10326046429986db124e12dc0a38313096a0c6c36a83eb078223be270931509b507464938193127223bc0c9811903a252a2477c11911de064a493c927032524f61b6956a92731b8408c85332952122438181472f3212d2493c4f7023123be2998bb08f3f061c29346c7850e50620e8c1d103364f72339c0d701aa0e92187c5910c35082630085fd185d064e08c81d91c2a5a6c2c8820906260c2c0c98673061e0db42c8830f2ca20f6c1b78c7b18e2120437494bc861f1b1c1b9830e8d8f34c468b8d2d09021ba4a5f42099c2a1e7c363820911de5e8c8c1836d18ed23be1b782098412064c3cf86c711de31cc6598ca50dca5bea477c3731a551e7e2c8820903265ce41b78ce70f3e31e213dc2c50749082613d8193124e082470a484d86da348a104c8ef041259f408c85911272252c240918306de5944bc6893d1099252e08c836f12a2213249cc8ef041224e41878c72927323bc104893923060dccb2849399a6236b460b94ae924f09ecb3e81192f82253442648ef823223b61cf9320909b155437d827e84f7249c477827b032623b449c836f06da17f4644963b07522132476c8ed2e72120469c85fd129631cc65986e529c25e2419087529297301c69f427b924e5e7c0c98d390bfa327c08c8ed304f523be0c9818704120d941bc88ef124f589469d48ef924e23bc49cc36d1839249e69c88ef8bfa58ecb8248ed9c1a381c704864b0bfa4424a708379112e325c1b1484d8c9650eca7041938232064c42681d9124d234e1ed8e36911b1554a7d484d86260464a6281d906a119ce18d86db023214cc0c393a30a4e153cb9646458036053499c46198c324c82242c36d1ae9064e0c984852e9d14261c89320890b04640c9846b090a2fcc8c18cd506e6358a242c1931c8d11ae2a6944283270464299856d031e1b7c96a84fb0dea1914388868f0d561a7c96e83e70b1607642a9854d090a10740cd819d0a125e5c0c990f121963fdc81a90eb21d210fc07d8043084a02a490f846a8a13046429984fb25aa191436f86f50e224b74242819d02e6162c2a68553083a14e41f386ab0bde213410c86730902460c2848d83106e571c42c94a1196919ce1458ff721d619cc87484251995213608c853309f64b5432286df0dea1c4496e869f249207642c5854d0aa610740eb878703a20f9c35585ef22ea5314b3e89dd01da08641a8839b06c61cf4426888d199231e42048cd2911b308c106907f1f16092c839484d9bf2336462182df21991fae42b968a8ce745748474619a98a075c90e461586e63592247c70f2125121608c85332f710f66402881885bb0dcc5f7428b87b638aa141c3a10ce61cd213fd3970e65084e1d08fdf06c5082608c85330aa2241c476963c840314d425b411982324f3408c82011a060dcc6c9420192f60464b76820912f6) (ReplayFast.packedGroup 6 0x1b7c605813b152d2c2ebaa8b0b0c021b7cb71d6e31aa12c2ebaa86df2ee6365c09d8b0aaee75d54bb0c4ed15b54ce699c88bcaeab1b84baa8e3f0dbe1b843008e46aeab1b8461157518b1e1b9cb2a574f8e020d32ba1d7bd27bd5cee320859b0c6d5ce6377979aad2b18fc33386b12d2a1acab96c1bb24dd5cae0e081bb25c543ce1c897412c3243cc8bd571d86c2146c713571385ae4f3299bc6e1266d5bfe1679512879f0f3c28c8420adf70e441da56f383fe09d260ecc1d21d55bc69e2961eaddb09b41b456dfa1321c3c84452db803e4b6a90ac22324295af633a95ec9a07340c01b50f188b243c2b5cc6750a2915a637d85690e6d5ade22c845126bd3b4e0e38ed2a1471be433a85e4a0ef12446c44f9ba0ee3e6c7c75077a0ee092c1239082a0ef41dc12890a2abe703dc12b86972be524963708924ad2b1454943917aa0b314f482c40fd809a03f2b49c05d22a10c76240859107b616a4204831cad2352a429884f72d1b017425a461d8c961872b45d75506d15a06374949a9f1b1904137836706c61b64094958f0c751e862cd8f8c842b1e943d387a10f8608529ffc535097543f6332935ea1f3027c1669108a1ef0aec11a49e78886279a85dc0f1010142e6341868708b21cda85bc10d0b153b7e76f90b921ee16f487e4edf9dbe42dc2d990ba9dbf16dc2da90f89db30ee40f7844322e5319e62f8ed918c631ac2f88c669daf318c605821117e13196105820d1b2d31869ff869c98bf3b5c6328c610bee317a632c5f30bfa319276bc5fb0c02180c76b4ed9ad023b7c2fc8ed8ad0317d42ff8ee493ef185c4fb54c7a98e03b203ec03f00f959f612b8084acdb00fc03f516184964582b34c241047a0ce48ce565f80620522b24c02f07d5591e01d80a6ac83045c0ad563d991e0522b1dc531267558b608b8176ac4b1144a8d51e780ba0522173d1e705cd58862e386dc80fb094403e5613821e11dab06c03b00fd388e2238e22ac0b025c04a8fe68f6f07b413c87b6a3db3f347df8fc523da3f1a8d8c097055a09e48d855f3855a0bb2adcc1eb04651fd63fa876eab6f1904648511d83964472adac1f9059208eaacfc1bd23714dc69b883fd001e005411055778912137aab9c64d2c6617e41718884aad7111421c8570aad31114331555d80ce01a419655598c860a8a329c6530a821c92aa8c2d1048154d6291852708a20f0c5ee961aa5771b9c95d54f381ee557404054e3886611a2a70c4f90e2117a62ce84010bd10f4636b85230a4e0f44b875483a9061ca2a6ec52f25a905c60b884a8a9af114420c54c98db61b5426f54bf8a9205dc3c9883e8fd7192c3f5949ea97b19349f7944110ae0de444094d6a9731a64a6885a8a76f442c9db8ddca95f192c7d4830f08461a629dbc379276d529e2cd85e4a6bb06e421b935ca913592c3348634930f10dc0dc8986a8f3219c45854778c8e254aa34c5f7242d512e24a84e0a88358cc8fd96008fbb1f74130543981f610dc8d853cd8b22216c43793cd0b555066b46861aa82b017c6f9540d8abe241a98ec06f2c36048c01b50db8b7a16d486d432190ae20942d78321094d4956942844909b548461388269023141560329254a073174c8904a6d836e562a52cc44125f928e621a92fc9453027c16480ec940b10ec1de83f493c3109c98e49b18246563a4cac4472bb202d401080572b36106a3bfc03d0efd263e0db8160930718c4b09497d8206111c05a80210831238633386b291bb199c31b48d18a5a56e2070c0e101a6415245fc0f701011cbe2cd938a8dc7061cb8445eb8daa1b4c0c3872f274516e629796208a17556c08c43858fc20e12072c0e50dea2802072c0e50df625c436989e5140a22fc3718025003216e425d84b509ce131438581492886142c4f045b98a6a5842072c6f50dc627942dc94310a7203944c788dd12f903962dc89e501ca17aca1885390dc6234446ec4e9242117ae4f280e50b7250c429c86e309de4842072c0e50df603842dc94310ad61c0c37a86d513ca034c514955111ba04ec275902b243a128c0ef45b98df61bfc38186f50dc613144708a59131e26c418689e514da28a40398071004a006446e814d0b7228e4a2185ea8b7304ec29e967f0902407c81c85b91045238626284e70df61b8c36a89e511c225f44ca870b281a510c4c18a2d8a7a326a470c6e309ce279438586fb281a50544f08897104a142c516967f11c150562629442a81b038406981dea7ff50e438453f78db21b441a453eda81a02023a9c7530e0d4f9e1899388a7b7215c43593ef279b5ed4101825f05454f1e32182f90d654ede16b83b4a73f163c45688af1162215c43287512d014e5e9c5826f27614e5630196b6a71719049c5539181f656329c6c5df19f94dee37593eca6f310d4a9a530385664ffa972c1b12c0944f637a913c9b2714e46c94f8d8c7e3e323cfc52f0f3d4b1e07995769f3f14ac7cf4c178a5e305a95bc52d27b52ec62988bb0a3d30f3cacf422f80d208ba1c3c2bf070d476604c94a6a36f019c8ec5187856a4b1a8c1c06728d145de1239558a2e716f48f4952ca2c31ea43af807d000a08ca7d3c0951f4d4576332841a85ef2aac08c42f185ee0bc4076513d89f61c426d8c8570b5d1a0637c86810e6921364268db0a22f01741f45109821a4832338c671272943ce1da90f1858e))) (q (ReplayFast.packedGroup 6 0x22a636f8f311ce630ac3008e6483af0af4127877082fb1b7c17c835902fa32c400e82fb03ae03c477c81a50169075e012802b03ae49c40be8cb126b23c9c01f82fb05f209dc21886e10d1e052c99f81e5031e3be42b6846f014e3d1498c876e83af32c49ac8f27007e05f408d8f17004a00ac01886c90d9e1b84179827701d2052c0c7945b034a0d1c79e8ef9047603c40538f2f0ed2091c19387a72b8105f6012802b00621b2436786df0d9a0bec17982f906b23c2479d8f35025a3c5c0eb80ed02fa07141a38f3d04762abc1938f2e83af1b3c3668f35025a3cec65882f90dbe0d6478493591e4e075c7a38f191e8a03e40888033003a00c437082f307da22a479f947f1e953cd609181bd004a00ac938843105f21b7c1ac8f2319623c249ac8f2703ae3d1c78c8f4501f20194088871b0d920bec1798f3503c93cee65882f90dbe0d6478493591e4e075c7a38f191e8a03e40328111004a00ac38d86c905f60bcc0b48f1702464a440de8f230862547c79ac1dd0afe063c13f81ab051e3cdc9838f1fa3963cf278cc2f90dbe0d643578f4b04aa2a4c0b48f159e2e06f49004f13a71a174c35848a988621b7c16b86a50c1a3c4c45487592cd922a636f860d0b6217bc218878310063c5478c84030b621b2c364868f19ea0c940ac80c9036e06d433088a90dbe39ac618820f1aa13c662d88f511e6a4d6c2e98f529e2b47343c18247268e54bc8fb8f4f06be3cea789c5b11e3e3c6478a91c50ba61d6478991cd048e54ba0ebc2f903ae3c2636f83591e113e4e07c846d249a01fa658c01d05f60be46584f319e6216d42db8f529e633cd42d98f309f0f0db46a44cb1a25e32c27c1d21f08d13bc637082a718324bda70bd48128fa0a9a606c2f9181a32c636f83591de1306601a80212c0d303617d878694a70ae4a094a4b8de628f633294a6943347748c18a1180260fd2124c249211a42cc1238fae8493284412782491f0d284683782551f2927ee1b481c506c5274e2c3920493972a145d9813b16b1264e6068cb0931759e44fd8b6092c709241278f9092b71b6431783689267080cacd49238ad624cc076490da04e24347ba824b20412436980824d1ec524167cd890d14a624147cd890d14a63e1248cc4a115a9244e5fb8b851831243e37a94e0921b3e6c129825504923e4a482c24d1f05238e6f488db86da352a460d3e92445191628896248aef18fcaa4930f0cce5a5428a86b10a7215f401340db8912466a052c4610aed008e05289fd0046180c48e40a581b6034405281e503be087ea47809f1e1a573c08c83910db21e84a5940a5814a2464011860113160db44e540a5803600b404e948f03b2087c05295cf2a320ebc32247b781f61eda322c0dd01a2006c016912f0476325c32240a5803600ac0ec8149291e008c04d83b30c8a18044c588db120a2844052895a8c8b006c01581490136244c47189231182243c052c135014a3f2a011c0db01a200ac486802312c628f446481df0a5e19124b1c02313a6008c4868a4b12c6523c53495cf07620e4470b8a7114c2387450c49638046258c1b989929c2f026c04f929e9507102454185069267037c06d80a1013a385a011c933005e00ac00d802d2a4a1bcc2f7871300464c141a85301849e095c8084023805e008c00d809d0bde532c1d7961a921b17bc89e890ca5ff190497f490d93a60764486506d8daa1b642f14a5ba60218e2499c933260a296a48cc91906da244a52dd06d14b60d42836c0db01ba296c04f809d0bde01e41d287130daa0daa52dc5ef013e0274ae783690daa0ebc3894a53849e095c12a906c9267037c06e80db0046034404f809d0bde24cc529890d13a6076408c930506d2523ca6395e12999243648683751325294e04f8a530bea17fc52d87a114d1274e4c9836d13a55336a668a68abc31b54af05305813e027498254b381be0374050809f29655146a288322af8f190c96a57c3af0209b4b475781806e062cb0d577784de566cbb9c2a72d33040405a533986c21b72848c55f25792b1e1ed94ec955f1b845578ac7027a29da78dc18f1f013c5678a8f1b1e3203e49ad4f1d875e4a2278acf1d0d5e3c525e5cbcb041e2cba5a2cc011b0a083463e47478e8e2d1467b4b5f8fee20ba0ebd5ab03ad12761078d6883af12740eb84ed09de05bc36f86e11de20d645af81d91c793ace0c3951896bf12740eb84ed0dc22d7c09a8d4296bf1b845c541d782de1b7c3708b5f19a21b7c37081d903ae0d642508ef1189a35cc759920721212d7e5af977683af1b7c0ec83591e7e3bc40eb808e893b127436f8ae2893b2acc370849d15a92c2e323938a893b12742508adb26722c2cb4c84e72ee61b8467d978115c95a6637283212d315f0693d8a04af7b040c2238476af031c6c9909249266a0b4cbc09108af7309bc9f957b7a37a16a25afc6df09da04ec09b8b5eaf670abc11944798ada11e2bd4c7f70fdd3e0607a8a05084a3e02bd1c1b52b155e8607c91c4af3707cca0a4fb18d961c647d857998ce24922bcbc567264d5e2e71f85fd1c895e0636486cd038206f426f577b9d4a13bc57b43538dbe0d4c79f57778dbe1b846b98afd026a2ee2582c4e909da2c12bbacbb902762d7a99cc12f0e361b8499c57738d921b34037807309c15d5687886b096175d54585977309da2a4abb9cb0b2eaa) (q (ReplayFast.packedGroup 6 0xcfc7e653e983da0ad41238232a68f0eb4944531982ce3efa983c2ad28594c0e0db81b31f7e4d3c7e0510f8fee3d1488791031fa24c062d883faa5f3135c7ec52c39f9647447e151e5a3ca3f0a93bc06d020e03b2934c097056e47d2930c2af056a3f2493b8fc6a477091c7e583371f89470e1e29406a38306d48cdcfcb066e3efa8b9d1ef1409446e7e480fb04a200fc04087590fee446c7e28f3722e5446e7e480fb04a200fc04087610f8a1d643fb911b0b6245548b9cfdd08a628147e951559f92094407d82b30d2a520417482791f8d446e92f8fd308a63d247ee503d820a50bc7ab8251206700fc7aa5027875a3f2a810d12d1f953ebe0df95a29f370ecc7e54f5581f202027a9c0fb0d2e11b27a8c2cd08a618c4aeb841b083a00d428b955b04e93d3e13c824505d13d3679f8fc503e203ec43a91ef108a110c0358f490b625204a398fc7059e51d47e681b51f7e08fc7a5c3371f953d2622183fa8f7b0ae413187bd0cb90f3e160830705fe09bc0148451079d3d1eada8f4586663f2a7a1c0972ac53d06122824b1f863d5c3bbcf3f0eee3f5279fcf37240e3d5a79ec5bd088647bc3d38f3987fa0054a964f3781f60af412589e69e6b091413c88789e6711547998f2301f63f542c092049e671a4c2da824d055e3ccc7e081af1e113cce1af8fc723ee1eb43f3865d0c26185c7e98f318a3a454a791c6930b6a09341ad8f1f812e025432dcfc706be3f021adc2af00d208843bc91af03d207bc42282771f8e19741af861306b6196a0ebc5b51e2a075a78cc44f00e61a4c2da824d055e50447e391f70f5a1f9c32e86132e153c5e0dc81b11fb214747e04f15800200348e04f13813210cc3b84f0989ae3efa782cfbf286e49a2781cef30e3d0ede21a8f0510ea47bc1fe83b7002a0ee47818fce9e0b06b4159869501f610d432e86610c261c8478283fd23de206c236856d2e1e56a40198fc1036206bc7e68fbf067e059a782c3b72e1d3c0e1598695086a5894b87851d0c263f04b0481b1035e3f0c7e68fbf1e063f142de82450cba4be41194f03856610d419f8f0182f23f2a77fc2511f8533466688eff1e024c0a77fceff1e03095c1298f57240e3f0a77fccd105661a5407d958499a316cc21a87c3112747bc1fd4673a2363d5a0bcd1e300660444092812319a23f047e481b303623f647e69155075e48747e8928901b250bc3398fdd0d2a1c842aa855f03c2063c20c8fd3140a1fe43ff91ef0f26211440d81790cbe10248a64077888616f40f78097057a01a48b983fd04961fe43ff91ef1f9246ec449832500ee33448fa407780ee55fc08891e299a34d3c7e081b11f9a042c90e4877857e10e420284d7099616c47ec8fd70e4606e4330945f108621da2e4c5bd0772110c1fe45c38b92170a540ccfb19a129f653e8a8109d22a2a77dc4ed09de3a8a77cc4c9097e1b7260cc4cf09aa467259dc98b15fd2cc638184de95432a8460c8b3b02762cc260cc135026e31e2550caa114e604f454d41818a5e0602606d43d206522a6454903d084e3f52454c42908463f4a17dc0f9258632c20bec17d18190a66010840482fb1b7c17c835911520a3c04d829902fa1b8417d82f305f23bec7848eff1e2e30640f0818f033a48ec7914c198d1e3c0477c856d02d200fc38d8f4501f230642c58f9328ae10d40398f409e0315b40b4803f0d1e10c42378f931e893bfe79b809b00ca01bc94881bd0862547c0ee846f031e0674bcc8f451e464c1c07c81151e3d30662bf8eff0eb2306277fcf49036e1e0cac54efb834a3cf277cc6e10d5e3d2c1f3947f1e7d306637091c507ce3cfa454c2f91e72306417d82f904ee223c0c786df0dc20d640a588a91e11306660c80f908b6190c14c8203054e00fc36f82fb05f209dc1ac8f391df2029c3b491ef0eba020412a82471e963cbc3528e1703f23c4c7a685b11e8210e41fd4ef98dbe0d64370818f03ba052c7848169037a3c5a60cc299007e1b7c37082f904ee30641ac8f391e8a03c43578f4b04aa42ec3ad8767014e063c0a58f091e3205bc7a34c198dbe1b8417d82f904ee0d6479c888f031e30640a58f089def11144294ef186da300a60ccef9111e063c454c1912c623c8a14cc29905f23ce445482991e620a3460c948d02fa0bec17982f904ee1a3c79a8ef108521b7c7a74ef181f21b7c370948710f61dbc1ac94251e1220840b484691e2e10c494848a985323cc414686431de222a2763c0f1290d22a614c8f31051a3064a46871b0d961b3417d82f30c863c5477f86af0d4e3c0c31b8ec71dfa111c21088a90376070429148a98d961b2443e926b0bc622a2763c6a71e0a0a3432186cb0c6e1abc7818ef7291a1b2417986171d8e21f42f1947d11513b1e782871b0d921b340dd81bf03823bd429187351df63c0439185051d8d3c5617c817d1e623c5413b80f11e66521a78ac6df0dc20d64a128f091e8a05bc0b48f151e8d3cce14c82f91e663ce636f83591df13cce14c8f31051a306436f82f91e663ce47a184271e9f0d6479f4f438dbe0d647a14f398dbe5c9c1ac8f449e6700ec14686cb0c8609dc30987a10c6e51f435286a71e663d5479c81ef056a093c131926121753cf602a814e9e77108c6588617103220142074f358dc24bda798c2f91e610a6617c82991e631b7cb664cb18846538a557d1c32389) (ReplayFast.packedGroup 6 0x409c5084d8da5263f2a508c2c500f63bccad14909838a110c03582b9012e033c429877b22861d6440089091b1a16f47e2947d2bd23f0c192803f010248ec7df8a11131d363604b82b9088601ac0e295b90ef5242603581c50ef62004980489b85723632353c5b10d4e3f1416195e9060e18241a78fca8d4f16f47ee92371f950e1ea408fc4846b460c1fa4159864e570c87b4153a3765412046d5b11fb501ee0a98fd500f610dc7ec83871fa210cc7e98561224d01ee0a98fd5038a05640468fc5035a56ac0de81bb037e3d5c7df8fc1281e3f3404a82bb064e1dc48db824b049e3f2c03d8fc91fb648dc7ee41c581f255fa0acc5b102b23d5c1c38fd101d203549d0840482b316c41c38fd102a63f540468fc500d206b407481c5080a4f5c1e08fd31f9e0264a1e804102b2496c82a868f1135071604694631f89056611a808d1f8a01a40d68041238a07143ac822d0f06214c04a800b1f8205640e18fbe870f1a9c1c3489b849e3f2cac88fda8d4f054c7ea8435011a3f14ad581bb037e3d5c7e08fcd01f2226a0a9d55302a64bb22f2cfdd0bca3f4a0a9c153070d17961e495b082a7054c7ed80e901aa179403d8235254e3f722f2c08d1f8a0c9c0d6815f011a3f140a98fdb01ce1e2c8dd85e504963f24ab38fca8bcb02347e2832702a63f6c0d680e7121257048d980f71f863f1c7e4828d247d054e0468fc5049e06f40dd81bf1f7e3f047e683270bca054c9129143000a1d7c04145e58bca03dc7e480e901aa01ec11a8fdd0b121a9c23d45e5a2ba02347e2824f035a17947e885b726e2518e15d92ed837e3f322f2c08d1f8a093c0e08fd922ba06b42f28fd301324bb411a81bf1f9a518c3d396792d9b132c7df567985760c9c118801124054bb62f28fd3013245740468fc5049e07047ec80850eb21d743c1946325da3f320e2c235011a3f1403481ad235a02547e081c3038a59e22f2c3c9011a3f1412785ef01d24f5c8a385b12d9a3f3c02080810eb247348fb8fc70836166c31885e4ad9b3824b4ad4a907cd45760468fc5049e03a406a96951fba07047ec8441087a3f447e983c927ae457423b5695818203340468fc5035a11149728fd903960734b3ccf051f9959b69eb8fd2acb31c7435c563181ee55fead58f56a5db06b40e481c52c623efa8e7c2b325d901f607b807c82a706f40dd8fbf239e3f02046c1bd011a054a7a2cf451f991dd62e9823c82a71dd47ee8fbf1eae01ec0a9538da2861d7c04247759f7e039cb2c823b064a3f2c0dd81c1037e503c7ec8fcd131e1e143c691f910021dd40f481f103f23f0c7e3960304ee09e4a378fc88eeb08f49c685b11fa211041fd4153837e3f340e08fd903763f040739659047a08ecabf85b1064a3f748e78445057e1e2c3ba87e3108a03dc0a95659837e06ec0fd81f906d558c6a07815aac0f110c7ee55b990020feaabfc0e7047a4e347e8823b064a16c40d681c11fb211047a58fbf07f645140af5563abb63f3aaa9c08d1ead08d60de943680f7554c11a8fdb01ce06f40dd81bf1f7e3f047e6807b1f963f1444d80f701f23f24ab38fd4846b06f4a1b82351f95554e22292e51fb2072ca1b4235a5ca17bc32380e7046a3f1403d8fbf066e08ec12081fd09965c42972c443088a3f442618fd8846b16d41278235070f06f47df4235857a06b40dd81c1037e3f047ec8fcd012a0c9c11a84870f521eb407b87e10fce054e1c38fc880f706fc7e681c11fb21c8c7e58153286e191c03392e50e7201ec61952e5837e3f3415f81c11fb21c8c22281bb1f8202540d680e7019e1dec3f087e72aa619842d8824129020c949728fc6aaa703a406a80e70d1e44b47e48695254a3f52a71c00f1f8e0ff42d89480a9c356d404b8fc6a99b0a3418152ed8d260bb23bac117012a06b40738774a5730c9411d4f1980e6008c076941105560b3c1628fc71f8a3f240f792b904661eb43f392ed0c2e3c647e954b3857a093c21884550892113c3308fd91faa3f4c07c8f130a8611b2a53c0f920a9528e0858fc89e8f008ca518fcd294e3d1c7e354a385620afca5154a7855a0ae4a51cfc91fba043c226926aa4770b0ca3e824124763f0aa43c10b2521518621983bb081d50b620283c11f9d4ae601185b70b6a3f4495c8fdc90ef3f7434a843901f616c415580eb10ee3efc03381b5286a3f141648fc728ea211432e86610c2e1c8c7e98fd9285a449aa1ac1b500ce0c9c8a591f524061e9c0088236a297002c00695529e9f1a5407d82ab059e0b2c7e28fc71e7e3d047e191f722963d3a43bc40110ed50b6200825f1e663f742d880970556035c26b854d0a3a3efc7e08067035e50b47e48d012e1e3f54309869501f6528aa16c2ab05860b147e28fcd03de0c9c11b87892a1d3cd634a96589e673f7407580d70872110c222843f1faa3f447ec8fd308025c2c2cd87a1286a153423d4f319f7e06dc7ec81af1f82032c2d881ef1fae51847e682c51f920b4c7ee86ff01d6038c06e8ef309c21004a168f311fa6185c79a8fc3227600dc09491411e663f6aa30c2ab01ae06d419382370f52450ca30947fa25e3d5aa16c5b104be3bcc30986792e763cd49628fc2a7d316c4155805300be3d5c7e1943701f259b43ac91cd27d23f1c1648fc5048e56e29f4cfc30b62097c9f48fc505863f24a09c2a104f209445ef54079f7e)))) (q (q (ReplayFast.packedGroup 6 0x3f142f0840482f301a47df81b5018e04440f78327011a1ee43ef826107060b7c8d987a92286540a046d1df02c1022e0348fbf036a0de412f8067022200cc045817b0a0205e47e281ef0bae3f4c8a9861323da4824126808d0571175e08880691f7e06d4045817b018e025c28081791f8a0c9c0f792032a1e102c909430188aa113c7ec85051fa505e604b80c700d23efc0da806702e60c04067914328ea211401881791fba175c2d885d3224e3f6c7e986930c2e19722ebc0691f7e06d41b5c0c7022200c49018325047d05e616885df02f10c0603480310572508418b8d3085733f7421f91271fa5022e0348fbf036a097c04b8067018e00cc3ca879723be033c218808b1f8a0ae420282d11e650ae621880691f7e0094015803100f603b40bc85df1fba10e4a17417984860c94a87408b8f321f8c3dd87950f4e07bc193960304620b7c95a406982f201a47ee82cd02460b4c045406982f201a47e48123058a0b04045c12506d501a6093812500623bcc0348fc501163f442f08163047d022e0348fc52c62022c7ab8031024a049c15c8fcb02463f040928127018e00c419b9237047d0ae677982571fb63f2c19b823f0ba25882045c17901ae4c4a034c17901ae0074034824b1e823d5c0458fd080d358c415c817901d6048c7e0809500660c047ec844500d23d5c2eb8fd125ea58c406b953123c9175eb1885bd2a621ddc7e14069857201a40918fc1012a031c8fa91ef0ef246ec2eb8fd10b7a3ce22ebc2b902463f0404a80c702f203ac3b890550b620d6e020942c86030d6c221830086b758c415c806902463f0404a80c723ea135c79e8fd08603135c7e842b982f203ac06b81231f82031c012802b017e06cc0d88fd91f9a44dcad5945b059e3f747ab8fc91f8a092c26b89e71fa105e60918fc10e5a3f440bc81b325f105e6015802500f605e4076942f05723f74a438fc90d2a10e418080ef1e963f342eb8fc502463f0404a835b0e5a3f440bc803325e91cb615c8fdd060200ac012807b02f203b42eb8fc5018e03bc317d5ab13ce3d5a15cc123024e0494779872d0572256c36e42b9857205e4317868b0d1e01ec09181251e963f343968ced1fa60c04015802501da03bc7e080c702220d041d283a722da3f2417687c10f26544426c8fd88c5f3bcc0918125024e1cb46768fd30b624d0c3178fd099db18c41b4472d857205e47a58fcd024e04940198ef30d1a16c49a18fd10c5e106c7e9462f860200ac012807b02f203b407785d71f8a031c21d95ab0e7e3d5a15cc02b004a01ec0bc80ed01de3d2c7e685d71f8a01a40918fc1012a049c09280c7022200cc779872d0e621b747ec81b305723f4c21e9144860300ac0bc85d71f8a049c09280331de648fc7ed830122823f42180c02b004a05e47a58fcd0bae3f141808fdd1e82516c7e443018056175c7e28179247e3f6c7a58fcd024e049477985c306023f1c317868b0d4a3f24125957e8c5f049409385c3006600c4396862f26810c06091812519d905e61808178a28b033c3cb95108a5311447e943018bae3f140918fc1024e071491d8fd51fba112422584471fa23f642948fd30b7a1414ad58f5701ee3f241808e4e866b093c7e593571fb505e62188f4b1f9a031c8a28fcb066a05e28a2c43101b23d2c7e685d71f8a01a40918fc1012a031c00e80cf0ef247d43cb91bb108a47bc8a28fdd24b6113c2238fd11faa16f493080152a5a3d047e492770c2619743479027060d49de088803302f6140420f526181b20fdca3f525b82463f0404a80c70862175c7e28069019e1e5c8a28fdd23ea47bc06c8111003a3f4ca888fd908aa112c7e88fd50b7a497ca3f51458222116422991451fb148fe03d824d049e3f2493b8f56a4770094015807b01de0714076844d1fa93d2e0918379024a0d922ebcf4b0bad17862ec85e10db948de77984111fba110c2d880951e021d12912c0310479175e018823a818f031c15580310bae08ea8a2d5111fa5175e06385d71fba0afc7a245dd82c2451450245d780560aac01280c7006600740188ef327fa125411e84118bae1772063c02500563f1415d82af1f9a3f24a2d8fc5057a3f742298fd308ae3f441de84591fb200949128fd5056a3f1c1578fc905763f3406680c701860444019801d00564ff41af8fc10a0a54443ca879b10121044ad986131f9e45647e181eb0e8600fc9a48f56a44b0af47ee807b089a4982317c72d0c5e1b723a5c7330da218d21abc51506ad0ae6316841a83fb03240dc8179066a3f320fdcef318323f640fd81fd1df23f5c0fc8035003e10147ee8fc70572025c0e280d9089e3f4c31e861728fe15162b7843900ca397492493452b9639ec728846d0a8a1d2a906c5b5057a093c11987ad10421f9ca5951b78c2e3f1a8c1c439088610fc7ea8fd11fa6028443e515d88720afc8fa512d9f9a06d47df817906620d8a45fc24b117d3b66163920c942328447e283011e823f22508c0410772110c2d883fd10021d8c8f7806b09ce28447e480f704a20acc03f8fc3286e474419b8fcd2b6a05e49348fc6942301ec779887985865772180c3f30c8e56ac7ab810f00f63bcc7e285e710f2091c7e58fc306020ecc14d912503c921e632383f30bce1abc7e285b11f9644b418082c104ee5cec7e388791db2185c7e78e231fa5242648481b91f9a) (q (ReplayFast.packedGroup 6 0x4ac7ec808b1fa201a47df8111017e0714b188fd51f9219cc16382c102c23f747e3878b0b7a054a2edc36b1f8a01a47df80c702220b4c1668fcd1f8e06d4193927c8b9f0dac7e2812b1fb20cd47e080691f7e031c088851d1fa602642e785db1fba0b4c7e681b524c9176e2e783351f8204ac7ec851d1fa614041b58fc501163f440348fbf018e16f4a1a94711f9a185c1658fc68b9f03ac0958fd900d23efc08880bf038a58c47ea8fc90ce60b1c16081611fba3f1c3c288050bb50dae1b585b100d23efc03385cf05863f24b1880c705923f1c04b82cf1f9a06d48fa91ef01160fec7e845db866a3f040458fd10a0214744518fd286d7173c1618fc92c6201a47df82cf1f9a06d41648fc7012e0daa2e7c08b1fa201a47df8111006248942d883fb0ffa450c11d83252a063d121abc45102f3147420c415d804a00ac03d80ef038a03b42258fd4825700c40bc8fc502560b3c95c81791f8a04ac16780691f7e06dc19a8fc1018e04440ae9203012e0e220aec03102b904ae0bc8fc500620d5c09596311f920b0c0aec15d0b6208f2095cfcd0256022c7e8811100d23efc1ab898f0f1a20048ef81791f8a06dc19a8fc10252019c0638031240649a40078fc707fa0b242d893bb048504ae0458fd1022201a47df8357131e1e3440091df02f23f140db8067018e04ac901926929c504ae19a8fc102563bccb188fc9058659a42d8815c86af05e47e2832500d2022c29c83351f8204ac0189579047d05e60348fbf02f20c9c1ab8fcc82f3173c7e4808b1fa2176c7ee85bd02f201a47df81b7018e04440ae914b24050d5e2e78fc901163f442ed8fdd0b7a05e429c807b064a3f2c1d68357074905e60348fbf02220b041628fc71f9a0c9c0bc898e8bb7173c7e480691f7e06dc19a8fc1018e044403d82c72476108490183271f9a0ec4085818303b9108619a8fc1006610822e7c01d0b9e1cb22eac5bd1e824dc22e7d63100d23efc0db808b1fa20cd47e080c70066092c9b885bd0b6e3f747ed85cf0843025c04c8fc71fa6114c318818b0841173e0348fbf018e06dc7e5811123ba480ca1b8325064e3f341d79246866b00ac012806902e600cc00e93fd1a6105760458fd100d23efc0888025005601ec07781c501da3f5422584471fb222447e9408d88923f52045c7711eae05742d8808d00d23efc06380250056022c7e283271f9a0cd405f81b7035e055c7ec8fc108aa0d7ca2d8fc71f9207bc1258233239a1d64042433580d23efc046808b1f8a3f2c1938fcd0ee23d5c19a815d0b620c9403380c700660074012802b00f63bcc3bb85cf1f9221f41d68fd5074a071439086f927fa175412782471fb63f0c2e285cb0dba3f740958fc1012a1de442286630c2645622eac0330056009400e80691f7e02341938fcd018e05742d883350ee23d5c3bb807b0b9e3f249fe887d1faa07147a18fc706be34c22e7c15d0b9e17542ed87888b9f58c419a80691f7e02341938fcd1fba3c8c7ed815d0b9e17143c4c033003a009401580311de659ba3bbc2c505963f247e3963104963d0a045c08d064a00c490c95b504763f247e382cf2c62022c7e64771803a20f219ac01d066a1cb641e8f56866b05740348033003a009401580311de60cd4396943725ca3f742ed85d52cdd0cd6218815d011a0c940348fbf005600c403d877101ae0cd47ed8257049e3f249358fc4866b174c2e58fc51fba0c9c12584391f9a3f2419a8fd48ee301ec11d8fc5049e092c7ed8fc90b96460c7ee472d8e5a0304042472d8222032c03495831f7d19ce0348fbf004a00ac03d867282bb00cc0ae84048ce74a1c0878fcd24d60c9c7e246598d1e1a549698fdc8baf010417d95071fa50e261af8fc682bb023419280691f7e00c407580d904863f141938fcd243a3f2a046c0691f7e031c088808d0862115422784491fb23f4c7ea81b701320714901408d803a0e247ea867307123f54046942f2b0102360468fc92c6200cc20285b1092a451c03480c709be50dc0ae91430ebe45847e285d32cfa3f6a1c4d5ab1eae0e240468fc887130e247ec84c300d2031c0ae878b228650dc8dd875f05be0ae47e24389838a00cc20285b1092a01a47df80c702223bcc0db8437240602548a58fc11f8a04a42f042dfac624714b3e8fcf20723f6a130c26101010ae612588bf04c30014118415d80d23efc08884c3286e05720c2c24f1e2a121a046c0691f7e0444019808d05860b141608fc51f9a3f1c20285b12a0605e63c49504811b0094015807b02f1022e015807b01163f240468fc5030a0936085926a830b022c7e4808d1f8a0b0c0348fbf036a025c03380c7006210c422a844f08ae033c3bc8fd91fa63f743f088450c2e494c39183250cc616c4121408d80d23efc0da809700ce031c193808d0862115422b80cf1fb23f743f09252811b01a47df832703de022c7e481b5012e019c0638111004a00ac03d808d0f721f7c8fa8267071219647ee82c702f3042c076408b80d23efc0da809700ce031c088808b1f8205e47e9824d1f8a0c9c04687df23ea0e0c1c48433087a0e9c3908fd51fb24c240c2911e849b022c7e0812b025201a47df81b500ce00c477985e1049a03ac218845508ae090ca3a8fd91fba0c943f19252849b3bcc0458fc1025204ac2f092a882f3022c7e0812b025200cc779844f02f2) (ReplayFast.packedGroup 6 0xb0ca80808d1fa21a9c355815d1c2e381a0aed5e929024fca0a9d5ab1eae008c0a985b10fbe05747e2824d28fa200c7e1803f011a3f442d98fdd0102114c3ac8fd30fee2812046c2c32b563d5c11f808c82bb054c011807b0b6a16dc7ee8fd102b30b1c8bc4153ab563d5c0a980711f8a093c496815300e601c403785ef2bc20564380834901c601ec77995dc82b33f2c0a9815900e601c42f785e701c601ec9a383ad074a53ec1834159ab563d5c0388fc5049e01cc7e8806f02c201ec7e682bb0bb61cfc21a8fcb1faa0ecc9004153ab563d5c03d8ef302a6093c7e288791f95054e3e08fdd004617bcad58f5700f60d6c0bc8fc50bce0af40a9927301da3f1c0ac82c523ee3f343d491cd0fc21d64042815d1f7e50dc0da832725ca06120bcc35b0f823f7401185ef2b563d5c034807b24d610c42018fd120da22447ea844708963d1c7e98fd902f246a47e187e302ce05820bcd5ab1eae0ef4a0087fd0fc20264161807b1de60c9416f874502c20cfc0bc95a2912356ac7ab802300d23bcc0e287e31f8646a40f8870123863f3c343804110fb20043b18f5486b7008cad58f5700f60d6c7e2824d058651f47e188030fc63f4443e823f1fa9200ead58f5700d236340b047e3ab563d5c01f843126c50d6e3e08fdd004656ac7ab807b057a054c93980ed1f8e05648fb91cd0eb20d6c7e884430e7d0d6ead58f5706b602020a9c2bd004656ac7ab807b01d610c40a9873f1fa221f422a844f1faa3f647e986911e2648340d981b903de3f041c48fcc82a756ac7ab806900f605840a987ff23764bc40b347dfab563d5c12782551f8a51f47e147c180f60b1c77995dd1f951e661e083c91f9e32c47e9474f9e123f6211ac27905d1003e00782348d0f10d496042619fa23f1413087991f850986157806b038a10c479f8fdd08a611647e98fd901320ef43a7806900f606dc7df95ab1eae28143ff880123761d8c34382608f330b5cad5911b1ead07a67ee84591fb207a403581c5086207c40fc8fc31f8e09e4ac6878b85be4c0a3c4cfc90d2e58c422b844f1fba3f4c11e81f103f23f0c7e3825328550b7e0db81b9280d08fe0af8fd9086e0714779947d1f8600fc11f84571fba07ec7ed82550d2202043b1882108da15bc7eb84bf2cd23f2a0fdc1fb0ee908fe085807b2a01057e03d845502be0b0c085950082bf130c22a8ef31f92135c60c8fbf286e0b7c3ac8783047e08f419282cf02be06d47e6424d80f609323bbc03f01de020412894a28ee3139c0349437236a3f2a396c24b055e58c4034807b0eba1e9c04282b9286e1a1e19281668ce70f04b188f5308da3f6c34a95b11fb9198e7ed85cb1fb918be7e780410496196417d966c8bb73efc0da8f0486fb110c159963106fa3f1c04b85cf1f8a3d044f345cfa3a2578c7e683371f7e50dc0da8a1886fb0accb18837d29023d047e24421a2463f3a1c3c03f056658c44f380811f8a1d6403887b500f60acca0189e71f8e28a47e2437d93ce0e1a19dc1670982133468942cb85963f247ed8fcb089a01ecad5810d1eae0cec1258fc506d70b442e69500867717247eb810d2c621a8c226837d06763f1c3ac87b508423f14168836a8b930434351844d25490ceead58f57021a1a8c22680691de6139c0428081286e00e402091e31f9e0cec19892f3295211ea210c069239a47dc8d985b1064a478c7df83271f9a0b4c3438613230d0df6ad58f57021a1a8c226807b013e0b3487c929100e63f44aba9437010a49ec5028fd32bae18c42d88e232ac50dae03d80710b9a28a4a3986871f8e3f0c3099402866b0f04ad842cb9fb61a8c226961282f33f341d3924082c3008cb188fc9038a3f5403d807502b221f40778161264648042714161ac623e6c7e441599eae58c47e482c705860b047ee8fc51f8e16d412791f70f5a20040ac946b1fa105667ab96311f920b0c7e2824f058e3f742da82c11f8e47dc3d487e1058a3f340ac815d80d201ec0b384d7064a494c7ec4159ac623f240e28fd500f63efc7e583b302b24804a1b4159ac623f241618fc5058a3f3412782c71fba16d405f815882a701ec07781c51faa008cb188fc91db23f7443e80ed1fa2111ca0083bd1fa504ae03d807114523f1c3b087c50eb2200c032802301da49ac16882cf1f923f747e6963104ae1a4c21f936f239e0df452940c7821e3b62016c069005a006c01780a100463f4c7ed843b1fa2172ca92408b865e3f2a034c03301163f4419a8fc100d210c4220843b02f23f62034c2cb02a605847ee842102563f640ae836b1f8a022c7e880691f7e019c0638025005656ac8788f571f924b642e487ff100246ec3b182b902ae02122e4c08b1fa205847ee812b1fb2116419a8fc1006628140bcc1791fa50b2e0b08fdd06d63f140958fd9004a00acad590f11eae092c7e441618596054c0958fd9004a05847e480691f7e0dac7e2815d018e022c7e885bd286a3f3401595ab28ae0ec40858f5708a2381c183946b048e3f4c34787ff1f86211414691b70cb90b2e0a9812b1fb2022c7e8836b1f8a0574063862e82c3022c7e8836b1f8a04ac7ec8153004a00acad592851eae3cdc7ea415386d63f140458fd100d23efc06385cf02a6176c7ee85bd286a3f3416282cb1f923f1c7a08f4f23ee3f543d6880128da17247e991191f9d054e075836b1f8a))) (q (ReplayFast.packedGroup 6 0x8e40c28fd3038a3f3c02083b902c24d920e2c4770f42388a0c2cfdd1f8e025c2038617077a18f40b08c2c82f309e45f641618b62110cb1895ab1eae0194034807b1de609447e18fcb28123f3c50883fd1fae47bc19d91f5036a3efa045c07100ee58c4ad58f5700ca01ec0458fd523c23f4c04c81791fa2058421d83bd04ae09441658fc31f963f74a3991d12bf60cdc15985b11f9a3efc0da91f082f3022c7ea807100f61124076802f00463f6c2e9932c82c3022c7ea807100f605847ec844b123a03b20b0c43b0132022c7ea807100ee58c4ad58f5702c20b2c7ee82b30f161d1482a85b1007e51cc7e14161887601dcad58f5700f6008c076844d1fba16cc159913902a7078c7e5408b80e201dc16b95ab1eae01ec0458fdb0046095c07681530f123f446688fdd03d2116422982431fb23f4c19282df23361774502800310f9054ead58f571fb601dc34b825708b60b5c0a98fd10bbe1adc61741538b6210c4ad58f5700ee1a5c12b963100f633447ee84530cee3f4c92f87ff23de1f1440d8f530ada07941d395f305de3f1c13b873c811701dcad58f5700f63bcc0458fd1086a054c2d885cd0ba2171c7ee82b30d2a05840bc82511f863f2c7a691d12bf60cdc330865d1f9a0cbc7df86130e461b740da8fd9114e3f4c228851924b105e6b1895ab1eae3d5401c8007007e0fdc7e187ff03e21f1410d827705d105863ac87f71e91054e0458fd100ee0b5cad58f5700f651cc7e1803f04a23d543b087c522aa08f40f49500811b0ab411a408b8ba607ec2e9807b08ae540203bd5ab1eae3f240a98fdb00ee022c7ea808d1f8a0b0c2e9823e811b022c7ea8fc900ee01cc03d8179011a10e42198fdd1fa60b1c05080ec811b05e47e58fc900ee01cc0a98fdb00f602347ee82c7030a03b41d695ce811b3f2404681611f8e0ad40458fd5038a56ac7ab806503fa025c8fa87a72a0a0c940bc807700e601a403d824f1fa6028407682c5051b3f341939318849f05847e382b501163f540e295ab1eae01940fe80970ef21eec0f782218c2e099a0fec17902c23f1c0f782b51f963f2403b8073011a054c7ed807b019644b416283ad01da061418382ff01423f7434782771fa6185c3de417982c23f1c0f782b52b563d5c7e5808b1faa07147e48077011a0194075843108aa113c22b8fd91fa63f740bc81e383fa06dc7df41798c2e025c3bd87790fce1eec32e889b0d1e09dc1814161ab563d5c0b08fcb048e3f0c7e483b302f105860458fd5038a3f2403b8073011a01ec7e581e324e605842188455089e115c7e18fd91fa63f740f580992a5e0af48dd828d0441078e7e5808b1faa07147e4807700e602340a98fdb2b563d5c032807b1f8e025c15a91f70f4e46ec12781e301da10c422a87791fb20a360fe950d1f7d078e7e380a1125e078c7e9424f9f8e025c0e295ab1eae019416382c51fba3f3421c912d22b9078e2e285cb0c7a3f7430b893082c3022c7ea8fc900ee01ccad58f5700f649cc0f195bb089e1a3c7e78fd300820bea045cfc902a63f6ca29807782a63f6c045956501163f4404681531fb656ac7ab807b1faa071421a80771fa6497c8f7881b049e3f1c04f927324d63f140b0828d0d1e1a942348fdd287a0af41ad95bb048e3f0a0b0c06f1f7e56ac7ab833f114e0aec0b0433f836a0582127cfd1011a56ac7ab8fd500ee3f4c92f87ff237610d419f83491f8a0ad4a82824f114e0c947808fbe86930cfc12f808b00f601c416193f3298d0cfe12f80771fa63f447ea808b02a63f6c03d833f1f8a565c1b5926b0c7a27dc7ee433f84be0234ad58f5724be1fe48fc843502a63f6c0f782b5114e06147e58fdd225a226c162923c80ef3f447ea84352b563d5c0e2808b011a019403d80a124d63f1403b8f9b051a3f1c15a83071f960b147e6912d112649a2146c07b2a7649ca127c4352b563d5c0e2806504be0ad47e583ad1f9a44b419392690f4e54120f1c2c1299901de045807b014249ac7e28fd51fa2054c7ed95ab1eae1a947ee82bd06b6091c7e1807705f24b248b6407782a63f6c3528fdd1faa1aac779871f2b563d5c15e835b048e3f0c0bc8fc712123f647e58435038a023403d86451f9e0ee49ad8077286e15e40f24179858223ea045cfd1011a054c7ed95ab1eae3bcc0758431049e1c7419f8f9b030a49141838fdd1faa1a3c0bc8fc52b2e385c1a485d103c63f4c2288fd912123f1c1e7808b0db9078ead58f57038a01ec92f91ef103611b4658856d1f9e0f9c29a81e282f309dc21895ab1eae0af41ad82471f860a347e3890903de05e21add5ab1eae07144f34349ab6a46a4153433f9f36381a127c15301d63f6c78186ab204105e63de8fd90c2e14a20b0c3b11f9902360468fc502a63f6c0b081851fba16f47e8817902c201ec779824f0582568a127c1c502a63f6c0b081851fba02347e285bd1fa216c49eb8fd3087e026415e95ab1eae3f1c0f78617049a3f3c1e091211a7a03ac7038fd92b4a09dc31c889b0a8a1eec7eb950d2d99093621f83bb25ce3cea0c2c6a5182905860468fc50b62054c7ed81610d4a1abc17a8fdd1faa0af42de8fd1038a01ec8c183a72b563d5c032815d27ae11547e98fd90132409c7e6872303720e140674179a8a63f520b0c1530b62182c7ed415d80e603b40178404811b16c40a98fdb00f6) (q (ReplayFast.packedGroup 6 0x1dc0458fc5055e58c4ad58f5700ca00b40018fd1089e3f4c04c877b108e092c22a8fd928ce1efc0468fd508ae3f7434a82ed074e1c8c2a5856d2a3d06160468fd5005a000c7e8807701163f1415795ab1eae092cb188065012e07bc7a1947523ea16c43dd875d02f23f3c1e093d72a463f4c1108fdc82f301047aa408d805a000c7e8807300ee022c7e282af2b563d5c125963100ca01ec224808d0596008c07682cd1f8e025c0bc91f51e861d742d89361084105e604680031fa201cc224807b0596008c07682d302f102360018fd1089202347ed8ef308ee4b7c3549124811b02347e980991fba000c7e88449005a01dc0458fc5055e56ac7ab824b2c62019403d86930b6a3c647e6817923b24dbc243837b0f7e473a0bccfcd02c306d40dc874e811b000c7e893d70b62022c0018fd100ee3f740468fcd005a3f1415795ab1eae092cb1894351f7e135c7ec81b902c2075c7ed4161811a3f340018fd1005a01dcb18808b1f8a0abca1a8fbf09a60f242248ef32282055e034807b02ce0cc47e5408d80063f4422480732b563d5c03b808b1f8a092c03d94111f8e4f5c2d881c523ee3f3c8e680410eb222fa016c0031fa202347ea802d02f23f7421f966c811b05847ec807701163f1415796312b563d5c125808d02ae176c7e680031fa201cc21c84331fba3f4c050913682f301ec0018fd100e600b47ee843f1fa64784218807701163f1415796312b563d5c125808d02ae176c7e694111e6500b60b08fd900ee022c7e282af2c6256ac7ab824b011a055c2ed8fcd00063f44039802d226d058603b808b1f8a0abcb1895ab1eae092c04681570bb63f340018fd100e601ec21b8445087a3f547ee8fd305a647820abc43100063f44039807b25ca3f740ab8fd9086e10f47ea8fd323c24f5c33792a482af000c2618fd0811b000c7e880732b563d5c03b808b1f8a092c034807b1de6059c19284d309ae3f6421b8445087a3f547ee8fd3059600b41e491e1059a3f1c8d991cd0eb222fc9b080391f9e0c5494a912280070234065800282570c94034807b02ae4c62046c08d1faa56ac7ab80772c62022c7e282af04961cfc070c5bd0255000e001806f02c210ec0708fd282c302347ea807701163f1415795ab1eae092cb1893710baa04ae2db82cb1fb903860468fd500f647840468fd500ee022c7e282af2b563d5c125963113ce3f7416582cd0b6e3f1c8fb87ad239a20043ac83f9000e22fa001c08d1faa01dc0458fc5055e56ac7ab824b2c623efc7e5812b0b6205847ee82cb00461cfc2208fd90b02000c7e680e1226d000e125832721ee1ea48e691430eb2540c00188be82c301dc0458fc5055e58c40b0412b80ee022c7e282af2c6204ac7ee816188861752095c08d1faa01dc0458fc52b563d5c165844d0b6e27c445594171fb102361f9807701163f1415795ab1eae092cb18807b1e6e098421a8fdd0e7e16c42db8fdb011a3f1c04f82cd01da01bc7df8161116a04aa0b0c1b502f23f32046c08b1f8a56ac7ab807704960abc21a96310e7e16dc7ed85b11e6e3f741f9826103de02347e682d302c205e47df9325013a3f040d98fd90e62131c346872d0c261ee4133417980d201ec77981af036e3f047ec92d30d3e1c7c0cf8513031905860458fc5012e10d4ad58f5700ee0abc12596310257019496c408d81163f140f78097086a56ac7ab8077055e092cb18806525b210d4ad58f5700ee022c7e282af0496023411887ad239a1d6445f8007265d02360da8fbf00ee022c7e282af064a3c02045c0772c6256ac7ab806501160aac16882c9059e3f747e38fcd012e02347ea84390d2a05847e8812b1f8607c47a681790b62198432e87230c2e3f647e99409076e47cc7e74179ab563d5c03b963101160aac1688fdd05923f1c0468fd502c23f440958fc319a23f6c21c80971f96173c387860c82c302347ea808b05923f1c1688fdd01d601dcb1881612072174c7e793d7049a3f4a0b0c08b05a23f7403b808d1faa1a5416b95ab1eae3f6c35b8257185d04ae01f825104f207b4a058080811b022c1648fc705a23f7403b96312b563d5c0b08fdb04ae1a4c0958fc323fe023430986170f863f4c3ae8e2326c23f3a095c07701160b447ee81611fb61a4cad58f5704ae0b2415580eb00e258c40348ef303e204aca0a8fcf26c230bc0bc87610f8a473c17483a704ee469c014834305ee4c220bccc2f0f424f5c61585b31fa104ae0f880772b563d5c12b808b05923f1c1688fdd055603ac06e807100d23f4c30b812b26c23f3c02f8037078e18f4616416181160b247e382d11fba01dc77981611fa2174c99693d7079a3f4c31e861702f2578c7f595e51f9505e67e382d72b563d5c7e182a104a205e20b0c08b05923f1c04b82cf1f9a0b447ee82ab00ee58c4ad58f5700ca110c0b081851fa6388c1e191190c260fac78b805f0ef23f0c3dd9402830b022c1648fc705a23f7430b816101d601dcad58f5703c606141c38fc283c756ac7ab82511f8606160f8940882c356ac7ab816101160b247e3807705ae0614af194131f850616ad58f571f9e01040b0808b05a23f7422182c91f8e025c1678fcd055603ac03b818504a23f0c7e5958106f90616b1895ab1eae470482a416181160b447ee844305923f1c04b82cf1f9a0aac07580772c6256ac7ab85b10b8e) (ReplayFast.packedGroup 6 0x3f1407084371fb2002c7e880cb002a3efc00180ef2b563d5c7e4824b0f56130ca1b4011800650bc006c00b1fa256ac7ab843708723f647ee85df02bd002e0018435285d00160f8800301ae56ac7ab823d000a3f2412b8fdb2a421734b038fd0800b000c06b807b021e460c7ea8fdd086a177c7e84001800a3f140008fcb06664afa002d5ab1eae00147e181eb000603bc000800b001a1d648e6823100221ed40458fc9260e3f1c11980151f7e3c7c1af822f035e3f02008c0051f8607ac005800d0eb247341188001000603bcad58f5700ca04ac78f8852801b00147e195ab1eae00fc0058156800b002c00180d32b563d5c034800d285e00443ac81791f9e00143d691bb100200b404b80991f8e5e6c7e9402dab563d5c00180151f7e50bca1b80ef2a1a3f642618fd125ae3d52002c00b00060054ad58f57001a50bc0088759000a205c0858fc900023f2c1d7943701de08cc11885b1064a04ac923802d1fb63f4479186970f32548c7ee4005ab563d5c0028f5480230004ad58f57002a3efc006800b000603bc03291cd1e3e214c09581af2366196a006c001001a0ebc7e5400d81163f240058001002a3efc00195ab1eae3c7c00681af036e3f047ec942f00221d648e680771fa23cdc7ee9289064a46cc1c44077800600547df942f036e3f640d78fc10016000406980d12b563d5c0348ef3099e01dc7e785d70d2e1a54331865880ef017c1e0803709aa44ea008c00301de56ac0428f56801b022c7e480151f7e56ac6748f568017000cad58f570496528a000c00329460004ad58f5700160944125808d1f8607c47e2400b800603bcad58f5700ca00547df8fcd036a002c8fa87a723be00347e2832702a60044a81400d800256ac7ab800d007e3f0c0f8800301ae08ea006c001002a3efc7e681b52b563d5c032800301de002c429875901ae57ec0b08fc2801700047e680151f7e000c06b80d300d2025c04c800d1f8e3f4c0058fc303e650547e7808d00ee1d648e681532bf63f120a9c3270461023600180d72b563d5c125823b1f8901de00195ab1eae05e4a17400b800200547df8fcd2b563d5c128800b1f8a0c9c48a400ba9c200067e680771f8a02340a98fcf00d2025c7e381f901323f4c00180d3282a3f0c0058001064a00547df808b1f9205843ac87832a050586ad58f5704a2055e00180ef0101054e00194a3011a02547e080991fa6025c7e38003285e000c07780d92b563d5c77981570fee3f2c197833902c21d843b187c51042054c7ed82570d2e3d4c17682e90ada0e9c13b81e10c3e16e43198d890db9054e0fc800301ae52043ba815282c3000c06b95ab1eae05e49b082511fb652047e1952102a5055ead58f5700060364779875926c23f6ca408fcb0b8e1c0419786dd0a3e3622046c0151f7e06d400180ef01ae56ac7ab806510a647d43ac91ef01c2022c0468fc91f9e05e49b082511fb63f0ca90947302a73f442d8868681c350bc001408d802a3efc0da95ab1eae000c07780d301a201a4779808b1f923f2c1978339011a3f0c01f825120a902360f891c28117042c0014077802a088c83840158006042c00a8fd109ae3f642658fd72b563d5c7e480771f8a000c077872d1036022c7ea84370ade119c23686731ea650f434a85e51fb5022e0868002802b3f2403b8fc5055e56ac7ab824b01161d643fb91cd011a0384119801507f1023604587590fee3f2403b8fc5055e56ac7ab824b239a01a47ea843507ea0054118832523c5022e034807b02ce56ac7ab8fc900ee3f14125800301de034c06880691de60c94381808b1fb213443bb80811f8601040ab913b23863f3a045c2af2b563d5c1258003088250bc7aa82b9000e4cbc3d6402d800603bcad58f5700ca4dc4070802d1fa901de0348d8c805b4b640008f548007000c7e8802d02f601dc22a81531fb101de0018fd100e656ac7ab807701163f14125963100f605847e694111f8e06142d891f7239a1d6404684cb1fae1dc4042408dab563d5c03b808b1f8a092c0468fd500f6000c7e8807302c23f34a088fc7030a16c48fb91cd0eb205e47e7817b1f7e06bc0db8fc11fb2027426784c301da4fa4798418582c23f340bd808d1faa000c7e895ab1eae01dc0458fc5030a3efc0db8fd9224218ba0c2c08d1faa00b40018fd101163f1403b96312b563d5c26584d71fae3f642b793d70e5a3f4c40d84670ce650f20b0c17b000605847e8417b811a3f5401680031fa201cc03b808b1f8a0abcad58f57049658c4034807b030a3f1c0bd8fcf008205e482a8759013200348e68fd30462113c1929411051905ee0c28fc7013e02347ea802d00063f44039807701163f1415795ab1eae58c4032807b078205ec8fa80991fa6113ca0880ed1f9a0b3443b80031fa202647e9844f224105ee0c28fc7013e02347ea80031fa201cc03b807b02f61014a0880ed1f9a0b3443b417b8f4e56ac7ab806500ee58c4016808b1f8a0abc0018fd1089e3f4c04c87730f26092c22a8fd928ce1efc0468fd508ae3f7434a82ed074e03ac0c28fc700f607147e681d70e420e94192835f04623f04008830102f5075e03b808b1f8a0abcb1895ab1eae019401680031fa2113c7e980990ef61f9c423824b011a3f5422b8fdd0d2a46bc13b84551fb203ac0c28fc71de6517c32f8fd70c2612fc26496f2838b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35d24f3c2e31631272e0a587ab029126560198021029d04b60b1812c931f304c3008de6930734f47d1492f837a24ba4b1c05f24cd250e04a8505087a55c20abc15715e604f455b4931884a24c249bc48927c524c621991da925f42dc0ee492d925a5dd409b81351ae524b657e8a8b027a2b02484c307054123eeb508d5091bb193411148bfa20e517245ace291c5a13ac56948ab86ea2dda453d5e709750ade15d82b72139228e6bb8cba91370db46a64893ab9e45ba2ebc10d0bad16e637585b883e30c5c0f840db8dc2036a448c1c12645222e081899490fb18fca44478b80621e2a3c4c7890fb521e6125946490ef10ec7dc48478846518230fc5310c3d061637f818490131814525421f83b2087a401c59b21451ffe078960c8feb0be4aac47e3807642ea2f4c6ff0bd11f8622989828fbf05ac53647c98c7e23723e1c07114511de601787788f83190c6ce47bf8a5a4e7211fc19b047d1ef637d97968f6b18fc87e47ad812658123d5c4892d211ea6081936a8f4f114476e479b8922312a3ccc3c92ced1e2e00e89368f13412c64c477f81ee4d9a3bcc01b21011dde2b2975e87970f041e584ba8eeb112428f4771843208740f994aa8ea703fc9b5474f81fe55ba3a2c44f27ae12fc2f09141124d1cfe02d918e8e6305240a5805d256d1cb60d796408e5709f4b2346a780b20f0c1f546a1859a18c49c2469383721c8ca52468b8a6213f42c54689828e0514461468787b613a4b78467f89de59142b946738a7257da336c535039713e40e5919e8a1714bc28546638c864cda330c66d2bd9197e2269204879f190c17c83cf1b39196e9e381e30c8e116caa546598a361382317c64d273e5a1a30fc4fd096d1796b5283648bc750ec38445df88b21a222eec1370ea5176e2c797388baf113400545d58916436496245d1a16e11dc2c544879a9e352c6958d19090e2fe210ac2151dca195c77442158c96193477140f39dce3bbc3248eec808b09140f5828701e6011410a45cf8dfe13822dec34b02cd16e62cb86570b7d1676625841501da06062b0818084630b8411845798dbe1bd483b86dc8ab318ec31a82cd0d15152e55286988a8b5d5435c451f8b124812289c10b03c912a6270811b11dd12965ef8c750a263234186812f1286251c28f87cf0f921ec443387d5094a1a3c25485ef0c0a32f465f820f0b1e08b4377945104b25ce42e0832d06520ac407b8647088606d41bc91d722f6307c66344a99116129428f87d1105604bc2738545196a32f40c9863f266e32dc1ed84a88a8b31d41ba8b368a5309041678362894b14a4661851f0fa220ac3e7885b18ea04bc65e820f130258043608cbf0de61c4427384a509f232da294c51f0f9e216c63a85ef197a083c2d783d506ea2cdc65a83db2c8632da28fcc750a263234186812f0646083c65e42fb80ba12cc17d4513af3e327c042c34f06260e2c04244d58b1e07121e3c203241d072e24493b5096a01741f58033078e0f0426d84e10396059cace94f4890f0decab9444b87220cce1998e248843157c712440d91062194b9c43fd88c232d21fcc43508d10fde02383e30fea02a21f6c58d0d7652c431b43cf843208743219238879b43d497543b7aec238fa1c4c3db1c710e1e2fe8e80870b5304722437d910a1caa1b5c72b22ca53521adcac906de2a7a1a4c6a10e3d0d1e0b085a522d6542219fc3970ad219c219dc6f90ab20ce633f873286670ed4878873486633ed42128fb286033f8482f42fbad8a0fb2177cd4905db350416fc3db1a850b4661495c718450b2e4e582cb026e04f455e42cb95ee04d46b642c981fe02e215ed72523f653b215cc64b2f690ad633395ec851b1be439b40c18ff21d6c1fa80c100fd09e6223841884cf04543bf4261887a509a127cf55086a490a126c05b00ae06aa090c1212dad090e08e818c847f047411dc1bb031908e61ba8d52846b199c9a542338bfa442a118c5ff0c9a5714af5422f8c8209bc153422388c21a62110c8570f9653bc2d5421b843642fc84d82471f79086e4b18f9d04aa41e20fecd7917fe31ecaf58d7a83f70e44ba041f98cce1cd20f8d51927e60e2c0919481069907be31f90fd0f42449ca9941e98cca1cba0f1c64305f21ae20ebc66b25f507161ed85a8830b167420085e282f70e5499041798e7a5d3a0b0c033004205220afc15f026e04ec5ae415f976e04d46b8415782ae2eb409a8d6682af04dc09d8b5282a72c14bbd412b81421144a2a4005800a3fcc7f682791fe1038682d80e11ffe05bc7be40e182da05ac7b3408d95ce2ba42748aee81170be41da40858dbe1bdc4d491932eca0d1c1da95971a1d01ee321847680ef17c42c794b880d31e040a1403fab6a249a016c6412e760a8c32394d4802b1904137863a80231b643688344801b10dc0dc885280170b4ca2c4007886e03d4212850502ee1e6c3cb88090ed6103400380a8800b0014860828121050016143827d20f5000e341868b08a618ea000c0010006042c7e482b11f9a0ab47e382b31fba0abc7e280cd000a443c3ac40058006042c7e4800105623f341578fc5207a4b0a000c015000603bcad58f570002002c7e88011000a50bc21b8439001a3f647ee8fc50986176c7e58f1d1f9900160458fc92b563d5c1258fc501163f2400095ab1eae001477f40118006042c00083250022) (q (ReplayFast.packedGroup 6 0x1b64dc80e1069e54f2013c0e12a7226e4038806d01ca009c389891b07662412013c02701c254e4012801912e2246c4f4820f2aae05344ee88cb0276402a013c0e1004e14e4387943093cb5254b6d49d98be252f24cec3b907c524e63a888f3a8721a62070c91b140203844f289b912e20dd40ec88f281c3232c49c8ed900de01b401280190ada13fc1aa814d01c124e649c8cb1133a4cdc76e499d919627942778ed9133a1ba44dc953f0c82190c4f989d9168a27a430889f92f1211841018f96996314c43708ed900e201b41aa9539196241941244ed98e063b6276ed61112e13b664dc807100de0c4c1c5834c9c4708b42fc95989c2f4f6408c4e1380e201b47098e171ec609147b24e17848e09448084e1380e201b48038f6104964022703d0111eca091c8044d9d83b226e26c6c0712a8e40726bcc52b27b134c629693c09a5b415c8124d139ef209147bb4d0f82de05b47fe4d03886a0fd2676c501083133a642d81c499a312cc6494cb180e201b46964c998bfa1ba42f14c7b8b1e45a2625c5310b15307e2aa9430983309447cc4c1580ba5cc25f6c641275a4eca4e3c9c72ec631fa5abc48b2209112e1c895cf08952d4e6188e730bea39aa5a2c5ef03c6082225ec53509792c6630d8698867f0cfc1cb934a95070e7c0fc4a1998fa279e2748c789267109443d47478e8e2d12497c09d2c5d23ae38d858a91cf2e441ba8d488413239c10495c91cd1239e73e95c90bfe30c2445c44f20ed203e6f687d986da353a007c00f14311f5e04980991fd1146628c84511b11185e30b88468d0b1c0c2708fa30db61a1239bc433084a119c90f80aa8d0b3fac68143e5894201241f2466b8932125c01b43019fc20c047f1842920c5192621c869508d90c1608583b10609144629584910dea153449784de878f165c3248a8285e71cdc2eb858a815b23ac5e988e704de02b417986d90da2166c9d989fb0a2258e49888667078e1cccb32958f24e24d64acd42f3815a2f4c137938b0f9219d440740ad97a62d2c137967b0d0a2d241bd86ed05e64e2c3238727115e1f5c05689fb061619ac0f48b59183e2c62335cbd304de0bcc9c5866b0c8258e400187d916ad02b65a58bd305e64e2c335967b0d0a2d24376837b0c8e1c9c45787d71106005413788eb11ce0e94076836306ce0c2c367831b0632063420b97810a2e2c640568b3b183e0d24b578b570fb258e2335c6790cd6203e288963885e71a145e9826f0c821b642cd836313f614441d2963905a60bcc31c8b3b11161ad2342cbd304de190447588e706265bf41b1839b0d0a566c117810101da220c2d0859b0a2258e40eb880f0c71220e00a845327151a165e9826f06260d8c1bc967b0d0a4e2c5f686472d3a1b9439388af1132220cb1c949b1631220e5e981e916b228a458c468597a609bcb7e864111d6239c2d1859b0a2258e434286390cd249c459d887f80ae0872342c59b17a609bc189836307364eccb7e86410c5a0f1c96a851729690f1e5ac969d0a2258e45e9826f0c8223ac473863927162d5c36c86d10b420d8c4fd868516922de41cd83c7101f09bc320959b24e21054bbb801d101d1a162f983252576080cacd927105e6114499383a48a232d645e9826f0c8223ac473868f18321a1436c93b306c627ec5ab85112d3a21fc323864d0c7259ec1d092bb0406566c117810101da1054bbb801d031921feb4e8bd30dce178c95d886585ae24ca288cb4b17a609bc3478b5918321a1436c836306f21684365858d16320b8c288869b110621fc43291072e7251745a48b792cf514465e9826f0c82191c32686392cf6599428a871f0a221062342cb4b17a600549c584530c8e2d6413786412c7223ac4738b570d0a1a6c440888310ae2264b0082032b3608bc709912902022de40768b49074627ec40983672d3a06245a9468597a6005447382d71676566c02b8203241e5a7460a8685082e4ff23eccb4b17a61cbc33a967b0c8e1f641898b492d9222c43a889e70bfe2c624f3cb4b13ce1a6a3eccbd30e5e19d4b3d86470b3609bc1b18c1506f208ccb4e468597a6305436a830b0db60dc41b68bed16924e2c323801504de2d4c1b3837925120b4c34296b90f922d64b1c86ef18322c6411682e306521a6c3a887d8983317c45ab4a11a716284400a46858d0a449c2724b5386e20db45a9831b0daa1b6c203817306ba563cb5296192cf65b24456883509be4e9c27d8b54982b2fb436f938b002a09bc32093b306c627ec169871f074a145c37891050db92fb636f801504de37fc37b83132dfa5a2c88293b291575c841b688aa901f203c0748418979f11c435a4bad8966052a5bbc16d271a056a2bec57d08e52cee137929e966b28e49b492ac8f3b027c3ce4b27812a494230dc4230c352c161c8836295fb2bf459685f3164d2bf62fa8601179d260e4c1913495ef08341078c8887df014c1f74af38922137a577d0e521b642ca544c15f151204f455f4ae788723cd2560c59b1df1085604b82ad23e903ce10a80f290ef21dc93a8a04957b0f6c59a81c48e531bac29e8728956f2acc6a384eb1a85072e37a81ca954b13ac53c469d88c21a72545c7891a95294e18a80370b4653d2525c01b2c9128a637385fb0e1124c607a89309423114c20c42c39ed205b4800423d847a520416182a093ef262c59d8bbb026a) (ReplayFast.packedGroup 6 0x4e3c29c855f063a20a4735428b8aee0f9c09e839109fe384c37d938f2d86112c29c88290c2208241aa90ef2a320a2c0b98ca90e1920a67348e591c5e393423084812752458c20486e71cce238473245778a1204f2288c5110a2b0dd41bb8c748a232d341b98b368a17146c0c6831b1c4d0c760a5831d07ce04dc81a837505dd0c765cc8b9713ba2e2213fd6d315b5038e2a880e2827b307c13f85111bca04f42758ac8827b26f413f85111bce04f4695891b18261b7c2858ddf07b6378c18e92231bd620a42bb851510b617bc8308c9e937b04f4288827f1bce37bc6508ddf1bca26f469b85ef0be637a43c4863f0c86177e08c8bd28a23144409e8ef92d86177c7c34cab9dca2b4a2efc36d2f3e1e7428ac66704de177c28a450ba9ba18fc285479d9e123502288c27f1956144200cc0190f3924be00c892e8d0b0064342444b8032112a179c01905e5294e00c8a528e7f006439f4f47803243ca344c0190d11167600c859c8baf00642eb433380320cca2a2c0190a890f3600c83cc82570064095412180320482461c0191185257e00c895e83af00640eb433f80320cfa7a2c01923c13d0e00c9414818f0064063400b8032002a7a0c0192b793cfe00c97c29a53006469449238032248a79ec0192cdd3cee00c968e85e30064178439780320e5a79cc01922113cde00c95349e6b006492a4671803219c2799c01921e13cc600c902e9e4700647fb479b80321e6a6f9c0191be53afe00c8ebe97bb00645ee431580320c5278fc0192ef13c7600c93fc9e330064b0d4b4380322d0a78bc01929cd3c5600c92729e270064a2b4f058032516a777c01926d935f600c939299d300649424a8b803244da4bdc019250d223600c92968ba300648b640ed803203b201bc019006d123600c848c8a2335f409e827f1f0e3b741b6979f12ea35043218d370bde17cc545435397320dd46a8427f827a09fc1a98de709f649242e885110cce3bbc6ef4353827a09fc1a98ef890c7218cb9c43538de21b7c55583530bd6139ca7e839f28650d4e36f95a1230909fe09e83531bce3c044de8d2b04fe378c2408ddf1bde2b2444684ed1b4637a4414858f0be633a22f5c5332b424f640c94353827a3e1c446835315c62b4cb8b8adc86a73e1c1a98d7c84ff00642a885eb04fd0d4e276836d1a9617cc3738d9d1a8104f660f813d1e0204f44bd8de506a60f9c2398ddf1a5624f46f684611bce0f6c60985ff21da182c36996c31ddf37ac18e8de292f704f41a98d2b0ba2246e1ba8b748c3315444bd413d8c323be209bc13d026e2aca46dc0190de2155427d891a8c331f64bcf83530c323e1cb618eef1e0a236c1b68f099a8a0c746a648db8da6236a782c5f11e0a0db455b4f0590963b761b68d469db30f6c76c846121ce3b742ff884b09d63b9656f831d15ad3b7693f8c2c9db3397418e8e4a8c3318641a94cb187b62b4a30cc36d1f0e3504bcf95b71a9a0c746a28551120e59944bd45d18aaa5c5430c435386a63c0477c835386a614cc77183530a66174476c8cab06a614cc2e88cb11db10d4e1a983e708e6174476c8edd1dc93b8e1f384731dc93b766558cb19dba3b8a457c713271517467358e691bce32c472c8f051c5d0d4e92486470aaa5c54b6183e72f4e17442738f091bde38dc4578e5524460d4c1b788290e3e331443786411cf210241874f099e1237b44ee8dde8ba349242aa9335089a1742784cedd070a394c8cc8dc29dbb0db476e4ee39c6a3b8c72f4e1388e60f9c73e8e37115e384c7304f0588c25dc46144f039df23c065ba8eff86ea34aa77cc36d1de70dc45a64eef86da3502776cd4b06ea2e4a774c3db171118962af86248fe71fcc34c4625892258641cc94eb0a2a1bc42978c17281a4b540b386252e161392773d4d104453b9671b8e7d115e39842308611041243b2771c2091a6d3b766a089dd8bfa277276ccddf1bde32844f98d371bc9071636081c490970f6c9e2884b11020664bc182229a6f0f6c34386bb0d7a34dc2d44e1388c243aa6ced7852c3d363627689dc935326a41a783952bda1a941da4cf5841e17d4aa04cb1ac52396260fcde1168b0db46a14a018ea25c4c34d49f99b8617f46e249f39bda17f46f745dfa622177c3e449e98c7e166c3da96b7224e27a420c49ef8c0217cc61549e9806a33d2419c40927a51d2e00c863f0cce1ac4072930f0e9618d494386d103f1141eb998e3c863b10241ed8481063a17bcaa484e7244620a4411886f10660c3cbc18506863b0f6c204831d2f064f4a4eed7852d2d26e66d18ada92e3166c33a863c92370bcc92448e18df2550a469c26f27620052465c62b06cd1b8e371879e91731b6c3cf48af9c8e234c73547398dba1c4e00c90f48da719d439746c987b63782335c3a10cfa1cd22efc5a129ad0cc6082890481cb18fc47040e39c4a1b243698391051a1ce4b8192e30a563d4429040e18df64f849a794e881a7006442793a304da19aa039c67529f101c6305954880df06ec0cd81dc80db0ec47d7402786623d6200cc0191235009643988ae8033232c01380e109f650c4a62801913720094aab814d227a307c039806f1f4654e407180d300e201b44ee897113de04ec8ba96f51c26177c98683ad1b3a3e32036c0e501c2009ca6285b100d903964658019137203840129557029a009c27d88b91b19))) (q (ReplayFast.packedGroup 6 0x1c430393cf1cde1a0c1aa90e48cf30ea40ec8a810752076430884ff06aa438a285d2ff0a1519de6e1899b133e1a7cb4f910b15a21a6415880fb26b90f3e10483ce8a171904137872f1552142a1e7c33107523524038828b1b7a39a444a910706ea0dcc5c88cbd079e399c32597250a72076472c9059288639321e7c9ed0c8209bc55483cf1cca1776397850b8cee19e45ee8b7b01d90f3e44a91072d0e14e442781d9079e39321c4c4ed0bb90cc60388e6d0662354c73f8dc70516225c42b87d91cea1ba41ba8b9b0712392429a850b1cfe4654a24949f025e0f5473d84bb0db6036a1c4c50b071251223ecc58f130230ca06dc59b01b50ea678197a711f6241cbd3889307521ba43ec8ded137626dc6958373193e274c1c0837f11e626a46f548f386e6485c44e8751112e215c325853f2d0623cc64c49a98c824cda483d7a711260ea4038890713f25e2c2fe89f31352464423596aa93f3061c3749217112e21ac4d48ded1a560dcc64f89d306f21b8c1b3840704be09bc9ba8dea93a7485c44a9107221658cc9ef86471bd21cbc6f549a9912a441c0c395ff0a724e8c36d84a3037e4f72483c90711f723ec1b689f2920f485c44b87d91bc63784695848106420f6c6ef47d98fb2485c44a91072d92191c1bd86e92ada4f7c1b6878f1a961cbc6a6489380e234521d4cdbd13f2370c0388dc70dca36ac1b78c8d0d3e0ea42f1469f8c8e19343258dbf0e5e37022eac4f7126d170e2a68af28a17083c61944dd8a5e4f84248890709fe4d3c27184dd08024f5a1e7c53d1cb10e1e3258a00866301c473683871cfd0a2e38492170dd2371a0fdc6770cf203b209ec6772a3a113c9af407180e20a2c19989a9027a01c414583330de21b842e183912b9e07ec141917b0fb609041e7852d0eee45c42ea8925069203b434f833113790f3e378839103f245ec1418e2503f61b8427c890f0ad253f43528eef079e142c44943cf85520f3c443805f277126f658e837517f1170e199882900e10cfe9989140851701c409e8333051626f4662833f0b860ddc5cc48a787221bf4a7588a72bd926f61458071027a198c1a948a7ae3a4fca145c33300e204f4145833f0cda144219fc6e10a62038c9ec93992e560764882818d0486229a145c13d00e20ccc1c8972b0cc60be43ed95cf137a0cfc1ba86430516080c37d87bd05520a0c777433f85f2190c5c9920f04060cfc07f82a8937b01c409e86e12ab6190cb1d8e590f7a4e3c4e9853903c62b6c2f7867e921b20dc888466d8cc6170e37085351c2d14de2fd8e6486670ccc77f83710665112e33386b086670ccc09e80710cc65e72199cef916e901c609e866d08960ccc19286f10dc20e448bd84f9121e122403885cb0b860c6c4774333827a19b422585370666243447bc4f923250cce37888f716ca0d3c199495f96ca24361ba8d188897112c29b8889972e14561ba8d4e889719b4225837507222acc44488fb1aa2145409e890d051a14e433f8bb11a8d243633683910a6e181c4af86fd29d60c4c1098f8d1219257e5fc8d4b1aa234641aa96fb2bd2533a486d0b90e69112e29b8889173219b45a68373166e0e444868b930df21b4c2258735172a191c2c88355163a4fcc4c0825f1237215443497b4921b163c37396551639222629b88e6909712244af42f385e61cca340d6ef1cd519b629b8f011df214de09e85370cda0e4429a81d5039e4ed40cd92e322ae0d9c36a80190e6919b609e84f90cd919c60bf82f08cdb14dc1c881d5039e1bec9c7934b089600645bc83548cd707540e783af2e821a04076420b841608346a445778a0a21da199c3950665009e0138f5d084610a47ad43398df6159c19c421184222fe229bc537027a1bc43364537827a14dc6f38ded1bde2b244f98bb11bca377c2bac4ef0ab71c3444f8851014914de3ec836d027a35245d88d51156623ec6a384ef0e1a227c42880a51a8108461088bde878f4d3cacf428b9aa2483c6a5413d827a0e44145917b2c320f1c0fd86f103f215d436f85372732071c2af850a8a6f0e44ae7917b2c32156c0fd85750dbe556c2af85368ab7156c0ed86708aeb0e44ae781cf1e3d0f1e1e38e3f1c8a04f41458391184617fcb0c853922f6191c2bb8e3d1c521184111888910a215d21e3c13d07220a2cae78f470aee0f1c473884b0f3a19ac1ba8b968cd70d3c486866b06ea2a92335c66b061a0dd45b2490d86ea2e3a425cd471a9e2fe455b85ff109635023cec1372e9519ae5ed837516390f1e09e828b03f60e44ae78569078e1a047a0462586e6330a1e3c13d0722573c14585770de20f1c2b481fb023219ac7a043c7851604f41c895cf1e8e182c8bd834f2aa215dc312856908e60f9cb0c853903f61bc47a082f101ae4844335878706ce10743ce819b078e32ac09d890d185e3b6461043c79cd238bc7268e651cce12041e3479d85161e746a4428b827a0e441458e3f1c8e246c3ed8e4118465d446a1491b827a0a2c2848e471c7e39142fe84ff15021c3444f88511c7a391409e8e2908e611840cc90ff0a7244ac712454597160dd46a1428b827a0e44ae7828b0fb620a437d8235271e4d2c2b4833f0abe043430683912b9e15140f1871927325c740c6831b160920a61c895cf03aa0cfe3de833e851715dc540828a863b0dd45c4428b851615dc09e839109fe) (q (ReplayFast.packedGroup 6 0x26041078db10d825b6c1ea8da3025e55ec6fe43e1832638640c983b70dd21c1c6a68c1b112e1f2c186820f064604ec3318dfc83270f840c98a899c1a2ebc68b43e1953a0f840c98a88953b0f840c98b631a2d0f861458ab103260edc566866307c21c3444b8a9d1a3a5e1468d4acd86da2fd2558c193076e36bc6078d17153b16441078a7a92272a741b98ab083270a2c0c98d4906da244a0c9c9131df2244c1db86e903260db4383889710ae0bbe17794ec8327198c0c9491392261ba457d8cfa92270edc3748707112e215c4898b85159a198c6fd4b858dd22bee2c88c132caa34aa489d735293e2e14489820d18e52a261b8836d1691261e4c3869882bf2a240af8afa959b0edc3748707112e2094566849b1a6a33ec09d91811c0a510c2978491030211ac0c3879f2e1e5b148dc46b38dfe122427b86b299f7597469a479d826e1e745a64cc580e23922645c0eb1915278607889e085171c1414545d98da21762179c6fb05e5034e7f280d296a713a469b418983122d4a324c0fb0c9118be375862e8e5703c43954cad8a5e4efa182c2c50609224608688908f1700cc3c54cab80e239b23ebc0950fad12c60d384b102951d161e48744808b0abc0224ca980ca46b2650d0c91e6d326603293ec991b00cc8f44ae785662b9a645c0df1e6931862ff939e93c3011c4f04c29836652fa2cec4910b3918be2ff862e84cf05bc13340078366001a613c6412eed3086ae7931c9807573c79f4be9ab9e3cea5d7c37319152d560dd8eee947b51346a645679bc213b456443978066100451e4339a696159c1cb42138dfe0ce41098f4094bb29749c08a5096a330042748bfc851b0e441464a1994320ddc5a884e916a92cce1ba973c8f870dd43e18b3296ff5abc1ba972287530ea4ba28b7e92f725ec39945259b0a13a46b540298052149247fc48111fd2e3e75b84e91d9d2c5e1ba8373162d2c76bad8d6c8cdf3bec3374afd806628f624988ee839b375c2748dd2839307340e484e28d271114349484b89da2eba3e1c3732ed9169e3e182a2876f0edc2d3884b0a6a1b840bc89f98e0a556c14545a782f2212c382828b0b4e3c0a4cfce1f275e14e44cf498f88123512425d79d03a22e3a385c6e110951acea548937080212a232dc7051959169e1aa86b2876f01c41db8e491aa62b9473681791b8e1ba409d84ed0e162bf444b85a7104a24421dbc65b076e180451e465b97d21c1432d820902f21c141aa86b3131d196e32d8be8931f27e44c7465b8e0a082437281790bde18045fc8c11184630b48c88591112a0dd4bc69107163a1204612846b2886309c29c865b2bfe263a5f4cb050c025eba582cb0517f12f6e5f48373180528f651e8a9293f327e477848a3a68a5c2c4514b379ac235342048d7e960b0dcc5ef4afd8e16225c41287cb2d460c8a51ec4ed184527be07380d5060517ee2fd8e3088e311c4237932493bb34341b98d9e920f5c3c01447c3902a0a92359c0230bde175e9e381e30bae022a337cb0309d22bd229bc537138d05e60bc81888a6f1c142f9860115fa0dd4602439d891213920f7c6010bf6357c6c84181892206020c4c9ef0a6e30a20bcc9dd0e02241c2f781792a324fcc0f7847108de19bc0c48a3d0bd25c9c0ec8b3683df05e44ee89070e020e7470481ef02322e3a0f7c0230bde18fc09e86650ba21aca0c4c7c30e7a06240f7466f804617bc9e3866f03a603b21cece09160905e64ee89070bde078c1ce8bdb06260e2c610854d03b205e2610c1d900522cde9a28b3697b717bc48389dd073a078c5bc85ef120e27740f183130716128c5c7c9c70c0219da5bdc0d501b215aa5bcc313071604640bc4b3786260e2c0bc4b05804617bc9e3866f1e7105e6a8c93f32d4a05e2552c6e1091a34a21cec63f0cca1ac21cdc39b073a03b2500c5350dae1a2425b487f854621fc15245d98dae176427249f98c023e1a4eec9dd17f218046a449378f5624da4f9d68d096d27761b6898e93af042c2389659216d274e372853d22c526ee38e86b2936f1eac27b893787d624da4cfc4070f7d2536189838b2d4e5462483c70504111a160b1868485e7155417948a38a9a5d5a2f2c5e506990ff629e94431d850f3e158800c87530dc41ba8d34870336ac198c36d1a310a2e104838105162534661428b80e20cc4145889f10a2225c4068381079e0ea448385110dca0ff41b98d4103b2228c2308c6105124df42039493226635121fec1d911460ff44cf857109de2a7a4cfc539133714f4afb8cb8920f14440ec8cfb120e0dcc6a089dd1a85241e65b89dd196919e61bc83ec87fb0ff465d45078a0e38a233bcbdf06ee2c72285c53526550e0628588890cf20ea41d38331079e01c4145889d0ea219dc2858895220e225c435885704ee0e0447dcb9511e70dd46a643818dca192c29f8fa9293e0ae49ef830f2d3e1a6421b81ed070203ec21189d72b1919e61e7807106620a2c44e875111e60cc41e780710516142c33c8eec91e709bc397802d0c8e5a7c88582d706f22cec1b380570e9d19e644e8751112e215c326960110ca5a7a285c331079e1b9433c850b0a6a1b8438f8641109f353c73b85910fb35954617469f81620faa285c3a906620f3c33c869f0a161b941aa84890fb23534616820f289246541ea812f27fd1f6632593b68d3f19e429a86e10662) (ReplayFast.packedGroup 6 0x215c5f08bd917c607161ed81c48d671c1c35980628e0f07643838d07118e29d445083db06ee2eaa53acd07118e2bdc2d7885b113a29ce38483732c1d279e1ed8cc491bb215c1b982ed0b5d231e6448b468e0f018c3599217112e215c38388c706e60bb483048c786e63522433c3731ab51c1e90b8897197a19fe42b8cb7196a0f6c2d7820f18e914de53a8d9c8a4b485c44b8857138e0dcc0fed06106ee27ac1ed8b4e83df569cadf85ae80c71c1403181ef076e319c31f93370a6d07be03181ef03fa1b8459e921717b619dc44e85350ea214941b98c0517f630049078119050a1a749ec8c088a4b19b458b41fd91ba07bc0318ddb242e227443386e10e0a0d5446381fd0e0e1494551820d1a9a19fc8464707a42e225c42b8705041e483ca4f908d1a1219fe9ec86088a4b320463883810bb6353432693d9190907f690b889710ae14d42968a730e0e149490b889710ae07f433f8c7c918f485c44e88670dc2231cbd68d851576364463f8d1f1ab65dbc1c08d9527b2353246ecd0715ee483c4ee48c78a6a271a383c3732bd65d9a292c20f06ea483c5a042cf83b219da0f7c1d90a21018e03181ef17b617cc5414063859e376c03194450a4a231c3a3870709d22d441b98be2918f16bc9f78b1d171e485c44b83730442128466f47078e8e083410789e680c70b3c0318ddb0e0e225c44e8751118e2c5459e811914fe2c5c1b98c09180a23745fd4b1797de2fac3268c5094ff18fc50c8a7e95430d541da4a19830e5c1caa285390d9e598a463ca192bd20f9c3828355118d286616780630e0a07543c3835509fe3742031c53700c6149450c8b1716a1286650c89eb2ea22f02031cddb0e0e225c42b8063138e27ac1ed8dbf2b4e4fbc5d142cf83b20b3a463c60d21ae0b449278248859f1c141f38355118d090612082cf076929fe41282d114fe311a463c14b03121834846902d21ae231c550820d05a1018e29b8707112e018c4e34a7f90ae29fa292c52506e634b467b406390ae018c2d795a706ee0dd46404a8397d60dcc6024a7f80c64f148028d6c8dfb1bf4541473781ea1cda0abc15714fd2f062748375178134261b98d0896af14c4a8c81d316ae57344f996e69c130eb49f84e058abe53aa6fec38b07691e6e0c090d50a5e1e6c2ce82f104d60a8a621c409188537ee382960a9bdf1c143258355276d2c8e5918c00820f041c1544dd986ea2e8a6ebc355192d2c7e1ba8b1e96470dd45914dd5872208d26e9d66b1a8d37468458fad04a2431a599c1db03ad29d653984ed13d72ccc4f54a7394ea0dd41b98a7294eb2a6c1bb8a749b972d3c1b98b389b7f0ddc1ba8c7688431bec2104c8986ea32226d7cc2700b208ba6cfc6ff1e79357ead58c9699a703a46694d399c9213b45724d3789da367233fc53d0cfd34d62f7803f041134ce5e780ec9a5b13a466e4c5f8b8a3e8a484c09f0136034406e890892e301cc28c897098af4f5ca918638900717bc4018c5e98a32f845f7822317cd311e623922318a1246e48d949e8cfb44ec9a0424d849a5b8233dc67d0cf603b253ecea708c23a12425ca7d09de212a62acb2516462c845a98b1e986f0edc6ec8dd11baa2d4c6e548638bea16449ed8862962b315461b8c4518ae3672399c4530e652c4e96d83c50b492c1e31b86390b421062090c0370242046c26f4757984e01541174541aad615043ab4aff8a624f8c4f992808f6f1edc34d4af195e22bfc5a98b06874b0d8c4fd83a4961f2c3c589864b1629345e5c58ee9172132c656a8cb115b534360c3852f092e105c2934cfb81d65baa653d20b09c514eebb982a287a714ec1e94c73a69e48ac1b2479b882a4d32209c18108261e6a61fd33109c124de27b85d5078a24da60dc4f70baa0f0449b4c198d0630625d7cbaf09bd30664fc90e4981f2b5c572853d15b114ee29d8033083d2a7654e8c68981b1bfc8a784a8950b08b454248a9915230348184bf59ec209147b14baf81d2471a5c2ce7d1c6e11847304a018a6a0f9a01fc665007e1e82209c41301d927e650089f8970742bc0b690508b6f529c82a80f11fe916d65c185b50b6e43725c1d0a90b6642d2001c0030c6d2d8e31b863901421c4a5a2cb452abe3e2c125907e968b428460c907295f72bec1258d2c95f740740b490528baf523c2eb4281a0de3fbc140909c959f46a48d583b4959b077c0738302957b5364a4f4ab1807a00ec0004a01ab9628022a5c64b0a952a7661f840918a528067388e7e93f358fc73d440d881a088a4a5c5f10b1e2af2489d405118634a2479ca0129bd21360388d5286431b0425341c5838a0c822b3c09f01360a9a1f0d1a31f290e062cb86572e710d6e2c897b68327064c6a6836d1bd6064e1c0835b07c2064c2b3836f1295159e2b383e11225159e0c984ed06b60f84b4d435b8ace0f841ad45678dd20edc2b38709112e215c42685d507aa53b47c3484d87c2177a2b3c19309de0f841db8ca70dd21c2444b88570baa0f54a7697a487c33c0c2b38ab306da0f822b3c19307c2159c2768b448acf14d437089f887c32b240c985671826064c27786e107c21ba469996571c1d0f86ad0828a8327064c426819307c2226c56743e1953a0f840c988f317052a760c9889a87c3064c6a6836d032634e40c98e19032635340c983e11c42306c1db86e90e0e225c41287cb10ae)))) (q (q (ReplayFast.packedGroup 6 0x74c777837908de51dc885404b8096354a1ebc6e103f90bbe62c8c3b16a6312216eced11d362d4c75c404b9a92018c382804b0bde0edc2f986011b4a081e9e386651809012e6a4806304ee485c44b889d10ae21ac3a882ef07ae0b746a694ed293e012c103849b07ba35646b0853f0c9614f43f9830e87bb485c44b885729da21ac2c8889d0ea2188a103d217112e215ca4f8895220e22743a8886b0dca0f745fd89771ab2358410386530a7e0ae432593df2e9a06e49c8869885bb0f5c17780631a920b744d485248a6f09bc4698367272e114c33843d780c635240ec82dc85df018c6a49217112e215c1eb8d4d0a6e0bba1ebc0631a920b740ec948f05f2190c90b8895220e198c1eb8d551ab213a43cd8d570a83416459f89d287af018c6a482dd0cc6076437283d716a6350a1ebcd691a6e2ae216ed217112a441c44e8751112e21ac42b86e504ee0f5c2a082dd1a9a527c29b868717f625dc6ac8d61040e14fc15c974d0ca619fa343c8571a9a53b42c8886b0c4718546a74537a42e225c43587f522e2097c9ba84dd931e350216ec54107ae0b7426e97b90a6d137690b889d0ea21b946b0959b04de0b5c26e4537a42e2254883889d0ea2566c6d7875705ae34c429b869d1a4a35fc874905906f2178e32393968a6f566c16b826f242e22743a886e51b16178c01685368a830f5c90b889f10a222743a8889710d6215c13b86231a9a527c2a08d4d0c860be43e093cd0c8e1ad40818655a29211d2311d7b907ae485c44f8851113a1d4444b886b10ae09dc38286231a9a53b4a4f86550a830f745fd89771aaa35646b0820709d2150429f82b92e9a19fe2a182e52b190f7656383dd2dba35a232ac2f90fea1f04ada93512c160b4427f8b448c470b74292d217113a1d44372959b04de0b5c292959b05ae09bc90b889d0ea21b941ee85e3005a1a7429bc64d1b0d0f766c58b531ae10f5e90b889710d60f5c1ee8537051518563258b188a6f1b840fe8d4d27e6097c15c9375080e2cdc5ab857f0f7d0f761eb9217112e21ac42b83dd27e65ee412f8d4d057214da1eec3d7242e225c42b83dd1a9a37bc29bcd61158e35c21eec3d7242e22743a886e52b3609bc6d782d707ba14966b084dd805a178c3268d5c87bb566c16b826f242e22743a886e50e0a0d541ee802d0bc6182432684dd21ad0f766b88d37157d0f5e321963b0fea0be43219217113a0f5cacd8d4d279a191c5e786b508de5464134892e87af1f049a887f505f2485c44b88570e0a56d416e8d4d29da375c16842dd85f2566a167c25f133d08de5df8bc92dba2f1a0fec64127c9018e031862300c6354a0f7c3751755018ebd780630dca07bc0fe8373046e2f841679654846f0f7411b83730a4a2f9c759866d151e2f9416e84ef07ad14961ee8179242e225c42b820f044216bc09783d52af50f7633b820f02f21b9488a82cf8b1a537a11bc17906e62f7c90b8897041e564c11041fd83de1b8424d806302f2485c44e87b1112e215c37297af064a31d416783dd0a6a07f45fd820d20c25284af591151a9a164c2ca93d91ac20b849ca86552442097411b80412aaa1e920fec3dd02f2485c44f885103fa3004759866d17fe302429e8a9109de06620fec3dd0a6a07f21eec179242e225c42b867706ee5284af58d4d16b20c4c06d42cfaf5e018c0f78bf90a6231d40fec6e102f2485c44b88570dca0834a5095eb222a35342c693d902f21c146a58d4f0c221c041709395242a48820f7c06302f2485c44b97af03de07f41b982cf0e0e05e41b99217112e20d442b86e5041e59542d786c107ba0f6c66683131d6628b466543dd99b65464759817329163362167d7af00c605e40fe8373242e225c33f82ce83fb07bc0bc9217112e215c37281fd0a4a14dc5fd83dd17f914de0bc9217112e20d442b86e5041a418488a86c10a6e0f6c6ac83131d6628b46ab45379ad2546475981732916359a292c1fd02f2485c44b8525059d13766ae83db1ad907f60bc86e518ee31e46ce84ed153507be0bc9217112e215c33b81fd06e60dd40f741fd82f2485c44b84dd10ae07f226ec1790dca31dc29b8c7881771c043708313126d018e03180bb0e0a0edc2cd8d34817702ec58243d788c2274a05dc6b307ae185437080bb198e53dc5398373113a583c6b283770ea22a8c5b084dd1a9a14d49ec8da681771acc1eb80bb06e6350490b8373113a1d446a384dd0a2219b46a740bb8d660f5c30a9217112e1b943438c77199a083c1108db12caa0dd409783d50d822ce469893ff19961b6c05d46878d660f5c65d87050a2219b41aa861108e65cfc86f461597b6341c30a8867199d185690b889d0ea232f44e38db309ba0dcc3368d948907313c62e8b5318810f5e35983d7167a485c5ed88970e0e0dcc5fd8c0116a62ff21ebc6b307ae341c24188a10c2a2d4ca7b448399fe335c5a98ce687af1acc0319217112e0f5c2418525841a237226ec2e10d39120e90b867f112d0f7634383db0e8e16ba1ebc5250cde0f5c4338373023236146b59759118d0f5e3378525242e227c4288897104a1f2c2d8870519ee337463f8c9512b2333c4ab8aa70a8259fc09d89111b4633acb6d83dd07ae120c26e8119040a1d2429c8613108a0664ab08ad106fe1972463cd950f6a18fc2038a192d663662292c52522fd1ace35982ce8e0f) (q (ReplayFast.packedGroup 6 0x88c5c3920f00c62dfa0e2c3df04061424374920f0e12225c0e28bb313d61b4c5dd450996d22d4c5b5422389061ba490785090e12225c0e28223176514265dd83db288d120e2848b728117118c5a58b61090617f40458b5c8907118c5b08b4b16921ba41ef8203147a0f7c101920f04462d62231c6e507be080c21583b708bb44542c88b9488570f7c101920f0a222e4c0f4828a88270f5c10c43fd8cce49221efc0171e050cce1998df087330f6c253431180e238e217ec59b1a510b761bc939685b70ae4b6596dc811717bc04583b684db363c6ba8b531ac9088e1c888e083fb17d42ed41ef805e104a0edc66513d106660d9894282730afc3494131914e5462036c2c500d9005e0388016811b1c142f78179076e022c63388030df219d42cd95b50e6a25c431b87192dfd022e3a580e50cce18fc17a82fd0d623d141cc8735253a1b54446915680c71554039404b84de3e34b81402d8c8e088a00bc063002e0edc382959b05f2082200bc04b005a022c046819903b607bc00b8c41143a3a741078591241e595453d8e990dd2139c4798dcc802f19b400b8c5d18da156c2778a98802f14d410780170b22527c53d911510be139c35f87d3064604bc9da40178cda083c9078ed51dd6298c5328461232a37d4588870d14f6577c0988139113a1aec2c9859505b61d448b1801704461f9cab441ef9d2e3b343368ee10aea2c320edc199011a022c016804b03b60736241820f039a3a447438e9d09d2444a0e6c20f03de1644a4f8a7b222a21543748869039a3acc9f9825f0c422bc42778cc883df3b545a98eba83b700b404681990116012c0318e971d9a3ad4274870d112e227c412885103b6029477041db94ae190c3fa87c121aa09b413480b1161a59fc76284131e610666046808b005a012c0ed9685041e0dd45e28bd50b2229ec2778a8c811b0764046802d0096018c0cc81db0a621b84aad820f06ea2f5cac991948333023401681990095076e1ba8b2e833307bc1ba8bbb1b1a2a32046c02d00960764b42408b80c608dc016808b011a012c031852503de0dd45dd8b531789023603183d7011600b402581d9011a0dd45e58bbb13164652046c0632b360be40ec802d2d12012a045c02d0096018c11b9684805b0234045802d242e225c42b804b00c609dc1d3823703b607f40cc853f041e527c7194199a42e22743a8889710d61b940cc85911f52595430a8c2e8333485c44f88511cee397423081991bea274c7284199a92657dc29c96750332139c95b41fda42e225488381fd1d1e3a54749864b1c3e416429c95f71d1507f690b889f10a222743a881fd1cd25b7472c41fd9db63b24584846109de274c0cc86731d81076e0458063005a08dc0469217112e215c0258277074e0c440fe9217113a1d4444b88570dca07140ed83fd242e225c42b81c503b62254883889d0ea21b946248af905ba289c5128a7d041e5954277869d0ca6088c8b185af0442164c2ca82b305ca150c1ef813123910ff62c896dd12a10c4611b9217112a441c44b88250dca19bc1fe8e9515d63a4c7418e1f2da6368c29c83111d150ff63379217113e214444a9107113a1d4444b886b0dca10ac2a083fd27be192cba696dd1c3e4e6c34c82b114822c0c0dc845d08c65b4cab843fd8cde3b2c1fe85728a833b6c0528ec888573a8c75896dd1d5d0ff629c83fd1d9508de320959b045e435404d80b10a6e2f7444186d90e26060c9d941fd8a7e083ca4f822115da04ec742408d83b200b2045c08b00c61fd412f802d0c86012c0ec82f9242e2254883889710ae1b943828a190cda566c0fe823708561504277808c88573a342158c34846f485c44a9107112e21ac37281c5046e16449ba9655188508de7508af909de15020fec85703b6071457496d31d11076e753842b1889022e01680630c86012c0ec82f9242e22548838a190cda566c337808b0a823a2c90b8895220e150474f86e503b65b4c72641db96022c24b6a8af481171b947518ebd2da62c0a016c08b03b6485c44b88570096018c13b83a7046e00b41ba85250ce207f45d296830a7d07f61ba9217113a1d440fe9217112e215c10796830b5e08845438bc307aa04bc27784611a62274c5de452584de309c6d78757003a00846988a110db226349d942378116076c90b889d0ea2012c031870506ea2c945d08bc90a4a08da0fecb232dba2ca2016d217113a1d4444b885706ea3154107949f241e16bc0fe83db174e2e940168ba283fb2ed45db8bb3005b09bc016408b83b6018c38287f50f82022c1aa826903f9022e045914901fe3c5a0fed51922922d520edc1db242e225c42b804b00c609dc1d386230dc207f4b8d867f0a7e083ca4f8ba88a7f485c44a9107113a1d443728c3d1876248448f93df2e9a14fc32589868cff485c44e8751112e21ac37283750ce219fca578b288cff215cb418b948ce31b94595965717a1188e0ed9217113a1d4444b88570096018c382971b0c462c7c107949f0442057c292921a8c47018c02581db2e36485c44e8751112e215c3828375038a2edc59085252d062ed2292d59b04de5ee4613822f06aa007c0269219005a182412441c590ae07121eecbb516520f6c1078db083b7018c3fa87c105f2190c382826907ba0d54a8c874f0376076c777801d26aa592c0c6955b0a9e1b3429043dd8116) (ReplayFast.packedGroup 6 0x19ce439890c8ccf39a40388e7f0ca6370c6a78375172e38d41bc8c2f041e0c34376825f04de39dc33386719c8a19be29a81ca8ccf1644ae8885510d21d349ba8481080e1b8c7294653810a203a056cd4f0ca639a40388e7f06e6330c32081790dca1c2444a91070fb202b49f3465380e239fc372884f1cd118eea278e728c6f080c00b408b8626022a0fbc63f04de0be43fa8b3b10fe4d6401a805703ee456c1e688832a6d188e01a8a10807f166c01f4621876e588a30ec37517311596b529105277912f6558807e89573afc0b341298dba44ec0948f4283d703fc40a404583d6011412297b288971384271849116f500fe302803e874b08d41db8179031207a4bce42358cc60e9411a82110dc21c1410c801706b2177c70a85eb142a139cb8284bd0dca474a1d2c145028e08d410886e1089612b41d2444b8a161b8411a8211028e051425583a5a60a0e92108c189032508361068210846b1b8429a93d883f3441c394410f89025b92072c667261e18fc3a580e50896043c22382350aca1f24368897b03f1159678a856507464a7211ac74b0c7e112c22380e5021e199c5838f15074608d230ac391044a012a2e0c5f50b1e17021ecc5a707b256ca2edd2db2811169e21984231149093614f824c8b2b05bc8bb816d1ff5164e5428a7685873274161816f02d63dfa2bac0711956279c71c43078a26039c1834573aa161062183c10b060d041e8d181070f0d156e37b871488b311649464555a152110485842cb82f2442a0afc15f13ee19341654541a90225141b1453fa79646248c044658e06119218bc4611c5d04b618b812c8a7715c49f596868a6f32ac29e8e4c8a130dcc5f893f32f72097c63485910c3a14244368c53104e59fa284c3751d662cb2106c20f041a31d2045c65701164fec48d44838be22214a2e42bb8be24fbc326944126f6215442b82bb220e2204b4386990d36150ca1c4465862e425a231d50b083d117629a8147182a4ffa215c16314a5105e1f584b8882716844c143dd83fe14ea1cfc313073e4e221ebc64726bd0e96189891287132d8c31d845300150dfebd4899c825b1254096409b813e026c152432b8d9e2aaa177c38b2be907362cd803e831307341db85ef0e0a08cc14593c70cca0622136c12b0e6508a601a873e844b14dc59d4035806a594a0e6c1cd051504ce0998f2284474d3c0b3831b06c907360168829005a073437085352ab608ca0e6c68f005a1c1411982f90446005c550820306f20dfc11281cd04d9089637292172216558444b8895088a215c3e587d5293e0bbc6a68c37061a5ac4b6d920f222a16bcaae832b0452089402481130b26197443a91df0e861f7c5138d9d14250dfe0ec802c844700b4119864305f21c1400b81d904460dfc3068cf086ff190c1378aa88467086400b420784de556c7d886cf0749071613783a4826709cc5f440fb8c8e1cba056c26f0cf102360e98b3281174fbc45f8854805b00b404585fd0be6180461e83b707be088c61c408b811a022c01683df040602b40e286e9241e37643849115112e164c2ca8db106ea372c5d38b9f07120f7c10186e90e12225c3e5830d06ea23e41918049112a441c44e87510eaa5574320872f0da609bc3238bab07da2b4434c86530a860dfc232800d23921fbc09983e2815b022c01683df040602b4374920f1bb2088c10340ad811600b40e2408d805a22ac04686010bfa00b41ef8c3d0be60edc2f78219278e1994718408d805a22ac045802d071202b4045802d011a0714374830d07be080c3aa955d0b36445438483750b26165444b889d11f2372c5d382211b621d441eb938b0da601245ce8647175604cc1198ad11bba1a643a081b906fe10dc07d8772815b02b4045802d07130714374820787be080c88a83750b222e920e2c37516cd02b61ef863f011a1e843da866504320be44a9826b179e074c7a2408d811600b41ef8203241e3762045c02d011a00b40458d591a361ba45a783df04061c2444b889510ae20d41bb9107293e31dc6a68641015a166c88a86c103d209bc00a86d30e5e35842038d650c8e536c1f68ddd1aae0de416b84171676015c60140ad805a0f7c1018d1b0dd21c2444b885727de3572045c02d011602363008bfa811700b468d86e9169e0f7c10191150d8216446a6808b1aaa0e2455a408b969e0f5c6df402d805a0db401683a703260e9c1b880ac805b022c1ba802d0c022fdc01686010be60edc1ef87050bde36941038218805b022c1ba884d01160f7c101802d0dca0dd451e402d8dca022c1ef820306ea485c9079115112e227444a858d10ae1d4488385af07b60234016828b07be18fc49281c5044719943978218838b361c6bd8b1b16164162016d217113a1d444f58d6d1ad207a49c5802d1ae102361ef84130b1a27ac6b6864103d24e2c1378d710c8e5a7c16b8b3b01fe169a045c46301161804199808d165d022e23183df0406022c0c98b87241e2e043698bd28117118c04581c507be080c11183dd0dd2483c2158709222a22742c8875117aa2f345e186f907221f6c39a802d17a10f761ef820316e62dac9078b6d0f861be41c886d30fb61cd45b78b710c8e3b9ca4f422387be080c11186e908ba104c1ef422397622dca0e2c3df040607140c9822309061422111c6e90e12445444b859107b907161ef8203038a))) (q (ReplayFast.packedGroup 6 0x10dc313881b10321d74402847d0ccf042c84f447d821a42b415882b3055a429485a909d01fe3fbc23e90a7066a18cc329c1051f2911f6ad9850508f918ce43c87e28c4f043485680ef08ce10942118fef214e040484f82b30c4d18a62c5860981fe3fba2fdc4cb215d162e08690ad216210dc07780930bf6414403381b70b1517ee049810d215a42c421b80ef01b2035c0688105290e3e5484f80650076173485583c90c122c9c0069069214a17ec04095270ec610a441090a70c92189e7a990b5066a42ca2fdcf950076427c08690ad01de034443c8c970c4e1ffc3ad87630ece208422b86490bf5189e0918f2f269e1c0c26584d3215e1cfc312c16f2025182601d810d215a03bc3ac88170102119c32488790bf710a485a8335214d17367ca803b00ca427c049810d215a10dc07784250e6e119c13e8817213a2c9c006906906be42922c5c8532ae2205c2808467084a449c8554565a566429a2acc3c1222d1506917909c8a2b135c85445098d42427223ec35f20d111ae26190b088af02ac13e835f21390bee17d9012888b131c828442b87e2404a20ac68321c9102e0c38bec877705e4ab04385862a0d2a190d5d50f4e18e20f1c39105f2078c9e3844d17ba1a340818b3a800719049c4826f0db2000a18ed3df11621d44b1a97430f6e152a177c5ad10560c82139c8c121d104de0cf955a813712242158b30811b136c271849523c5006e2c5853305de0f7c0f58137082a0e14000801b206a410c214831c803709cc352858b0a660bbc1ef83bb00360234781401b8e3a027c00d80a101364aaa1ddc38504e61a9420a81370b1614cc17783df03d614ac38e8c4b159622a471484ed15a50e162c585331896052a18ec31d1a8109ce09b858b0a660bbc1ef81eb0e3a481c2958c4b0ada48b44eb82730776102c22280ed08ae052c1c244458056008cae9904888171c142c585331896074c0a5835920550eee2298035083109ce4eb858b0e3a48b429582730142449c22983bb083909ce4eb858b0e3a48b4177840b04e6008c1dd83b688170bbc22b858b0e3a275c916853307be523407681d31e0509ce2c5871d13ae48b429982ef07be09cca4683ba84e7312c2c585330a560bbc1ef920703d604dc20a868f0ada052c0009037115241048228f7504e640ec7158e33081656547c9441598960f9a1ddc669252234ea1c2c001208e410c7b99049207e364c55883b7084a549c33285fa826f312c2c58533026e14cc92b85330f390bf617e8137969a04dc6a142fd8f3a2e2c09a8ad485df162c29983530b161c7417786b90e221c5c37b928a85df162c29988eb05de5aec271849523c6464c78142efab62521437a80330926137c0de933302cd09ce01d80431ee909861dd842704c2338405442338dce31ec4094225803e597a0ebc097261505fe08c813daf72086400b813d044a4fcc1389519071618fc0eb863106260ad41c2817f0c665ee410c868f04e602141d382ef05fa08cca7a814b125a403a17ecf290e3e145cb528d89224e4ef2119c613064a0bf411943859e1a3b4cad485d11a650bf615f844524a61c8c6d04233857e184c1928f2b0e3e145cb52904d036a0e0c3f287e70466110c893909484670afc189865d0b621504abe422582fe075ca8c80e9089e114420a856482ff4fcc0eb86332f7204f410c863f04e20c4c7869519010a05fc7a0887d002e0bbca37819f1e4e1c7a0ebc13d06263c34a8c822502fe08cc0ea81d6846704f4112863f2a3218d436581f1833e1c7a09ec13d2f7208ca09ec13d2f7202140f88c670c12086479682ef870a3b5a0f8d3f304e60c4c09e85412f7254641c580850e060d3417796a503e2189c3148c672a2e53d423541f183e21c7a177d3f3062607c470d86290e3d090e38182ee827b5ee4119808504120e2ca8c81bb027a14242cd870127e609cc1898f0d010a0bf4b52818d048644141a6801d00661b745528719125a4d7c2e68f0e85fb0764b5e80850a12166c18997b929ea0bf209ec5092d7a1c040f893f304e20c4c78697b92a320e2c042862b0fc2156438f81bb0dc203b411f812b043204f400b85ef0a2a11ae0ec82fd85fa11ac1c2847d06e634146728cd52f2a33ca23ecd631ae63604bca8d96870b0e14632847d190d156628480d901aa54640ea818d0066106228ac2190dc224b47838f0b2f760e12284ceb3044b5ee411241f1af7207c47598225810a08641ef822483e307c4bdc871d0e362aac99b80850432005c771446b98b6318c6268c0b18d631bc2848a9685fb32cc6a841f1aa325ee40dd871b0e3a0c4c7868131031a441400e803305fa07c4368846b270e10642ac446baa325ee40dd818d0e360c4c7869105003a00cc17e93f304e6150410b8085107a18244828676870b318c6328d04844b4dfca4841cb802e2a72056c1cb1cfa02b414541cb95c2072c72f82251cd201c473f880f1a9e14545cb80851b8619bc72283852e6e2444411910721d2462cb808e528397222440785331a9e02146e181cb190618920e5ce691cee353c29980711cfe1bb418681cb227a11ac72283850bde394c240835a844b353c31280711cfe194c6e1837b1bda353c1bc89fd06ea2e5c33383670ce239dc64181a3044919c60388e7f0ca6370c6a78375172e0de43338367030e394c0b98e691c6a164433984810ce1) (q (ReplayFast.packedGroup 6 0x3bbc7f781051f2a0434856805b00ba325c83790a70fc60a1c91392ac819f03340ca86db021a42b428080cf025241a4291871d01fe3fbc0c89013020a042c84f811f00b6017464b906f0552429c143842917c1047e0ca8501019e04a483480ff1fde0644809811f019a234496741298c12199c0ca8361213a025c1ae90a5056e033485881b905ae09f4329810d215a03348588437032a1b6436a86db01de3cbc03a80650076529c49891db192e42ac2148129214d033e08690ad019a42c421b80ef01fe3fbc049810502163e5484f806500760ac42b783fb215e42a419e84cb20a2033cb16906901a20cfc05390a5079e1d92067c03b00ca024c3ca87970eba1dac06787e305b2029a19fc35d03290cf606683fb215242c408690ad0ade42bc0db84cb20a10ac6085810501fe3fbc06690b1056203242c585cd21520b861a090aa856303bc08690ad019a42c421b80ff1fde04147ca810b213e152401d8841107e210c3ae8767103a1f8c05382e108d903460ca86d90daa1b6c797827d0679033608690ad019a429c06881051f2a5e843ac87f70f061fb451c90a909ae4144255872d214a41a4bd19013047e140428e95b32155034608280cd214e04348568f9501a242a451c87f90ece01041dc824f01b2035406b8eef1fde10a41fc40d18986135c5c140cd821a42b415880cd019610e421a90b521520cd426184d7215e414419f83c1032a03440298f1c867f42cc0ca86d90daa1b6c08690ad01de036406a80d701a23cbc7ca8eef1e263fbc84f899300761a5c5bb94f3022e09f4834833da6724272158c195021a42b4158833d215e130c26390a920a20cfc9598f9526f2450c23e433fa56606547ca81692026047c668433d8562065427384bf1f2a0cfc5c1816f067a4abc80944bf89ce065436a86db01a2014c25f84e107823c7225fc1950daa1b6c19e812509ae23ba19fc2b1067e3e52255c47d03290cfe0ca80d901aa035c7778fef0ffe1d643c1833f20a211f6396835d20d10cfe0ca833d024a4c52158c19501b2035c06890a501fe3fbc0828f13213e0ac419f81b1036a41a48288313269d0cfe7ca803b012606540779055192e07d4a044289a5663e520cac609020a3e5423e90af067e04348568289214e06545c195950a29065614490a7032a034406c833f01ae3c4c84f81051f2a043485687ff1d8e1d643b18277050e09f43f6882120de42749259385216a184c318884721550a260ca80d101b20cfc06b8f13213e04147ca82890ce23b1a144c19501a2036419f80d71e2604147ca847d215e04348568f2f170605bc809811b09b213441e2873f0a11065606880d9067e035c789909f020a3e5408690ad084a10a485590a7078659d4b12835720d212ac1448195111d12ae0828f9508fa42bc0688f2f170605bc809805d0956046c38944ab81aa034402e811b095511f608280ff1fde0434856847d21520cfc06c80d501ae03447ca857f1e2612fc284862d214e131485580710ad6140443b462d81a2036406b8f13213e0434856862d0fc60fe4334c6690ed10fe606880d901ae3c4c84f810d215a03bc43d82e107f2206c334d1ef147118b63ad8767051221ea284d09f20de18a491392c6898b0f0cb0444bf81a2036419f80d701fe3c4c7f7810d215a109421490ab214e0f0c25f875d2c1218a225fc33f01fe3fbc08690ad084a42ac21490a707860d5c83496750a32034406c80d708fa42a4789909f086a01ac79784c5098e1b74828862d035e545485a447d89860cfe08690ad01b2035406b8f2f216210dc23e856f215e0414777810b1f2a3fbc84f83fb2152142433484c9097e0cfa334c10d215a03bc85986330d2e506a284c47d07f642a406a80d701b2043485690b11dde3fbc2b790af1e5e1094855970b15824f5a1fdc0d501ae036408690ad21623bbc7f781051f2a00ec085909f0a1242ac1fd8461085219a485390b507860acc33994f32c12325a339d0ad0852429c84f867184ee0a1c13e906f213a017c91743fb8a1242ac06a80d701b204348568eef1fde024c0828f9500ca042c84f843707f609dc143827d20de42743509385216a184c159869515ce45342a192cb103d0fee06a80d701b204348568eef1fde04147ca810b213e10dc077887b0ed21dbc8f7875d104218cc234868f07f616c43054509821a42b4085909f01aa035c06c8eef1fde04147ca8437077a142449991730ed1142608690ad084a03bc06b8277050e09f4837909d270a184c20788070fda1d7440b87e305c211a223ec10d215a42c421b847d215203fc7f7810502163e5484f803b068242ac21285cd0e6e0b64a934341820a3e5401d810b213e0d0408690ad086e03bc33484672a4e206464b876710f609dc13e85088cd3042c84f8105012601ac08690ad086e03bc06c80d501a23cbc21484572986429c84e83c32a360ab420d86130cd21ee48fc87bb0eba1dcca8686290366414402f9069024612aa334c3c3280658248374457885256bc1e190a6868342d4333809300d60434856843701de036406a8f2f05ae0acc324881b1032205c3ae876710a6003459381050c5206dc85290691f2a1734828803b2156048c22b842902ce429c1a0907722763d0a314cf95192e40cc83746278d4e429a23ed0b10c5211f4855866707920acc15690b52b5e427223ec10d215a) (ReplayFast.packedGroup 6 0x42c2094c3a71f2a03e4797871f00b202ac92e906f28f60c2414b8117a13e325c8d8909c8103001c0d29013020a3e540b790af01f2067483481a9003242a421a806b01563cbc2bf90b10e3e06cc04090a700b2497418480b70c52427c14b875d042a4272040c007033a41a40d29013020a3e540b790af0afe42c40d9856d02d241440de803d0032045404a90a90102045c855850507b1045e00381a91e5e1c7c0828f9501f20694809819d20d204540c78019215210d403595fd049a427464b91cb00da4292040c3b901f210d404090552a4e32643b182ab084605544108eef215611b42298651216904168d180068033001c8d180070032019e8f590128037015491940199f2a05a40b785fb20a1001e00d90a7025241440338f95170605a480984b30ab2006c853812900ce3e545c1905102d2404c2598007037641a40e090b11fde42a400c90ab0786445a033c01b0ac900662128576800f04a48288007215e2e0c0b58f9523fa404a003c01b214e041409490511fde02ac79792b31f2a05a4809805d00da00640ee851300de063c2bf90692162045c00390ab07863c6200cc01b214e04a482892b31f2a05a480984b300ba00640ec81508033041409490511e5e02ac00d90a725663e540b4901300da42940da80671fde03d40ef818f03364fd48348117003242c421b8007239642ac84e862b0522046200cc0f5012602ac26190a9086a472c84e82c1003204ac85a90ab057e4754a144129837a02ac0948167238e0074809826d099642bc0b7912f1f2909b67f781bd0252471c8098043269e41a40c88105215209b47c090aa84db06f49a78167006600740558f19037a059c01582c507623c1467d86fb04d906561638453252104a67f7801b214e04140948195031e404c02180f5012602ac797808f1f2a01940b790af0996131c85490b10aaa3e0485580a1078609d403690a5070a06e415b805f10a60a04a1142758e0609d41af95f484eb06ac29990fb2be906560de80ab04860772094c465020a006c8538fef01563cbc02e8195011e07d4094809f0142427485592cd1f2a00ec07a9429283a1da485a91ef066a281485441f59f2a00ec02e83c3078242ac8548f1b22a1065600d90a7020a3fbc79790b3004605e409483c32156065421287171c6d04a602e806d0709041600d90a71fde02ac0478f95007604a40c78105215e05bc80981f5045332341e090ab1f0242a20fac0ab0036429c0478f95020a42bc0b7842a833f028402e8f2f09b61ce4b3a41058252063c7f780ab0036429c0478f950076427c082906f192e4a649138f54820b006c8538105098a42aa082c19f20a206f4094818f1fde02ac00d90a7011e3e5401d909f01ea10942199429021604143b4868f0d2a264c8f790b5066a182c85485b124bd067e055801b214e023c7ca816905f504a6055801b214e023c7ca8129033e41440b48bad2025067e05581bd03be065480984f705f9065608d8cd0825302ac0478f95215e2e0c0b796932025047e10c906e821703d47c180a8820b00ec7aa875b0ece03d40549527031e15b40ef401b9fde3cbc0668105003601b4ae7401b81de3e54032842901ea024c797806d214a006c13b92ad0ede1d9c41088a508d215b43478307021649bc0d681bd0ee641445c182b702d20a4480984b10e3d042e13b92ad0eca42940778f2f039e0bc408582b7057e0a4485a871f27ea3ccc229819f202642c4855929b20d1042e85280f50126214c0da81b120a241a4091934f062616f200dcf2f00da42940778f9500ca10a407a80930156006c0c78df90eca1dbc41084690d1e0c0c15582c110a606d40d8905120d24fc49a7401b9e5e01b485280ef1f2a019421480f5012602acba9810b1032205c41088050ece37e408f801b06060aac16082c710a6003484e90b5036a06c4858861720a241a44d890aa8037074c07780f50126116c79785d1003642d415f8853001a06d40d890b120a241a42a796a480373ccc1a485850035047e797806d214a3e54032809324de5cb40d681bd13de41a43bd8b8303220afc80990b509620d22085c8a508d215b43478acc820b03347ca909f1fde042c21489db0209042e2148769100e206c43d92c7229a09dc13e906f216a42740f986a1059a09d4855861328c1041684f8f9508520f5404991ef0eba1f8c3198c97020a404c02d810b147242a408f84d3099654aa08fc0651e5e41445c1811f15ce42d4ad88493099208a208fc1b708d5042e80980650066046c08e905120d206bc57390b52b6228e4854410582de05a485790511472132c85440ef887210dc85a8f332161035e21483f681a302ac04790a70996481c92790a9234641bc84f8fef050e2cd2067d1a31fdd03363c380ab819a42c406c80d501ae3bbc0858fef213e02ac80980ef0f2a033c06890690366064408a8174819f03bc3b480d501ae03647778fef020a3e54067810d215a4ab449990a72a3642aa077c0ab2026035406b80d91dde3fbc0828f95019a42c48f7875d0ffe05a40b79051215e132c85483fb140a0b82055c0cf019a42c40ca823f20d206cc08f80ab03ea0872055c0d501ae03647778fef012604147ca803b0216427c08690ad019a42c421b80ef192e41bc3f185b7050e1d6c15982ad0ece42d484e89330156115c855411f8216427c06a80d701b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c00c9013008603d403f875900d6024c85a806d214a0afc006406d800e0064809804301ea01fc3b188210eba3cbc036909f0c925454038854315c904e6003937922861cb4ac4906906ae42c2023c0192026064408a87590eb61e443b3804702ed047e223851e808f00648098191015606cc0d890b1214a114478b8f05008d045e2809118820b4f241f740a98032404c08a8441000e30a42809119214e029e52c974925a1026e21283e900b23fba043c023015611b47a98691213e056485a403baf4249342d34019810e00ec00c85d50295021e04d90ad234a3e5401d87a91fde017400387ff0eb21d7c3c18831010e126c0a7811b023a41443969068810f021c85780190ada001c278409b8136029c88b803b1329029e8548435007600642b680ab014e0f0c855936b1fde03d4212846722e6206a053c4ad093642a404390af003215b400384f1105e1fdc50290ab2be21534a6b409b80ba4a02043c019022e00ee01d81a51fdd011e84e872b213d00ee0438f950076011c853805d031e0064003819b20d2029c828811b255e3e7c05490ad03ea0104212926d2156028420f962501360532054c0f100ca15b40038581223242c485580670332141485482ab11ae11246be40a7811e3e5400387590ffd021e02390a70156047a023c04701e20552023c0190156011c857804f031e001c7ca931f0b1242b2023c18f0156011c828819b010e139c00c8007263e278485690ab088e1604957870320ee3e7c89384da810f021c7ca408f8f22507a023c019008e063c05387fd0ed6023c6fc80a9215242b421390ab2e16449c224801901563cbc6bc8476814f001c8a1872d033641a2047ca3914b242b42c090b080831ffc078931a80371fdc3c183f50026056a00cc0070156023c85380a7009e3e5400c90ad2f421d643fb8783147242a426590510e5a41a40cd896c8033023c85380ab009e3e54020801b000e041485480190eb21fdc97e843108e900660038018820b013c224847b2a9a2a4c30286af192e00d4996401b814e006c27f40c98c22082485940a7a15e006ca428a80811f023c00d8c92811f457c00dc00715b2006c8548139078212b404790ad014e3e5406490af020a414400380ab1e5e15bc8588455038234f48a3819f20d21cb48a1875f0ffe3fbc0d281de833f017404e811d168504e60538f95011e42b4064810520a2001c85392b72f421d643c1813882a3001cbd081298ebe20c4278411f80ba44ba082c0c9215e023c856801b2152135c858856f023d006e06490af011e42b424d800701560fcc24481290236047c2b790b123fa070400d92af09b23e547f788cf03be041401d8067031e051c853822921560c540cf41298252023c856905102a205568fe8f9482a3001c9bc914302731cb411f90688253032404790ad086a0fcc00380ab119204a482884e30ac2157407682ab23fa3e5407c87fb1f4e06d483490a503360e34b0b412981924adc02e88c9215e023c85680ab023e15bc85891fd0382006c957855d1fde07940fa80ed07260e1208fc00715b1041651c804708520dfa064c08f215a032404790ad0966429c24d800701562b640278f9500825e843ac875b0f061fc44ce83e32152004c03884c315ca132c858854302b64142064c4b3214e10a48f58fee814f02ac027408f800e02ac047847308ea340485887bf0f7a303a047c0ab20b902065af84f280df023c7ca4067af821ffa00cc7ff00fe3fbc07b933f213d001e0558007215a03347ca8067215e2e0c0b781bd20264abc381801903ca464c54084891916481200cc007215a019c0668f95170642bc0b79013255e1c0c055811b139602040c7806f1f3e1604858906900323fbc01d80f12d8a324c853826104f242aa040c58109122bfc26d406f848601ba033c0ab000e42b42c48655000e42b42c48473031e00647f780cd1f2a00ec07880650126001c856868f00ce172435790b5213e0acc04080a70eca1db43e282eb074e480444881ad1dee42c2040c277050e047a033c007215a16240338775216a42cc011868f00323fbc0668f9501e201940498007215a3cbc2f385b51856264c03690a5027242c444882f519d1019e003865f215900660338019034a404c0d48007215a02ac79791a31f2a05bc01e90af0eea42a423a8473088e113496e86ad215642d4859909f0b661dfa033c019034a404c00390ad0b1242bc0b783e08033001c85680ab23463e5400c81df0b1242bc5c1816f0036404a00cd1a31f2a06f40339050800f001c1f080190102001c05580c903be1614857933d0c4903260408007037e06f4094905103c205a41da933f202500660408007059202ac04081050252077400c80bf01920e9c797800726a209dc38f829f053a427c64b82e70c5104a600391a3037a41440408f95170605a4809811789ee052a00cc081000e0b24797800701024d447ca80f9074e0064854843500d60a7c38f906f052e0a7408b4105800e468c055808103be06f482880071f2a019e0b4806681030064854843500d6001c0558f2f031e06940ce81a9202641a408a81051f2a03e40b4816f20a242bc0de808103ca054409490a70772131c8588155214a0fd404a87f923de1e4c8fa915d02ee0aac85a85051dde114c8554155835200f487d84cd0982093c64b8057053e4b120a8c1b3098e) (q (ReplayFast.packedGroup 6 0x3e414440498032404c00392b31f2a00f403f808f0eb10106224804125be2aac05a404180f649e2005c041023e002c856404781ce42b47ca80f900ca02ac02390a5036a01240778f1524d24272024d0b3215a001c84f89930d2e424c54a4047a16642b400382d31e0a42d435b89930d222a52005c00b214e001c02487592f42011c7ca40498016429c02087f70f0628e406b90a8808f033c06680a30016429c02080071f2a03c402384c321622abc03640479f2a002c85380410032404c00390a9097a1d643fb878325fa032c2aa958b0889010eac4878d10024bf2005c0410d4e002c7f740418032011c7f78041009a010c024810b214d0126037818f00860f24227806920d2012485881b30032404c08a90af000e4b443be879119da05da037c0471fde010402680ab0169010e0238fef0082013405580b5009242c485790a90032404c0349069022a011c7f78007031e029c3134041809242c40349069008e3fbc857840701563cbc7ca804100de03dc856909f088e010c98b90a90102063c0d480a90d5a11e2040c0192026001c3d483df214e12840408a588093114400c901300d241a408a80471fde42bc00380ab0192429c02480b9016e03f40c780211f2a4b4413384190efa02fc28092e88093006480980c9214e01240349069022a02540238fef000e02ac13b80f50042013402b970f1f2a41bc309806502560aac135909d03da098c3dc875d0e865e841dc90ad008642a207ac0c9214e14642288019202601a48348115008e3fbc857800701563cbc05a818f25a21df43c881a901ea10743c583d10a0205dc0d781b120a2429497791e281eb3cbc9e740c9808e3fbc0558f2f28f619149e7967480d3011c7f780ab019242c4034818f26a6563a034c069215a42bc06490b108a21474a8d90a70032404c00380f520a2044c968877d0fee28e489390a881eb03248588451014202ac091931506260e6c1a540c9808e3fbc0ce80471fde101c03490ad26a201be7ca80f9008101a60238fef01563cbc22380690a2e01bc0c780b52bb200849e7841a80df01a428b8019279202ac0238fef088e42bc809806f016a57643d488150042429c1ef841b0942320c5dc406f808e06747f74069808e3fbc0ce897c808f42bc05080192026001c0668f9501e21ffc03490690322099c0238009022e429a034c0cd1f2a001c85780c921521ffc3af88310eb61fc43ac87f7080e01a48588019202614740379119214e12841dc92fd2bb613cc1f284430be608ca064c407019a01a48588f9507920552029d0af0032404c00380ab225e014c853807da7722462037c0192026065c00440699f2a03c4020404381563cbc89383c9089e5ef423a83432e31010685790ab0032404c7ca803d00ca001c02090ad0ade10dc03f8f930eb21d7c41880690086429c250815080d3079c3fb84370ade42ac003844f08a642a485a86911e9216ec3268d0309ea19443848547077e2c9cb7440438032010ca8d40418156111c23a8f950032010488c8043a7920f9a020c56d215e0064809803d000e429c250812900fd004ebe0807e801b3e54006906f000e02ac34786af0d46427c64b90b501ee0acc03e87610f8a1e8c1748fef04ee51ea006c0ab1e5e004c23786a9001a1c7a009c05f00320f9c52592db091a187c064400d88ea14c41f340098012427c0378f950026003402f8007111e09dc09c400980de050c13b8f950026003402f80192026041408a9069013a044c8288009022201a485680f50086001c05580410ffe10943ae90ab078637cc1ab81f32162427421b8195060a42d485281b903ad00360378069001a050e7ca8007111d041600980690032404c0218007020a0f0c0378f950ffe223c3ad91bf0286126c97b800c827309f42a0400d84ee028c055800d12ca0a02085c3c32b0e449a082c013000e00648098043215a42ac21280410511035e261806d216101be9598013a15a429c003931f1f2a00648098013215e01bc0a790a880df19a46fc40139bf21da43c080f509424b4400980d680d342b407a80192026010c0038139215e01bc85384a11bf2035c3b4801300d101be34790ad0032404c021806f21561094219810a80df05341e08139215e1a3c85680192026010c003806f216215bc21b8f931f2a0414893406f829a0f04055806f02ab028400387ff224e0d5c280804720d1053609c868f215a03d400c90130086028c00390a9086a042c21290ab01420f0c0a6864506ae1464b129069096e14040aa8f95008e12f20aac3c307dd053685690a9086a42bc3478007015642c42b78f9300dd04e634790ad0032404c0218139029e42a42b284350299053e00c90130086001c26184cb2162414403681130f0a1d9c8df8df90286429c24d805324cd0536214810a827342b400c90130086001c7ca931f214e0104212800b215501b600c9013000e132c5369050801b3e548378007213e325c363400b8032404c003800b0986132c8589051036e562c8a1875f0ffe0a22005c00b023e42b2005c28901ea42a421a80192026010c1e1800726f201fc3cb87590fee0fd4009813920a2131c858800b20d206cc0c8817480170f0c85480f5000e0064809804300fe10d43ac87f707ea004c09c90510386131c858806b01260284055806d08a603b400582ab001a4292036d0a9086a) (ReplayFast.packedGroup 6 0x2e441685910fa630b4b6d8203046d02fe0c094430aba061c01d8f4081731204a5b9074816f07543c340ab97f202ac0518c31002e080c0c4807102f230cc3729115027a164461640ab86da304a054cd0b1375029e0bc921681475ebc7c38de71a9202ac735971b015227b432192d503ee399c36f8d4929ba4cdc64880a31c9a38fc72c88370902029c41389b8815702a47c38de70c8627b465580b71cce0edc90b8897106a239c99b8e3f01461b3c0558895220e32ac8cb8c9b06f2128c72640a38152190c99b8e3f2a8a028c72688ff1c5d028e55580a31cb102de17c864304de02dc18c887e816f07a438293890c1a078a05ac26f0d9e3ec40e240a99f0e379c0548dbd016a021473540b5816a38fc6a48cab0dca02dc13f8e4c816f02a46de8f871bce3524759971a816b02a46de8f871bce32ac05680b511ee39ac37281790e12225c44a886b220e04f49f982cf1ccd02d672680b50a7202a46de8f871bce23dc73580a91b7a3e1c6f38cab015a05e4568864b016d02d60548dbd1f0e379c65580ad016a39ac38180b91cb21a0418b89d281731224a5484f70f5607648a884de816f04f473340b5815236f47c380851bcd02a60548f871bce35241ba8b910157028c0ec8e5881533524b8d80a91cb23e1c0ec8de681530c941458e6b015a0c5c05480a70cde38fa054ccab0dda352405692290ae20dcc1bc8849197a441cb9287250bc6399a053c4eb15b5028e29c94430a6d02762cb949881375cbcb64808f81f63532044c32f0e89001e1168351000d01e603c8414810f55143718187195a57f41b3408387221be439a828d0cea157c5bc40818716019203fc5ff041e16bca56832280e757a412040678aa201fc03980e300ce020404180e32d39020ea4e852b11b5020603f833b0aa201cc30c407f8aa25c542a8852b01c101f633d88ae80f70dcc559406f86ea2aca036cbdd0736064a035c657070251e4b64406995ae2b7c2048ad280cf5c540c9406586261792029c239173501362da8aee80932df4a3c85b8808f1c7c36783628087061c32582b9061e097c203804191720da201ec64b063900ee134838d06cd00ae09e81888037015408e81a1029100669038106802714bc2054011874e3a947568a1f14423aa432685f1002600447558189241e0b2cb5694691bba08cc0dc889d055e091449c401384623112008cc45093a3a944ec937b069e36a46e7400d801a00447de82512135004612b82531f2100368698fa504aa4212005c3392579002601580310d09001e00690b10016429c0668f950012001c008806d22861d7cbd087752159004600590a70032404c003807d215d003600590a70012006480980070986133c85784b91231002e00c9013019a3e540328009001642ac04c80070156004419a90b5087e003485680f90026130c26590b120a201b408981b70f0a477c9d2915d03ae1d9c15582b3214a427484f83b105fe09dc14789331fdd004e009800d215a001c857801b216215bc56c401b801a42b400980090782002c8558019000e02ac0e084cf15a6077c100809a80270064b4a400d8022033400480ab08924b7c0068476802300240558f2f002642b4008905100363fbc00c9013022603347ca800701561ffc3ac878302b606dc026401b80b20102008c0092246112485980230782006480980cd1f2a00f400590ab0132001c05581bd09ae132c94890b10e2e0aac21e801b214a06e400880c7213e264c07b8ca8802342948588009228e42d4493873b0e46166c0088e81042232aa00dc009089242cc01180cd001602ac9588f171e0a249ca6989930b3630b2009d0b30032404c0668f95007a002400590ab000e10cc07c807f0ec620840099051037a135c2658087216215bc8574013800e03347ca90b30032404c01e80f900fe1d643c1875d08b6008c00483c10156562c39681b720d242c422a8d3d008e24ba004c00902123e5400c9013007a0024009818f001642ac85483bd00d602640038f2f00ce28140608fef100246fc0ce876320d2020c690811501ee1d040a0909f040a498c837805726510026009818f00123fbc856801b008603e401d4043801642ac8548a0510021d8c009818f00123fbc00d80192026001c690803b81123e52009c01b2152002c85580192026001c02190ad007644c47ca803d01f2004a01dc043215a006c2b6803b01a2014a01dc043215a002c85590a9087600ec7ca40438036010c2c485810b0e42c4024800b215600648098007269e4ed49a290690a0a055a024c0430b0202ac00d81bd03ba53ac00c85890ab6161c80996a9276a329438188bd13ee24b41bc839308e20b2c886815e8087006c0de80ab03bd00ee00590ab0032404c003803d01f200ec03f90a70ec6208423384250ea63fba00dd0a9001642ac828801b140a00648098113001642ac1de843b000e02ac3fc87fd100a450c20795890e5a5e8c8589069214a0274545835f29a5006e00c901320a2044c00590ab215210ec00380ab009242b400d90a70086013603490b0803742a400d804d1fdd01a62c08d00809b0a2400590ab000e019a00dd051009242b400590ab215210ec00c9013000e3cbc3d4819d20d206bc026909f234a3e5401e80f700fe006c3ac404d8f52016499492628093002c855842508463fbc85380590ea61d3c0c790690092))) (q (ReplayFast.packedGroup 6 0x46849dc4027a90a464c08886f50e22002c8c98109004e00c407480d500ba12548c991e30dbe138c07f857a81d300c48c994850dea04acad580fd075a041447786db01d2138c28d836481d303f4a4283ad232603a2082c01d2d3100c6a4283b3006103a69a783648063464c37a812b2b561c4436f80fd0062035437a91930dbe15ec04640d5a7aa086202ed35911dd00c609580fd01aa00c49ac8166806303f400084e10db61224a1f8069020a04341258f6b1eda3dccaca8f70804f1bd400591930062047c013403182c2052c2028d3d09122eba013c6f5004e464ca4287110062017401981290c1501768c991e2806301748f180310066085c07e83ad1841017600e80211a22059a013c00b004e0424a42919300ba0ebc1d982c301fa04141258f5f064e07ac9eb8f6f1ed600042138db480bb002c084919315660dd42c940278dea52148c991210782037c074845500ba579c0b384df29922bcc244910512c6009c07e405d844a017409041098dea002c36f810902660f04091811723cd048e9599193024504ce95986f5232604ac091cf63203a01a40b68ffb0227579c8f141098dea002c8c98113021201a4091812b81ea052a091d48523263d8c80e816d1ff60ecc8f1935901f9042692791a323fa481c08490110002048c14390068227044c08fc787107a036414c4113a7ae01a4089932d080a34f4074811f0296471cabb411fa02a3d8c80e901b2032407c0b6856f1ff60f649a785052005044e01981611ec640740b691e31ff502de10783db06461f3c3e8885b05dd002e05b800a819b396c2758e40816f45d4066811e801704ac0058112804f0eb41b2400b8dea1c44337948523261b7c1d981cf03b202dc239800b23c6471c09293590b8e2d1407e8069014604ec0b7820f0a0e3e22005c6f50e22317ca4283af2b9e19ac0ec81cf00161bd4013978f09c25c2c3cf4027a90a0ebcae7866b03b2073c37a87110922009c2e58ca6804f1b6ca4283af004e0d8a030cf911f121a547c24027a90a0ebc0e781d92326573cada81d50dea17b4201921101d9002e37a948523261b7c2cd81d9075e073c0ea95cf03f6002c0928027279e1904b9d852f0c6a56d409a978e804f1b7c8c994850b3604941d795cf03aa073c0fd800b016e0ecc37a87110cde076423983e7043201a403096c5034e06940cd92d50266303409f863d2b6a2d1401388b4827f12444458dac82671bd436d94c92f1e157446592a2824b478c0928f1080c307ec37a87110dbe018409997092f1d03e607c8b44826714bcaa28491254216740d584e12bfa174c16a4061833a0184656978f092604ca09cc59b0b96449c31a41358b36222c31885ec825702b40518d4103b219bc1f38473156e374c16f90ea8247406c0009017166a4052007c22d061a1bbc2c7820f1302215442f87d510c21ecc3e98329065a16fc2e0825904b65b6c0da82bf0c9e0b940b4800e819b1c7409186f50e2252148c986df02560bdc06695b1265a10149eb86b501d218d41d682231305033636f871d02560bdc29980cd043e14bc09186f5290a04d4018801d03061254a258f191e7a136c1d6895b223a1ad209ac5330a5e1c7437a919311de1b5c09a8635039e059c65341358dea23bc36d86d70af21e9c669412b843e14cc29781230dea1c448c986df105207dc09481cf0256059c271844b241634044a9412b806200748b58f3c825356c4996895282471bd48c986df005e00cc0108afd07fe00d408f871d02460bdc0d487c082474f5c1e6827103aa073c0ae411f8dbe4f64be381d0822f046c4c18c8e822b0ebca424051855201443b841138dea53c2088d1032bca14a2087c3db2f260e62085cd51026a2e62083c48b1a621a9c2934105820a3dec7d041059a1e2bea07cc0fd0b2a03e40b58d1281fb381c5fa82510496401a013c30102da009a07cc5951ef503de06f88c308b103d624484a881e3176c9dc40efa56647f49dc40e3992e1c3c48240e18e3a04fa020c1870081035e6a683b7293d034629982f2810f05e4384407ba93e080c1ef406f8be257aca68976880d3028c03d8d3f159201a456f806f00562b8a037cd3f159201a456f806f015a18fc46781f725a901be559806f15c601a456f80a306da00ac564406f9ade01bc0428ac480df01bc0388ae480df2acc45b80b90dda35bc559830d0dbe01a456f864106ea29e411b93372a8a028c101803515aa32c456b85ff142216bc240858d237901a66b78ab301a201a405680b90dbe01c40518ae50b2217fcb41820f0c96215442f8abd220e1f4c0428ac5061a1bb4b6d97250e4e1d341ba812f0a060de453c808715ad01a606886df0c2601bc323807b0c8601c4572865715ba18148ba93c70d62139c564845b0b062b641b88a7929ba4cdc56b8069021e2b52037cd6f00f6190c06886df156601bc56c8aab01ad01be0388ae500f60be432180a301a202e436f8613010a2b144318add0c0a45d4273890f15aa01bc53c954519622b5c0348fde80f701ec54f40d786ea29e2068cab315c6184c03880a315ca164431080cf841e02e2066cdd50231002600e80088197166c20940c99e1a084a063c493187d03062fc840c8173349c05c8085015502e65828d231826304405c8071186502e60558a9317f20c344de891d0dda028c33782d1184604ec05f8c2520ea) (q (ReplayFast.packedGroup 6 0x9c00683130dc253d42e380190a6a14b444385310822481c2c6820300124ee4273801b278e08240518a7b00aa253200dc531009900663708703001a122489d8e01043900360048313004e1224370800d2952006c00f804f008a4ffc25d8d310e3a53d41ef80190bae018200cc70307be006404080558e0617842088337278e57b41048b8500a90116027801f00360034a5480090626009c38184890dc24acc022801729ea178420893c72bda08245c2805508e60cdc86f40558bb213842be90451f76419c8808169161d011600d801f009e16c4004800d295217a400b83eb00b21f042398209170a017485e909921a201147fc404f803e0024189800d29521224027871d0c8653d425d84b708e616341ea84e706b2082486f8b850e1a225c42b85a90145013e00694a92676013629a81e0803f00247db801b062612243709405001a002400f82a7054600c403f80398d3e4ffa018c2f90c21007e2b3801b062653d42e384890dc20024006801f0e1600c4160803907160d7c22e807e80731c0c1a6834502ca5772018c00d00121c0c1548059016234c41ef808d00c9007e3818163025a0d7c1a6401b8012183400694a90012009c244801b006212ec3218071003e0be405440318626009c38186e1162653d200fd3ff00fd006e00694a900120c4c013870309121b84633847329ea2c4c03889f927fe1a0c88083df170900360048313004e1c0c24486e100aa190ca7a801b233a007c30385a50042190c8fe823d19fa01c418489f9001a02e200fc01b06260154a7a86430012122437094050b8e26dc1048473014602e400f8017170a35441079098803f0154321848906261b84a0289b708e6002400d820929ea171c484868906b20f7c018401b8036015432180270dc2007c03880390bce432c866804f0172092448282c72bb900e602a80091f6d007e038802706260154a7a87030012190c00d83470e3a007c0cd83d0803f1b84231860723fa007c00b835900e9007e3418e7301e6013476f821b03960d6200dc6e109121c0c013831300aa53d401c801f052e006c1b44039a66246742f085a4803f122438180270626002402a94f518361c74370933107e212d4265801f27ee0d3401c859f03fe101415080eb01b23824ad24039871600e40a2807e803f1b84998801f028e16941ef85e1069a02361c5969c80ab002418980270e0612243708055011a007c01094df0b4a031c2f093f7069a0e2c1ac408d811a03542b38037028a047400480ca81ab015418994f5011a1b842cf954f1305031e02a870309121b84aa784e0811b0c4c02a87030dc2553c063405586261c0c370808d266e17540b281630292015493782a880c311cc03040cbaa3201fe1ef969c80130024bbe807f06261c0c370808d878a0fc2004c07f09f20c4c013870309121b8438e85350a5a467c38894f5078a00242d2867d003e0f72004c703227e171c62f8009236a019203fc4f90626009c381964327724adc8cf871129ea0d1c2e38c5f246a019203acc670c0e3062030c20900632e1486f402786261904381848929ea036c2d185a1006252a40308f0d27660e7c13793e713f6315c03a8037004e598203ac01d00be43649ff818c80c30184018848900ea4ffc29240758dc212bc9e740618062122410093c900c25a949d94061819653d202ec01705f2493c5c2847321323eec85e8247017100e6ad6803680631c0ca7a85a10c8212243708f0d276609bc08e801b0e7e0a9a013c64109121b8478693b304de0c840c3818b1a621ce402f852480172f741b240018172002c01380612b56144436f9193290a1bcc38880a300fe00c48ba80ad29520bf400089751566023401c805d0b8601d40e995b50db6125467c408d8b8a171cb5480fd0aa6155c178407580ba174c2e74039a3261b7c0924001a952350c426856d0bde080c9ac803911de172c000403988fe043c6a04001843209dc101913b043a00e402b872f000235343f5864b0e6e2af2018c07f0146464c3798397006201d424493b900be105a03acab725ee350c17e8599206900c68c986f3072e1c4403a86d70b8a23bc018801d022a3c6203ad1930de61b7c03a8071011a0704092844b03bd01d6a42807f15661bcc38885d300ba464c36f80d505fa01d206ac113277101fe8c986f3072e1c448ba86df029603d411284890b8a01fc06a8d47015a25d44268d451b3e27cc38e8d41027238746a640d58b8a052c3d5963c80c30184051407f991e1cc203ac3b3024a171c07e4061a326009c379871122ea002c36f807500fe018417e95ab0016009c03a86df23261bcc8ba871100fe01840a58397041e3d8497b80e91ed5018610785ef01de035409780f5110e08842e585c50f5e323c12e814905ae1eac239806081ab12241cb85ef277252a420b83d52bce11cc02f85af11de3e2442f85cb0f663e4434a825c80ff45d40564075a2ea02b403a9193290a1bcc38885ef0dbe01a406a807f09124ee407895e711de174c2e2812500b901fe8c982fd041e03a42d7807f10ba1b14186882b094e36da074c3751a2d03561078397025e052c07a8489080617148a08c8f06160524398832313e61f3c38e885b02725a0cb8f405d876603e2018d34f0cb2138a013c00b004e1bd4097805d00620bf202ed19323c604bc17e84950066007420b40318912) (ReplayFast.packedGroup 6 0x15402c831f00b708bc9cb94c30c45016604a8093012e5dacad4826f1fcd015600687d70dbe02cc0f8404f801a004ca8f866f012232b40c387d701665b14b87852f030e32b460b8523284a1b6c1548f0506c900c69b98a22801b024436f8031001a013c05780b10a5e1ddcaa280d3052e158c1b383a101d9013e04880b1015e013c36f80950132025cb33906b052e498a027d3b304de0c6c1b383a300f90036018809501320034321866329ba013c02a8a0f141a26fc50593a70a7a20e441d886f11664e04aff8a1313420c4c9d9405580aa025404c809300b228c471e937307b6433a02cc05913860db44c24059812a026404993a70a7a20e441d881110de22cc217938107b6270451395ff27660c4c4d14055939200de1b68988801b00c4006803700aa025404c8a4d147e286c9c1866f1016593c51740558062003401b80af0162015476e89c480ab024402a93b30c8209bc36c831b07120d9a02ac09900aa282c9fc8a12806f025404c8a47139e29ac51b93a70a7a20e441d886f116657fc4d7831327662972006c03100b202b4058852f0122004c069878b07a214e400684971bfe016c4df89cd006e275202dc04d0132025c02d8a1313421bb41bd963680b74e0c01b880b2cb626b202cc52f006202c404c8097138a291c52680590026034c1e88a450a32192c9d78dff10de269c45896c880b302442938499092e003202ac0950132024c9be8037101637dc51a404f93aa01361b689968063068c36f80b30e3d00a60148031008a00a4018804d12e6000427386df01665c6402788bb2dee2352027c13b231a0dd4480404d805200c400084fd2df225fa022c0b3192100c60228031121501160ec802880732d6c3679388805300a4022804d11be00a4022804d1476264402780391455013e09d84eb231900e60228029009a26441ba890b003200e2026c9e3009a000427c89de809b25cc04c809526e620dc413967f119901160148a491462000427384f91a8e38f446c813b231900a601486df0166551447a837512e500a60228a5f0062242c2978a490842025404c8119030e00ec0ea804d14ce556c01486cf1e4a3b4c2288922809b29bc01b8a16808b2644018890b012234340c3837312c209bc11b93b30f5a015c78e400b830e14bc04880950132024c04b871f2e0e1b3c7908f251dea114400595af0202040c35a403986e6258201bc0990126025c9d5937c80630dd44c8402f9386275403389c48037523c00d4027805a084401386e10a6a4f3c0118cbb004606240138a89005a062401780710516327c66383a506f632fc2f99560805f14e401680711336331a013c0271c7a4a0c108802329fe32ec14581e91cb5009e017802700622d4a013c02f006e008c1888027196900be71480370422008c038828b196e00bc0f48e40806f008c0c48ddf0422062436494ff0516327c0f48de8805f53fc1ed84851c7a06244098895220e0844016836d1a3a0db41bd90e92d36004c6b34027842200b42749191113e2144013801327963722013c4e923222254883802d04220dec874836d0026355a011c02700460ddc01b8e02804f00dc013837700560624053889710ae0dcc13b802e806f009c0c4827702fd00c630080b8805f569c06b402784ee5e72011c373004617bc1db85fd01ca02b2011c02f1aee009c386889f10a2008c13b836f0bbe59445a98d2f0dc214d49ec80a5015900be011827717a5009eb388d76804735dc0c4817906e6008cb38870c804706240bc8373004602b4af68647112e227442b886b0ea25da4b4f80272d7a00bc9078c04805f0624af68647004602b444e8751050a5a7a013cd4d0a1a035a011c1891aee05e41b995ed0c8e0ad46a685912ce21c3453d889710d65f1200fc37111d1006e04f80a101ba037c52d40198012122429a8019003652a49ff81ab003e1bfc01183c719c613941e080388047006429a801b039e007c37f81ab015e12249ff94a90cde01c400480392bce041c1e58167073a482c680818512a6184200fc66f00120d544d4866f00e2198c03a401b8cc6122400f9529028a19bc00c845d0a6a01c4004802303aa328400d8f19001a48ac1c781d9211e3c3200dc4892a520f540a2802f078223bc36a86ff18e6002c27185530035008e3bc800d078223bc36a836503924f7200fc6630a6a1b849e784f7028a19bc244801908ba01c40048027170a00c478c800d06f2008c5308a711366007c53440318cde13dc0138b8508e612cc00c848908ba05140388009006200dc341860f01e6319c8804037805e1bfc461840107a500c66c181d5007607ba013c009032600860c480a2803f1bb42a54019833652a4336848927fe00641e08021006652a4004934f00e21b8400f86ff073a071c0c3856b01d6544c07b401fa95214d424493ff07aa5df400480710037028c056828b1d0218ec5c280771ce5006624493ff07d6002400c801b091214d4bbe80b11c020a841af8aa0803712249ff85352efa52a400482f907d64b6c01882091c02486402e4019801226a429a977d0326360a006c0371e3a5bb2004c6e109121c0c0138313001a002401a867c80130034101800906261c0c24494f50032006c02f805b21b24ee49ff808109ce1634b4e817914f60ea200dc4890dc21c0c970800c8033122418986e1280a0034b0484890e06)))) (q (q (ReplayFast.packedGroup 6 0x2018c0711cad00be476817f0261008613785dc803f117c3e840178bea366a006c5f92e8d002e005836f001a007c44b8021010e1b9c4f881790e1a029c00b802f12ce018c4aa84ef118900be0108017073e003400f8897001600bc010c035006200340058021003e225c37487090bee27c42fe88ad002e2564369872f2e1a2952010c021122900c601089150042007c456800b00620decb648037003e002c3f480170c2602f406280c30cba1f9c3e39585075500de006801f112e00da018c00d003e225c010803113e200de409892a806302b400b800d003e225c37487090bde0084048863f0f1224d2010c031140e0034005801f112e008400b8a2913e2166c45696c906de191c9c58946804300dc018801f112e26d401089ae806f00c4006801f112e180cb409217136900c6006801f112e28a44f880170da600c4b40804e806302b400b800d003e225c51489f10cea1be4a7d82832122076a017c0a70099007e0188039005e002c00c801e805f011401780370132025441a9373002e282c4bc8375002623e201bc00b06de2522017c02f006d00d61b7800a805f203401a8835005e005c005836f06e2253c00988fc808b002c1b6897e802f27d401b800d076e4e0402f886d0406226442c83df0e1a53b427383d5002e142c0224017801a0edc01b938110da2164a7683d500160e9c0c988990e1a139c05388711076025404c80170baa228c02a4045801a002c1b6897f09d2351a01bc037001500e61b6800a8063002c1b7836d127500be005836d0089005e006800b074e23b40c9400b801a002c02583b7002e00e4b6389aa802f003402583b7008e005c005802f0312017c053803114c9012e017800d0056005c005800d0072012c52a92170bde07344f88a291255012e00b8dd5005d011e0178637001900c633080308073003400580a702f2005c0178a550cc2011a010c00d0dca029c01c4017815a0034005804b001a005c01780950132025c35e86e90dca1b9c4f8802112d605e44c289972bda53acb5e86470a7201646a64021801a1b9c4f886e50dd21af400b802f012a026404b8021134a26d414683910a724d2c28786470cea0edcbbf89ac8043003437389f10dca002c01781790e1a04f402d802114a9016e006870502f6020c0048a8080b35dfc2874055947e4dcc517404ba93602e2023c7090dce27c2018c81313e1008649a8a65041e017a00bc00b005e00340108179014e00c44cb8935002e083c02f802b14c900e60068709145217bc1db81cd13e100860068021005d00c6702802e802f003400580a7005e381452a400b805e225c4358039008e005c435800b270200c201ac09901264f0a018c00d03123acc015842c8017003404880950132024c04b898906ea240c297818701661c7c77a970700161b3c7928f2108a2343425195f900da0a4c86a4017912e20d400680950132005c0258035031200c451940358132024c09e93f32a3248c410c9359006a241c0dd8efd026e0632025c897106a21ac006804b00b201540c44059812a025c5198a4f141e4444360949680ab003400b820310d6215c9c080d706e654644ae93590cc608ea025c63f266e04f4006818900c1005e00b800c808f0034528802b14b9011604a809900a900e644b802f001a01140c4805900b600e413b89290122293c1c8861504de012c1b381a3008d00e644b805900b600340c48895220e203404c80931356293c52a86e904de018402e83790072290c9be8a0e80bb1c9cb19805c80c3240c1ba898880bb191cb9d89f080b700340c4886b0132025c9d7964d273627c4323937714a90166006818912b20dcc0068189131101564bf93731309011644b886b005e01149c0805906e6015202cc89710d600bc0229381106a025404c805900b604f47598a3526e60064513405b805e225c022886b270204f42164059801a00ac4ae4045808a225a02ac13d1a990116435813d149e01149cd95ef14a900be4b788e5005e016a022c00d0132025cb0e80a6805f015401789cf001a026404b8059112e2254435910700ba27549d789cd27ce0de416596330089017602c889710d601541cf89cd2702272202cc00d00aa05e4048870d014e139c4ea80d10012271427489c080ab25bc47289c9001a26643748193005e273c04a8099005a17f43848897106a004c4e1937300322702017c00d00aa25bc017819306e6250402c83fd13a90166006872100aa00bc0c9805911e214cc103402f92de015402c88f10a660244017863f06e625049e7832b0d9605f443e8b3b271202bc1cd402f92de01544e4856d00b223c40068095013227341b99381128221b44388663113220ec4e080a726e600ba02ac05d139201544b7405d801a01744e683b71392017ea4f93d1270101764e2805911e200344e480270046250418986fd00264e244ea89c306f214f41dd4055841e245a014c26f0c824ecc9c4851706f252c431c400d801a00a402a805b91e201661ba896e80ab00341b6801e808b03ec4f8400d801a2644014800d06da2742006c029008a0032027c93f06e625aa006c00d009e0dbc472893a809f0034472896e801b013c00686df00aa016437896652cce15cc137805b06ba1eb202cc055009e003436f8059037e01743d6835d2a3e10742b98b3b0dee09ea02ec26f2a3e107202cc00d009e) (q (ReplayFast.packedGroup 6 0x34ac32382dd22f9005e05c8035005a16c400b80371a55005e00480a3006a00b42d880050dbe00dc00b8f0310aa4b54adb954504de441c6f28de301c252ec39440378012001400092d505f21fd401b948101c500d61b68009014600b400286df007a02e42fa8d471a823be499b95451a86351426a853d10aa441c01a95ff1a3100f6004802d0dbe2d6c77c403592ea08bc0268ef2800f02e401a83a7064a16c4af18006806b080c05c8009014617d41d3802d000a0cc41b68f0327de56dca6e93e710aa351c6a2837903f100ce2409482805b02e4051802d2f3a00cc6a18c750012000427380050dbe082c2fa8377169a55146a297951a8100ce00293370a2100b6bce8009000202e427c80090002028c10c820f0bea0dcc65b84a500661c3c016900a80674034016c13b00d10036695864d2ae60b8c1bc93e7062600346a6401d86f6388c05c4005803a00b405680051a56190c3c7402d8d1e007400280091a5600ccbce86411a9a028c3258021005a21b4435885911025ec4a7696d90a720bb422d868b001d00b6019801d000a5e743208d4d0c9600b40514033803a2132016c30f1e06010c26e402b9bbe11846f2401d803a028a010c5ff01710076002979d000a00ec32080051946002438e97c7015a192c00e80050172083c2ff891b2e522af412f8f03080e10240208de2803b00146ef80090e3a5f1c05686411c66192c00e88812c5602e200ec8572d0602e2002c0090002001400e86411a9a38cc05180b9004213f4721802b00d10086004871d003a5f1c05680a3000a190400580b90bfe35341078e3304ee000436f84731cba11841ba80210e1e56ac84c8fbb052a0a6c14f90c321a23fe415682650e550086844829b159e4314ad58faa803b02e40518219003a083c0028009000200846608cb50c7e02b42ff802d08e632ecb9f96de805b002427e8069196e00ae09d803880430dcc00ec005001200046a68c750c7e082c05680a3043217fc00e83e705da123c843401d806a0022002c0b9000a007405685ff0145007600486130002139c38e86df2f8e028c02380090e3a5f1c28840058c26002c004871d004202b4be380a301720864106802b0c0a5e1c03495ab07663e3c482873d000a40340b4904f23c64d3c00e96e10065001600491eb000a1292015c0090016008405680b90e3a5f1c10c80a3041a00ac00480010e1e02e4ad583b302222412015d08d00e61aac6af402789f60002010c0210172002400084e700e2028c4268a09041e0dd41b98b9b198e0c4405f80312f2a13e472440218146192c00580b900423464107891b157a097c2038db508120dd46dc804116c9008605c85910c961bb401083790e4e5d0c2a588ad041e215c4358d410c3653b2010c0b90012000427380210d8a0c2c1868d4106c65e4412f8d4305b613f46a340218dda1c7400480211a8200ac013853912d2108c15e402b8b22192c00093d328320bb427e8dd2804f350420384091a8a14843df847f05da0d6a010c6ed0b22192c347871d041e5a0c3f58abd2f7e21541ba84070a721d3423f85030a422e3460381d91c9500661d380190c261a3c39085b10d06192c004806f0c5e182c0dc8079022242fc11682270456012c1c187dd12350066375864b007a3184a2e400b810a00260058019001218fc320828b027a5e72004c00b005a009c0048895220e225c42b8021008a1c84015801900161de413780a3004e4f9c0268379045e0fb410181790b55009e00c8021008a1c84005828b016a009a026c0af01624f9c189839b2766220c0c187128043002c00c80212f390116016889280770db4199402d80320084005402b8016006478180218056028a00cc021003223ec00580210032028c1088009112e215c1db807a8043002c05182110012225c42b8071076e213473d802d293d006601d800b014608440048895220e225c43580190626382c6a58857076e53b4372889d0ea2350417694af004100ee051800b0032164437296550155008611a80ac8033002c37280a3042235341b683731bd633047598e510032390cb698068801f01146a3400b9aa2589c6a8861d03b2002c08c8e7900e23a04730804d015a38dc70e803b1ca9002e0388e810146013405681d91cc2354450189ff027a3714b6083a704ee09bc11b86411552080c0108e73001e002a01dc03b288501366c1835303b2360c1a9804d1caa39843368a811052391c74096e30a7d01366a896c11aa2360c321803b2e0e187201dcd510a9a15742af85610c3a061c297803b03aa248a016c20f0155009e0518027155600b2007c5f1001d00be2cd87b50f42199436f91752f0e2024b0a80892b69008e2998f02801305e404386e7242e013c00480231762277402780bb0047013c0048179242e00bc026802f009e00240bc870d242e13bc5568023161900be028804f00121b840174051809e0024bce404f82f21c34027865b11da05e490b804f0e1a01442768ac280a305e490b8d7502f2485cb68804f809e021c37381790e1a485c3828caf02a60e546fd856906ea212c18980c8809f05e490b817b1a721c32026cecd004633fa025c20f1a3100ce0518163005a01a4093811b0066007417e841709f2042a005c00b0575011e2f58118808b59ac6a7403987b6083c05b86c30d8a16b4b5a8398806f468c028403589f2) (ReplayFast.packedGroup 5 0x101cb5f40198a7a00ca00bc01700e233ba00bcedd01720db4198837b074e003400280092f3a3c0c0518017015a45d4a6e866d09ce35146a182ed04e5005e1b6809b0bfe22c43a88387011e58aa006c00311c601c400680031dda000c7208d4b001200042738e751cb6001436f95451c9e01a4008c13b0a7d0036002933700063bb2003c009010a36ea001c00d000623ec05c80a3000e195c0068011001202144af802d000a17d4431801905f202b2008cf03001b001c001802d0b620044006801d002e195c44d907c802f000c00680a3017217d400b800d0146004405c820f005a000c00e85f5000e0db40458dea803b002417c834f1bf9005e004800529ba35346a280090146001436f8aab0cda35041768832801b00442d88071005a000c0038009015a1a0c4fc80b9002e0d3c006836d002200242d88003000e01c434189f9015a005c1a7800519221b7caa28028802f00240028c91015a11cc870800f06da02140154011801200146488017000600440568007003600740149337006238cc7158e2d1a8238a42cb853d09020094b434031801200042738071000616c44fc80ad000e00c47288e5d0a7a384429d4031815a165c0188e4b018202e2018c5971c3a02746a38e3d10da120443940299bd6378c6f28e1d1bbd007600e800680370014a6e8008802f000c00880ad000e001400486df1b8236d46488dbb1c3a55146dc4011800e001400486df29ba005c6dc80110a7a2aac6dd401180120014a6e80171b72001c00886570146163c37594e5081236d200bc0070022195c004802d0172028c2fa800529ba08b4431806b00920be46f18c910a7a3792008c009005a000c05c80a3000a53746e08e510cc6390c2408cf51a99001e0388d15000e01c40018e7b0b2e001400486df2a8a354c0188085266e32446e38e491cc61204bae88232cfe01a2003c07100a5000e03880031aa6000c038928f000601c46a980090002139c051858f000a1b7c0038b9b2a8a4cdc0188e490aea12049118823010a5d746e34007800601c411c4003800e02b4326802d000658cc456885701465804432848280070044003802d00e216c41bc856d001209bc001939711a60d9c07382c72b52566c59d80570f322fa2008c007015a00b42d88011002e02e40068486802f004401680090dbe0db46f28b5b1e05004605180090002001c27d80711c5a02b46a380090002139c2d884f900d2004409d894a800f00b403880050012001c96a801b03ed001e00480050dbe00b438f80a3017217d400b800704061bac9f78855220e00d49f3831300460de40148de50e52378a01ac8610faa028c0168dab03fa))) (q (ReplayFast.packedGroup 4 0x14fc65c400380d201c40018e75001a393c7208d4b1cb60334008400d801a063c009cf03001f002c000400d800a002436f800d2a8a2d32006c00100160db400d8b748003028c03480090026000400286df001e13e400b9545001a004c05c807106e6006409d8e491c7a36dc65b8e3b1c521bb429e801d015a5ccc2ff8e1d22ce03ec721401d9b6e1bb40048605007e4f1c72186470b221024a7240198012004c05c820f0002139c03880190072392471e8db71c765b6c29e801e803338ac6da8e2d1c522794b3f40178026002400084f90172003c17e837512be151418680b71711003e0098009000213e40098d191a8e00340388009002e5e1ca65801905fa052c8a49205001e40a200cc013000a002496a800109ce28041768473001e307200bcd530dda350c00480b90002139c00286df002e55146a28d4105da14f49118fdf1046101c20491071a9a0f5c3924017801200043878d4300d2139c17e814b07ce0bb40b8903704ae0ecc8114013802e3c0400b80131bc214d400ac00525aa0022009c0171a5636ac6f280711be20034051893d061a1bb400987cd0029004e009883710da006c6f180192ce65b3c1bc840702e60d9c469825f1bd6525c6ef40158dda24f4009885910e6033c24f96da802716342c88deb00261cbc00a8de30c8e) (q (ReplayFast.packedGroup 3 0x419280031a8e0db40038de4800701c40018d53001e00ea001c0010012000c0428c1e8007003400080190006002c5f94003800200240428017000602b400c800d06da00a2001c019000600248ba806909ce004200bc003001200bc0008009002e021478140178a7a005c00180fb00064bfc0518001015a0014010826f27ce0134152837906d5006600b800301460034000800912ea351429e80191df2006c017859b271609bc02693e7253e02b432380b906f20b5c2ff837c803700346a280a31a9a2adc1768d4108123f7a00cc0010032002200bc00d0002002400b979f003302146954017af5601a409d84eb06e6) (ReplayFast.packedGroup 0 0x400480270002008c00a40018002001499b80128003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40326 : (runProg 6 (evenMask 217) (s40326,get4 s40326 0) p40326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h80 h84 h90 h93 h100 h102 h107 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40326 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,Z7044,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z4506 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1805 107),(R (R Z5081 u84 84) u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2681,Z5616,Z2681,Z2681⟩⟩,⟨⟨(R Z164 u36 36),Z3827,Z7519,(R Z164 u36 36)⟩,⟨Z1082,(R Z4744 u76 76),Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z5203 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2869,(R (R Z5707 u36 36) u100 100),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z363 71),Z4091,Z7848,(R u71 Z363 71)⟩,⟨(R Z1230 u84 84),(R (R Z4877 u76 76) u114 114),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2295,(R Z5298 u114 114),Z2295,Z2295⟩,⟨(R u121 Z3059 121),Z6090,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z629,(R Z4276 u90 90),Z629,Z629⟩,⟨Z1572,Z4986,Z1572,Z1572⟩,⟨(R u80 Z2489 80),(R Z5395 u90 90),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3415,Z6760,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3696,Z7105,(R u65 Z23 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4563,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1923,(R (R (R (R Z5127 u36 36) u84 84) u100 100) u102 102),Z1923,Z1923⟩,⟨(R (R Z2744 u54 54) u61 61),Z5647,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,Z7584,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R Z4774 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2151,(R Z5236 u102 102),Z2151,Z2151⟩,⟨Z2908,Z5764,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4147 u84 84) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1305 30),(R Z4911 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2342 u125 125),(R Z5322 u90 90),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3211,Z6246,Z3211,Z3211⟩⟩,⟨⟨Z683,(R Z4327 u102 102),Z683,Z683⟩,⟨(R u93 Z1594 93),(R (R Z5006 u102 102) u114 114),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2550 121),(R Z5413 u90 90),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3489,Z6835,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,Z7161,(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z4649 u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5147 u84 84) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2807 126),(R (R Z5667 u36 36) u100 100),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3980 u76 76) u84 84),Z7641,(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R (R Z4797 u76 76) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2219 107),(R (R Z5254 u36 36) u100 100),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z2945 57),(R Z5824 u114 114),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z461,Z4203,Z461,Z461⟩,⟨Z1386,Z4932,Z1386,Z1386⟩,⟨Z2409,(R (R (R (R Z5352 u36 36) u90 90) u100 100) u102 102),Z2409,Z2409⟩,⟨Z3319,(R Z6542 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4431,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1689 65),Z5037,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2637,(R (R Z5450 u36 36) u100 100),Z2637,Z2637⟩,⟨Z3546,Z6885,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3784,Z7267,Z87⟩,⟨(R Z1044 u29 29),Z4716,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2044,(R (R Z5180 u84 84) u114 114),Z2044,Z2044⟩,⟨Z2850,(R (R Z5691 u36 36) u100 100),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z327 71),(R Z4046 u76 76),(R Z7762 u28 28),(R u71 Z327 71)⟩,⟨Z1195,(R (R (R Z4846 u36 36) u76 76) u100 100),Z1195,Z1195⟩,⟨(R u107 Z2239 107),Z5273,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5861 u114 114),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4247,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1490 93),(R Z4951 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u107 Z2440 107),(R (R Z5370 u90 90) u102 102),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3357,Z6734,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4482 u36 36) u100 100),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1732,(R (R Z5062 u84 84) u102 102),Z1732,Z1732⟩,⟨Z2659,(R (R Z5588 u36 36) u100 100),Z2659,Z2659⟩,⟨Z3610,Z6909,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3670,Z7084,(R u1 Z9 1)⟩,⟨Z873,(R (R Z4512 u36 36) u100 100),Z873,Z873⟩,⟨Z1879,(R (R Z5085 u84 84) u90 90),Z1879,Z1879⟩,⟨(R (R Z2714 u84 84) u114 114),Z5629,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3831,(R Z7526 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u30 Z1090 30),(R Z4748 u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5207 u90 90),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2875,(R Z5725 u102 102),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z367 71),Z4114,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1234 u84 84),(R (R Z4890 u76 76) u114 114),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5303,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6130 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4291 u90 90) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1579 u29 29),(R (R (R Z4991 u36 36) u100 100) u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u80 Z2498 80),(R Z5399 u90 90),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3427,Z6801,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R Z7132 u28 28),(R u65 Z27 65)⟩,⟨Z922,Z4582,Z922,Z922⟩,⟨Z1937,(R (R (R (R Z5132 u36 36) u84 84) u100 100) u114 114),Z1937,Z1937⟩,⟨Z2752,(R (R (R Z5653 u36 36) u100 100) u102 102),Z2752,Z2752⟩⟩,⟨⟨Z269,Z3880,(R Z7590 u28 28),Z269⟩,⟨(R Z1128 u94 94),(R Z4779 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5241 u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2916,Z5771,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z430 65),(R Z4163 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R Z4917 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),(R Z5326 u90 90),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6366,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4346 u114 114),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u30 Z1608 30),(R Z5010 u102 102),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5417 u90 90),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3503,(R Z6841 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z7168,(R u1 Z44 1)⟩,⟨Z974,Z4667,Z974,Z974⟩,⟨(R u71 Z2010 71),(R Z5153 u84 84),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2826,(R (R Z5671 u36 36) u100 100),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3988 u76 76) u90 90),(R Z7695 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z4826 u36 36) u76 76) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2223 107),(R Z5258 u102 102),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z2949 121),(R Z5839 u114 114),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4211 u102 102),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1391,(R Z4937 u90 90),Z1391,Z1391⟩,⟨(R Z2423 u43 43),(R (R (R (R Z5357 u36 36) u90 90) u100 100) u114 114),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3325,(R Z6558 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z748 71),(R Z4447 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5044 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,(R Z5456 u102 102),Z2644,Z2644⟩,⟨Z3563,Z6890,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R Z7322 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1051 93),Z4724,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2053 u36 36),(R Z5188 u84 84),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2854,(R (R (R Z5695 u36 36) u100 100) u114 114),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z331 71),(R Z4059 u90 90),Z7804,(R u71 Z331 71)⟩,⟨Z1205,(R (R Z4852 u76 76) u102 102),Z1205,Z1205⟩,⟨Z2254,Z5285,Z2254,Z2254⟩,⟨(R u57 Z3022 57),Z5869,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,(R Z4254 u90 90),Z548,Z548⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z4956,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u107 Z2446 107),(R Z5375 u90 90),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3375,Z6739,Z3375,Z3375⟩⟩,⟨⟨Z811,(R (R (R Z4490 u36 36) u100 100) u114 114),Z811,Z811⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5067 u84 84) u114 114),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2663,(R (R Z5593 u36 36) u100 100),Z2663,Z2663⟩,⟨Z3615,Z6926,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7096,(R u1 Z15 1)⟩,⟨Z882,(R (R Z4532 u102 102) u114 114),Z882,Z882⟩,⟨Z1897,(R (R (R Z5090 u36 36) u84 84) u100 100),Z1897,Z1897⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z5634,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩⟩,⟨⟨Z194,Z3840,Z7543,Z194⟩,⟨Z1106,(R (R (R Z4752 u76 76) u84 84) u90 90),Z1106,Z1106⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5214,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2884,(R Z5737 u102 102),Z2884,Z2884⟩⟩,⟨⟨Z387,(R (R Z4126 u84 84) u90 90),Z387,Z387⟩,⟨(R u57 Z1251 57),(R Z4900 u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2323,Z5309,Z2323,Z2323⟩,⟨(R Z3118 u128 128),Z6166,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z657,(R Z4307 u90 90),Z657,Z657⟩,⟨(R u93 Z1583 93),(R (R (R Z4996 u36 36) u100 100) u114 114),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2512 57),(R (R Z5403 u90 90) u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3441,Z6805,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,Z7146,(R u65 Z31 65)⟩,⟨Z938,Z4623,Z938,Z938⟩,⟨Z1977,(R (R (R Z5136 u36 36) u84 84) u100 100),Z1977,Z1977⟩,⟨Z2761,(R (R (R Z5658 u36 36) u100 100) u102 102),Z2761,Z2761⟩⟩,⟨⟨Z290,Z3884,(R Z7594 u28 28),Z290⟩,⟨(R u7 Z1137 7),(R (R Z4786 u76 76) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2175,Z5245,Z2175,Z2175⟩,⟨(R Z2925 u128 128),(R Z5776 u114 114),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z443,(R Z4176 u84 84),Z443,Z443⟩,⟨Z1370,(R Z4921 u90 90),Z1370,Z1370⟩,⟨(R u126 Z2386 126),(R Z5344 u90 90),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3257,Z6422,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z719 7),Z4362,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1640 80),(R Z5015 u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2613,Z5439,Z2613,Z2613⟩,⟨Z3512,Z6852,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R Z7217 u28 28),(R u65 Z64 65)⟩,⟨Z982,(R Z4683 u114 114),Z982,Z982⟩,⟨(R u71 Z2018 71),(R (R Z5166 u84 84) u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2832,(R (R Z5683 u36 36) u100 100),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z318 71),(R Z4010 u76 76),Z7725,(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z4837 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2228 107),(R Z5263 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 Z2955 121),Z5847,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4222,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4942 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2430,(R (R (R Z5361 u36 36) u90 90) u100 100),Z2430,Z2430⟩,⟨Z3335,Z6626,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z788 80),Z4463,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u65 Z1704 65),Z5051,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2648,Z5469,Z2648,Z2648⟩,⟨Z3569,Z6894,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,Z7496,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1064 93),Z4732,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2076,(R Z5193 u90 90),Z2076,Z2076⟩,⟨Z2859,(R (R Z5699 u36 36) u100 100),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z335 7),Z4071,Z7814,(R u7 Z335 7)⟩,⟨Z1210,(R (R Z4858 u76 76) u102 102),Z1210,Z1210⟩,⟨(R (R Z2264 u36 36) u43 43),Z5289,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R u121 Z3045 121),(R Z5990 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4266 u36 36) u90 90) u100 100),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z4963,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5379 u90 90),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3382,Z6743,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4495 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5071 u84 84),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2667,(R (R Z5597 u36 36) u100 100),Z2667,Z2667⟩,⟨Z3633,Z6980,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,Z7101,(R u65 Z19 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4548 u102 102),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1919 u102 102),(R (R Z5121 u84 84) u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2738,(R Z5639 u114 114),Z2738,Z2738⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,Z7559,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z4767 u76 76) u84 84),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z5219,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5746 u102 102),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4140 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z4905 u84 84) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2332,(R (R (R Z5315 u36 36) u90 90) u100 100),Z2332,Z2332⟩,⟨(R u126 Z3204 126),Z6202,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z4319,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1589,(R (R Z5000 u36 36) u100 100),Z1589,Z1589⟩,⟨(R u57 Z2525 57),(R (R Z5407 u90 90) u114 114),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3447,Z6814,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z7155,Z35⟩,⟨Z956,Z4642,Z956,Z956⟩,⟨(R u7 Z1987 7),(R (R Z5143 u84 84) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2769 u125 125),(R (R (R Z5662 u36 36) u100 100) u102 102),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z297 u102 102),(R Z3974 u76 76),Z7621,(R Z297 u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z4792 u76 76) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R (R Z5250 u36 36) u100 100),Z2186,Z2186⟩,⟨(R Z2930 u128 128),Z5783,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z454,(R Z4190 u90 90),Z454,Z454⟩,⟨Z1376,(R Z4926 u102 102),Z1376,Z1376⟩,⟨Z2401,(R Z5348 u90 90),Z2401,Z2401⟩,⟨(R (R Z3261 u125 125) u128 128),Z6474,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4422 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5019,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,(R (R Z5446 u36 36) u100 100),Z2629,Z2629⟩,⟨Z3521,Z6874,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R Z7250 u28 28),(R u65 Z68 65)⟩,⟨(R Z992 u28 28),Z4702,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2023 71),(R Z5174 u84 84),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2839,(R (R (R Z5687 u36 36) u100 100) u114 114),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z322 71),(R Z4023 u76 76),(R Z7749 u28 28),(R u71 Z322 71)⟩,⟨Z1183,(R (R (R Z4842 u36 36) u76 76) u100 100),Z1183,Z1183⟩,⟨(R u107 Z2234 107),Z5269,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z2962 121),(R Z5855 u114 114),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,(R Z4231 u114 114),Z514,Z514⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4947 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2435,(R (R Z5366 u90 90) u102 102),Z2435,Z2435⟩,⟨Z3351,Z6723,Z3351,Z3351⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4470 u36 36) u100 100) u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1720,(R (R Z5057 u84 84) u90 90),Z1720,Z1720⟩,⟨Z2655,(R Z5495 u114 114),Z2655,Z2655⟩,⟨Z3577,Z6898,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z155,Z3823,Z7500,Z155⟩,⟨Z1077,(R (R (R Z4739 u36 36) u76 76) u100 100),Z1077,Z1077⟩,⟨(R Z2080 u102 102),(R Z5198 u90 90),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2864,(R (R Z5703 u36 36) u100 100),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z341 7),(R Z4079 u102 102),Z7822,(R u7 Z341 7)⟩,⟨Z1223,(R Z4864 u76 76),Z1223,Z1223⟩,⟨(R u107 Z2271 107),Z5293,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u121 Z3055 121),(R Z6062 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z624 u29 29),(R (R Z4271 u90 90) u102 102),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨Z1553,Z4981,Z1553,Z1553⟩,⟨Z2481,(R (R Z5391 u90 90) u114 114),Z2481,Z2481⟩,⟨Z3388,Z6751,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4502 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2673,Z5609,Z2673,Z2673⟩,⟨Z3644,Z7029,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z7055,(R u1 Z5 1)⟩,⟨Z864,(R (R Z4508 u36 36) u100 100),Z864,Z864⟩,⟨(R u107 Z1808 107),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2684,Z5625,Z2684,Z2684⟩⟩,⟨⟨(R Z165 u36 36),Z3828,Z7520,(R Z165 u36 36)⟩,⟨(R u30 Z1084 30),(R (R Z4745 u76 76) u114 114),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2093 57),(R Z5204 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2872,(R (R Z5711 u102 102) u114 114),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z364 71),(R Z4099 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1231 u84 84),(R (R Z4883 u76 76) u114 114),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2306,(R Z5299 u114 114),Z2306,Z2306⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6094,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4282 u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1574 u29 29),Z4987,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2491,(R Z5396 u90 90),Z2491,Z2491⟩,⟨Z3422,Z6793,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3707,Z7120,(R u65 Z24 65)⟩,⟨Z917,(R Z4567 u114 114),Z917,Z917⟩,⟨Z1925,(R (R (R Z5128 u36 36) u84 84) u100 100),Z1925,Z1925⟩,⟨(R Z2745 u61 61),Z5648,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z247,Z3866,Z7586,Z247⟩,⟨(R Z1124 u94 94),(R Z4776 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5237,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2910,(R Z5768 u114 114),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4148 u84 84) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4914 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2344 u125 125),(R Z5323 u90 90),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3231,(R Z6254 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z687,Z4331,Z687,Z687⟩,⟨(R u93 Z1595 93),(R Z5007 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2551 121),(R Z5414 u90 90),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3498,Z6837,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,Z7163,(R u1 Z40 1)⟩,⟨Z969,(R Z4651 u114 114),Z969,Z969⟩,⟨(R u7 Z1996 7),(R Z5149 u84 84),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2813 126),(R (R Z5668 u36 36) u100 100),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3982 u76 76),Z7680,(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R (R Z4798 u76 76) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2220 107),(R (R Z5255 u36 36) u100 100),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z2946 57),(R Z5825 u114 114),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z462,(R (R Z4205 u36 36) u100 100),Z462,Z462⟩,⟨Z1388,Z4933,Z1388,Z1388⟩,⟨Z2411,(R (R (R Z5353 u36 36) u90 90) u100 100),Z2411,Z2411⟩,⟨Z3321,(R Z6546 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),Z4439,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5038,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2640,(R (R Z5451 u36 36) u100 100),Z2640,Z2640⟩,⟨Z3547,Z6887,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3786,Z7278,Z88⟩,⟨Z1046,Z4717,Z1046,Z1046⟩,⟨Z2046,(R (R Z5181 u84 84) u114 114),Z2046,Z2046⟩,⟨Z2851,(R (R Z5692 u36 36) u100 100),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z328 71),(R Z4052 u84 84),(R Z7764 u28 28),(R u71 Z328 71)⟩,⟨Z1200,(R (R (R Z4847 u36 36) u76 76) u100 100),Z1200,Z1200⟩,⟨(R u107 Z2240 107),Z5274,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3018,Z5864,Z3018,Z3018⟩⟩,⟨⟨(R u107 Z535 107),Z4248,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z4953,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2441,(R (R Z5371 u90 90) u102 102),Z2441,Z2441⟩,⟨Z3359,Z6735,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4483 u36 36) u100 100),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1734 u36 36),(R Z5063 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2660,(R (R Z5590 u36 36) u100 100),Z2660,Z2660⟩,⟨Z3611,Z6911,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R Z7085 u28 28),(R u1 Z12 1)⟩,⟨Z875,(R Z4523 u102 102),Z875,Z875⟩,⟨Z1885,(R (R Z5086 u84 84) u90 90),Z1885,Z1885⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z5630,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3833,(R Z7527 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨(R u30 Z1093 30),(R Z4749 u76 76),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2115 121),Z5209,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2876,(R (R Z5726 u102 102) u114 114),Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4115,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1235,(R (R Z4892 u76 76) u114 114),Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),Z5305,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6134,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4292 u90 90) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1580 93),(R (R Z4992 u36 36) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2501 u128 128),(R Z5400 u90 90),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3428,Z6802,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R Z7133 u28 28),(R u65 Z28 65)⟩,⟨Z924,Z4583,Z924,Z924⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5133 u36 36) u84 84) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2755,(R (R (R Z5655 u36 36) u100 100) u102 102),Z2755,Z2755⟩⟩,⟨⟨Z270,Z3881,(R Z7591 u28 28),Z270⟩,⟨Z1129,(R Z4782 u76 76),Z1129,Z1129⟩,⟨Z2166,Z5242,Z2166,Z2166⟩,⟨Z2917,Z5772,Z2917,Z2917⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4167 u84 84) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R Z4918 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),(R (R (R Z5340 u36 36) u90 90) u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6390,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4347 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5011 u102 102),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5431 u36 36) u100 100),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3505,(R Z6843 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7205 u28 28),(R u1 Z45 1)⟩,⟨Z976,Z4668,Z976,Z976⟩,⟨(R u71 Z2012 71),(R Z5154 u84 84),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2827,(R (R Z5680 u36 36) u100 100),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4002 u36 36) u76 76) u100 100),Z7708,(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z4831 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2224 107),(R Z5260 u102 102),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z2951 121),(R Z5840 u114 114),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4213,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1392,(R Z4939 u90 90),Z1392,Z1392⟩,⟨(R Z2426 u43 43),(R (R (R Z5358 u36 36) u90 90) u100 100),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3326,(R Z6562 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),(R Z4448 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z5046 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z5460 u102 102),Z2645,Z2645⟩,⟨Z3564,(R Z6891 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,Z7337,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,Z4727,Z1053,Z1053⟩,⟨Z2054,(R Z5190 u84 84),Z2054,Z2054⟩,⟨Z2855,(R (R (R Z5696 u36 36) u100 100) u114 114),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z332 71),(R Z4060 u90 90),Z7808,(R u71 Z332 71)⟩,⟨Z1206,(R (R (R Z4853 u76 76) u102 102) u114 114),Z1206,Z1206⟩,⟨Z2255,(R Z5286 u114 114),Z2255,Z2255⟩,⟨(R u57 Z3029 57),Z5870,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z550,(R Z4255 u90 90),Z550,Z550⟩,⟨(R (R u93 Z1499 93) u125 125),Z4959,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2451,(R (R Z5376 u90 90) u114 114),Z2451,Z2451⟩,⟨Z3376,Z6740,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4491 u36 36) u100 100) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5068 u84 84),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2664,(R (R Z5594 u36 36) u100 100),Z2664,Z2664⟩,⟨Z3619,Z6951,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R Z7097 u28 28),(R u1 Z16 1)⟩,⟨Z884,(R Z4539 u102 102),Z884,Z884⟩,⟨Z1908,(R (R (R Z5115 u36 36) u84 84) u100 100),Z1908,Z1908⟩,⟨Z2719,Z5636,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,Z7544,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R (R (R Z4756 u36 36) u76 76) u84 84) u100 100),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5215,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2885,(R (R Z5739 u102 102) u114 114),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4128 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4901 u76 76),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2325,Z5310,Z2325,Z2325⟩,⟨(R Z3119 u128 128),Z6182,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4308 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1584,(R (R Z4997 u36 36) u100 100),Z1584,Z1584⟩,⟨(R u57 Z2515 57),(R (R Z5404 u90 90) u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3443,Z6807,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,Z7147,(R u65 Z32 65)⟩,⟨Z940,(R Z4627 u114 114),Z940,Z940⟩,⟨(R u7 Z1981 7),(R (R (R Z5137 u36 36) u84 84) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2764,(R (R (R Z5659 u36 36) u100 100) u102 102),Z2764,Z2764⟩⟩,⟨⟨Z294,Z3885,(R Z7595 u28 28),Z294⟩,⟨(R u7 Z1139 7),(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,Z5246,Z2177,Z2177⟩,⟨(R Z2926 u128 128),(R Z5777 u114 114),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z450,(R Z4184 u84 84),Z450,Z450⟩,⟨Z1372,Z4922,Z1372,Z1372⟩,⟨(R u126 Z2390 126),(R Z5345 u90 90),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6430,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4364,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1649 80),Z5016,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2619,Z5442,Z2619,Z2619⟩,⟨Z3515,Z6857,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,Z7223,(R u65 Z65 65)⟩,⟨Z983,(R Z4688 u114 114),Z983,Z983⟩,⟨(R u71 Z2019 71),(R Z5170 u84 84),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2833,(R (R Z5684 u36 36) u100 100),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z319 71),(R Z4012 u76 76),Z7732,(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z4838 u36 36) u76 76) u100 100) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2230 107),(R Z5264 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z2956 121),Z5848,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,Z4223,Z493,Z493⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4944 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2432 107),(R (R (R Z5362 u36 36) u90 90) u100 100),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3337,Z6650,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z794 80),Z4464,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1706,Z5052,Z1706,Z1706⟩,⟨Z2649,Z5472,Z2649,Z2649⟩,⟨Z3570,Z6895,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3818,Z7497,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1067 93),(R Z4734 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5195 u90 90),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2860,(R (R Z5700 u36 36) u100 100),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4074 u36 36) u100 100),Z7818,(R u7 Z337 7)⟩,⟨Z1212,(R Z4860 u76 76),Z1212,Z1212⟩,⟨(R (R Z2266 u36 36) u43 43),Z5290,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨(R u121 Z3046 121),Z6030,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R (R (R Z4267 u36 36) u90 90) u100 100),Z599,Z599⟩,⟨(R u62 (R u30 Z1518 30) 62),Z4965,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5380 u90 90),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3384,Z6744,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4498 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5072 u84 84),Z1765,Z1765⟩,⟨Z2668,(R Z5600 u102 102),Z2668,Z2668⟩,⟨Z3635,Z6990,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,Z7102,(R u65 Z20 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4551 u102 102),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1920 u102 102),(R Z5123 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5641 u114 114),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,Z7566,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R (R Z4768 u76 76) u90 90),Z1115,Z1115⟩,⟨Z2136,Z5220,Z2136,Z2136⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5747 u102 102),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4142 u36 36) u84 84) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z4908 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2334,(R (R Z5316 u90 90) u102 102),Z2334,Z2334⟩,⟨(R u126 Z3205 126),Z6206,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4321 u36 36) u100 100),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u93 Z1590 93),(R (R Z5001 u36 36) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2544 121),(R Z5408 u90 90),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3449,Z6816,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,Z7156,(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z4643,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5144 u84 84) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2770 u125 125),(R (R Z5664 u36 36) u100 100),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z298 u102 102),(R Z3975 u76 76),Z7622,(R Z298 u102 102)⟩,⟨(R u7 Z1146 7),(R (R (R Z4793 u76 76) u90 90) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R (R Z5251 u36 36) u100 100),Z2187,Z2187⟩,⟨(R u57 Z2939 57),Z5785,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z456,(R Z4191 u90 90),Z456,Z456⟩,⟨Z1377,Z4927,Z1377,Z1377⟩,⟨Z2403,(R Z5349 u90 90),Z2403,Z2403⟩,⟨(R Z3263 u125 125),Z6490,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4423 u36 36) u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1666 1),Z5020,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2630,(R (R Z5447 u36 36) u100 100),Z2630,Z2630⟩,⟨Z3524,Z6876,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R Z7253 u28 28),(R u65 Z69 65)⟩,⟨(R Z994 u28 28),Z4704,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2030,(R Z5176 u84 84),Z2030,Z2030⟩,⟨Z2840,(R (R Z5688 u36 36) u100 100),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4028 u76 76) u114 114),(R Z7752 u28 28),(R u71 Z324 71)⟩,⟨Z1189,(R (R (R (R Z4843 u36 36) u76 76) u100 100) u114 114),Z1189,Z1189⟩,⟨(R u107 Z2236 107),Z5270,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z2963 121),(R Z5857 u114 114),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4232 u114 114),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1484 93),(R Z4948 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2437,(R (R (R Z5367 u90 90) u102 102) u114 114),Z2437,Z2437⟩,⟨Z3352,Z6725,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4472 u36 36) u100 100) u102 102),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1729,(R Z5058 u84 84),Z1729,Z1729⟩,⟨Z2656,Z5502,Z2656,Z2656⟩,⟨Z3579,Z6899,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z158,Z3824,Z7510,Z158⟩,⟨(R u30 Z1078 30),(R (R Z4740 u76 76) u102 102),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2081 u100 100),(R Z5200 u90 90),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2865,(R (R Z5704 u36 36) u100 100),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z344 7),Z4082,Z7834,(R u7 Z344 7)⟩,⟨Z1224,(R Z4865 u76 76),Z1224,Z1224⟩,⟨(R u107 Z2274 107),Z5294,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6066,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4272 u90 90) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1560,Z4983,Z1560,Z1560⟩,⟨(R u80 Z2484 80),(R Z5392 u90 90),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3390,Z6753,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4503 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R (R Z5077 u84 84) u90 90) u102 102),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2675,(R Z5611 u114 114),Z2675,Z2675⟩,⟨Z3645,Z7040,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z7065,(R u1 Z6 1)⟩,⟨Z866,(R (R Z4510 u36 36) u100 100),Z866,Z866⟩,⟨(R Z1814 u100 100),(R (R Z5083 u84 84) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2697,(R Z5626 u114 114),Z2697,Z2697⟩⟩,⟨⟨(R Z166 u36 36),Z3829,Z7521,(R Z166 u36 36)⟩,⟨(R u30 Z1087 30),(R Z4746 u76 76),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2100 57),(R Z5205 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2873,(R Z5713 u102 102),Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4100 u114 114),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1232,(R Z4884 u76 76),Z1232,Z1232⟩,⟨Z2310,(R Z5301 u114 114),Z2310,Z2310⟩,⟨Z3071,Z6098,Z3071,Z3071⟩⟩,⟨⟨Z632,(R Z4283 u90 90),Z632,Z632⟩,⟨(R Z1577 u29 29),Z4989,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u80 Z2493 80),(R (R Z5397 u90 90) u114 114),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3424,Z6795,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,Z7124,(R u65 Z25 65)⟩,⟨Z919,Z4573,Z919,Z919⟩,⟨Z1928,(R (R (R Z5130 u36 36) u84 84) u100 100),Z1928,Z1928⟩,⟨Z2748,Z5649,Z2748,Z2748⟩⟩,⟨⟨Z267,Z3868,(R Z7588 u28 28),Z267⟩,⟨(R Z1126 u94 94),(R Z4777 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5239,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2911,Z5769,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z427 65),(R Z4150 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R (R Z4915 u84 84) u114 114),Z1341,Z1341⟩,⟨(R Z2345 u125 125),(R Z5324 u90 90),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6270,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z689 80),Z4339,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1604,(R Z5008 u102 102),Z1604,Z1604⟩,⟨(R Z2556 u114 114),(R Z5415 u90 90),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3500,Z6838,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7165,(R u1 Z41 1)⟩,⟨Z971,Z4659,Z971,Z971⟩,⟨(R u7 Z1997 7),(R Z5150 u84 84),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2821 u102 102) u114 114),(R (R Z5669 u36 36) u100 100),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩⟩,⟨⟨(R u7 Z310 7),(R Z3983 u76 76),(R Z7692 u28 28),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4801 u36 36) u76 76) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2221 107),(R (R Z5256 u36 36) u100 100),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z2947 57),(R Z5827 u114 114),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,(R (R Z4206 u36 36) u100 100),Z473,Z473⟩,⟨Z1389,Z4935,Z1389,Z1389⟩,⟨Z2417,(R (R (R Z5355 u36 36) u90 90) u100 100),Z2417,Z2417⟩,⟨Z3322,(R Z6550 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),Z4443,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5041,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2642,(R (R Z5452 u36 36) u100 100),Z2642,Z2642⟩,⟨Z3550,Z6888,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,Z7283,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u29 29),Z4719,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2050,(R Z5184 u84 84),Z2050,Z2050⟩,⟨Z2852,(R (R (R Z5693 u36 36) u100 100) u114 114),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z329 71),Z4055,(R Z7768 u28 28),(R u71 Z329 71)⟩,⟨Z1201,(R (R (R Z4848 u36 36) u76 76) u100 100),Z1201,Z1201⟩,⟨(R u107 Z2241 107),Z5275,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u57 Z3019 57),Z5866,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4250,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z4954 u36 36) u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2443,(R (R Z5372 u90 90) u102 102),Z2443,Z2443⟩,⟨Z3372,Z6737,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4486 u36 36) u100 100),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R Z1736 u36 36),(R Z5065 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2661,(R (R Z5591 u36 36) u100 100),Z2661,Z2661⟩,⟨Z3612,Z6912,Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,Z7093,(R u1 Z13 1)⟩,⟨Z877,(R Z4527 u102 102),Z877,Z877⟩,⟨Z1893,(R (R Z5087 u84 84) u90 90),Z1893,Z1893⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z5631,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3835,(R Z7529 u28 28),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1103,(R Z4750 u76 76),Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R (R Z5210 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2877,(R Z5728 u102 102),Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4116,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1239 57),(R (R Z4893 u76 76) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5306,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6158,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z647,(R Z4299 u90 90),Z647,Z647⟩,⟨(R u93 Z1581 93),(R (R Z4994 u36 36) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2507,(R Z5401 u90 90),Z2507,Z2507⟩,⟨Z3430,Z6803,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R Z7135 u28 28),(R u65 Z29 65)⟩,⟨Z926,Z4586,Z926,Z926⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5134 u36 36) u84 84) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2757,(R (R (R Z5656 u36 36) u100 100) u102 102),Z2757,Z2757⟩⟩,⟨⟨Z285,Z3882,(R Z7592 u28 28),Z285⟩,⟨(R u7 Z1132 7),(R Z4783 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z5243,Z2171,Z2171⟩,⟨Z2920,Z5773,Z2920,Z2920⟩⟩,⟨⟨Z436,(R Z4170 u84 84),Z436,Z436⟩,⟨(R Z1365 u28 28),(R Z4919 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),(R (R Z5341 u90 90) u102 102),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3255,Z6394,Z3255,Z3255⟩⟩,⟨⟨Z705,Z4355,Z705,Z705⟩,⟨Z1637,Z5013,Z1637,Z1637⟩,⟨(R (R Z2585 u54 54) u58 58),Z5435,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3506,(R Z6844 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,Z7212,(R u65 Z62 65)⟩,⟨Z977,Z4671,Z977,Z977⟩,⟨(R u71 Z2013 71),(R Z5155 u84 84),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2830,(R (R (R Z5681 u36 36) u100 100) u114 114),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4003 u36 36) u76 76) u100 100),Z7719,(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R (R Z4832 u76 76) u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2225 107),(R Z5261 u102 102),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z2952 121),(R Z5842 u114 114),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4214,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1393,(R (R (R Z4940 u36 36) u90 90) u100 100),Z1393,Z1393⟩,⟨(R u107 Z2428 107),(R (R (R Z5359 u36 36) u90 90) u100 100),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3327,(R Z6566 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z751 71),Z4455,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5047,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,(R Z5463 u102 102),Z2646,Z2646⟩,⟨Z3566,Z6892,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,Z7490,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1054 93),Z4730,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2055 u36 36),(R Z5191 u84 84),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2856,(R (R (R Z5697 u36 36) u100 100) u114 114),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z333 71),Z4063,Z7810,(R u71 Z333 71)⟩,⟨Z1207,(R (R Z4855 u76 76) u102 102),Z1207,Z1207⟩,⟨Z2258,Z5287,Z2258,Z2258⟩,⟨(R u57 Z3031 57),Z5871,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z555,(R Z4262 u90 90),Z555,Z555⟩,⟨(R u62 (R u30 Z1513 30) 62),Z4961,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2454,(R Z5377 u90 90),Z2454,Z2454⟩,⟨Z3378,Z6741,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4492 u36 36) u100 100) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5069 u84 84),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2665,(R (R Z5595 u36 36) u100 100),Z2665,Z2665⟩,⟨Z3620,Z6957,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3679,Z7099,(R u1 Z17 1)⟩,⟨Z885,(R Z4543 u102 102),Z885,Z885⟩,⟨Z1911,(R Z5117 u84 84),Z1911,Z1911⟩,⟨Z2731,Z5637,Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,Z7549,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R (R Z4765 u76 76) u84 84),Z1109,Z1109⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5216 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2888,(R (R Z5740 u102 102) u114 114),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z392 1),(R Z4131 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z4903 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2326,Z5312,Z2326,Z2326⟩,⟨(R Z3120 u128 128),Z6190,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4310 u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1586,(R (R Z4998 u36 36) u100 100),Z1586,Z1586⟩,⟨(R u57 Z2516 57),(R (R Z5405 u90 90) u114 114),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3445,(R Z6808 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,Z7148,(R u65 Z33 65)⟩,⟨Z942,Z4635,Z942,Z942⟩,⟨(R u7 Z1984 7),(R (R Z5140 u84 84) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2766 u125 125),(R (R (R Z5660 u36 36) u100 100) u102 102),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3903 u84 84),(R Z7596 u28 28),(R Z295 u102 102)⟩,⟨(R u7 Z1141 7),(R (R (R Z4788 u76 76) u90 90) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R (R (R Z5247 u36 36) u100 100) u102 102),Z2183,Z2183⟩,⟨(R Z2928 u128 128),(R Z5778 u114 114),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z452,(R Z4187 u84 84),Z452,Z452⟩,⟨Z1373,Z4924,Z1373,Z1373⟩,⟨(R u126 Z2393 126),(R (R Z5346 u90 90) u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6446,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4367,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5017,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2620,(R (R (R Z5443 u36 36) u100 100) u102 102),Z2620,Z2620⟩,⟨Z3517,Z6858,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R Z7238 u28 28),(R u65 Z66 65)⟩,⟨Z986,(R Z4691 u114 114),Z986,Z986⟩,⟨(R u71 Z2021 71),(R (R Z5172 u84 84) u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2834,(R (R Z5685 u36 36) u100 100),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z320 71),(R Z4019 u76 76),(R Z7743 u28 28),(R u71 Z320 71)⟩,⟨Z1177,(R (R (R Z4839 u36 36) u76 76) u100 100),Z1177,Z1177⟩,⟨(R u107 Z2232 107),(R Z5266 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z2957 121),Z5849,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z496,Z4227,Z496,Z496⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z4945 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2433 107),(R (R Z5363 u90 90) u102 102),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3339,Z6682,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z798 80),Z4467,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1712,Z5053,Z1712,Z1712⟩,⟨Z2651,Z5490,Z2651,Z2651⟩,⟨Z3572,Z6896,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3821,Z7498,Z141⟩,⟨Z1072,(R (R Z4735 u76 76) u90 90),Z1072,Z1072⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z5196 u36 36) u90 90) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2862,(R (R Z5701 u36 36) u100 100),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4075 u36 36) u100 100),Z7820,(R u7 Z338 7)⟩,⟨Z1217,(R (R Z4862 u76 76) u114 114),Z1217,Z1217⟩,⟨(R (R Z2267 u36 36) u43 43),Z5291,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6038,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4268 u36 36) u90 90) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z4979 u36 36) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5381 u90 90),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3385,Z6746,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4499 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5073 u84 84) u90 90),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2670,(R Z5606 u102 102),Z2670,Z2670⟩,⟨Z3641,(R Z6996 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,Z7103,(R u65 Z21 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4552 u102 102),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1921 u102 102),(R Z5125 u84 84),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5642 u114 114),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R Z7568 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R Z4771 u76 76),Z1118,Z1118⟩,⟨Z2140,Z5221,Z2140,Z2140⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z5749 u102 102),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4144 u36 36) u84 84) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1293 30),(R (R (R Z4909 u36 36) u84 84) u100 100),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2336,(R Z5317 u90 90),Z2336,Z2336⟩,⟨(R u126 Z3207 126),Z6214,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4322 u36 36) u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u93 Z1591 93),(R Z5002 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2547 121),(R Z5410 u90 90),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3455,Z6817,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,Z7158,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z4644,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z5145 u84 84) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2771 u125 125),(R (R Z5665 u36 36) u100 100),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3976 u76 76),Z7625,(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R (R Z4794 u76 76) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,(R (R (R Z5252 u36 36) u100 100) u114 114),Z2188,Z2188⟩,⟨(R u57 Z2940 57),(R Z5817 u114 114),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨Z1379,Z4929,Z1379,Z1379⟩,⟨Z2404,(R Z5350 u90 90),Z2404,Z2404⟩,⟨Z3317,(R Z6534 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4424 u36 36) u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1672 1),Z5032,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R (R (R Z5448 u36 36) u100 100) u114 114),Z2632,Z2632⟩,⟨Z3525,Z6883,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,Z7261,(R u65 Z70 65)⟩,⟨(R Z996 u28 28),Z4711,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2033,(R Z5177 u84 84),Z2033,Z2033⟩,⟨Z2848,(R (R Z5689 u36 36) u100 100),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z325 71),(R Z4042 u76 76),(R Z7753 u28 28),(R u71 Z325 71)⟩,⟨Z1191,(R (R (R Z4844 u36 36) u76 76) u100 100),Z1191,Z1191⟩,⟨(R u107 Z2237 107),(R Z5271 u114 114),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z5858 u114 114),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z517 u43 43),Z4239,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u93 Z1485 93),(R Z4949 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2438 107),(R (R Z5368 u90 90) u102 102),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3353,Z6726,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4474 u36 36) u100 100),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1730,(R Z5060 u84 84),Z1730,Z1730⟩,⟨Z2657,Z5505,Z2657,Z2657⟩,⟨Z3608,Z6900,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z162,Z3825,(R Z7512 u28 28),Z162⟩,⟨Z1079,(R Z4741 u76 76),Z1079,Z1079⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5201 u90 90),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2866,(R (R Z5705 u36 36) u100 100),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z361 71),Z4083,Z7842,(R u71 Z361 71)⟩,⟨Z1228,(R Z4866 u76 76),Z1228,Z1228⟩,⟨Z2280,Z5296,Z2280,Z2280⟩,⟨(R u121 Z3057 121),Z6078,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z626,(R Z4274 u90 90),Z626,Z626⟩,⟨Z1563,Z4984,Z1563,Z1563⟩,⟨Z2485,(R Z5393 u90 90),Z2485,Z2485⟩,⟨Z3412,(R Z6754 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4504 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),(R (R Z5078 u84 84) u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2677,Z5613,Z2677,Z2677⟩,⟨Z3647,Z7042,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,Z7082,(R u1 Z7 1)⟩,⟨Z868,(R (R Z4511 u36 36) u100 100),Z868,Z868⟩,⟨Z1871,(R (R Z5084 u84 84) u90 90),Z1871,Z1871⟩,⟨(R (R Z2713 u100 100) u114 114),Z5628,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3830,(R Z7523 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1088,(R Z4747 u76 76),Z1088,Z1088⟩,⟨(R u57 Z2102 57),(R Z5206 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2874,(R Z5716 u102 102),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z366 71),Z4107,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1233 u84 84),(R Z4888 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5302 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6114,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4286 u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1578,Z4990,Z1578,Z1578⟩,⟨(R u80 Z2495 80),(R Z5398 u90 90),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3425,(R Z6796 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,Z7126,(R u65 Z26 65)⟩,⟨Z921,Z4575,Z921,Z921⟩,⟨Z1931,(R (R (R Z5131 u36 36) u84 84) u100 100),Z1931,Z1931⟩,⟨Z2749,Z5652,Z2749,Z2749⟩⟩,⟨⟨Z268,Z3875,(R Z7589 u28 28),Z268⟩,⟨(R Z1127 u94 94),(R (R Z4778 u76 76) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5240,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2914,Z5770,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z428 65),(R Z4159 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z4916 u84 84),Z1358,Z1358⟩,⟨(R Z2346 u125 125),(R Z5325 u90 90),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6362 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z691 80),Z4343,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1606,(R Z5009 u102 102),Z1606,Z1606⟩,⟨Z2576,(R Z5416 u90 90),Z2576,Z2576⟩,⟨Z3501,(R Z6840 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,Z7167,(R u1 Z42 1)⟩,⟨Z973,Z4663,Z973,Z973⟩,⟨(R u71 Z2007 71),(R (R Z5151 u84 84) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2825,(R (R Z5670 u36 36) u100 100),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z3986 u76 76) u90 90),(R Z7693 u28 28),(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),(R Z4803 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2222 107),(R (R Z5257 u36 36) u100 100),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5834,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z484,(R (R Z4207 u36 36) u100 100),Z484,Z484⟩,⟨Z1390,Z4936,Z1390,Z1390⟩,⟨(R Z2422 u43 43),(R (R (R Z5356 u36 36) u90 90) u100 100),(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3323,(R Z6554 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z746 71),(R Z4445 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5043 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,(R (R Z5453 u36 36) u100 100),Z2643,Z2643⟩,⟨Z3551,Z6889,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,Z7285,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u29 29),Z4723,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2052 u36 36),(R Z5185 u84 84),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2853,(R (R (R Z5694 u36 36) u100 100) u114 114),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z330 71),(R Z4058 u90 90),Z7803,(R u71 Z330 71)⟩,⟨Z1203,(R (R Z4849 u76 76) u102 102),Z1203,Z1203⟩,⟨Z2242,Z5276,Z2242,Z2242⟩,⟨(R u57 Z3020 57),Z5868,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4251,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z4955 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u107 Z2444 107),(R Z5374 u90 90),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3373,(R Z6738 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4487 u36 36) u100 100),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5066 u84 84),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2662,(R (R (R Z5592 u36 36) u100 100) u114 114),Z2662,Z2662⟩,⟨Z3613,Z6920,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,Z7094,(R u1 Z14 1)⟩,⟨Z879,(R (R Z4531 u102 102) u114 114),Z879,Z879⟩,⟨Z1894,(R Z5089 u84 84),Z1894,Z1894⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z5632 u114 114),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3837,Z7542,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1105,(R (R Z4751 u76 76) u84 84),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z5212,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,(R (R Z5732 u102 102) u114 114),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z370 71),(R Z4124 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1250 57),(R Z4899 u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2321 u61 61),Z5308,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3117,Z6162,Z3117,Z3117⟩⟩,⟨⟨Z652,(R Z4306 u90 90),Z652,Z652⟩,⟨(R u93 Z1582 93),(R (R Z4995 u36 36) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2509 57),(R Z5402 u90 90),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3439,Z6804,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,Z7141,(R u65 Z30 65)⟩,⟨Z935,Z4587,Z935,Z935⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5135 u36 36) u84 84) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2758,(R (R (R (R Z5657 u36 36) u100 100) u102 102) u114 114),Z2758,Z2758⟩⟩,⟨⟨Z287,Z3883,(R Z7593 u28 28),Z287⟩,⟨(R u7 Z1135 7),(R (R Z4784 u76 76) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,Z5244,Z2173,Z2173⟩,⟨Z2923,(R Z5775 u114 114),Z2923,Z2923⟩⟩,⟨⟨Z440,(R Z4172 u84 84),Z440,Z440⟩,⟨Z1369,(R Z4920 u84 84),Z1369,Z1369⟩,⟨(R u126 Z2384 126),(R Z5342 u90 90),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3256,(R Z6410 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z716 7),Z4359,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1638 80),Z5014,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5437 u114 114),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3509,(R Z6846 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,Z7213,(R u65 Z63 65)⟩,⟨Z980,(R Z4679 u114 114),Z980,Z980⟩,⟨(R u71 Z2016 71),(R Z5156 u84 84),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2831,(R (R Z5682 u36 36) u100 100),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4004 u36 36) u76 76) u100 100),Z7723,(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z4834 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2226 107),(R (R Z5262 u102 102) u114 114),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 Z2953 121),Z5846,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4215,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1427,(R (R Z4941 u90 90) u102 102),Z1427,Z1427⟩,⟨Z2429,(R (R (R Z5360 u36 36) u90 90) u100 100),Z2429,Z2429⟩,⟨Z3328,Z6598,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z787 80),Z4459,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1703 65),Z5049,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,Z5466,Z2647,Z2647⟩,⟨Z3568,Z6893,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R Z7491 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1058 93),Z4731,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2064,(R Z5192 u84 84),Z2064,Z2064⟩,⟨Z2858,(R (R Z5698 u36 36) u100 100),Z2858,Z2858⟩⟩,⟨⟨Z334,Z4070,Z7813,Z334⟩,⟨Z1208,(R (R Z4857 u76 76) u102 102),Z1208,Z1208⟩,⟨Z2261,Z5288,Z2261,Z2261⟩,⟨(R u57 Z3033 57),Z5872,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z561,(R Z4263 u90 90),Z561,Z561⟩,⟨(R u62 (R u30 Z1515 30) 62),Z4962,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2459,(R Z5378 u90 90),Z2459,Z2459⟩,⟨Z3380,Z6742,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4494 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5070 u84 84),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2666,(R (R Z5596 u36 36) u100 100),Z2666,Z2666⟩,⟨Z3632,(R Z6961 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7100,(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4547 u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1914,(R Z5119 u84 84),Z1914,Z1914⟩,⟨Z2735,(R Z5638 u114 114),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,Z7554,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R (R Z4766 u76 76) u84 84),Z1112,Z1112⟩,⟨(R u121 Z2126 121),Z5217,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2897,(R (R Z5742 u102 102) u114 114),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z398 1),(R Z4139 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z4904 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,(R Z5314 u90 90),Z2330,Z2330⟩,⟨(R Z3123 u128 128),(R Z6194 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4311 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1588,(R (R Z4999 u36 36) u100 100),Z1588,Z1588⟩,⟨(R u57 Z2518 57),(R (R Z5406 u90 90) u114 114),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3446,Z6813,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,Z7150,(R u65 Z34 65)⟩,⟨Z943,Z4639,Z943,Z943⟩,⟨(R u7 Z1986 7),(R (R Z5141 u84 84) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2767 u125 125),(R (R (R Z5661 u36 36) u100 100) u102 102),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z3927 u36 36) u100 100),Z7612,(R Z296 u102 102)⟩,⟨(R u7 Z1143 7),(R (R Z4791 u76 76) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,(R (R Z5248 u36 36) u100 100),Z2185,Z2185⟩,⟨(R Z2929 u128 128),Z5782,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z453,(R Z4189 u90 90),Z453,Z453⟩,⟨Z1375,(R (R Z4925 u36 36) u100 100),Z1375,Z1375⟩,⟨(R Z2396 u102 102),(R Z5347 u90 90),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6454 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4421 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5018,Z1659,Z1659⟩,⟨Z2623,(R (R Z5444 u36 36) u100 100),Z2623,Z2623⟩,⟨Z3519,Z6869,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,Z7244,(R u65 Z67 65)⟩,⟨Z989,(R Z4692 u114 114),Z989,Z989⟩,⟨(R u71 Z2022 71),(R Z5173 u84 84),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2836,(R (R Z5686 u36 36) u100 100),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),(R Z4020 u76 76),(R Z7746 u28 28),(R u71 Z321 71)⟩,⟨Z1182,(R (R (R Z4841 u36 36) u76 76) u100 100),Z1182,Z1182⟩,⟨(R u107 Z2233 107),(R Z5267 u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z2961 121),(R Z5854 u114 114),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z499,(R Z4229 u114 114),Z499,Z499⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4946 u90 90) u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2434 107),(R (R Z5365 u90 90) u102 102),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3341,Z6713,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4469 u36 36) u100 100) u102 102),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1717,Z5055,Z1717,Z1717⟩,⟨Z2652,Z5493,Z2652,Z2652⟩,⟨Z3575,Z6897,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z153,Z3822,Z7499,Z153⟩,⟨Z1076,(R Z4736 u76 76),Z1076,Z1076⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5197 u90 90) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2863,(R (R Z5702 u36 36) u100 100),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4076 u36 36) u100 100),Z7821,(R u7 Z340 7)⟩,⟨Z1222,(R Z4863 u76 76),Z1222,Z1222⟩,⟨(R u107 Z2269 107),(R Z5292 u114 114),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u121 Z3048 121),Z6054,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z621,(R (R Z4269 u90 90) u102 102),Z621,Z621⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z4980 u102 102),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5390 u90 90),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3386,Z6750,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4500 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1788 u36 36),(R (R Z5075 u84 84) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2671,(R Z5607 u102 102),Z2671,Z2671⟩,⟨Z3642,Z7012,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,Z7104,(R u65 Z22 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4561,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1922 u102 102),(R Z5126 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5645,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R Z7578 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R (R (R Z4772 u36 36) u76 76) u100 100),Z1121,Z1121⟩,⟨Z2145,(R (R Z5235 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2905,(R Z5762 u114 114),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4145 u84 84) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1294 30),(R (R Z4910 u84 84) u102 102),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2339,(R (R Z5321 u90 90) u114 114),Z2339,Z2339⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6230,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4323 u36 36) u100 100),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u93 Z1592 93),(R Z5005 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2548 121),(R Z5411 u90 90),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3458,(R Z6829 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,Z7159,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4647,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5146 u84 84) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2800 126),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3978 u76 76) u84 84),Z7632,(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R (R Z4796 u76 76) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2217 107),(R (R Z5253 u36 36) u100 100),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z2941 57),Z5822,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z460,Z4195,Z460,Z460⟩,⟨Z1384,(R Z4931 u114 114),Z1384,Z1384⟩,⟨Z2405,(R Z5351 u90 90),Z2405,Z2405⟩,⟨Z3318,(R Z6538 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4427 u102 102),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1674 1),(R Z5036 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2635,(R (R Z5449 u36 36) u100 100),Z2635,Z2635⟩,⟨Z3545,Z6884,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,Z7266,(R u65 Z71 65)⟩,⟨Z1023,Z4715,Z1023,Z1023⟩,⟨Z2038,(R (R Z5178 u84 84) u114 114),Z2038,Z2038⟩,⟨Z2849,(R (R Z5690 u36 36) u100 100),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z326 71),(R Z4043 u76 76),(R Z7761 u28 28),(R u71 Z326 71)⟩,⟨Z1193,(R (R (R Z4845 u36 36) u76 76) u100 100),Z1193,Z1193⟩,⟨(R u107 Z2238 107),Z5272,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5860 u114 114),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4246,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u93 Z1487 93),(R Z4950 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2439 107),(R (R Z5369 u90 90) u102 102),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3355,Z6731,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4475 u36 36) u100 100),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1731,(R (R (R Z5061 u36 36) u84 84) u100 100),Z1731,Z1731⟩,⟨Z2658,(R (R (R Z5587 u36 36) u100 100) u102 102),Z2658,Z2658⟩,⟨Z3609,(R Z6907 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3826,Z7518,(R Z163 u36 36)⟩,⟨(R u30 Z1081 30),(R Z4743 u76 76),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2083,(R (R Z5202 u90 90) u114 114),Z2083,Z2083⟩,⟨Z2868,(R (R Z5706 u36 36) u100 100),Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4084,Z7844,(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1229 u84 84),(R Z4867 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5297,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6082,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4275 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1571,(R Z4985 u114 114),Z1571,Z1571⟩,⟨(R u80 Z2487 80),(R Z5394 u90 90),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3413,Z6755,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4505 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1802 107),(R (R Z5080 u84 84) u90 90),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2679,Z5615,Z2679,Z2679⟩,⟨Z3649,(R Z7043 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40326 ok40326)
