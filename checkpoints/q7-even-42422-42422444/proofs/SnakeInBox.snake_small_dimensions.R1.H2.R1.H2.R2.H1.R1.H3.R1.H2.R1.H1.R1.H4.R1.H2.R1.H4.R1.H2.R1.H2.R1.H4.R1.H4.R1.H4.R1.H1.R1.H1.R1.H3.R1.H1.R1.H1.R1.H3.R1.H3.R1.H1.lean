import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s35340 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408193) (lf 999906875724726340) (lf 155653)) (node (lf 1318945) (lf 1080949679992782876) (lf 1318945) (lf 1318945)) (node (lf 12685058205) (lf 123159530176596) (lf 12685058205) (lf 12685058205)) (node (lf 1540279456911376406) (lf 134703329247300) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 1646729) (lf 3383707) (lf 1646729) (lf 1646729)) (node (lf 10846928735012479320070) (lf 8486403092794760036404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530505150531) (lf 17047486560) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603338648727093284) (lf 6493929528659879837704) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 7674638256168252833928) (lf 17047175307) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8707709974640019669132) (lf 12886425664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333810761) (lf 1103472078054785036) (lf 57730333810761) (lf 57730333810761)) (node (lf 1657386792662138960) (lf 738667310608580620) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1269787) (lf 1026943869403299936) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759956) (lf 9150539933640156676168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966972619) (lf 1103472079396962336) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 87967910264864) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 1144040759659118620) (lf 12953329821) (lf 12953329821)) (node (lf 105015911309471) (lf 9150666041026793046100) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060489244826) (lf 12751405118) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 95118293082253) (lf 1116978478555529244) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416508041) (lf 1116991671688151092) (lf 12416508041) (lf 12416508041)) (node (lf 125907840344261) (lf 9150666050922397696102) (lf 125907840344261) (lf 125907840344261)) (node (lf 127008828350631) (lf 738665112659066888) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 29139004465171) (lf 109960491614280) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 136354073100408) (lf 16040452267) (lf 16040452267)) (node (lf 12175202411205714526218) (lf 9396092940) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007219) (lf 720657311219318804) (lf 2007219) (lf 2007219))) (node (node (lf 8043492070650799079562) (lf 139653412872294) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802505322663) (lf 125357748158536) (lf 135802505322663) (lf 135802505322663)) (node (lf 62128917192721) (lf 1103475378200330276) (lf 62128917192721) (lf 62128917192721)) (node (lf 3260687) (lf 891803992664358950) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 9150485875051465343020) (lf 12013838499) (lf 12013838499)) (node (lf 1441187619047604256) (lf 15435874390) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1008928926708908190) (lf 134703462809670) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1433745) (lf 119858848129076) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 9150620987438333214772) (lf 102816082665643) (lf 102816082665643)) (node (lf 47833655337027) (lf 1103458883646619656) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500738633) (lf 855785093397463048) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295408773) (lf 116557292945492) (lf 14295408773) (lf 14295408773)) (node (lf 16174686383) (lf 109964048269376) (lf 16174686383) (lf 16174686383)) (node (lf 1495239061920104516) (lf 114359142055956) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17114783927) (lf 7305631311597431685142) (lf 17114783927) (lf 17114783927))) (node (node (lf 86322065875085) (lf 94568469331996) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 8855392030659290234956) (lf 16711622839) (lf 16711622839)) (node (lf 132505178546321) (lf 1103486373450989606) (lf 132505178546321) (lf 132505178546321)) (node (lf 3178785) (lf 891809489148756016) (lf 3178785) (lf 3178785)))) (node (node (node (lf 581639) (lf 3342703) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 131952938975276) (lf 125906229436579) (lf 125906229436579)) (node (lf 4765294659) (lf 16107913328) (lf 4765294659) (lf 4765294659)) (node (lf 15101313232) (lf 15972810840) (lf 15101313232) (lf 15101313232))) (node (node (lf 5435957261) (lf 12214951990) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 112162400469046) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453701) (lf 1103490769484300296) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058031) (lf 8781541966586139164680) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 819742003734659206) (lf 123154362794070) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550856883) (lf 9150611986836148224064) (lf 12550856883) (lf 12550856883)) (node (lf 1062963875027648652) (lf 134700241453078) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16376496316) (lf 828750302701420570) (lf 16376496316) (lf 16376496316))) (node (node (lf 2080595991) (lf 8855337961075482624028) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 131955086458956) (lf 105015911276715) (lf 105015911276715)) (node (lf 186922882998340) (lf 134701583630378) (lf 186922882998340) (lf 186922882998340)) (node (lf 3440941) (lf 114361558171728) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286731) (lf 3547567) (lf 909835983359918150) (lf 286731)) (node (lf 53330676293661) (lf 8486511165991677591580) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356211759) (lf 8486529211176512684116) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287348809) (lf 16443179096) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 614411) (lf 9060401163) (lf 614411) (lf 614411)) (node (lf 12282290339) (lf 1144024268595068980) (lf 12282290339) (lf 12282290339)) (node (lf 55531042054213) (lf 8855473108646722584676) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260036) (lf 8191029983444245594120) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1812127763) (lf 119859653435456) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 13423296584) (lf 3288719399) (lf 3288719399)) (node (lf 99135754527527676485877828) (lf 1103478675124649996) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507192107217) (lf 101164465717260) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1270031589404983306) (lf 15033524320) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1499191) (lf 13422477384) (lf 1499191) (lf 1499191)) (node (lf 16040845519) (lf 1103478676466827296) (lf 16040845519) (lf 16040845519)) (node (lf 3178761) (lf 891802892078989348) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3539277) (lf 1597579) (lf 1597579)) (node (lf 123708011454621) (lf 9150666010240467468316) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200551833775) (lf 136354072559702) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826911) (lf 1103490773510832196) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093893) (lf 900814492534374444) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416589961) (lf 8412724202890844700724) (lf 12416589961) (lf 12416589961)) (node (lf 125907571875973) (lf 17047683192) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846502) (lf 747672310840082440) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 46732801122309) (lf 13422362631) (lf 46732801122309) (lf 46732801122309)) (node (lf 1450033) (lf 15302344804) (lf 1450033) (lf 1450033)) (node (lf 120410416455883) (lf 1103472078591655956) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 101165002588180) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 16643981323) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 126457259802696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178595533) (lf 1103489671851704356) (lf 132505178595533) (lf 132505178595533)) (node (lf 3162391) (lf 101166478983210) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 15235113123) (lf 9150539918246993887276) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389089) (lf 16107044950) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144036915530023070) (lf 13556711498) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1695883) (lf 12080701492) (lf 1695883) (lf 1695883)) (node (lf 783720904639398026) (lf 17047126068) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 98531217785703672605851654) (lf 1103466580228128776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 101164197412872) (lf 16175177957) (lf 16175177957))) (node (node (lf 117110136348821) (lf 1008922873824018516) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686381) (lf 8265096213702441074752) (lf 16174686381) (lf 16174686381)) (node (lf 114912724082885) (lf 134700107366420) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307046488) (lf 891813891356016662) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 103914654638229) (lf 1144013271868014620) (lf 103914654638229) (lf 103914654638229)) (node (lf 1515701) (lf 1117004865827684428) (lf 1515701) (lf 1515701)) (node (lf 8855378520966094717072) (lf 134701315194918) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3195173) (lf 936853188446388286) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 1144046258291081260) (lf 12148056197) (lf 12148056197)) (node (lf 13356277955) (lf 139654084640880) (lf 13356277955) (lf 13356277955)) (node (lf 15101198496) (lf 6493884492663606050824) (lf 15101198496) (lf 15101198496))) (node (node (lf 3288604689) (lf 109963646132296) (lf 3288604689) (lf 3288604689)) (node (lf 103915460059301) (lf 1144030865799151670) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933703852103) (lf 1103496267042521096) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203773452463) (lf 936823496263729160) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416458903) (lf 1106006) (lf 12416458903) (lf 12416458903)) (node (lf 12550824083) (lf 136352327729216) (lf 12550824083) (lf 12550824083)) (node (lf 7449747535) (lf 10067181590) (lf 7449747535) (lf 7449747535)) (node (lf 140203773386943) (lf 882790195266093082) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6375596055) (lf 954848888681562140) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221082) (lf 1144050658485141580) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1531272257522401300) (lf 134702523875376) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244337) (lf 122058139566174) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 108858631192646) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 8486529180390187106332) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691405471) (lf 1144039663905570900) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526963769429) (lf 16443179112) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 1663115) (lf 864776899422322716) (lf 1663115) (lf 1663115)) (node (lf 15503646887) (lf 116560312827956) (lf 15503646887) (lf 15503646887)) (node (lf 97926681079912863791333380) (lf 136354743648356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820014244) (lf 693629115311538184) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 14161191059) (lf 12885426187) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 14228602964) (lf 4228243495) (lf 4228243495)) (node (lf 114912455598217) (lf 1103490769752735756) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507124990160) (lf 828744804740546580) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 102814874558611) (lf 15301959780) (lf 102814874558611) (lf 102814874558611)) (node (lf 170427993604118) (lf 14631370824) (lf 170427993604118) (lf 170427993604118)) (node (lf 53331750412361) (lf 1103489671583268896) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293449) (lf 891813892429758502) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 98967589650476) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588751548574) (lf 1080987063388209238) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025195727) (lf 1103503967650562116) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 7526974222789667537028) (lf 11543085067) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101166211170440) (lf 9150593965840568942644) (lf 101166211170440) (lf 101166211170440)) (node (lf 125908377182341) (lf 16443031590) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243941) (lf 765686709349597192) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12147925139) (lf 1080973870792310856) (lf 12147925139) (lf 12147925139)) (node (lf 62126769446957) (lf 15436562534) (lf 62126769446957) (lf 62126769446957)) (node (lf 927853687049044106) (lf 1103478675661520916) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040053) (lf 936830092259754004) (lf 2040053) (lf 2040053))) (node (node (lf 18143888187405) (lf 2080779) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288719541) (lf 131954818023496) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709085556937) (lf 134701180977188) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326231) (lf 93465468403754) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275619) (lf 123156845821996) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557105825) (lf 139654620708950) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332689952801) (lf 13959364688) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1433759) (lf 139650057429044) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 1035930181091246134) (lf 1417261) (lf 1417261)) (node (lf 127007486189767) (lf 1103473177297993736) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676909) (lf 7305793433487435923464) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832447049751) (lf 14228185172) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174817457) (lf 1008911876090413120) (lf 16174817457) (lf 16174817457)) (node (lf 130305886871693) (lf 1103475377260806166) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712122612) (lf 101165136936982) (lf 16712122612) (lf 16712122612))) (node (node (lf 846764701413228684) (lf 864793393506025500) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711688377) (lf 9150593979034708475980) (lf 16711688377) (lf 16711688377)) (node (lf 14698586323) (lf 1103478677137915946) (lf 14698586323) (lf 14698586323)) (node (lf 3260711) (lf 107764488273988) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229502117) (lf 1026922981702271028) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 8855464099248444571744) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 630578721601978376) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805715085) (lf 125356808921188) (lf 10805715085) (lf 10805715085)) (node (lf 130303739125901) (lf 14631223350) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166964745) (lf 134699302060040) (lf 48933166964745) (lf 48933166964745)) (node (lf 1144046262788145326) (lf 999873891047030792) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 12416360585) (lf 136348770959446) (lf 12416360585) (lf 12416360585)) (node (lf 20669964308) (lf 8265060189303468556360) (lf 20669964308) (lf 20669964308)) (node (lf 6375989319) (lf 134702523695130) (lf 6375989319) (lf 6375989319)) (node (lf 140203706269886) (lf 7305703374689027883040) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12819112095) (lf 116558702215196) (lf 12819112095) (lf 12819112095)) (node (lf 12953559227) (lf 14227783764) (lf 12953559227) (lf 12953559227)) (node (lf 1098995421161226388) (lf 1103490772168654896) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3391797) (lf 891817186803892286) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 111057654448202) (lf 1335429)) (node (lf 12953329823) (lf 1144039660147474460) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117047) (lf 1144040763417215060) (lf 140200686117047) (lf 140200686117047)) (node (lf 122610245066907) (lf 1103489673596534846) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 81000833945388945089052676) (lf 1035913685262712860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508069) (lf 1008905279020646452) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289283) (lf 1144050660095754340) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273252903) (lf 7305631303900850290696) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013756563) (lf 139650862153739) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 136351925076054) (lf 12819243183) (lf 12819243183)) (node (lf 110514207752328) (lf 134699570364428) (lf 110514207752328) (lf 110514207752328)) (node (lf 132506990543024) (lf 7305631310497920057364) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 120407194820755) (lf 139653278654564) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841255) (lf 8855446071655795523656) (lf 105015642841255) (lf 105015642841255)) (node (lf 53331750395921) (lf 134700912541728) (lf 53331750395921) (lf 53331750395921)) (node (lf 3244301) (lf 101166210678822) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 105564659515436) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 15301640278) (lf 1581121) (lf 1581121)) (node (lf 140202833862815) (lf 1103496271203270726) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 81605370723245044590002182) (lf 864790093561856052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 9150611980239078457396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8412670170696942895236) (lf 16443375696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243913) (lf 7305703361494888349704) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10537312389) (lf 1026932874287022156) (lf 10537312389) (lf 10537312389)) (node (lf 11216124835161333678096) (lf 2080954) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1679437) (lf 1103490770289606676) (lf 1679437) (lf 1679437)) (node (lf 17114800375) (lf 828747003898052630) (lf 17114800375) (lf 17114800375))) (node (node (lf 1279039888305586188) (lf 139654083960944) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953526455) (lf 1144050658216706120) (lf 12953526455) (lf 12953526455)) (node (lf 123709085556881) (lf 1103512761596231716) (lf 123709085556881) (lf 123709085556881)) (node (lf 3277083) (lf 999900284157935664) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 12148056227) (lf 9150611975841031946284) (lf 12148056227) (lf 12148056227)) (node (lf 869299194305052832) (lf 1080989269525135460) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1585320401457250336) (lf 14898937944) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1187857) (lf 100064618528822) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 7822320307239519846454) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035937878814244998) (lf 134702523547656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856897071) (lf 7674737322161552801800) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546515) (lf 1117009264881107028) (lf 10671546515) (lf 10671546515)) (node (lf 12282405043) (lf 123158187999296) (lf 12282405043) (lf 12282405043)) (node (lf 1062963875027697860) (lf 1103486372377247766) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712106168) (lf 891795195497594902) (lf 16712106168) (lf 16712106168))) (node (node (lf 2214846491) (lf 105563585773596) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559979) (lf 9150611993433217990732) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698569875) (lf 1103489672254357546) (lf 14698569875) (lf 14698569875)) (node (lf 3195179) (lf 108864000032838) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13490004101) (lf 3539321) (lf 13490004101) (lf 13490004101)) (node (lf 1368103) (lf 9150449850652492824628) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 8855473106447699329120) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 7674512142180183867400) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940553) (lf 1523851) (lf 14026940553) (lf 14026940553)) (node (lf 6936768500368374268044) (lf 126456051843126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 81373255860236) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913489) (lf 828747003226963980) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101165808402580) (lf 1785867) (lf 101165808402580) (lf 101165808402580)) (node (lf 103916265447589) (lf 954873077937373256) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027448519) (lf 134700509888538) (lf 14027448519) (lf 14027448519)) (node (lf 3227907) (lf 882793493800976416) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 1008892084881113116) (lf 14966579355) (lf 14966579355)) (node (lf 12953559221) (lf 14631469140) (lf 12953559221) (lf 12953559221)) (node (lf 48934106488855) (lf 134701986283568) (lf 48934106488855) (lf 48934106488855)) (node (lf 3522869) (lf 891820485338775620) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 107759119564868) (lf 286725)) (node (lf 53328528793629) (lf 1116978477548617756) (lf 53328528793629) (lf 53328528793629)) (node (lf 12684992669) (lf 8855446078252865290324) (lf 12684992669) (lf 12684992669)) (node (lf 53332287348821) (lf 134703463465030) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 106507) (lf 85770966892555) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 109963242962996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042021443) (lf 9150666047623862812768) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307497681093) (lf 828744803935240200) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1204243) (lf 900825487650652224) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488437388) (lf 1080969476168351808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933703852041) (lf 90169349013516) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792662138928) (lf 765688908372852748) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10404098780955983101962) (lf 1035951068658057312) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9002839869819446395028) (lf 1144030867007111240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040714443) (lf 1103473178908606496) (lf 16040714443) (lf 16040714443)) (node (lf 3482023) (lf 765702102512386084) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 3440973) (lf 1597575) (lf 1597575)) (node (lf 15100813469) (lf 131951865233436) (lf 15100813469) (lf 15100813469)) (node (lf 140200551866551) (lf 1144050659022012500) (lf 140200551866551) (lf 140200551866551)) (node (lf 122060489179290) (lf 1103503967247908926) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 112710479126669) (lf 139648446816284) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589989) (lf 139650057027636) (lf 12416589989) (lf 12416589989)) (node (lf 112713432342661) (lf 1144046262183395430) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143297191) (lf 6494001586253917896712) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 46732801122323) (lf 119860190306376) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 17047437498) (lf 12819226791) (lf 12819226791)) (node (lf 1486229663507824650) (lf 1103464382010146836) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 2023651) (lf 8781370836397368541204) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539944263818) (lf 16107233392) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505322647) (lf 8855464086054305038408) (lf 135802505322647) (lf 135802505322647)) (node (lf 101553901283135817486237712) (lf 1103478676735262756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293455) (lf 999890383050309670) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 112161729380396) (lf 15235063971) (lf 15235063971)) (node (lf 175926222913568) (lf 1080990361923141718) (lf 175926222913568) (lf 175926222913568)) (node (lf 1144037465621479582) (lf 1103512763877933126) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 1695889) (lf 1026919680147488820) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 1144040761269731380) (lf 102815948431523) (lf 102815948431523)) (node (lf 47834058006599) (lf 76974940848136) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 891813890416492552) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14295670933) (lf 116557561380948) (lf 14295670933) (lf 14295670933)) (node (lf 132504104607919) (lf 8855337980866691924032) (lf 132504104607919) (lf 132504104607919)) (node (lf 1495239061920104460) (lf 134700107235348) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16577781943) (lf 7305658333195195957270) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186389) (lf 9150359765465805717532) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526453) (lf 9150539935839179931724) (lf 12953526453) (lf 12953526453)) (node (lf 132506252353681) (lf 1103489671985922086) (lf 132506252353681) (lf 132506252353681)) (node (lf 3211553) (lf 891809490222497840) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 136350985551916) (lf 12148121765) (lf 12148121765)) (node (lf 5033730115) (lf 16644784248) (lf 5033730115) (lf 5033730115)) (node (lf 15101313184) (lf 134705073422430) (lf 15101313184) (lf 15101313184))) (node (node (lf 2214731785) (lf 1116992772206690358) (lf 2214731785) (lf 2214731785)) (node (lf 103915728511147) (lf 1144026467752575030) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933166964805) (lf 108860778528776) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203907735759) (lf 909801897425715208) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10805764245) (lf 123154631229526) (lf 10805764245) (lf 10805764245)) (node (lf 12282388643) (lf 1144039662563393600) (lf 12282388643) (lf 12282388643)) (node (lf 5436465227) (lf 10067050518) (lf 5436465227) (lf 5436465227)) (node (lf 140204310388959) (lf 7231844337501482516506) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228112411) (lf 9150485866255372320796) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 136353133035596) (lf 105015911276699) (lf 105015911276699)) (node (lf 186922882998292) (lf 1103503965905731626) (lf 186922882998292) (lf 186922882998292)) (node (lf 3457325) (lf 1071971072872398928) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3457347) (lf 936857580050448454) (lf 286739)) (node (lf 53330676293649) (lf 123155772080156) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356211743) (lf 125358553464916) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526963769431) (lf 1507416) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 1155211) (lf 1105931) (lf 1155211) (lf 1155211)) (node (lf 15503515811) (lf 112162266251316) (lf 15503515811) (lf 15503515811)) (node (lf 55531042086981) (lf 9150621013826612281444) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 675614717875765256) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 10134659219) (lf 1035933476472012864) (lf 10134659219) (lf 10134659219)) (node (lf 4228259887) (lf 1080973874214862920) (lf 4228259887) (lf 4228259887)) (node (lf 99135754527527676485877768) (lf 134702523580428) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507192107185) (lf 891789697939456012) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 87421711769747) (lf 1117015861950873696) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307581975) (lf 1080973869248593992) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781650092566125297862) (lf 134702523744288) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3211529) (lf 891802893152731172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 12953329809) (lf 1144046257217339420) (lf 12953329809) (lf 12953329809)) (node (lf 140200551833759) (lf 1026943867054456918) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690001999) (lf 1103496271069052996) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 112711552835717) (lf 94567060389932) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099600830600) (lf 8486511179185817124916) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125908377247941) (lf 16442884116) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 747672311913824264) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10182836931262867980292) (lf 13422878792) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737416622125) (lf 1080989267377651812) (lf 35737416622125) (lf 35737416622125)) (node (lf 120410282221763) (lf 90169885884436) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 855765298966937620) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 16644137080) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076626847213796245654) (lf 8855473093253559795784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085573321) (lf 1103490771363348516) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227927) (lf 882798991359115306) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 11543429164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691323553) (lf 16643981398) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 134703731245130) (lf 1843297) (lf 1843297))) (node (node (lf 1302663) (lf 12080021515) (lf 1302663) (lf 1302663)) (node (lf 837765199746654346) (lf 9150666023434607001652) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 98531217821735768159698950) (lf 84671522357256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177933) (lf 7305766411889671651336) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283269) (lf 1008922874092453972) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607917) (lf 116561118134336) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724082829) (lf 1103512760522489876) (lf 114912724082829) (lf 114912724082829)) (node (lf 25233924200) (lf 936849887629803542) (lf 25233924200) (lf 25233924200))) (node (node (lf 103914654638221) (lf 7379517370382741323804) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 14631403596) (lf 16711622837) (lf 16711622837)) (node (lf 8855446076609906966672) (lf 1103503965637296166) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3162407) (lf 104465953390654) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 7379517383576880857140) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 139654621511800) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 7231754255613330292744) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436088337) (lf 116560715898964) (lf 5436088337) (lf 5436088337)) (node (lf 95119232770189) (lf 1008906378532274230) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 134699301928968) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144046262788341966) (lf 999873890375893000) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12416376969) (lf 1138774) (lf 12416376969) (lf 12416376969)) (node (lf 6863008549520194945170) (lf 17047224384) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5302214727) (lf 130851950936086) (lf 5302214727) (lf 5302214727)) (node (lf 140204243271902) (lf 891797395594592282) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375858207) (lf 8265096193911231774748) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844155546) (lf 1008922871206690900) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 117112149942421) (lf 12349472816) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260721) (lf 130854232637544) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 1071965570348023878) (lf 1106053)) (node (lf 10625756967207516225552) (lf 125354795368476) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200686117051) (lf 126458065109076) (lf 140200686117051) (lf 140200686117051)) (node (lf 66526426865737) (lf 1507432) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 1155085) (lf 954848891969896476) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 8855392017465150701620) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713432342723) (lf 17047519332) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 693629116385280008) (lf 1892455) (lf 1892455))) (node (node (lf 10403111059) (lf 12886040640) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 1117009268303659092) (lf 7449468967) (lf 7449468967)) (node (lf 114362699792580) (lf 1103492968776024076) (lf 114362699792580) (lf 114362699792580)) (node (lf 132507124990128) (lf 828747003763834900) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 120407060603027) (lf 1080989263955099748) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 1080983770759037000) (lf 105015777091751) (lf 105015777091751)) (node (lf 53331750395977) (lf 1103490771094913056) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326217) (lf 936849888703545382) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624773776) (lf 9150395803058917769260) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371810785588751483038) (lf 1117015860944044118) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862875) (lf 134703328591940) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 7527046280383705464964) (lf 1116987274648551468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101166882275464) (lf 8486529193584326639668) (lf 101166882275464) (lf 101166882275464)) (node (lf 8412670172896167502018) (lf 16443113520) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 765686710423339016) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14295408787) (lf 1117002667811340360) (lf 14295408787) (lf 14295408787)) (node (lf 62125695672337) (lf 1080990366889279590) (lf 62125695672337) (lf 62125695672337)) (node (lf 981897982156300426) (lf 134702523645972) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007269) (lf 8191291198819703324692) (lf 2007269) (lf 2007269))) (node (node (lf 1279039888305635348) (lf 2080907) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12416639157) (lf 136352864600136) (lf 12416639157) (lf 12416639157)) (node (lf 132505178579145) (lf 11006574628) (lf 132505178579145) (lf 132505178579145)) (node (lf 3162395) (lf 882806693846089776) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 9150593961442522431532) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288670369) (lf 15034171488) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 134704133898320) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1695903) (lf 102266796302390) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 12483739702) (lf 26941055131685) (lf 26941055131685)) (node (lf 127007486173379) (lf 1103475376321282056) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906480301) (lf 7674728314962298044424) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256632915856606773254) (lf 14227767307) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16174686353) (lf 12885606464) (lf 16174686353) (lf 16174686353)) (node (lf 130306155323589) (lf 1103478675795738646) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905708437688) (lf 7305766419586253045782) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 846763051944411276) (lf 1035930179346415644) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711688377) (lf 8486529206778466173004) (lf 16711688377) (lf 16711688377)) (node (lf 14295916739) (lf 134702523826218) (lf 14295916739) (lf 14295916739)) (node (lf 3309863) (lf 936857586492899398) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989884648439812) (lf 3449251) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 125905692565637) (lf 12483723316) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161600707) (lf 9150612004428334268512) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 5534689829625983565832) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456909) (lf 126456320548966) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 123157516910646) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 9127657480) (lf 57729259986953) (lf 57729259986953)) (node (lf 9372026984762097385646) (lf 1071931485487693832) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12416458889) (lf 17046757462) (lf 12416458889) (lf 12416458889)) (node (lf 169328347742228) (lf 112163608428616) (lf 169328347742228) (lf 169328347742228)) (node (lf 7449731143) (lf 1103486372645683226) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 891813892027105312) (lf 3162371) (lf 3162371))) (node (node (lf 14966595743) (lf 8855392004271011168284) (lf 14966595743) (lf 14966595743)) (node (lf 12685107381) (lf 1080980466318360660) (lf 12685107381) (lf 12685107381)) (node (lf 134154714382484) (lf 1103492971191943216) (lf 134154714382484) (lf 134154714382484)) (node (lf 3424565) (lf 104460584681534) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 114356189331536) (lf 1597573)) (node (lf 15100813471) (lf 126454307012636) (lf 15100813471) (lf 15100813471)) (node (lf 140200686117039) (lf 131955623329876) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610245001371) (lf 1103490773108179006) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81000834017446539126980612) (lf 10470088732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11208532105) (lf 1026919677798563892) (lf 11208532105) (lf 11208532105)) (node (lf 125907840311491) (lf 131956831289446) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 720650713075810312) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161240211) (lf 918844284206678088) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 123159933567072) (lf 16040468655) (lf 16040468655)) (node (lf 114362699792520) (lf 9395961868) (lf 114362699792520) (lf 114362699792520)) (node (lf 2023669) (lf 7674566191972782178324) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 139653278367755) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 9150593976835685220424) (lf 105015642841239) (lf 105015642841239)) (node (lf 62128917192777) (lf 1103503965234642976) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162383) (lf 1071957877524906022) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 7822320301741961707564) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 1080989262411497558) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612367) (lf 134703462678598) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1187979) (lf 900818890580885556) (lf 1187979) (lf 1187979)) (node (lf 10994466657705893576714) (lf 1144039661758087220) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8412670172895966150788) (lf 2007128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 7453277314084833198088) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12147990677) (lf 1035940073541779532) (lf 12147990677) (lf 12147990677)) (node (lf 11879702701) (lf 1117024661466447984) (lf 11879702701) (lf 11879702701)) (node (lf 44535388921869) (lf 108861583835156) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 7010456384819777716246) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397525) (lf 139654620831864) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526455) (lf 954875276960628812) (lf 12953526455) (lf 12953526455)) (node (lf 132505178579089) (lf 1103475378334548006) (lf 132505178579089) (lf 132505178579089)) (node (lf 3391773) (lf 7305766433879904206896) (lf 3391773) (lf 3391773)))) (node (node (node (lf 73735) (lf 3309929) (lf 73735) (lf 73735)) (node (lf 15369281699) (lf 126455380754476) (lf 15369281699) (lf 15369281699)) (node (lf 869299194036617376) (lf 139653279334500) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12986944728738332016672) (lf 16442523736) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1140957193) (lf 12214255623) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510458404) (lf 900819986804178998) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1035941177416278150) (lf 12349145096) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503521126143398363182) (lf 891787498916200456) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12282159251) (lf 139652204912724) (lf 12282159251) (lf 12282159251)) (node (lf 12550840499) (lf 8486529200181396406336) (lf 12550840499) (lf 12550840499)) (node (lf 936861435992506508) (lf 1103489670912180246) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007277) (lf 891795196571336726) (lf 2007277) (lf 2007277))) (node (node (lf 2214846487) (lf 9150449837458353291292) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559963) (lf 126457528238156) (lf 105016045559963) (lf 105016045559963)) (node (lf 981901281160872082) (lf 1103490771766001706) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244331) (lf 1071965575314260038) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 30239724199971) (lf 7822320306140008218676) (lf 30239724199971) (lf 30239724199971)) (node (lf 8338874188302428700867) (lf 1144040764222521440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 195720049893444) (lf 666607517547266056) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 11879587985) (lf 131953878720624) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488486564) (lf 131953610063926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745221) (lf 1103464381473275916) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913457) (lf 7231817308207136849932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 101165137297544) (lf 1785995) (lf 101165137297544) (lf 101165137297544)) (node (lf 103916265447573) (lf 8265096218100487585864) (lf 103916265447573) (lf 103916265447573)) (node (lf 14966989007) (lf 10335485978) (lf 14966989007) (lf 14966989007)) (node (lf 3260675) (lf 8191237162221244547104) (lf 3260675) (lf 3260675))) (node (node (lf 12819095703) (lf 1026906483659030556) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 1117012568583372884) (lf 12953559213) (lf 12953559213)) (node (lf 52232641372183) (lf 1103503966308384816) (lf 52232641372183) (lf 52232641372183)) (node (lf 3359031) (lf 936856480538820676) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3506497) (lf 1071964470836396100) (lf 548869)) (node (lf 53330676293663) (lf 139648446414876) (lf 53330676293663) (lf 53330676293663)) (node (lf 7084401006900703232156) (lf 9150593983432754987092) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 48934106603593) (lf 13289062470) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 221195) (lf 98965106622475) (lf 221195) (lf 221195)) (node (lf 10847144912193109417990) (lf 8855337974269622157364) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 46734412161093) (lf 1144050659827318880) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 7305586267904576503816) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1543675923) (lf 954868683179196480) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 109963645730888) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 1103473177566429196) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657386792661942320) (lf 792710506137124876) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10404098780955983101962) (lf 15033491552) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9002857884217955877012) (lf 1026930672914841672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966972615) (lf 91270202834976) (lf 14966972615) (lf 14966972615)) (node (lf 3514795) (lf 792723700276658212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 106113677893777) (lf 136349911810076) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200551866543) (lf 123159932829782) (lf 140200551866543) (lf 140200551866543)) (node (lf 120410617757850) (lf 134702925938750) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 112711552868493) (lf 139648446849052) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879620745) (lf 14631206964) (lf 11879620745) (lf 11879620745)) (node (lf 125908377215173) (lf 136355548954736) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805189808295) (lf 828753600028393480) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 29139004465157) (lf 1026930675263766600) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040452263) (lf 15033909344) (lf 16040452263) (lf 16040452263)) (node (lf 1486230763019452426) (lf 1103469879568367636) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2023635) (lf 747678907909849108) (lf 2023635) (lf 2023635))) (node (node (lf 8043618171440365453450) (lf 16107044875) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010591510958326464662) (lf 9150611991234194735176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912858317001) (lf 134702523777060) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178773) (lf 91266445148198) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 8265096202707324796972) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421881) (lf 1117019159478976598) (lf 106115691421881) (lf 106115691421881)) (node (lf 9371954918371161129118) (lf 1103496271471706186) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1302667) (lf 1035926879402246196) (lf 1302667) (lf 1302667)) (node (lf 102816082649251) (lf 131953475846196) (lf 102816082649251) (lf 102816082649251)) (node (lf 56630687899719) (lf 1103463281693196296) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196222757368004680) (lf 936849886690279432) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516339626117) (lf 119860995612756) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460909) (lf 112163071557696) (lf 12953460909) (lf 12953460909)) (node (lf 1495237412451287052) (lf 1103503964429336596) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1144050661371723958) (lf 747680007421476886) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 103914386186381) (lf 98966515908636) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 1008918473160179788) (lf 12953526453) (lf 12953526453)) (node (lf 8855446076609906966728) (lf 1103490771497566246) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3244321) (lf 96764003287088) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 17047060524) (lf 11611185285) (lf 11611185285)) (node (lf 5033746499) (lf 2080986) (lf 5033746499) (lf 5033746499)) (node (lf 123709957996704) (lf 134706147213416) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 3288473609) (lf 139650191646774) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 116560447045686) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 1103492968507588616) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735727) (lf 909801898499457032) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416376981) (lf 125353386082390) (lf 12416376981) (lf 12416376981)) (node (lf 12282388627) (lf 8855473088855513284672) (lf 12282388627) (lf 12282388627)) (node (lf 5436465223) (lf 1103503964563554326) (lf 5436465223) (lf 5436465223)) (node (lf 140204310388927) (lf 101165405241370) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375596059) (lf 1144024266984456220) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 17047322700) (lf 105015911211163) (lf 105015911211163)) (node (lf 1531272257522401300) (lf 134701583761450) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178801) (lf 122058139484248) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 936857581124190278) (lf 548883)) (node (lf 10625612834976808796176) (lf 9150593952646429409308) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405495) (lf 8855464092651374805076) (lf 106115691405495) (lf 106115691405495)) (node (lf 66526426882121) (lf 134705074077790) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 1269899) (lf 810733703893778460) (lf 1269899) (lf 1269899)) (node (lf 12282355879) (lf 8265096207105371308084) (lf 12282355879) (lf 12282355879)) (node (lf 55531042021381) (lf 1144040764490956900) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099004218327990436) (lf 6493947543058389352456) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10403094675) (lf 12885426183) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 13691732044) (lf 7449485359) (lf 7449485359)) (node (lf 114912455614661) (lf 1103486371706159116) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507191877809) (lf 891789699013197836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 102815008792731) (lf 1035953267681312868) (lf 102815008792731) (lf 102815008792731)) (node (lf 170428463505446) (lf 1117002666804428872) (lf 170428463505446) (lf 170428463505446)) (node (lf 1712209) (lf 12349341728) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 90166933520420) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (node (lf 15100813457) (lf 1144050655263916060) (lf 15100813457) (lf 15100813457)) (node (lf 7084410014100092207262) (lf 1035951066443415638) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690001951) (lf 134703328460868) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 112711552966797) (lf 1026915282100977708) (lf 112711552966797) (lf 112711552966797)) (node (lf 101166882275492) (lf 123157382692916) (lf 101166882275492) (lf 101166882275492)) (node (lf 117111747289221) (lf 16442982432) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 6494019600652427411464) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10182981046450943836164) (lf 13422362635) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 62126769446959) (lf 1117018064396681316) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410416439491) (lf 1103473178103300116) (lf 120410416439491) (lf 120410416439491)) (node (lf 1728691) (lf 891794095985967124) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 2080775) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651826838) (lf 9150620998433449492552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178595529) (lf 1103492970386636836) (lf 132505178595529) (lf 132505178595529)) (node (lf 3277079) (lf 891806190613872682) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 1116987273641639980) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 2080854) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018385) (lf 1103512764146368586) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1433735) (lf 12080734260) (lf 1433735) (lf 1433735)) (node (lf 837764100167843978) (lf 1144046258827952180) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113812943986883) (lf 1103469878763061256) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175177901) (lf 855758701897170952) (lf 16175177901) (lf 16175177901))) (node (node (lf 7822230220957683957892) (lf 1026937272333533268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833297) (lf 9150539929242110165056) (lf 132503030833297) (lf 132503030833297)) (node (lf 130305886871749) (lf 1103469879702585366) (lf 130305886871749) (lf 130305886871749)) (node (lf 25233924184) (lf 101165136805910) (lf 25233924184) (lf 25233924184))) (node (node (lf 720662262378037388) (lf 100066027552796) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16711622837) (lf 1080983771027472460) (lf 16711622837) (lf 16711622837)) (node (lf 8855446076609906933904) (lf 134701315325990) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3211559) (lf 999903583229689918) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281669) (lf 100067638165556) (lf 15369281669) (lf 15369281669)) (node (lf 14161584323) (lf 8486529217773582450784) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 7305541231908302716936) (lf 15369789635) (lf 15369789635))) (node (node (lf 5436219409) (lf 12483354710) (lf 5436219409) (lf 5436219409)) (node (lf 130303739125925) (lf 12214517814) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 9127526408) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144046262788341934) (lf 74773770731528) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10805747849) (lf 131950455947350) (lf 10805747849) (lf 10805747849)) (node (lf 1482805) (lf 918844280918343752) (lf 1482805) (lf 1482805)) (node (lf 6375989323) (lf 1103469879971020826) (lf 6375989323) (lf 6375989323)) (node (lf 140204243271870) (lf 84669375381530) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10805829787) (lf 8412670146501176623132) (lf 10805829787) (lf 10805829787)) (node (lf 846779546229620890) (lf 1026937269984608340) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 134154714497220) (lf 1103486374122078256) (lf 134154714497220) (lf 134154714497220)) (node (lf 3309873) (lf 882809986475393086) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 999907975907491910) (lf 1138821)) (node (lf 10805829789) (lf 8855464061865049227292) (lf 10805829789) (lf 10805829789)) (node (lf 106115691372719) (lf 8855473099850629562452) (lf 106115691372719) (lf 106115691372719)) (node (lf 66526963769417) (lf 134706147819630) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 42334217805837) (lf 85770967367708) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 9150539922645040398388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853827) (lf 9150666049822886068324) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616135) (lf 6493974564656153624584) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 12013723795) (lf 1116998269764829248) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 1523798) (lf 11879702699) (lf 11879702699)) (node (lf 936859236700815496) (lf 1103496267310956556) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1085498367919390896) (lf 6493974571253223391252) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 120409073885339) (lf 1117018060974129252) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091735) (lf 1117012567778066504) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843418185) (lf 1103492970118201376) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178765) (lf 101166210547750) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 100067101294636) (lf 1335331) (lf 1335331)) (node (lf 9371810785588483047582) (lf 139653009899606) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025195679) (lf 1103512763743715396) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7527046286980976582794) (lf 819754097288069172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101166882259080) (lf 125356405981236) (lf 101166882259080) (lf 101166882259080)) (node (lf 7822338331541218279556) (lf 2007224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 828759097586614280) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 117108525670547) (lf 139651399606344) (lf 117108525670547) (lf 117108525670547)) (node (lf 11215908654132681342992) (lf 16107651184) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 981896882577490058) (lf 1103486372243030036) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007253) (lf 999880487445659668) (lf 2007253) (lf 2007253))) (node (node (lf 1279039888305635340) (lf 1117024657037197319) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12416639157) (lf 17047289928) (lf 12416639157) (lf 12416639157)) (node (lf 114912724066449) (lf 1103503965503078436) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195163) (lf 891813893100847152) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 8486529189186280128556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 869299194305118384) (lf 1035953273251348580) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585320401457315920) (lf 1103512764549021776) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1695919) (lf 900819990092513334) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 105565330604086) (lf 26941055131661) (lf 26941055131661)) (node (lf 927851487757353094) (lf 93467615510536) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1080994217999302828) (lf 882780299661443080) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10256777031044682629126) (lf 14228217940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 132504104607889) (lf 14631305280) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912724033677) (lf 134702523662358) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905708437688) (lf 8191210135125922136086) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 846764701413179532) (lf 12483526684) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 2039993) (lf 125358016593996) (lf 2039993) (lf 2039993)) (node (lf 14295916691) (lf 12349423658) (lf 14295916691) (lf 14295916691)) (node (lf 3326247) (lf 108863999901766) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188989885118226438) (lf 3473785) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 125906229436549) (lf 105565196386356) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235342531) (lf 1144039664710877280) (lf 15235342531) (lf 15235342531)) (node (lf 1035953273856082082) (lf 5903624711100845686792) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 14026940557) (lf 1523847) (lf 14026940557) (lf 14026940557)) (node (lf 103915728511117) (lf 125356540198966) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933703852101) (lf 1103512759717183496) (lf 48933703852101) (lf 48933703852101)) (node (lf 1144045712428351662) (lf 828743704692031500) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 828750302433935496) (lf 123159933182048) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 169328347742228) (lf 8855355999663247949896) (lf 169328347742228) (lf 169328347742228)) (node (lf 7449862223) (lf 1103489671180615706) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 101165807894560) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 9150539909450900865052) (lf 10671579287) (lf 10671579287)) (node (lf 12685107373) (lf 1117009263874195540) (lf 12685107373) (lf 12685107373)) (node (lf 52232775721031) (lf 1103496269726875696) (lf 52232775721031) (lf 52232775721031)) (node (lf 3473717) (lf 7674737355146901635140) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 122052770775128) (lf 1138823)) (node (lf 123708011454623) (lf 8855473069064303984668) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117023) (lf 136353669906516) (lf 140200686117023) (lf 140200686117023)) (node (lf 120410684874907) (lf 1103496270666399806) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 81000834017453136196747268) (lf 10469212171) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416589991) (lf 12080300084) (lf 12416589991) (lf 12416589991)) (node (lf 125908377182403) (lf 136354877866086) (lf 125908377182403) (lf 125908377182403)) (node (lf 1612349146718330950) (lf 720650714149552136) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 7748434236364146507923) (lf 954873081225707592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 125358956822628) (lf 11745452199) (lf 11745452199)) (node (lf 114362699776136) (lf 1103503963892465676) (lf 114362699776136) (lf 114362699776136)) (node (lf 2007267) (lf 720657310145576980) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 1080990363466727526) (lf 120409073868947) (lf 120409073868947)) (node (lf 100617327796375) (lf 1144037464076976200) (lf 100617327796375) (lf 100617327796375)) (node (lf 53331750363153) (lf 134700912672800) (lf 53331750363153) (lf 53331750363153)) (node (lf 3211535) (lf 882796792335859750) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 900814489246040108) (lf 11208532131) (lf 11208532131)) (node (lf 175926223028272) (lf 1117018059967332438) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699612319) (lf 13288276038) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1187975) (lf 954862086109429812) (lf 1187975) (lf 1187975)) (node (lf 1342096881098178570) (lf 126455917625396) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 8412670172896167501956) (lf 16443490398) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642341) (lf 792708307113869320) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14295474325) (lf 13691347020) (lf 14295474325) (lf 14295474325)) (node (lf 132503030849709) (lf 139654621249656) (lf 132503030849709) (lf 132503030849709)) (node (lf 42336231399437) (lf 1103492969312894996) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 8191048005539336503318) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397517) (lf 139654620864632) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184567) (lf 8265096220299510841420) (lf 136902151184567) (lf 136902151184567)) (node (lf 132506252353737) (lf 1103478676869480486) (lf 132506252353737) (lf 132506252353737)) (node (lf 3440925) (lf 882802289893998640) (lf 3440925) (lf 3440925)))) (node (node (node (lf 188423) (lf 3342697) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 9150620983040286703660) (lf 99517413499043) (lf 99517413499043)) (node (lf 869298094524989600) (lf 15436824678) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1585320401054597152) (lf 852056) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 2214731789) (lf 12214919222) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510458380) (lf 8265042165009354391606) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1035941177349128326) (lf 1103486371437723656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203907735783) (lf 8191246156226359771144) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282224791) (lf 139652204945492) (lf 12282224791) (lf 12282224791)) (node (lf 12148170915) (lf 125357211287616) (lf 12148170915) (lf 12148170915)) (node (lf 1062963875027697804) (lf 1103490770423824406) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007229) (lf 8781541974282720559126) (lf 2007229) (lf 2007229))) (node (node (lf 4228128799) (lf 900805693153017884) (lf 4228128799) (lf 4228128799)) (node (lf 103916399648923) (lf 8855473095452583051340) (lf 103916399648923) (lf 103916399648923)) (node (lf 1744981) (lf 1103496269324222506) (lf 1744981) (lf 1744981)) (node (lf 3309867) (lf 111063023157322) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (node (lf 56628540137507) (lf 900818887292551220) (lf 56628540137507) (lf 56628540137507)) (node (lf 1613893) (lf 131956428636256) (lf 1613893) (lf 1613893)) (node (lf 195720049893412) (lf 8191020976244990836744) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 14027071633) (lf 136351925198968) (lf 14027071633) (lf 14027071633)) (node (lf 8707655931444491223180) (lf 136351656640566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166948361) (lf 1103466580496564236) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856716849) (lf 828750301761896460) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101165808402568) (lf 136354072682616) (lf 101165808402568) (lf 101165808402568)) (node (lf 101716973625493) (lf 116561655005256) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730831) (lf 1103503964831989786) (lf 16040730831) (lf 16040730831)) (node (lf 3293443) (lf 891800693055733792) (lf 3293443) (lf 3293443))) (node (node (lf 14966579351) (lf 1035913683047989276) (lf 14966579351) (lf 14966579351)) (node (lf 12953559197) (lf 8412724220483030745172) (lf 12953559197) (lf 12953559197)) (node (lf 1540282755513507910) (lf 134701986414640) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3522871) (lf 8191291225207982391364) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155659) (lf 3522881) (lf 909835982286176326) (lf 155659)) (node (lf 53328528777233) (lf 14631010332) (lf 53328528777233) (lf 53328528777233)) (node (lf 1564735) (lf 1144037464882282580) (lf 1564735) (lf 1564735)) (node (lf 66526426882133) (lf 134704134553680) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 352267) (lf 12483354635) (lf 352267) (lf 352267)) (node (lf 11745419427) (lf 9150485879449511854132) (lf 11745419427) (lf 11745419427)) (node (lf 55530505183301) (lf 126459138850916) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 675614716802023432) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812111379) (lf 105562176667712) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 1035937877941076040) (lf 3288719403) (lf 3288719403)) (node (lf 57730333745161) (lf 1103475376589717516) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657386792259289136) (lf 855785093665898508) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1270030489893355530) (lf 15033171979) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 9002857885867424645268) (lf 1035937872303800392) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16040714439) (lf 1103475377931894816) (lf 16040714439) (lf 16040714439)) (node (lf 3547567) (lf 101166076330020) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 123705863938193) (lf 17046929436) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551866527) (lf 1785942) (lf 140200551866527) (lf 140200551866527)) (node (lf 999919527894007962) (lf 130854635290686) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 95118293049477) (lf 819749699241558060) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416491657) (lf 139652607934516) (lf 12416491657) (lf 12416491657)) (node (lf 117111478853765) (lf 17047617648) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846534) (lf 7305658325498614562824) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 46732801187861) (lf 1035937874518523976) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 1035953271103864932) (lf 16040583343) (lf 16040583343)) (node (lf 113813212455107) (lf 87970862596116) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 792714904183635988) (lf 2023603) (lf 2023603))) (node (node (lf 8043618172539877081226) (lf 16644104312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925158) (lf 1144039663100264520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085573325) (lf 1103486373316771876) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195157) (lf 792726998811541546) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 116559775957036) (lf 12013887651) (lf 12013887651)) (node (lf 106115691421873) (lf 139653412601942) (lf 106115691421873) (lf 106115691421873)) (node (lf 1144037465621381278) (lf 134703731114058) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 1433739) (lf 12080021511) (lf 1433739) (lf 1433739)) (node (lf 6862972516324592599178) (lf 136351522422836) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98530627489893313900199942) (lf 1103464381204840456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860044872) (lf 101164197281800) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 117108525670533) (lf 119860995645524) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879686289) (lf 954868679890862144) (lf 11879686289) (lf 11879686289)) (node (lf 1495239061920055308) (lf 122055723565076) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2039929) (lf 855785094336987158) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 9150395794262824747036) (lf 88521223348365) (lf 88521223348365)) (node (lf 136902151184565) (lf 13690912844) (lf 136902151184565) (lf 136902151184565)) (node (lf 8265082710607389065360) (lf 1103496269055787046) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3277089) (lf 891817192172601406) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 9150666019036560490540) (lf 15369347237) (lf 15369347237)) (node (lf 1450199766641705027) (lf 1117024663613931632) (lf 1450199766641705027) (lf 1450199766641705027)) (node (lf 123709957996704) (lf 5903588682303826657288) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 5435957257) (lf 105565599621184) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577771) (lf 9150539923744552026166) (lf 130304007577771) (lf 130304007577771)) (node (lf 40136939708425) (lf 111059801817096) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773452495) (lf 936823495189987336) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805764233) (lf 126452897726550) (lf 10805764233) (lf 10805764233)) (node (lf 12550824099) (lf 131954281152576) (lf 12550824099) (lf 12550824099)) (node (lf 6376005711) (lf 134700241584150) (lf 6376005711) (lf 6376005711)) (node (lf 140204310257855) (lf 8191210137324945391642) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 4228112407) (lf 112160655638556) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844221098) (lf 9150666036628746534988) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 186922681532436) (lf 1103512761998884906) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211569) (lf 12348883032) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 999907975236354118) (lf 548899)) (node (lf 10625756950164884652048) (lf 1144037461124186140) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691405487) (lf 9150611997831264501844) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287332425) (lf 14899675230) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1400971) (lf 819740903148535836) (lf 1400971) (lf 1400971)) (node (lf 15503581351) (lf 8486457135990288580660) (lf 15503581351) (lf 15503581351)) (node (lf 97926090784102505085681668) (lf 131956697071716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 7305604282303086018568) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12013707411) (lf 12886007872) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 1035944475010842708) (lf 3154468903) (lf 3154468903)) (node (lf 114912455614601) (lf 1103489670241091596) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057660081) (lf 76972793987084) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120407194837147) (lf 15301927012) (lf 120407194837147) (lf 120407194837147)) (node (lf 170428463505430) (lf 139651399204936) (lf 170428463505430) (lf 170428463505430)) (node (lf 62127843434573) (lf 1103486373048336416) (lf 62127843434573) (lf 62127843434573)) (node (lf 3260681) (lf 855785095410728998) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3375445) (lf 1597603) (lf 1597603)) (node (lf 15101075617) (lf 7379508371979579588652) (lf 15101075617) (lf 15101075617)) (node (lf 9371810785588751548590) (lf 15033172054) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 12913153249393488019486) (lf 13154058308) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 6346382602072256233604) (lf 1035922481355735084) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96768164659336) (lf 8855446060660679245876) (lf 96768164659336) (lf 96768164659336)) (node (lf 125907840311429) (lf 16443015204) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720617126) (lf 7305676339897124077576) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10537312403) (lf 13422911560) (lf 10537312403) (lf 10537312403)) (node (lf 35737416605713) (lf 139653279072356) (lf 35737416605713) (lf 35737416605713)) (node (lf 8043708269824413548682) (lf 1103475377126588436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108019663920054450) (lf 891794097059708948) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 15944730714125) (lf 2080903) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 1144040762611908680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506252353743) (lf 1103496268921569316) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293463) (lf 891806191687614506) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 29140078338083) (lf 14631141420) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557171361) (lf 1117024657037197398) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332690018337) (lf 134704133767248) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695879) (lf 1116991672695062580) (lf 1695879) (lf 1695879)) (node (lf 837765199679471754) (lf 1144050656874528820) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 127007083520195) (lf 1103472077786349576) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676941) (lf 855758702970912776) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 1035944471588290644) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 1144030866470240320) (lf 12953460881) (lf 12953460881)) (node (lf 112713566560397) (lf 91269531746326) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716307046488) (lf 999900282413105174) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 846764701413228692) (lf 9150404801462079504412) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581241) (lf 123158993305676) (lf 1581241) (lf 1581241)) (node (lf 8855446076609772716176) (lf 1103512761730449446) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227943) (lf 104465953521726) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 99517413499013) (lf 9150404814656219037748) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235326147) (lf 125359358771296) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 630578720528236552) (lf 15369789603) (lf 15369789603))) (node (node (lf 9731940489) (lf 14631256203) (lf 9731940489) (lf 9731940489)) (node (lf 103915460059277) (lf 139650191245366) (lf 103915460059277) (lf 103915460059277)) (node (lf 57730333745223) (lf 1103503963624030216) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080995317645164718) (lf 1071931485487562760) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12416458901) (lf 136348502523990) (lf 12416458901) (lf 12416458901)) (node (lf 20669964324) (lf 981896882375196744) (lf 20669964324) (lf 20669964324)) (node (lf 7449731147) (lf 1103478676064174106) (lf 7449731147) (lf 7449731147)) (node (lf 140204243140798) (lf 828753601639006240) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805829783) (lf 8486457122796149047324) (lf 10805829783) (lf 10805829783)) (node (lf 855786745484361882) (lf 1035944469373567060) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 134154714497172) (lf 1103489672657010736) (lf 134154714497172) (lf 134154714497172)) (node (lf 3375413) (lf 891817185730150462) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1071965570348154950) (lf 1204357)) (node (lf 123705863954589) (lf 9150611967044938924060) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691372703) (lf 9150621005030519259220) (lf 106115691372703) (lf 106115691372703)) (node (lf 12691900407449987481672) (lf 15973417070) (lf 12691900407449987481672) (lf 12691900407449987481672))) (node (node (lf 80999653353768227677749252) (lf 1026906486007955484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 1144030865664933940) (lf 11879637157) (lf 11879637157)) (node (lf 125907571876035) (lf 1144046262049177700) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616103) (lf 828750301493461000) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161207443) (lf 139650862735424) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 131953878499414) (lf 11879702695) (lf 11879702695)) (node (lf 936859236700815496) (lf 114358605185036) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507124760752) (lf 828750302298767380) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 102815008776339) (lf 139653278367751) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107859607) (lf 123158724870216) (lf 101717107859607) (lf 101717107859607)) (node (lf 62128917192781) (lf 1103496268653133856) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195149) (lf 999900283486847014) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 12483657772) (lf 2617548835) (lf 2617548835)) (node (lf 9371806279240076607646) (lf 1035953265466703958) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140202833862863) (lf 1103492972668338246) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 7527046286980775231620) (lf 102266662084660) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 8855464075059188760628) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 16443228222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 7010555456314998652936) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136283283) (lf 954875280248963148) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795126800) (lf 16644522104) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 981897982089117834) (lf 1103489670777962516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007221) (lf 81370840498196) (lf 2007221) (lf 2007221))) (node (node (lf 1279038238836817932) (lf 1117024658043895920) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136901614297269) (lf 9150666034429723279432) (lf 136901614297269) (lf 136901614297269)) (node (lf 132506252353741) (lf 134701181108260) (lf 132506252353741) (lf 132506252353741)) (node (lf 3244315) (lf 101166881636400) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 125355869110316) (lf 11611185315) (lf 11611185315)) (node (lf 869299194305118368) (lf 15302606948) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1585320401457315872) (lf 134705073340504) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 7600842271574581133446) (lf 954863185621057590) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 9150449851752004452406) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486430125394151096454) (lf 1103478674856214536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 882780300735184904) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044239291965446) (lf 1080980467862077524) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8855301943827497320592) (lf 139652608032832) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 130306155323533) (lf 12349259798) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905708437688) (lf 882787996242837526) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302559) (lf 1080966175620202524) (lf 1302559) (lf 1302559)) (node (lf 105016045559987) (lf 8855464088253328293964) (lf 105016045559987) (lf 105016045559987)) (node (lf 14698569923) (lf 1103486373719425066) (lf 14698569923) (lf 14698569923)) (node (lf 3162411) (lf 999907981276201030) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122437) (lf 3506553) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 8855301945472603127860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 126458870415456) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 7305577260705321746440) (lf 1876069) (lf 1876069))) (node (node (lf 11879456905) (lf 1523723) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577741) (lf 1144039661892304950) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 1103463281961631756) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974385) (lf 828744804203675660) (lf 1974385) (lf 1974385))) (node (node (lf 87970997764232) (lf 1785863) (lf 87970997764232) (lf 87970997764232)) (node (lf 99517816152213) (lf 9150503904843137646664) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448523) (lf 1103490770692259866) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 7674728328156437577760) (lf 3195139) (lf 3195139))) (node (node (lf 12819095707) (lf 1144030864054321180) (lf 12819095707) (lf 12819095707)) (node (lf 12685107357) (lf 139652204511316) (lf 12685107357) (lf 12685107357)) (node (lf 52232775720983) (lf 114361021104176) (lf 52232775720983) (lf 52232775720983)) (node (lf 3506485) (lf 891820484265033796) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 130849266532440) (lf 1204359)) (node (lf 10805813393) (lf 9150620974244193681436) (lf 10805813393) (lf 10805813393)) (node (lf 105015911309487) (lf 17047388244) (lf 105015911309487) (lf 105015911309487)) (node (lf 122060489244874) (lf 134702925807678) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 112709673787525) (lf 10470121500) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879637129) (lf 1080962874132316212) (lf 11879637129) (lf 11879637129)) (node (lf 117111747322053) (lf 17047535718) (lf 117111747322053) (lf 117111747322053)) (node (lf 1612349146718330918) (lf 738665111585325064) (lf 1612349146718330918) (lf 1612349146718330918))) (node (node (lf 1220629) (lf 109960223178824) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 1786042) (lf 12819226795) (lf 12819226795)) (node (lf 1663051) (lf 134699570495500) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 8191075026037589147668) (lf 2007251) (lf 2007251))) (node (node (lf 6862900449933387776138) (lf 1117019160485757030) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015642742935) (lf 8486529204579442917448) (lf 105015642742935) (lf 105015642742935)) (node (lf 62127843385361) (lf 10738270240) (lf 62127843385361) (lf 62127843385361)) (node (lf 3244303) (lf 891803991590617126) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 109962706092076) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028256) (lf 139653278367830) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621479630) (lf 1103503967784779846) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1302673) (lf 98965106901044) (lf 1302673) (lf 1302673)) (node (lf 1342097980609806346) (lf 8855473082258443518004) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1630279) (lf 2007144) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 792708308187611144) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12147925125) (lf 1117004866834595916) (lf 12147925125) (lf 12147925125)) (node (lf 12953460911) (lf 900825484362317888) (lf 12953460911) (lf 12953460911)) (node (lf 44535388872717) (lf 1103496267847827476) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783975) (lf 828750302432985110) (lf 17114783975) (lf 17114783975))) (node (node (lf 103914654638235) (lf 7379472334386467536924) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515703) (lf 116561923440716) (lf 1515703) (lf 1515703)) (node (lf 123709085524113) (lf 12349390886) (lf 123709085524113) (lf 123709085524113)) (node (lf 3490077) (lf 7674737344151785357360) (lf 3490077) (lf 3490077)))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 1144040760732860460) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 139653413552230) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 134706147213400) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288473613) (lf 12214255627) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510409228) (lf 109963377180726) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1646665) (lf 1103489669972656136) (lf 1646665) (lf 1646665)) (node (lf 132507192058063) (lf 891787499989942280) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 100615985488019) (lf 14630838358) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170899) (lf 8855464081656258527296) (lf 12148170899) (lf 12148170899)) (node (lf 1062962225558880396) (lf 1103496267982045206) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941693) (lf 82470352125974) (lf 1941693) (lf 1941693))) (node (node (lf 6375612447) (lf 109961632350236) (lf 6375612447) (lf 6375612447)) (node (lf 103916399583387) (lf 9150621000632472748108) (lf 103916399583387) (lf 103916399583387)) (node (lf 48933972254741) (lf 114360618450986) (lf 48933972254741) (lf 48933972254741)) (node (lf 3391789) (lf 114361558040656) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13490069641) (lf 3416479) (lf 13490069641) (lf 13490069641)) (node (lf 56628540203047) (lf 8265042163909842763828) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412128323) (lf 136354475212896) (lf 46734412128323) (lf 46734412128323)) (node (lf 195719848296484) (lf 666607518621007880) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 14027202705) (lf 17047175303) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488486540) (lf 17047142454) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 1103469879031496716) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454063665) (lf 7231844329804901122060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101165808386184) (lf 17047437447) (lf 101165808386184) (lf 101165808386184)) (node (lf 9002857885867424759972) (lf 8855392028460266979400) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13893198023) (lf 134700510019610) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 891800694129475616) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 10469687324) (lf 14966841503) (lf 14966841503)) (node (lf 12685058221) (lf 8486511196778003169364) (lf 12685058221) (lf 12685058221)) (node (lf 1540282755513507862) (lf 134702926594110) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3350935) (lf 936856481612562500) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc34745f38e6a17ca2f6c7350bd917c639a85f087031cdc1c043878e6e0e1a1bfc73706fd40a60469028834302340d0419f811a067a0d2c08d0349136603484d889b701a426d513d8e761d42830c73720c1416e238905a95d7019c575513b864e439a87dc6cf0ec101b687d806c8fc721a43f150e181ca438219ac30b01d210ec19a50518cbe414289cc05b00d9137603484dca26f07cc323513581fa1722899c7250edd14ee29d89e6a26316cc2ac47b390f61eca897c08301be0b6401e8096a25b04140a9512b805a12ea894c08d03f2448a893c10d00611f6601784ba857f1f6415f47a186421bd2141c05f050502e63d080b88307017c0c1512581fe15e406b512381fe44862bd80d68f971f2c04d511f867e035a88ec34101ad446e21d820ca233203c3c451179012201c22150b3877e0e9a40ec30f21652046408887d10394456047831501ad14ce0488532a2270d3406b50cf8172433c0aa4537812214da888c067062e035a887c57b0c911ebe1c587aea213442429b510d8066026a885c39f056520ae41585a2a213008c06b479b81e61c62038c0b90f3621ec3c48070a20f016c0aa50f58f3602e286cc35108b11e8e3d182828f1b1e343f450bf81c601d602d80748fa7038c18487ae867310ec19c47af80b61ebc42087d30502002c00190be8f5f016c3c887af21b1060e08481e1010e0e2c0c190f5220b1eac3db50c5802202e486287768fbb21043ee510386361bd23e5c7cb01711e763ce80b8a2030c6c38850ff806a016c07181ab00de1e9c09550fda1e2110a87dc7c5041943e602d80db012e01bc87bc78d0f3143d60848152a1e707dc18c84328573021c15c50dd811603cc17990dca1e321c440147858f0a20d2877c5cf0cad21c64398870906321fc41850ed8d662ca2875c6b3206d43a622e886781e2219a3d3c7a710fa1e2a873c57d01ad439619482b28eeb03bc3ba47d9817243143ec47d790f61f5a3e7c86b0f9d1f163e2878d90d61e32870c05f21c1438e1b790a1a1421d2a3f3c7d90fce0cda870c03500d91e5e43e87968fcb1f9419b50dd809e02ba15dc08700be08ec86e82bb0f9a21f43ec50df80be43720ecc1d9035a02e404c87cb8f3621ec3ca477f81be0b6419b47758116011c05740058f961f4c3ba877f0f12205c002479f8f3e02e2002c00500e1204e4358812a1bb08ec14150db88ca17ec26550d980da00040a950d78f2e1f9e43e87e6a1ab0244869c57701ad434686780b8a19b433405c47ab90d61eaa867c7ab10d61e7a866c7a120c6054a3f6c77f0fd9001600284c890cf022c0e388668f5321ec3d450cb80ba00dc07190af80da02e485787888f73217c3dc47c1901e1f0285dd0bb0f9543260f08152a18f21ec3e547b590fa1ed2407c87b101d431643e879ca187112c21950c18f82083a3e8c0e9041a02e485787c0834702340d147ad8f5a217c3e850bf82a601b485ec7a9217721ec3c450b990fa1e9a85ac08f216941660489058a16f1dfc3e947a38fa602e43bf87a2a16b0c7c16541a7811a069a859c23b0501069e08981a6a1630cd43f2c0b90fca42be43d879a90cf013405747838f06219a856c08d034d10c62c28660885f10c4068842ea0ff1b743b647fd8e6a127c2f647878f0e1ff27aec3fd20fd3d0e7ae8f430d2e3d6a855c7390ea91e163c28876a15301f40be50a781461582852c6bb0e91428e08f8176a14321bc3f8c87f0fe1427e39b909e8f0321c43c088030879427e1ac83808ea71cc43a9509da13a195a815c7312055220682e80308ff722043fd509d906221fc422509b841210fa84cc21f212f04f40e7509587e642523f9c7f3087e1e04401509587924242849c0810a35424639a835b02860e023aac73107a21d52419c8731065423e39c876ca11b18dc84247518e621d4241cc8811071422e1f483eb06ce0b22844c7bd210f21cc3f9508586aa0d0c06b50838146089c0e8508184920c84164507f844a028c0e8507d863a0b2283dc74920f319542e7c87110e6211a2e2c5c50186173a83bc7330bd941d630285e0a0e7005c01684b48483090411f83eca0e30fa41f6808f047e0c7c164504388260fa25f3c47120852f7e048857f08e214da5eec73707860fe41bf4bd397a62f7435886bd17bd2f765f386b317b92f4e5ec8bd70d6e2f4a837d06f1dce13ac76d506fa0ca3ba42778ed8a0db0fd41f6506b817e030c32050698b0a07f4320506787f61d82832c50109d23b7a26ac06909a9418e42f87aca0c30fcc1ad837ea0bf03240678030a0bb0904121872ea0b701a42bf84d4a0b3160429b50578e221c6418d90558b12035a829c1110bb541462bd904f83e619023abc73b0ead413605e80cb04651d663988758a0971cc439c8754a0930344119504788a2411607d8356a08702442bf852ea0831cdc13586908c87024423590408c7f190c069863ea08315242bb852e84eb15e428784d484c309d41308030a07f1b4c38f903d88061d8281dc3fd0ec140e612282c6a06f1d2c81ac67d206721bc427c87f109d40c638f86d30ec140be2d585bf01ad40b6392871f20570f043aa502982360682813d0271806181c61850278c1618445f950258ba61754018502386621c1a575c245063a0a5256ec6090b26142256dcadd15b618545754add8c16183456e502186620b6a284c4c50a11) (ReplayFast.packedGroup 6 0xc7c21651d9a3b2195217bc2f724a703cc0595251a10e200a927c0ad03a9492e925845ca49b011c0595225845e4892925d1590cd149261008656a48f180c2f15245909e19f2921c3cb070149061e88758a47f04ec1c0523d84c60dfa91dc143078a0e0291cc73d0ea548de086819ea46b1eec422523388fa1782918c7290d1148be2e887fca45b0c7c21a522b8c6214c2914c5d10bd9489e23884d6a44b19a4331845d22b2115a25ec6c90e3112ce259801b0979488e07a80b2a44301442a7921f88d612d290ec75124371c8c34552198ff20dba90bc5d10bdd48561ad83eca427213c33d52118ba217c2907c271070948361e28386a41702b4904c19503a5481e1a88712a40b12942f9520381f619840f99056a40316f433451ff8e521a2c344805708da12d28fec3f90ec147ee1ac8382a3f312ac34751f78c5218828fac60723e747842f151f18452115a8f7c52b0c3d47b623e85eca3d7065431045cf8b9e1d328f4c4a520ed479e3378030a3cb1d7c38851e3810214728f0c83523bf21dc3a651dd86a211728edc86f0e99476642288310bc5475e23e867aa3ab051c2f851d38cde19b401851d18c161d328e7c6110bc6178408f847d03aa15848e6c2010b1a19728e5c5d10c3d4726392861ea2270cf488951c787ea1d828e2c6e50dc6035c8de85c30cc9470e37280d6a3831d348dfd0f1087d46f6113821701ad46ee0a48384a37304f42f751b7a2aa19928dac127036d46ce1ed8760a363101c21f51af864246b611f82c8a357468c3de51a98ece0fa28d3c0850106469610481b4a34721c43a650b78af6170c06b48178b061bba004c05f102e204c85b879f00120a0a8b1c0890ade206a8aac08b01e2035a7b3c20d22aa025a79ec05101613cee299853708d615820f2cf3b03c2079279dcf3d1e7607a47b34f3d83ce078c0f58f3c9eab03f48b141e583ca078c7aa51a188ca13cc8cc519f83e603f4890519d8072039427f806e807f037c29e803f0135466e01c84e72333132488cd11900dd3ef627384f11f79465e02380b0a32b0c6c38691938afa1bba8c8c08d0c6e18cc06b801f0341463e0fa8113033d4636369855ea317025c8aa820ea3131cbc82e80310cda09da036c43b03ba01b28c3c3bf02c146160f3838b02a5460e08681ed0376067a8c0c19f0346046c30f47e785a608e43f3517f806e01ba8bec57b0c8d45ee26e8516a2f30c641ab51778e821daa23ac47508e61cba228c55308a120761c58105103a1eb40a9517590f612d2228c4510ec145ce2bc84d6a2e3100c180516f8dc61daa8b6c7230ea545ae1ac837ea2d301940fd80d68a7f00cc27c853f00de43dc04c5167821206128aec433086a0fdc8ae42bf861e08ec043805f057d459629c80988e1f1c3c3b0514b81b6452a8b1c65f046545860ff842ca2bf10d48aec36107d9456e20880d6a2b30c640ff9122a0ab07fc82a51578216058289dc1fb00ca44ea8aac7970f851bce2c486f287470e8c1cd872ea2a7161426e5055864e41528a8c58509b5453e234858509a91bce3b486f2a29b15e48a2514b806644e28a4c57909a9451e1b787f1100210f28a2c46909a9450e23484b4a2830cc456250c190364302415c81b10551bce19386f2a20b05548828184a21b4434216513f88d21372896d05d04ed44962c3846909ad4436193876aa20f118426450ff8af2137217ec5bd0e310be617e875f05f143e62d987188fcf0c1c3f382b88397072c05750f58ed2191a86dc769064e10d2865c02b022a0e0413b5065903a1eb4864487f81ea1554059487d88d212e243dc46f08da1cba1d6c0fd0b8d0e961d2872707591f2e04187ca8f47017c3d141d981ba0762002c061000921ce0ed90ca86730c2c19c486b8ada436a434c10721fd218604190f890bf076c896485d80d2449242dc1db220d1f4e0ed87d290b3020c88642bb861e0aea428c50320c901ce02d807280df016c037428180be0a0204dc08301350276041809c857b021c15e4185810a06120c4c0850311132603084c8812f020c04b44c780c2131a265c06109950a1602f828482ab01740aa415780ba055a0a9c05d02a5148604485208a4702242914099810602622a0c5970a8114960448524830f02140c3483b90e620ea425c87310a1208643f88208fbf21fc3ef47bb90fe1eea3bcc86b0ef1206e43d90f48ee721ec3b9480990f6206a403c809100d1fe640487f89093212c424483d909620f241ac84b1069209e42588268f7f212c3df446790d2119a429c86910b120964348824903321a440c484390d2214a3ffc7ff10c121063ff885c907f1ffc421482d8ffe20b2406c84110b5202e42f883e8f8f217c3e3477790fa1dda3e4c87d10191df643e87c888cf202c23340118efa00423bdc77b00211de63bc80108eef1ddc00847738ee60042036c0e300b601b240ec05f10394326084805d219142461f99090a103023c840507d811e41f23abc7310ead09d603482748a5f024429740b7811602da059c08b01651a2e399868a87071cdc1c143858e6e0e12298c0910a6114d60488534852b019c14a42cf811e0b3a163c08f058d0b2604782c88597023c1655039811e40e2166c08f059917be39a85ee89af01a426b416180ca0582058c08b016102be04580ae816b022c05a46898e661a22348c7330d211a36399868c8d1f)) (q (ReplayFast.packedGroup 6 0x4cce26f80cf017a171c03480631e6f39d476d4e7d80d2018c4284e759cea140c28290109ceb402c283900c9ce739cc73a4e798c1a258273ac06300d239dc79785071e5939ce79b80631cfa0194739890b266639d473d84e90bf239e432f8960a667018c0328815840205da3cfc7850e91001e40a881320c61e7c003815492174cfc325890b00d2018c9998edaa67f192c9a353339f2e4cfc999533789ca3b4a999c90b2666137c7cb80cf017a019c0318ee71dd63aa499b85cd0b8e139434c8ed52696267c8ec934f0956253a99bc90b266d4d46335868a83b300f40ec534f8d761b044c6534d80c60aba9a1c8a104122452995c08910e541ee18887ae92174ccc26f8f97121641ec87a933f0d5d43d626f80cf017a13c480d901d2696173283dc4df0a0e13cc357c0cf019602f4034900f20161abc2e6490b9a764d24999806920f643d4283890b02de3df2485c0e309fe141c26f8f97019e02f40348ff72016171c29c85551e1600cc89c878b0f2e026442c81a90412007c009890b07920532485c2d100d2004c01084ab028609dc7c4932b0d760f3c48550f59f2e4cfc9a1507b89ce13cc278900309e213cc69d934920f605bc7c0507b89e23e5c26f84f3019e02f4999901b0b8e155478780db0a9240642b5808900ce3e9480e80651ebe032c02c907b098a1a6c868901f21ea3fca83dd07b133d34ee69d8f3789e613c479b534b819e032c3574d3b80d234ea357d3110c8d1aae35787230d554d26034933ca68f3e5c99f533da67a141c2788fd8a68b0194031817ca67b3f542798fe6a6674cf4282850326664d0e0349010a6834bb43a750d187160c44868533f8c2a18244b7533da666338e031806919c54cee36980ad0ac14ce62e88640a66f018c77653358046004c36586c9096d4cce03184eb09da13a477653118e7e4c42998d0ef0e9d003e0678023001d4cbe2328520a65b0334065844508694cae45988cf04a62652994c86f0fe20dba8ccc2530d01003e36585308007003c0019198a62f0fdc98b53278d921a22248c4910f921e2a1dec73d077a1d4a992c6d10ec14c8e1ea8758a33711848cd532190ae19f23c6c06900c63bbc34d8eda866f1e3419b531f819e032c3234f9787aa3e5a744c06900ca018c7758e890bf23b727f4c6f10d5d3e5e98f806500d2019c7f28fd71e9e3e5c2fc87530e76259c34c8fe8a63f033c06587530e72191a98ec7612637033c05e85cd0d96171a98cc0691fad493e201924ea62f06540e753158fe20dc2989c329055d4c4603480670dba1aba987c06700ca108c1b083aea61b019c032835907554c2e204838ca61301a403393078cd61ab2004c309001100160028282a60b1ca4396824aa6070fd41f45301846e0c4c14144d78b0e135a297c46b0a5d061608381af03094bfe3a0876ca5fb186485647ff815e1f561fb87608db703c40de80ae8667045c0b042bb8d36022411d87a305060aec3ea83330ffe1b6a97dd1bf0e9d4be60e19236a5ef4bcc39752f59066200a8aad1551e754bce2c184790a614bc62dc91bd0cc94bbe0328063045e05da976d21310dd4bae39c8750a5d30fc43b052e78dba4b9639f876aa1ff146487f851ca5c7174c25b52e18e7a40aa92bc3b524ad4b7e3a084190edd4b7635e92dd108619f296ec7f506e54b6e0f887a6a5b31afc96bc48924254b563af81d1039e013405952d38cd61a22968c82710a9487e345868900ae487a967c35f026e0e12966c4030da602b417f52cb892e12a401852c9879202040bd512b802e44aa90cc051016d215e90c8856a58f1fc41b952c58116023c368827106014b0e1318386a583129428c52bf8c52196295ec081056941fe39f907ea577101c3b652b987f20dfa95bc11f0bc54ad6048808d0c454ace1298372a56308bc22e52af891619ea956c8350bc13c5e24585e09e2719043b84ef59e2e3c4c0d68ef4a5431b2c95052ab824e4aa61b892a78ff24a9643c874ca53b0ff4045808d25394a8e1299036a543024404585b70ab94a7e048808d0c66188a94ec22903a14a6e048808d25254a662f1929786e24a563fc8836a527174431252918b1a146a947c033234315ac8d04787871e1d343c38878a51b0a9422e51fd8e6e47f2945c5cd0ab925d64a3861112e94a26045808d04460742943c025018a0582942c7850bc540d681a8748a50701440595281848e0924397527f8e5e09241f6527da446100c05848118c8e02fc2e545259022149293dc0ff0b9549e608490cea4ef02242b6881a9ccf037c0748e66a00304fc1c34f7ba00219343298f7aa00340043288f78a4eb07dc1f2819ea4e703ec938c1f101ad49be2a68760a4db03ec935c1f301ad49862c384da9f773df47f78fc11f7607c49304fbb88a611247dd5269a346200a5d5c6c10d7a2eaa5d1c6b70d761acc5d152678d7a1a04819874a92731e9c06b808d07d9246e933891b091224e2933c48b090a2492932c78310e91f9e37e87e6a4c71a8c14a516783c2459a930c3190859497e87b8096a2cb036c0198f550cbe171c0d491648f4f023c18f80d6825b13f42ef806f0f4e04b2867c05d219d44160f09104a4bb015c01843078ce21d0c39742b9814a0bfa11cc30704720b4c15c525b8ae61a54264525983ea044c0b052278afe489a868c1db21a2055a92bc35908020e0292ac1f707ca) (q (ReplayFast.packedGroup 6 0xafc1ef408580d2018c8378eec800f242c73986af000e095427684f309e2021480d84df09ce13c445784f300d2400c453876112764cf406680cb017a019c032844d05463e347c08fa51ebe00dc07181db22721e243c790c70f8e083c15d83570e1a407c34d930085770fd417a92f91e1e06b47b64085800e095427884ed1ce61abc0428fdf02de19a2042ce730d5e001c12a87b509e2139c06680cb00ce019449d866305763de47e88f571f3a3ef407181db0fa60c243d783891fda4cb4222842d0ed20f6c1ec90051ed23eac2b9869b010a08ec3d142bb9ce61abc003825509e21ed449d866309e60334065806900ce019499e8f811f4a3d7c7e280e303b61f4c18487af07123fcc9968445085a18cc3b483d90c86407c7d890190ae60aea49dc65f02de3f923dac4df09ce13c445787b50ef922be76e8e2c8f6b13c427984e709be1d8445390028efb13c415fc4f309da406a12ac00700d239d435780070f6a137c065806900ce019432f82bf1faa3d647cf8f7d1c76038c0ed901109fe3fdc453876104aa3f0418487d30f5e0e247f7844521b61c4c35590130d2e1bec4ce425580d211341518f89006e01a40338f9f019a02f489c87890f16431c3be825506ae1c3480986972601095611b82d105c609547d686b50adf0c3c86f42bf800e01a499e80070a0e13f435787b50cbe137c03480651efe3d6c7fc8e4101c6076c1df88a70ec215bc7f8932d057e18cc32190088adf01940348f5b03b6038c033907b1f410afe03380691f4203340658445085a436c1ec90171f5e15bc15f48a7819e02f42a993350b911f0e4db833112291ed6034900f0a0e40521efc0691ce90dee0f387ae800f01a4031800720de3b7c0348063011341bc776806900c641bc2748ee8800f1abc744806500c6197c0be86af1ce63a2432f890b09be033c06580bd00d2019c0318023003e004c04485c906f6001c27784fb19c23a9c74c8ed11cce12d425b93351cda1d841ef870d0d563b8434b893b027a226404a81ad115e3a3c1fa819e87bf018c0348ce10ec2197c74c80671d4e019474280cb003e3a3445582670f6a3a3c0e1819f07be0f6c75783bf1d960b541c588a68f6b0374031806900ca3a140ed81ad041e1f0c3da91669157019c9a6400786f602f426f80cf0b9201a40318007115639a47338e6d09c639aa455c0bd019e17240318edd1cce39c2003c06700c63aac1bd806900c63a6c76f84df1dba02f406785c9266a1d84041865f00ca018c02c8e8b1d3a17e40ed80dd11561c3477983130ae61a6c00348ab80c6019474585f91d7e3a4c7518eb305aa22aa751c0cd1d3f00841644e9380c6197c74e80651d1617e406583f508064be474981ad11293a6e034806309873b7c2718ed6800f433c003800d09950dee03480631db63a5403180bd09be033c2e48ceb1cce39bc0118013096e3bb4751837b0cbe018c74d80dd00ca3a1c0ed80cb09860b441fa92f91d2206b48c5803d04ce3a7a261c06700c63aa40348edb0d32197c74d80dd0106019474381db09863a3438686ab1dde0a8c45788c5062615cc74f824f0f45130e03380631d5201a476d80dd0106019474381db019a008418484c305aa0b2475844c38dee016426187e49d47018c67580691db6137c3b08eed266a139476a4e67817a004c93e92230d9a1d82044c06900c602247338ea19db63a5676a84e51dd9399e044806900c6399c76884fb1dbd399e0318e669cd301a40318ceb19c2138c66f4e6789c613bc76b40898d5e39cc744865f09be032c00f8013004215242aa85531dba1d841bd83cf01120a8c7468e69029a12ac13b82e907ea4be47334e69819a008420181c307ee0b1c733c0631cce0334065806700ca0efc2168ead1d2a3a1c7548e9b1cde3a447588ea31d99022673986af1d1214e42a485550aa6137c76e83cf0ec216dc32f80cd019602f40ec8e6925f23a341ab82e3019a032c033806300b20efc2168ead1d423aa474d8ee31cde3a7c74880891d993ab6034806700ca018c7428ea71d3239b47478eaf1d963a8e0d681829d43019c031805909de3aac74e8ee51ce23a847498ecf01130c440444e8d80d2018c7464e69819a02f41fa83571cd10766033806326250226044856b03b13a56033806500c613bc7458eab1d3a3b9474985f90612076c044856b24f13a3675f8eb909de3af2740d0a106e139a6034806700ca018c02c8eb91d463af474a8e811d7639a40ed85f9011215ac06e90d11d6e0f6c1ec8e8d1d5a0c3c93c490792da241c19888aa9dbb008c00987350e6612e2744c06900c63bac76e84ef1de1130e26188aa926f06541b083e89237246c49b8487129939e63a0930e930714147fc46af8d5e242c73c898189da13cc4c090f5130539e64858f971316018c74489830d7639e47764e899f2e262c26f80cf019602f4034806312c23a2430686471dda4c442e6906e930313144b046af92163e5c4c5806900c61abc4c089490c263b6c7fb8e7d89fe40424c0c6af019e032c0348e79201e4ce42f646af92163e5c4c580691cfa1abc4c0858d1f2e262c03480631292184c79b46af92163e5c4c593331292184c26f8f97131601a480886af0d76260a999c90b1f2e262c73e8069130312ac4c086c1202239e64858f971cf2262a73ec4df019e02f403480630b8e4ccc73e8e751db1) (ReplayFast.packedGroup 6 0x3cc17983569a7713b42294bad8cd61a9a3bec77d20dd21463be8ee910a23bb23bec77d1ce92e8e35886bf0d7a2eb25cfcba517462e7a3e6c0330f99046e08d92fc8f5b1eb40ab4ce381de465a4c0c5d10c412586397887b12bf19cc018493b8c2240d2457c437086a0fc41f6481d848a41f23e6c0db24be44e23d7c43322ee10b23cac3cd0ea51bb611e82948dd71bac06a86ec8ef708841fe84568c87014405745218a42252430589408a431844303896083071acc976874a800f01940c180070a4213c42798f5e8a4301940318e8709de3a2a226c1bd01610b1e41888450cb909ee3e6828284ab033c011853081bb03747b34185819a02f41e7835681131e544048520810b22fc26288c4800f060c044800700c6047c0328177000e021432f864b03060614082827b030613cc278901c810b060c3d7808504aa17ec1634255830602140c280070f5e047c03280631f2e05dc12a808909be13c427388af2639095606580bd089e08cc1fb88fc810b060c042825513020612042c4df019e02f404285c70a72060c0c284f109ce22bc00384f309da047c03380590e9e21dc42482bb1f4a190c22690191e1e15ac23281530cb9111610088490cb906160038185030617e43d7811f07aa25bc309893a858f0f544b74185800e047c032806302ee060c044806319d61ebc0c1800709be111498d8185089e1d820c2c0630306032c05e8007088a08cc26f881d1cde020c01d931b19d6019c7548105019a01640108761037e100c1fb8e91058e07840c28eb10f6e1ee411d87ab0ef613040aa48a7888619744248804903b018c67584df089a3a52222c10500c6192c32f8eeb04f707a42b885fb088a0afa0a9c03b010604140ed809901ba1e643ca87ab0ef2206c13d81528f5f001c3c6c11f0ae70194031817a889b229c05e80130aaa1e3217bc56b265d0afe0f485fb02a9060e6718069267a257c671800700d2060c22684df0ae63b744af800719c60afc03480bd002634ec73a82f70f1b49f43b042bf8f1a0414072811f09be033c06580bd00d2019c02c8e75103a190c15f85071f42402418490e10f121e2c3d48797230a3fc422491650f5e405215fc0e5019e032c05e806900ce01647cf82bf200e0c2487084490f121e2c3cb91650f5e403a321c0230026152432192170969207678685071e151ebe0f492768f1b01a4032878c8ae7338c03483de86f70cc422142bf81ca01a403380651eb23e7c7f7830906f5060e17b82bf0305114e3d784f909fe403217bc4df00d215cc73a418380d2047c26f80230026060c1ef84b5096e17bc39481e585461a2a0c1c45305ee0ca41008069019a032c05e806700ca007c73a8761030608cc7aa85b7208e0b8c1fa83bf033e10b473381e50a0e3e847ad8faf103a3fc20c1c403035201a473a845305ee0ca410080cd019602f4033806500420d5c38781bf07ee0efc163842d1cce141c7d08f5b1f5e3dac0c18ff09ccf01a403380651eb23c2c7dd8f9f01b6260a17bc06905ee34ee73a855507bd0afe26f80691dba0afa3dac4ff1c510bde26f80bd00d2004c05882f70166100c3b087350e663b743da8e289307079c83d483d8bfa20f48ef495f80ca001c03190a2813306c404c4087810e08ec3bb409981ba026249dc95f242e250248dc7290be1242e255886ba46217c241fc4eb266d1ed626f891a8f630b6404d47af93063fd23d1c6c925a51e16065801f215a18be1fb81a0888b1ec441f862e86271e142f0400984121972003c08500ca002422284f309e23d7c00383130012111427984f10f4600047e247a380ce3e92222c00900d20194222878d9eb2141c7ad444d9f82141c7e144458012001c1898445089a18a43c685070bee0f541e4896f1d0222fa3c6c0690aea3cb22b9c8a707bd00062b8805903d217ec44480e50612206c8678789000244e2226c44d09be033c05e85c700ce019402c878d09e60aec7e28fa51ebe15242aa80e5061207a480c85731e1d1e3622684df019e02f42e3806900ce019402c8fc11eb23e7c1ef80e503d20c242a48555200e3c2c2b9d27700661e2489c444d80d2141c278844d12c2193c797816f1efd1136304860d07aa262a222d349001301a40318445089a0c4c00387a3001205bc2b9806900ca018c3c6400989be033c05e85c700d2019c032806300b23af476d8e871d5215c40f48eed09ca1a6476a85490aaa3b8c737886b01be00223d1c0070c5215d422646af89de13ec768457582de198a226c06900c615d2189c06900c60c4c22685759cee39ec2778e7e889b34ec189c007010a01a4226933d0c52137c06780bd00d2019c03282a302de198c2e685c70e1a1aac18984f309e23e947af901f0bf61a6c4b3431380d2019c03283df0a9215d42838f891efa3d647cf90130626401a2bac06900ce019480b8f8b1f423d6c7bf9009062715d4189932a889b18a426f80cf017a01a40328063089a05bc33185cd0e1a1abc76d878d9d0a3a642fb864f12c11abe03380690d56019403185731d0e3aa43c685fb12cd15ce03185f509de25843278e9c889b01a403184459d863b1c2778ec8811301a4031877d01110f7e1ef8ff70a0e3fe21efc4fd1cf90bd615d82bf9c7613f471442bb89ce13cc278900284ab17ec4b0408580d2018c042885104aa0f7c76c425589de13c47744085810a)))) (q (q (ReplayFast.packedGroup 6 0x3db67b68127144d3db662691f519513dae30786031711128e2da84a30ac13da694b92469ecf30044f88b4b183a2fc484d860b24d13d6e5b48a2518963cd61048127087e4bd49234f33841218448e04f2d9e4e307a795c60725553c9e6548c811e4b289c791c61125553c8610491c09c9f12bc139868e935f16cc4d74153860a054a4d7c4a10a2d0c164d780910a520c147278f2116713c765148127184126be294852b01220fd41f287610e361dbc4d782c3033a0fd478e4f218a5202443b88b03064216dc167866500423c7e0f680d69e3b194c01885b9014a19942b080fb00ae0c0a0a9c1531eb62c9278ac3bb0749387600388ba99ef099c3484b3f8c1e18445d24a2b90de1d224e8c267060524ae103861da1120dd218ec00712550bbe003891c85d301940318176840f08240d941539eb6054c58842038c122fc20a9cf5b048a0c1467b82e90a9234fc04885291c9e0bbc295853905a228ac0a9871b09aa1d841fd82e3139229cc101831d0c1e180c58242038c3a27440938f1d1e4a3cd47958f271e5a081c101805f062215c4858461d8c1e180c59f4153860a173467b8d3f0122393c8c7861d1632272478a8d1d02a61d7470e4153848a1d8426a8e2d1a86346471d8dc91cae35846cc806108c215c40a94f158e621d8470ed28105c60b3c693c3210e252c661a58d26945716340488529060a393c0c085b31b2e27245158a7313aa049c5808b190412197491a81b2962f02040bb431d9c3a2752122c245063a0b3a581c7710ede1cfc0024a2b81220c1472787311a8a1d847b682e31a8a29cc5158b0113aa049c1048f151e461bec7904a2b96062c5c3018a2b1c3b049c1048f1c9b2f0d14693c3fb1e6533de00c8017059e03440cf4305818202fc167802b033d0ba617785611eb614a40488e4f060a1ccc250876107f60ba46938cf7183d351639c876e9a4f29cc4e48d3f243a349a69fc10d0299349e68e8d27024e275268ec60f0c22180c5c64cf7a4361dba182c52905de15847ad852b0a720c141fd8b11139229cc67b89d4963318443018b1899ef34740868cf69a3b053467bc1271a4e180c58a49c983da08ca182c0910ec227241828b108c9b0d2438c43059c9e463c1688305062a0b3c010802b048a035c0a681ed1e363c7c01d8127024602743cc87ab0c9a34fa182ce4f0e361dbc25c84df231e0b441818719047e3db416780cd01a20c1418e8031246e040c67b8129024e347404e87990f5634fc3268f33046534fe6e38e1d230a357a68ecd0d1a2a34746848cfb1ed2341267bcd451a7e34d467b8d4b1a62348c2b380e103d61bf402e882a9393024472787610e361dbc16889c9062a3d9a4e4ce4f231e0b3c010802b048a035c0a681d703da3c7c78d803b1b2e06c44e44d979b2e366c6c78d4d1b0603842b3805d06221f2a7b3c0911c9e1d8438d876f0e323db47b34f5b85de14a4295809107ea06741f282c30ec21c6c3b789af0ca600c47ad80ff04ca0c0a7adc56100ae3cc61a383029e3f351469f86511a493c6e68a8d1d0ca233fa6a3ccd10716331a177c5290a5602442a7854b015602941778985164a194e160819b01ad0bbe1778d47162119367ad864d0ca6366a727c31f24ea07dc00f80d69a8f02440ce82c312a200c2693cf1d1e62194479a42ef85de0b9404981811e3e351c015801f02060674089810d03320b3c3d383051c9e08cc6934e4f93aa049c8da87bd1066491c8338d451a7e34d46988d230ace07ac07690ce9a8f05347274d2793aa049c6a38d410ca2349a727d27503021d84398871b0ede3dac727819f03da3c6c5b58b37235646945134f6d86421bc27b5d2751e670f3c22a4e4f833608cc78d8f5b1c9d3c7e799819d14e53c6e78d864d0ca63dec2ef8f1e9e373c6c7fe864f1eed3da602f80ed03d60e2c2b390cc9ecf1dc45644f5b9b32194472b4f578c1e18445434f338122232401882c314e53c6e2ef8f330c9e3c6a7aac6b1264139f608590ca841f038c10748118af6204269dc1f9232120fe3958e7c8f63163469d403d807a1ec2043c05f010d0f7e279883e85770aec1ef4f378446198a5d5c6b317553cbe18c92729e1f04248824f0d87ee482a785c6cb21f114fe070853e867303a419c486180662182779c401247d026601d80989de30fe491d4eef8d6219f2775c32524c53b960ff90da9dc703d493e4ee183e63d5242fc05d10bd216606d88589dbb0fc48214e7f86b639fa08dc1f902353b6e1ff92c49d9f04ec92b4ecd863a40e2753c0b100a23a9a75fc55105e23af67518eb701653aee02782769d7314cc29885d108d617c2166c5330a6200bc23b91eb05993ade00c801b1d670b2406a85309d631dac3b8872507ca1882757c1950c453ab63af8eab832a3aa6310872d07d93a9e00d804d242214d2751c0c101860b2401785309d3b162419080d69d3742241b84e998b2e195274ac72707cd3a4e438874a9d2308a43324e8f832a2602746c361074d3a2611786629d0f1cec3aa4e8588324bfa73fc3f307cd39f61f483ef07ea42020e5c0f1039539ee39586ac9cef1c1c932874e9ceb1cb41d54e7386b60fcc1f44e71a2ae05fa737c0f5016900162c183210ddd000e00180048c8b16240ff87690c8939b6029814c964f1af435b8b269cd71af435b8c869cd3181c3004c8b8d7e1ae43618c8a9ccf) (ReplayFast.packedGroup 6 0x4cb62c18710a657101c21e531d824e49d298dc09125961a24348847904e600c2987c24d06dd4c062bb926899c7338c18152fd9f5614c297ad06f0a614bc630892c7841243f27d5c5771f554b162ec819d0c410c4e189874ca54f181c4fd4fb188263ec28dac7271db945562bb85309e4f1acc3a54e958b1a1c624c3c85111160fd479392e71f762bac7d092e722aa3a544c38c1d177e304c3598183206e121c1268b7d06923eb604082ae930f3eb42458987144a457e093901d86e23e0680e87f6930f3e044c34fad97c63e047d64e95a5ce455474a8c0aa2ab2a44821cac7156a2a2c55e900f8916060a7ddc4230e821dba7d6c98717c53c9e60f83f51f422b24428888b1e4e32a47c0d0db1eef181c30986610b7a2e22793cca9130f1d344c3886e9e3746d46394e95992230e47958a129a1b11c42bf8530930f20c42f185e1024e284c24589e6911706547bb485187ea054c75582b88ca7160c37a454b8342457a174ce950edd0ae60a982e922ce0fd4048854b0b6e19948e389870e420f9c44582b88a970ba45fc854b10a2194a4c3c1ed03e20faa48cc60713f121461fa8fa11fe63c9a329c54b07ea3fcc564454b87ea054c2a583ed0e42471a2a5c2e9034200b44288536860b444c329825f05f50ba60a98305239e152c1fa8ea9002634fc82682e88a9702440a9852907ea3aa40cd819d0a56152a15cd11305720c9c38a4653a22600c405582fe8a97444c17d82ff0156095c018430587ea0d2c7dd82fe8573444c15c80d682a7194c7c0815311ee0fd42a58fa1060a24642db90429233152c18283f51f422464821854b060a459c4288fad014a3cea48cc54b060a0fd47d090430a960c148b382c10cca21440f69154860b0c147bb488b8b06403a2a5c54b0ca725e40a9454b9eee0f942948153010602444c3854b238e1c6c686876f1e36222c32980fd01fe33fc684843b12313c6e1f2852907ea0244445865301fa03fc22c49879eee0674294852b05860fd40a98091111600c432980ab0ac2015c18180fb0ec2020c78d8986a52f15242bb85ed0ba6174429b529598a6182c613527d812240942f685ef08d604d40185279a00e1d2293bc6bd0d822a1293ad2a706e541f65128b69041241f2939c6bd0d822782934c5830e2d449e04885ed0bde11ac8935265830631da931c6bd0d7e2eca8eac4ad23a9497e2cd865ca4af18543068c2ea4a3001c49a523f800e24ca91dc007120548d63dd903f8be23cb608f820685c7067416183f50ba2194c01880a5095a15842f880ff05c52c0e0fb843282a7054c58f8f2d02a640fc581521b8c0e1844615520b823e0dc287cc40707192c0e6328403160643e22dac5b501ad459e0119166a1fb43f43a651df8c162fb28e7c5b70cc146d63018c3ca07f054c7968403015a40fc632519786920c0a581c2c1015a100c04885830a6e008c235933b232e0f94581519783a203f48c8c21501ad462e14886aaa07f3ec47d78ff307ca40fc8bbc21f03a1459e0678536a2cb1a2423c8536a20b21bc43b88311092473a87cc7610e361daa796c1531e5a2c7a42ac83510a941be23c906e9a4f0c546934f7984923de287ad2ab140d43c630386131711438630890df8c262e5a86dc61121a3181c61750cd8d6e1d22865c6c30e9142c625092d2822707d408981a0a1434a542f15089a356081a83ec40720f71fcc1b8506f88d61a227b6c41316053cb67b68f2d02a6410e8218c64a08f181c4ff504387ea410c3b08b030e36109c3b585830a6e40fc23585b9014a1582821caa517f2281c629812718c618449544f5b9eb618443a68879100e426c503503f8a6e008c3d35039894233da818c1271435407e10481b8a03b20d42f34f6d82a63db46325019868a274280ad01516d5405e21083a8a02b289c60f82c71899404e511812718353db639887390ed6160c29b847708f23db2796c8511e59403e1a48714a013182c30a8b78a00f4b1c43750058e7245ba428c5830b520d2438b477d8efa21427d7cfaf22dd3cb61a48f2c9ffb049c7f8c37124a2110a7dec12714253db639c8fbc9e5b054c7968f6c9f7b1cbc1f0876e9e5b0bac7de853707ea3e8401182c101223fc479680d69fe7109c7d84ff18b761c627b6c1530a6e008c7b683f51f420c0c2a580910582029406b8fad1e5b3fc42138f2d15913fc61fa8fb11e5a2a927d6c3f50cca1d8496d8fac9fdb3a6c0dc4fc581da20aa7e1c4431f8343c43a54f6d82a62a941fa83e51f623e847b68bf89f7b16dc79d4fbb8a961c627d8c76f1f5f1c6c3b04fad8e424c0a7d5c5830e29054e7c081529f4b0c7c97887a69f3b18442f44f81812214ac29480ad1f3a3e9420181d303a218842ec8fab060608fc0298f809f573eac07d821522293e967ce85290a56064c0c78fa49ce339c40be4fa5815a100c7d28fad06053e960488fa49f5b3eac1a391149f57008406682ce9f4b08fc1328f809f431cc43b04f9d832a40fc31042e380a60c0a0a9c1531eee0b8c5884f8d847e1a3a7c5c48920e90b8e0a986211eee0b8c59c4f89994e166c5da42c78c06049c10482c7248d3e061678f35819a00c2171ca730e521c9438f85290a563cd4818876b05c63dec00282451efe13543564f7f8b62198279ad0670ede101c58a8b0113aa3cd45924f7b8b6e1c627bcc23f0d153dde310871f238d)) (q (ReplayFast.packedGroup 6 0x3cc2b0532d87e2104c3b882e90b061b9499b853682a71b2c33e916701220fd40a98ff31f5e444a909c6cd24253e96245848916e53e363378f8c8db716dc332932d22ce024429b8f3b003603c40e587ff0db602bc39083ed07d2085c7d252cd80ae12e2909c3491f5541f6245921285730a4483e41538572054c9665337805e0b22959c67d18c9403e837932f0a6d3dde07880ae9d7b1c6c38e86a69d63440432948258e4e1cac353454ba3ca06842a583ea8cfb19f43ad86cd0d921b2c4128eb125ce263c5238a911816304c9b88c1c9d63307c412c67d0d961b24366875b0a3e2094973898f1d5a3ac475e8a1313ce28948078a1a9d7b3ddc5f18c911d7a298a758d35913893ab675682cd0b063ac294cc6cb001e1b343af80910ee20ba42c186e51d46035a4c7c7391a8a40143b5853125e611dc31083e30e5d254620982e8904b19f436586cd104a289c36586c90d9a4aca44dc4210f4d20961238eac8d3b131435d860d0d3919f6412935f10a219f49c086e50a5202444a8937e90a3066c21391330c4119f69af882527021b9436b934d25ce4b14294852b10a2024433e936d26ba4a644ff889b1436277c262898f266e289294cd2eb024e3ddc5d9929918954d769738a83153a232455e84c526ba4cde6a2904b23ce109c06b85bb266d4d764c78ac6a533181494c533785461c628d8c4c50d3b1a743a6498fa66e1aec34ec87510a61a7233ec82526be4d349738851131e27144e08a131436094c1b787f510861f8c33e867f0d6a11f49b54fb1840246c24c7d35f104a21449be8fb1269a14a4048898f25d64d729b8c25321d54d760938f7706e23e0423e8489176616cc9b8498f824e4e04372935d16ba263c64883711a8a1fc420384271002035c21f85bb040208243328c6ea7031dc43b587250e3646cc310537da69a4b9c2948091156a232455e937d1a8a1094213937f81ae16ec9bd537d958e060c359847d09121d2c54188750b66214c2b087750e22145c36b84bf0d394dee1a987189557184455551e78d221a2c25791e6a6bf4d7c60f4bfda3be2ff29b1c35108a944068808718a207440c38c535f90a220949af937926c6289a9bcc3f70a52065475586210e521cb483883e90d1e0c7c2a782c903a245dc01092daa6db12849b686890d220fdc0ca93778e5641c29b1c825239e4d8a9bac28d07494dce3a183aaa6c74d7c39992e916d62b249af873325d2320410481270352313480a92470b1a4d8c41b536d894216cc2b086890eea1cac4d7806926d94dc62b0936f8eea14729b6c7330942158434486910e521c8c0279188a6d7277c2d98f0b0ac20ca404982dea6bf4d7c9a68a26a6d30d44785536784a64ca6994874ca6cb0d4c06b5363900e110c1948718a69b0fdc0ca934ca2ef028c8bb535f904a2144564935f26c632a439892e916d54d8e6498a6504a6473c0938375024e3e042448bb519023c2c10483291fe14d869708ca8a6bf049c79191f30c0e473c617535d824e47cc3098611174231bc2d98660a6b716dc33253498402110a99bc6130e9944761a9911c9d6716dc3884857852242ca412c8511d664d249998857104a27c2695c7390ed52096428933310ae147c6958a47177e302c129809506de1fd43f1882505be4cdc2a14d2ba6662a4442bc8511d664d24695935b13ce2704509848b04a6215c33f535b938a4d261fb8eab1f5e0b32695ceb310a234ac9ad52d18a8a4b4433f4d2b824e4d248db93490352290c129932f0a6200bc016801b04ee053469553498352295c5ea8095265e14c4016801b016e053467c4f77824e3dda75ec48b012a3af27bbd3491eee47ca9add2e70a3e4d627d8c3f11f614d665458a31156a2af424580950a8a208c425867b0d664d569758ac69d67307c7598eab26aa289a9abc25306dd3aae1fb8eaaa6ab4d54999d06f26654d5642892b2a6a74d449a7c6ab052e1c5a9a5c3f11f413af60938545104620cc2f349878b7a1c42123c9871d6e3af440e8091059a0fdc0ca81d101aa034c296905f0c42074c84582470e4a058c0b7822126954d36310871f0ec14d2e1d58434a66f0ca474a52b39592049c6498be509163e049598a64a5e3160c06b51b78916407283ec7431d193d9e08f91f29e671c943104eb390a24cbc298802f1a4f349c1644987805600b4759488b809e02c2428c3f51f423ccc1fa88511116261c99b907d05d23ec42038427236e3d9a4f4c60b13d141f660f8f3387ea21444458987266e4bc41748fb1080e109c8db8f3320fa049c51289d921b61d3443788790fe2201c1b7843d049a0ca417d507da69241f463f5349a1b647ca799cf33158d46de0488faf0a62008c06b91130b8646dc17f53478d664d0299fc61123e54c6e3598748a5e3261c428888b25e24c6c513533d8aee198298dc88b07ea4cdc99e91c71d521c840cd83e71592049c98d8ca8a67b31fc5568127267343448f9531ba3e6181c30986610aee16f42e1891f12714bc61fa88511116261c98d92f0a66f030406a833d0a620bfc00d80b0a6370d2c98d531d849a1a42978c98711160fd46548a2716d618449788ac8a6370bec17f871904ca03d405852f1a5e20ca498e824d05f5261e428931b130d4c56093843d262a2002799caad138a3ccc53a531b86920b0c7d58531004600b423c931b243d4cce298932f8aee) (q (ReplayFast.packedGroup 6 0x4ba41b948279382288c50989df0d7e166c8cc884f10c6408c97489d8836f2f940db8a268a8b209c3df8be114c2151451152f582a645947479393190248d425292190b8a2f945328a271f124b4604a8d16a46b48a48b251678d861adc344866b175145960a99165246a31944a88c6322ce3512959cc7d14a231fc6378b591a8a094c1989299880e451a91ad235095611ac29a5235a46a14cc2c18c651a56318a91ac6cf18ca318c40bd2d30e7235143b58425102d45960a9916524693db67b686bd0d862e827b6cc8f0d822ec24a8c3f11eda254291ad23508fa3184527904318ad48d62f687250ba614dc2c19234a4fb182c62652358ed631928b3c40718c22d545278c570662094c8a35165a2ca4e5c29a51658d9e12ac8b284ab0d9e15dc2b080c30e6a459c2f8804d0ffd459e25586cf0aee15848b380910e521a3c027825b2049484e40e90b2a087094c9334ea78956152e367868882a70b8c753853324260b8c0a9932d18c9054e75382e30a6a00bc29980d5059200b42c1857701a6054c82181a126fe152a821c535003600bc8b3927c9d4f054c171932e935b1d3443787f126ae293a4c7c2090cad187609e85f285c7054c17185d10c42473c82142e382a6174431081811d1e1cd428f82e3135a263c8448ea707e23e843648ac9144e174430e4ea782a61cd41719089135a263c7478ea715921744310818119020dcc51349ad85c6054c2e886210d963e841ed8d4515920b8c0a985d10c421b2c7d083db1a8a3a3c9c98a27270e174431086cb1f420f6c6a28735238e0604640837396d629946498253136224aa171c1530ba218840cd873505c60dcc974929915921744310819b0e6a4ba494c8e8f144e1744310819b0e6a4ba494c81810e6a4ba436486cd0ba2147c30ecbe5036f2994649809504a606dc08f85f108fa4b420dbc61d036d0dce17181530ba218840c08e8f06e62b1c53a89c5155a3a9c55a8ac925ce2af4793818310de11f491a437382a63a3c1718735135a3a9c1b990898d9a471a1b9c5d10c4206048448c9117c628945b48c7f14c6094c98a83730f79422697390892566284c4e0937114354ace2e88621030246ce4d892b2a11331bc528937118ed3a9e3649332935b054c74782e30ba218840c092c5135a46cc3668ca907ea1744310819b258a3a3c39a80911902422430592170bda01542358531019e0354061905f1d4e0b0c17f9383065227fc5a98c3918821acc7e15089944e32045b58181136242228d9cca902a61744747862103020b8c64091b30c16485c08f89ff25673a6c10381b7168a025451c51b382a63a3c1718c81144e1744310818123662daa4d6c0910d9226b423584a5096214c418e803101863a9c97a83f525654bd64d684a5195232045b592f50c2a2ed297aca2723671d3443787bb17ca4c5453249ad812219f429880cf0d924e6436490050d21119e2bb92f485c7054c2e886210e6a1b2c3fe82e325ce4e048d991c70dae119c4d68ac715062af434e8a9c935b17443fe85ed08fa26b499084c124c94c866488a631766327412986b5264149963a6886f0fe20dc44d8c11f242d26b663f926518dd119e39186cb09561a22171d39b02a64e1c2e88e8f0c421ff418e85290a564b1404882e319024e742568031159208d423e85d10c42060428f84668983182c30a8b8888cf2dac6548c93144e26c44d68bb504121b0430a874f10de21d443b88790f7621244038207234a195c32e909b0886048409280e103d6159c185879d0eee31342608466a73b48a40a942e38ba21ff418e86cb09560b8c3d185f10ac2013405780c101e61bd438b539ba52e054a9ccd38b00614cbe365932f0a6e4e5e23b846b0bd94e561e08e8ca72717449c8c4ab0bd94e3e09e85f0a71b20741f3538b8cde1a229c4c3ed07d20c7c16453878e6a1b2c97453858d82185481a486b827a21aa9c1c02b06ce25841f3874308694dfe8b7872723ca0fb29bec40707d53f0e1048fc28a9714d4017853301aa0b2401685830aee034c2a54ff58a0213ec2778ff4a6bb1cac1f350ef8ac21dd428b5087a1de1d32425c60d18550dce843884b06e6403c33f5033a0661d229acc5bd0cc14a662099298a62b02548d243058cde096c34542e38d92066c1fa82e3060946ce8d9876ea567097c1618300a24f19bc12f868aa1eb0efc15c5043a67a14c401780230036449a2a2c0950a8a06dc807c47d023e17c2802c5d100ae014c2f84ff38c162fc233ec6c920dd054e33e815317f13ebe36487109f571cc41b0873d0e5d3e367c682c89eb71e043a5479b86c20fba36dc7170d560a7c28d43d786524d220a9c67d201e4acc33e81530e621ce46a290050a6e14cc23b84790e5e0f5c8534153a56619f482186cb02a61b6c959935d0cfa2d5433e8c630cfa4acc9ae904302a62a948b386cb1eb614dc23593590dca00bc1648ff30f3616cc87090f48f37459c3658f5b0a6e11ac9ac86e5005e0b247f9801b0ac21e6c0574f5b8b063eac7d7877106520fdc2038f5b262a282a9afd1c118c5410e95992e70cfa4d7c8218c5718c64dac9b6c6b318b94dae9518a4ea6bf484c299535d8cfa104c996877102a64d72807c6c9201d4d762c18532a14f1b2c7d04ff38d960fdc3ea82e90e423fcc49c85bb214d4d6629b846b0d96459c0488771084a109c06b85bb0e2a) (ReplayFast.packedGroup 6 0x2dee5bd90df1735301696e929896f72fac602860d16f54c86046802727112e6e5cd860518654c765fa86091701426609e90992506074a7bcd3891ef20fb297bc5810c8d4bd626786aaa5bb03341644a818d862a0288bcac50d862a0a75aceb50c3a445c2e88e8f032a18ec73b8624a5a30fa41f5808f24694ace046808f07d5445e88b8eb50c3a12ac09e8b5507ee104c11081d508b203cc94151179d6a4bac88b529987ee48d4018916583224e2288bc61d094a314c94c8c6322ca314c30e84ab027a18a41fb92130962129424e831d246a445c0c6864101864a0c0ea919b8402421a8b2c3f7027a484c75a861d093a12ac25284b118a6466c18e9235222e49642f791b50e4a4a0c0ea820122ca4a662608c62a2cb45949af519b87ee466a91ac36706d200c2909c08d0116074a8dac21f03aa03bc0bb51b38cde092a8cdc36108461d0490983e69fdb0fac1f4808f0e4e3fb28ccd1b51f6545de2098456a2cf166c8115165880e1dba88bc13d07ee074c9c49099003202ca858cca50662298a810c5770a6d407618a82c8a02b09b434650138e4e3efa7f6c41321160fac7dfc3210ed93ee632085890ed93ed606a86409f67104c3b74f898e5a1c9421183a89ee31ccc36487609d6b0fdc63285d125363a3c0ca86250b0220a43234e77895637de23585309bbf1ccc1b3866f0e5d2e4e2cb85931725089611284589a831d0c148866b0d51345e3648fa090af1d0c42b4d038e4a1d425f2d30f0d192f6e34493770d21296e35686a91257161c26a482981a207fc84548278d9e42c23f9c11f25511f8639e836107ee0f9c40e939485bb0fdc3f08803087a110c203820107ce075415b809305b91f7e36784ab25a50b7e19883f70fc2200c81082df056e024c1f381d5080e0804220454d8fe60dba2a1d17701ad15061b0842307d1147e1b0842307cd0dce649848b17c90b1e08f8221039d06de0db81530a3e0dcc23e846b0a82209c4a888290a9a14c42a18a5b01aa030c2bb858306ae34ac16389c113ce1f7c4ec42c79e460b1c5b4454d82a6254423e87330d9e12842a4854f1256054c4a88a5b22be1532419c12706e115364e089df13b2166c30783310a9a289469586d70e0a1784419886494b7404c80e492b9836291c4f88b7d1696166c198892b183a35143b0840707b2451c68b82d71bbd24ae3618fc2905311f4600915f1415209e2a0837308d6054c41392190a6215dc6408a27194e29945f2859725a1209e2a08373036e12842a484af1902054c60f8c65258a05345138f89024e3502411c12713bd15061b9846b0a82205c29a85311d563ab406a8f790591205e39986cf0fa915363618e7686e706dc0a9851f0a9a209c4a8892b06e6150c40b8829024e0b1c52d88231066491c5a942c7824e3dc45218597058e292a414c95112560dcc28f8543102e27044ec833110522f6c512482993ce165c68686111cee1b0c35b89df1436020439f866b0d5a1a9c28b868d0532160c93d85cb1f6a3ee47d98eb501b215c48cd481794c2404c5118be116ce02541048fec8a87306c5238bbf13e22d2c2a182090662445c414437392a21b3c40b83731a0637dc5128a6316d2049c7b8c2091e4b0cc47f84df78c221b3c3a6886f0fe24c741b74d0394463c8c65243738d9e306c52389f1169630741988fc30d6e0dcc8b3492b92a2300463e8a5114162d64093833112564ce463f8bdb9a8a34ac20392f3228e0934346492b98fa1b3c40b8c7f23e643848588c770d6e3a02413c54d036e054c28f8c81104e307c6538a65144e2f9409385431256208a52dca39168a150e2cb80950a85209e63286cf0a5214ac64081530a9a06dc4138ca926961b3c969901509ba16348778f88925720cc9238c4c904f3c9460f454d836e054c1fb85410a9a065431087290e5a41c434786cf1d5915364a88c530a9a14cc06a80c30aee0d5c6308a4f16aa2f2c3efc3310b2e37da2a6c6cf102e314c4a88c6118c61b3c1fb8bf90c22293c5aa83310e9a21bc43c91050fbe1fc4403809306de10f416e824d080e0adc9ae868e8a8b19ac346454198ca0f6e75582470d9e4de21b9d0b1182506de0a9873522ca17443108181036e25441b985410bda151449583db1362209a1edcd450a9a0f6c937492b82a615142e886210bda11ac4a88181258a024449591b308fa1cd4256849f063a3db4018836712c2296c5ae8a391682094c9c24a5b9f860cc452b818314b5258639f8960925711ac23e85d10e6a02446478a611346094c0c18c9b0e7e24ac256900500a22f8404a8d02925700c41b389608a8b3a3c4a889b10a89209e6488a6316d2094c49545459382288c50989d904a60cc496e8a25253235122a0c15322ca06dc1b989510ba218840cd8181258a3a3c39a851f245211f4255846b094a12c4686854d0a62171482f80d501860d9c337835704661cbc39f88270a8232945318b691766312c64e8331041213147b8454189821d34437887510ee208440c85450a822dcc5e38bdb0b361b0c28448279382279c51189d913be27fc50d8597066213147df454d8e72351469583e325ed0dce4a885d118fa29441b992b318de094c821900f25b90dce7478a0b14a231f491484ab094a2f3c90c85c5172e02542ca8d16836f459474785d10c4206040a9851f25ea320491a81b708fa1cd42a6849f104e))))) (q (q (q (ReplayFast.packedGroup 6 0x1af449d4e87836e2da23f1d387036e1f8c60e4b758aa21c8416d47e39522150c7f993288a87094c52342db832a150a15bc4070fea0fac3f182b705b5154636587d4878f1b543b042258dca421411280d685c7122c2448b74836f15440948c6f0aa206dc1e38e8718a61cc409483f7032a111497482e30da93a1e1e38551036e2ab452883f7214e31f41298f551d0e31da1e3c55118a60f1c8b2537d8ba246e28b2d2eb27390f1e2a88b591902154452883f7214e31f41988195036e2ab41298543078e4df48a34e8d86c24e34746510987ee00ac8b24fed87ee3fb26d9c09122112ac60ca83f70a562ac491a45518aa24bac0948c9285c70fdc0ca92f70e5a0fa4208873125d20b8c8538eaf2752191a2a8d2eb18ca154497592f70e5a17441fb819520e229946268c1f04a6180c6d94551a5d62b240dbc55125d60fdc0db93ad832a31929d5c6031e2d4ea611080c325a94e9e40e86a8a74b11f433f45518aa24bac6324551a5d615449cec19507ee4bdc392872d27120fb400c881d2696091c80486471a3a030c1e080b30756058c0e8527fa4fe4e22123c195048e188a97bc19507ee47ac312900925ed40ae3968725205620a29c0c407003915469708550956304e405481d28aa34bac1fb87311f4206541fb88290e5a1c9c395862523d602442958551156204e40e94829832a0fdc9908d1d042a20a431192938aa207421f0d24510c50f1e1b383e1078d476684785891a89422e0b28169039d3d5e24f861c8a8716d41fb932127120fb41f48021063e109c2a145b58c7614a431145a58b4a16d275ac1952525345e0a485f3070a015c43d84b692930f2c82544498e320f6e1528516878f423c19082c8836f0d6c1e39380825304a40db8eb508922a42120d223233e0742094c12908922522094d39d032a06dc1fb84490252232468b8241036e112451883f7273a04a468b8ac5032a1ccc1ed8a8b088a165c53a8a9d0ec20cc430191d9274911261fb835b273a0654838813b07090f6e1fb819507b640242248f571a3a1cb497b862488930f6c09483f71f420654804864701920354061858121164b5431284490e4a1d4a9d2c1951d5a188a751c1950822112497492d501863a8c3238eaea747034c2e353a1882639fc9cd82c8a73f1314808539d836e4e64552539b81aa0c84789539984d64e5e1e49060a72b034c2e55393800e24c29c3c35b1de70f2477945338b0214ca9c2c26b0d194e0e2bb8532a70341c41bf533987ee0d6c9908031180a033421a8e7e836f0db40db924126714dfe1e891dca67304a49759338a69301440e9533982520fdc632819507b640247ab8d1d1ef31c9c3a84f57832a0fdc0948d1707b618a47cb824106c21cf49c48f7900323d5c9a5816f0ea548b614c86aca3b71c9c3a94fed9a3a02fc0f892d49a3b0fb491683e899e70cc43814bdb89521a324a4c12925d63202166c24d08fa1a42163c32f065602e2120c6cf07ee2f6c25084af1a3a0902094c1b7158e3ad4094881717ca06dc16391db15221844166862915163fb456242cd87ee06543108ea9256a188c39682cd1d5a25240678cf2a3b706dc5644f5787ee402496a80c30c8d0b1e55681b7825206541fb81b7088a32a409481b7058e3d5a7f6c59720f10b1e1fb8195088a3ad460f861107ee065416392a89eaf04a41fb8195036e3204222c4131fd906de2228b69102e0fdc09481951d6a2f942228f57183a32945f185972162312c30181b723b318a432a91d923b621320dbc1b70c45404e21a908a9eaf111463f4be587ee3dc2522c5810a6125261f683e9063e4ce2222c129032a205c75a83f71ee2252452286111d6e18445b38b450b2e4aa43a6811f10ee11140e74a459fe63d5a4a4c817025225248688eb716b125261fb8129032a2f9475a88171ee225244a58a451692300c1989349201218ec9bf83eb07d2404c845537f832a0fdc2038425087a035c400821f0fe2482c0e753798e661d829a4c19507ee1884311872d1d5a3de294cc74d255221e48edc11f100e4d240e75075890a41d27abcb4b1d6f06541fb92a9254a047c403934b039e00641009389087e1cb420386251d6e0faa5f2c3f7025206547ab88171d6a320460f861123e64a9408f87f92696074c0288be487b706541ed8622825304a45524cf39ef22f6c1b38369259525de37185ad0e2104a60948c6288ff0a2c3564129902e476c62992990c2204a2127c29b0a3104a626f8a4f179625dc4bc92a9254a1d3409181290ff221bc1b78831049a093c2f0847d08fe020434686910eee19ac364878b18ba318403986b719e5407611f901ca6ef18a43b753718d924d429afc60717894d76393876ca63b1b243484bbb8c162eea8edc8172532314c6318611263a476a83cd0790e994d2e0e781d301e202ca99ccf8d05924cce00c802f09694c76418931d0bc14cbe3718640a65b012c157531f84da1a4298ecbcb090a2e4294cceb517f13d6e1988f5a84830fdc7ab86cf0d121a2c24d824125314b7624d868ea51718545ff50df980e18545c14f578e5619bc9c44ab18e5e4c7c91a401d87ee0fa41f5801d06ce3012546ca8d150e2ac43078a94951b2a347ab861514f52a3653f861315194026062882885c74bdc1714d1d8116024405d80c925150076046801d25a12dee5bd8d1d20124c725cdd23507cd) (ReplayFast.packedGroup 6 0x906120824705b6328c09483f704921c843b085511ef10b6e1208247025208a41fb82dc848f04a41208229048e0fdc16d84110e161cb439087610daa3fb44d6470b84923192208c24705b609041fb8445032a26b21a1c12907ee08a42098459088a063494e83e7062a0b2401083430daa1d8438d93b086874a749d042db84820d6c8fe86d508220b6c6324225825208a41fb82250e421c9c3858760844b04a494e822907ee104c3f083e708b21c6c1a18e9f044909260ca841104911f86094929d04520fdc9da841307ce11641a1870f05923a44010908c85bb0f0c8ee42db825208a41fb939c848309041ad824705b60b744d642db848e09041ad89ad0e420b6a16ec1290e420fdc3b085510e5a1f845ba42db87ee0f1c39681290fc22ac2120c2db05ba31949de82409f570c6421a42db85ba091c16d89ad05b61bdc39b914705b62fe2566d2e720fe2b3421290b6959b4b9c36e907f0c6e1c5c212936485bb2b3416e8ca3935a091a566c2dd048e0b6c6514a69959a4d9c53442dd848e3eac16e502d9eba0dfa16ecbf916aa318452783310e9a21bc43892b705b9404e80981d09f57091c1fb81951f561d34437883125313eae16d8c1e96ef122c5bb4f798452065496a85c30cd11c2e20984590e161db2123c2471ef23eaa809c7610aae19927f6c3f7032a4a4c3124fab8e5a3eac6544ab186c21cb409483f7032a47ac31286350122404c0668ab09f5704a43f08c6296eb0d84396812907ee06548f586250c6a024480980c104464b523f0c63323d51cf6533825315950926094822907ee4e240e88019244619a2123cb750fc20924654424187ee04a40ca938900320fa41f6831f00424c841238223048219a2124c12907ee3e8436a824904524dfa124d3ad04910ede39e83b70ea509261fb8fa107d24e241f68fed049240b47d547e196ea1f8465453bf87ee063480452b790624ada9dec6cb02520fdc0ca93bd00424e229dec3f7032a4d341f483ed210618c431a87a6a7773cdc9dcc6490b4e19a23f0c7e108223192414c0c30c9110461fb819507d2103c20893b68fc30fdc7d088290fc2107c2108c65276f0fdc9908129032a4e24841802101ae14a43188eae905320a463253b587ee109c0c683e896ef12245bb53b3884a1b943b653b188260f9c22c83151f66448c3344b7585b62dd416d875118c54ebe8de8668a38b47143b553a19d5a3a4431b93a0a74f16c4334539d88260f0c22b4fbf884a3efc1f34ead8b72169c06b4b758e72318a16dc12907ee4c840ca863307d24e244288eaf269a10940108ead210616d406b412996ea04a46378b75036e04a464882db25ef182c61c42db96ea04a416d8c57025206dc5ba8c9107ee17440ca8e8f0c4a16049ce8149156a4e9c97b42db82522dd416d8c92a75311f428c5299a0e24adc1c251dfa436477a112c3f7082611143b6818d04492dd65ba872d23724a629d3c72d07ee06548f586250b021fcc9ce529985b6319494c8b74a7430d3c06b539d8be2074c2a78eb896eb2dd49ce92f718a5257e338895ea2631b2c24f9130a73b2dd416d8c8088ff19cc23f538da04a4ab624c85f0a3db0ee49b149ad935a2a9233fc25306de1fd442191ed0cfd2dd65ba938d1de64bdc527929525594e369c681b725ee318a99cc4230e823a3297bc19507ee0fa439a85d11d1e4bdc3b3927ea283096413483b3267142c60ca8c629ebb096413480309d471d0c1488671099e1ab25bacb7505b64e349d0861119474e745324b7585b6319439b93a116ea0fdc990938d05b6065475183e907da41c49c485511eba104401087a725ee14a43928eaf2162415435986bd2282328a9d0c2db183d2dd616d8b7518c93d9e3058bf696eb4e3416d83f7032a41c460f86111ece29945ba939da6ce2b227b3c3f7032a0fa49c682db1a3a07c47b381cea71b0b6c0db8ca8a7030f3c8ee529985b61cb497b4ea386b61cdc1fb81951ce60fb48388ea320c13ade365856096eb0ecc83042db85b604a463782db02520fdc5ba8445032a315a112c6e304492dd616d812914ae4e3409482db181618449c08b5d18ae0fdc0ca8ab525320cc46478b751d6d4e060948c570c2247841ad83f7032a41c49c08c38a71b0b6c0db812919214e061c2811f248d4ab69b38aa4a50b1b74973871322b21c428a3cc610e9a15444378bcb10623c5a8a0c35b0e6e49fc1f68729274d42c6308835b070a047c743d2850e9d24ee0a2826907090b6e1fb82db088a065462982db07ee11140c68195127642c474391410c220fdc2228195135945061fb8445032a2a92858c2db07ee11140ca81b718c524ee49d82da9d0f104c1ad8e7f274208fc5ee493b87ee11143f1c19517f10b6e16d8c010fc624ec5288c2f04a6181c994493ba70e0b6c55647e3836e31fa16dc93b0fc64e1c743861105b626b49c387e312763a1c55282db8c220fdc0ca90b11d6e47cc95282db023e201c39681cf03a6189410080a90a564e0421f50b187ee06543088a31153a1d34952886f100e20c492385e1023e122c0e78a8b04022dd48a084429d0f06dc631893b0fc64e1c0db83f7032a2b1c5318c4b056e094c3018b7506de2f8c3fb848b25590ade53190b104a6451c15b836e92772d543f18e870c224e1c49d8b75168a45962458312a14f0d4c2e08716927729d451c825316ce)) (q (ReplayFast.packedGroup 6 0x1f408053b580fa0aca553c24d113631ac9948aa6a76317442ea90aca75f1cac3918f3aa75b07b485653a39fda1c442c486f4a74307c40e6539d80620644968530186020c0c19e82cea52704f41118663039a046c2f7430786b20c1a236c055038612d4236862495872b0c35d8a88a4d312742e985f09f6f023404783ec9f4f1b243454f859f523edc16a8f089f0702449494f0583fe0fa229ac5350cfa2914781c6c923fe187c98093648a6b19f429a85370b5249a2780cf011f4e3c1416b8f849e033c0416982d91e053c0678082d51f050d0e0c98342a6ff0c5416553658cfa14c299ac0bf27454c8681590830e25147e00b81390a3d4ade1ad8380a53307dc85650078e9a401c553529388d600c293fc10502a920a605f8828a4df16dc911524d837a07040bf522b864e1bd28fec5d9032646d48eaca450c4946d630f86210a62064c82f5191831e18828adc727261248d28a3c5930a8d40ae38c902b0e2545063a18a410e5d44462349008a2130eac08b872ea1e3030405f8432a1bf13ac2828ec2a1631a2c395837ea0130d741af803094830d8c804440f80ce0334207487f80a221fa307ca4114a6183c524509983fa05f284bc15b02ed420e06080c30de940ae2be85c6a0130d940184fed8af6171a745ce8b0bf63b7a31fc63f0c4a063c32385890af61c5a7bcc5930cb93cee1d383ab03f610ca79bc95b0c0625ca6d9c18b025e08540e64d03a04a00c409a85ee927707540e982152159226e49d889b21bd3216056855c980b3b1c3e68f0896df04ec1c349ad8e5a0e9a49dcbb91846183c642489b8c2618445ce45098b2a14223d3cfcb1f6e10ec7ba46d586d61cba322c6450b7307f41d2410f821e044439745a786ca0e9a2abc21f2321154e0f884328a3f42b40e6440f80ca032c21983a48687176431042db8b362e4c5b74249881e456a120c5d70a6102a6009802300c601a425d8518803b007409482290cc64efc33485a70b7216dc1fb80a902524a7411483f708260d0c22c87270e5644443b6831b0dde217435640a98c92065412481d10e4202a42ab87fe803b007416d824118c90b6e1b0812907ee065416d908307da4e241f485a70042226a16dc3f7032a0fb49c482db058a4eda120c3f706c24c84094851f08464bfc9da83211275007609483f7003a1b2c2db85510cd219843908217277a090468e81bd048f157479d852720b1090609485510e424ef410b82270e3616dc36583f7276618dc6d98241037a157200ec247003a04a41fb85530e6a1d8409e82231a0617ca2a9c12904464e9c15bd0f116fa18345f84247848e0adc65442db82520fdc80482170ccd0ade09483f71f42091c79b8223277e4eec8158fec848f4e1c1fb92eb158e2da485882b684830fa49c487a707d9089692c8176803b0fdc1208735003a1d8412386d505b6089463242db82520fdc1148195212d091e120801d02521cd41fb8761045219a433185530aae4efc2f681d10e5a174412384131809007600e8b750481007600e8241135a1cd42a88f7905b5404e35986bd157d26b6120873507ee0f1c1209013003a0b6e16d89ac803b09045ba801c99430654312401d803a090439a8ca10aa23de4632508d8e4a17b27bcc12907ee17440ca9389005e3de2123d3b9048d404e09483f7032a3a3c1f4938907da420c9df86310f4f00843d34ca1803a32a400e82410e6a04a41fb8fa10daa3284396836706d217bc2f691d5093249bc2a9905f0cc219a49df81bb0c4a1922650d2e11941340e2a98668994304a412083f71f421b5439a801d1942091c0ca818d0c92169c33481bb1a0617ba7bcce8f2456189268bc0c1017e10d2651c24d0555328609483f71a3a402410b9012803b090439a812907ee1d8400e8ca31a2e1cb439383670bde4ecc3b682c90e1232841f54d178e6a0fdc3b08ca31a2e3a7e39291b89a2f0fdc1f3932102524ecc3b7876d059218dc3848021275d328e39a855107ee328c39683e3213217b2651c427084a04a439a83f70ec24c8430e8ca30bde345c0dd86630cd2480499a90b69a2f109c212812907ee4e2493f80210ece1f843304ca38c3a04a42118427221205841fb87350aa217ac1118177236a49340ea4ab1844619a200ec12904821cd41fb87610daa2ac4602872d0bde17b48ea84990aa60074650c1bb0cd1301609483f726424ed41f3893b058a0c843b687250bda475424c8c0492773a7c49d4247848e06ec3314ab184821cd41fb87610daa2ac45bac72d23712ac6213842502520fdc990893b00424e245ba81bb0bde17cc392849f15612dd633186690ece16c4558c751247d24ee75689038cc219a431b91bc915311a426c47e18b5e170c49c470b95961afc54342db84820fdc1ad814907020f0c16d44118d6a328216dc24105b61cd4094855107ee0d6c0a4838507024c8413482a704b217bc39290251a2e01a416fc5bd0a350b6e208824106b60fdc0a48385049a0e04884932102521cd43b086d512760a9c16d806905be127c2d8851485bf001c454939312061d3443882de8823090420883f70e6a1d8436a835b07ee05241c29071031a0e04884932112760b6c011914088230fdc1ad8149070a0e04884932102521cd43b086d50bde17cc12385d3093e154c31b84d5054e0f2c7ae877d12650b6e12c938d1eb9091e2f985530cc1) (q (ReplayFast.packedGroup 6 0x2bf410e8ad50e7e2be438d872504021adc3a58879100e0dec51a8f87238e2b4a7c3c6d10da62bd457090e10305110639c8afd043a2b54576873f15f2080420387650ece11043af8f8715f61adc852d1bf0e953e1e8df8f87214a261c56f44418ece101c39c8afd043a2b5439f8af90e361c94100876108822bec7b890b115ea46fc98d44418d6e1d2c35b886f10f2213c4038441146a1b443698af515c219ec870c47d091617b4572444186621102858caed1f0f18349ac8ade843b3e1c10e90158c662bc210ec21d04621cfc38d872511c223743b88fdd21624054002861f15e142c69748ad2a02b1c9c3af83e715a53f7637191c29f0f104c5694f8588aa3dd618d926c9e77107420d80d69e6b18cc3324be587e245da5cad1030e21194e1b283630e864c243358ea325964054520418ba1c22df4080c6151801000e3648003080209ac1e490b08007000c080865324a2062a329c6c90b6e440438887a30ca615620c5c6c9000604042db92a1172a0c1424d80310d921c641a991010e22088c097866520ae16240c5815917ca1bd49a8866b052e296a794c08b0122157a781c08d01221892750c2bb1d413a7e1d48299075d21ae7f285fb1fa9040600186c9020212ac4354101a4a2000c5ca86c9060a040434487290e5619b46328e9f0062417c0628647256904060018b950d920c1424d81010e521cac6328e9f1f0600c404686249d3f04bc1a18193023a18940ac85290c8d2d5e0ad83aa82032d5c47c8100954f0d0437087168203000c5ca86c9060a126c018868b154e17640c9862524421524294910102012f96392872702392e5636484af263d103e1df840e820302447c18db301ae155c1a9810096af000c399855080071b24399903d0005226e33587a78e860a4452d478581de02ca1b5c66d093a1a2206ec6910d1619b425a40038d922f9400180dd042e0dac38c926f25250dae364836b00061e8c24e821701ba0c143c292511a051e1605d902a86d7000c10b80dd0d920c141b587130e3216bc3c286890e5219b42f886f5026a031c79a478586d6037436487190b5e1c4c0018217060a127437a80c7019a340a1b5c0dd0d924c8210bc6c9039312c498f40dd80061b2406e87a326a219ac24e82971d3e296a06ecbe526fe03740e4866f04b60a241b1824a83931b245f28351068203743c280030962127439981c9026a17ac82f93650ec2070c3d341c98d922f941a8834101ba1e141b583532506000c7b885ef242e1c94394872d03921a2c10b8297054610cc1d347858d221a2414b82a3275d0dae06e8be526fe0d041a9800306d61e147b8436b896212741a083510d92032406780d3148210cc1b5849d0962417c1df815b0a691e1637a85c723c914d61d282970d1611b6395872307510dae337825b0512092a0e4c1cd0f0a2d5a06ec0030d9221ac001849d01ba494415182a504b609b409e8d03250e05ea06ec35300062f94364869125064a4c1a086c90d1619bc39483530d22000c258849d274646d463240038d92000c3d181c90e6647fc9c5931f0d221a2433687230e56037438987190b5e1bd406380cd231247f463241c98d92000c34882a3052e0d041a886890e461cac5f28f3b0d92000c98f835301661a4415182a50d1219b49c591ff0e6603743b081c9025e070c82f93650f4d072611180e1839a49640ba40dda4a231948fe91b520be00c4062864680071b24399800306d614d438987190b5e038428f86f501a21d8406e81c908da192433140dd80061b245f2836b0e3216bc38980e10a3e48ac3d0887f01b91e9e3128c6481bb06a41df822301ba0adc59e40dd9e123f2c3d38f751e523e1401d81dd01b91df61fe822903a9038639986c906d61d8429a8b950e661b24001836b0e3221fc11185c30e261df483980e101a21b843a2816102f205dc15380770d161cac8ba40e184460384632477d8026008c25a40e1839a023407081cc86d72f94001835106a64a0c7b8836b068241cc36483bf081e226c25a80290cda19f434582a50efa2e562368c648efb088c3be489b8446005402580550efb05d40e6815d01c242b21b5c3530682000c8398be50d9247fc399877d04da1a1412d8297096a0dac014802308d2226c3974b578cd2198c89481cc91371d14355870d0dbe088c06b86650c6a31923bec35325060d0400186c90e661a2c395872322ea005400980550446073463280e1831e035c2d786310cc9000e36480e10a3e4c840708be506a64a0c9bf80028a3f1b249a8866b05223014136914280071b2428f826d0d0a0a9414b82a3096a487c2348b7b000518fe0ff843280073f9c7ea8fa91e123b1c7ee8f950ad613cc34c80db061e000a28fc6c903521ccc345872b0e4645d40258b9481c31b248ff80e10a3e1a1490f863f1e06319228fc6c926a24c82070d0730d922f9439983532506147c136868504b60a9414b82a3113612d490f836b08d221ec3a286930d561c347848fe71fba3f547638fdf01c24a3a28fcbe506a64a0c1a88341065241cc36491ff0e664d44345872b0e4619b48ba804b00aa2dec7c392f30e1a135c37a93a301a6187c28f82010efa2d5a7c3c3291f0e4e8c388861f0aee171a7c3c93b23ca4cd428f8201276d30163a186ac972b0efc5bd8f09180a3ea416b8f8696af2e5487e8b56a76f2d5c87e8ca88203) (ReplayFast.packedGroup 6 0xb9e126806700c60b9a40ac9850c561d3443787f106de0e2439286290f76026c43c880710da1fec06680cb00d2018c8f5842d102a0e3421e8787061221cc7654815930a4aa403280630c561d3443787f106de0104126820b03be20c400387230e4e1c9403480590812206c47f87890f821cfc037888911e6178423e8e8b0d1a1acc478440f8e4a18a441787250e82228c8f5840e84ab168412a803a8ef722548f588ec84ab26143a68879100e10fc221830b03d61c94314886f0f76026c43b8849000e018c02c865d0ace03b440d878926524aa4020806f19d9026e8d388828077168431489850e4a0164442877b1c3a22d426f874d10de21dc43c87bb1092201c45f862d0c56230440a8409116e47ac44682090cba43f4076879d0f2e3ccc0c091a5040e00ec30f82550a7220ac1bd809a902b20548f588b6902b426c446477b8e8223422d0c9850e9a21dc424806500c6168470e92a9023e205432b4767820a17fa2d0c9850e9a21dc424877b131e21bc41887250b4222343b391b9117916864c2874d10ee2124437883100d2018c2d089850ef61c94007874d10ee21244c787c110de1fc41b7824d10f2201c393806700c6224c1738889880e23ac1fb83e9032a25123e0c06500c61f023bdc985001e1c94032806311721dec48287c1a372413485192a88ef748ec3a68877109221bc418876780d2018c2d0cf930bc10b9e989843c841b1d044b940eb832a02161fb83e8801f003c4bf800f130a1dec042860b12e50216042877b24ca033c065800f0c8e168404289850ef61d1c21c897312b61d9c173874524a2239434984df0e9a4e8c437886d10ee20c441c8849248e17842ff85fd0caa049c23081510aca03ac10687c109911d9e3928767081a23fa3b3c0cd019610dc8f592ab11450b9e03380651e29003e38d800f276e1c9c444400f801e1d9c3bd87fd0e9a21dc42485a10196033c320888f11761d7c4c287270e4a033c06680cb0046007c01085310c4a067c1f382c905ce492422c48bb8ebe1c9c06680210da60b241f388f4911f1c9c392888f194223d2447c61b11133b7447a400f801e23d2443c0cf019a1b3437747fd8e7e261430588bb12cd003e39f871b0196007c8cc84130ee2003c0d080cf019a1bbc3fcd08902511d8e10083cf17c91686042877b0ff21ff43b185a0801f1c6c392861f25d2003c4a84883910647ac443482f911e47ac46945a18e821cfc4c2872500ce018c444896711b2001c45d874d10de21dc3f88831109220bc4a083cf277625b446285a10cba08045f288ec8b4307a40aa90630f1e159c2d090cf04fe01d475248c5820a178a417c82f241617c245dc007123e01a403185210a3220be003891f08fa12940c189648ffb25cc47f877b130a182c4bf8629010a1c948f588a32552047c093921712b51fe61e79358810b22fc4c2808511a21dec305874d10da1fec3b187f90e820e4445a47f99072182c3fe86008ec701a42fd83cf1c0902163bd8985117e182c41e877b130a22fc30588d10e7e021445d874d10ee2124437883100ca018c3b188bd248e195c08f82011fc51d8e45f877b130a182c468873f118a1d8c06780cb00ce3e8c320922908fa4eba3b1c7f90ec60f3c70747638e7e231434d8741116a1d8c3b387fd0716389a3fec73f118a1a646b447f98e8222d439f88c500d2019c03287f90ec61d9c7a1806907160f3c7e347f9879e4c623bdc77b119e1ce4468477b8ef61ff49208fc90e82238c4b7898b12b2261403480671f3e01a41e787f9248e20bc41c860107163f1c20988fc8ff30194031811f024e05d411088a08ef71ff4920896f0ff23f242fd877b00ce01946a7477b8e7e267c032869b079e1dec3b28d6a8ef72564032801f00261dec450814d024e3c4241bc99f00ce01947a286991ebd1fe63fe924112de262c4c28959277a211432b93c1106e1fe41b8820100ca018c9df53c1840201940319247277f047c7f153bd80ca018c4189247023e049c45082211fc70f3c0ba4fc9a48226ea7c9d2b70ca93d2e2738ffe8ffb49043fe493f8b96146a3fec3cf277626ec00389330e4a1ff43a088e30e7e267c4db8985019e02f4034806700ca24fc2e585971fa63e4c7a5838b0d363f243b28fe2a777019c031835105654a46034806325214ee62529326a76f032c00f92e90ec20ff40cf53af894a060c46153a38c22421a9c5c3cf02f94dfe82681769ad301946b4535980ca355a99ac6cd06961c4a990c0b106054c2603480670d553b2e2fd8ecaa5a7129491452b788fa163428b528f8d9249be25292d2931714844ac8603131540661fd9018a4db02b48c64b6f88022dba16ec3f905b948f6364931e9c9f1b4c72751f98da233da06fc6cf23f100f606f803ca24f1b44893522b87e64ada910c4f9007201ba90fc049110147961a482630569470e33884d4a37f1ce43b583271a8946d61339350a3130ffc91e51778e7e1ba43b65015851e1aa210ec21d202a198a8a1c6c922534a1483f4e938d120c1496548659d262192881c6d70e0143861ff8760a163015425a4f8782c20d7c1c04afd83e20c9c57e48dd81fa439a10ec21d202a1dbc0f8876b064e238446e8afd845a035c2be866095f31db41908fbf07d604640d0444184623cea10ec21d15f6110457c90150ee12be647088dd043608b47ee421d8e72)))) (q (q (ReplayFast.packedGroup 6 0x27e43318f63274e07f40b08017225602c466f8d911aea25fc68787cd10d2280482189fa91231ccc5f986110e6e224435e921b1536088c09389fa912330c454f8223024e280210fcbf30c223f2439987350eb6020410f85bd044608b410d88910cc2146c7b0905708d2005495084ba843f1ccc38e871b1856258c4c289f90d66085410f8c2d1efa16b47c2901501ad3f26308811f240227e40408fa39a9e05fc0bb83bf24b12fce39987350eb62fb44a189410d7a1acc5f98bef22522fda7ccc75b1f313e7e77d87109f3316f417e920324013e5e2e087189f271d742ab80d701e607527c2c6e111b93df63ad91010e221b7c2ab4f7581ea03bc28d4f638b7e2fae116866895331c7c0648f030c8127e639a873713f22a640938bea9ec31cd439b8941112a049c45f4f5f8bf217dc71f4f519f323d441c58fce9eb30f0c9b14f4583e607b48cc4f43882647646a2908f07e23e145f24f418e6a40f279bc41308a93cce21e86d725753c66161906c9e23093481b4f058da209c49a84eff84ce3bf6368868a9df716247ba4ef983f23c12765c75f03a13a9635e8a109d17223420c92ff08b608ac7ee4e798e6a1d823c2c0470f0926b6027922292db1b448da4967935a259c4b64e278d9e1a426c2c10d022218826b6c3b322d535ae2db85589ad3023c19088dc9a9f1d740e749ad836225b229ec3110509124639289ac88c700e4231853d092233fe06d806e99fb1bac37785890edd328e19082ce89b715e426d49eb87720a4415649a18cc203f433141af835e35b40d88cfc835f06bc0d58cfe92ff25fc0d781ab1dfd25fe77d81b11ec525b677e81ab1df1259e0d78f6092cb219438347eb864e1bc2108c2110f8e1faa04bc033012d24d60848154926714348a644c988ca15ac26449238aee37da48cc7ed06710c3e34288c4810f0c3c04349179f220e2c7e3457f8afe11c426e439188f21894310868d04f711ac522405f8d92481a02ec05d00be0e42043c08704f524563af871892130f3c9b149058c66188247fc631267a187a479c3b9074e0eac1598415069e45a2473c0e5066e01ba472c24d2651236636e86a691a7015c3ec8276918b015c13b48bb8dbe1aa245cc3cb04d6476c1bf875f22da1a2a237c3c908dd0c4e3038312916f2a9c21648b5a01200c409883808a1f1aac28782b291470fcc1c2489988fa0c4a44bc26b0cd60dfc3af868a909b0ed43a0835907f2213420c83a902c6115a449c6bd206922462de851c88df1b24135830520821a2c1c1846f00aa04c401844798e521884312847914890c1e39b8306911f40942f6488d8432105c22d488986a24dc438c87130afa1bd419283cf0559221648c89ea91070fc41f5845903da2372439c6a30a3121361d8909e908f0fec1a58458908b1a6c34b8fd8907707b404680fd21a520de0f6819e905f07c4861407180b601c240ac1e90bee49fa3fec0f900c607fc890477b8ad6119426346598a1a453a304c64f03be083a096c035025916861948ca2881f047c98b43c1880e4dda173c0e500dd095673c88fc813722d473c88b680770194031803b02f600ec032806302ee080404d83d51375026e003893512e6261403480630c161d344378877106221244bf92170136256a01dc8d1007625cc12a811f07aa4aa44dd4255930a01a4032860b13763e5c0b785f70bea193c7a0403b84aa25cc007898500ca018c01d860b13761d5409e904d02f900ee4b980cf0196191c173803a84ab25cc08f800f130a0194031801f00263cdc4ad814d248e20d44188877108a09540be820105ce195a12ac0cf0196191c06688ff07ee1d344dd8755078225fc21a91eb00b3065439683e8807701a40328f4f1fca17e47eb400f8e4a003c8dc80590e72261479b803a801f003c826805900ca018c1ea817c80b3261401d80590c161ff44b940598076003c392898504aa01649a14255919e003c4c2803b00d201940318255209a25bc304893302ee047c1b892910fee212432c85f70bea3d0212ac03b0e4a01664b791b9131500ee00780cb017a00ec12a8f97081e168402c8815046501667cb898500b21d0447180670ef620549a147c18e4e1c943e048158e4e1c944be88fd0f8306548f583f723511dee32b8847109a20ec40385ff087e0e2c6c245a1807609547cb89ba881f00ec12a8f9712dd095601d825512de1ce44b9425584aa00ec4dd87410e7e25f4314840f0bf620da207c06900ca16842078f588b4301a40338f9e881f1c94007803b0b42238c1c5840e8b43261403491b9268641347be440f801e00ec4678725130a03340658069003e004c4ac8fef085a47ac826814d00d24d0c45081271e310b9e03480651faa17ec7a6425580d2019c39c873b13420f547f38fd50d323e5202cc9150e72245a01dc00f007622e42d086290e4a2424954811f00b2485c4824059824e22448f588e68077016401d80070e9a21e44038877109221bc418800f0e4e1c94032806312464aa408f8177130a032c05e806900c60804119843f2372222404dc5e1256e197202cc9850b4218a4392825504121dec4c285a10c5600ec00787250c5209540ef820b0412103c954874d10de1fc41b78041049a1eec04d8879100e20c4003872300d201940318059102a228c39f87c11132224c2f0847d05ce102440d878900de3a2c34686b3112d) (q (ReplayFast.packedGroup 6 0xf240a185ef0e5a174c2ea89b29917474c1389312991304340d04bcd821a07b40d04b9f81e22e4e02680b085b70b6c5c98bcc88232e7c64584110d821aec64444119916104464a50338c6a4642208c67719161042340c6810d8240ca5b7c3c916dd4efe2cb8700a71b1b2c3b04145828a4e328cbc6cd04ca465a98fc5d30f4d25c61a089709d273a4c18291d325964c7a80bc15d06c2405a1a5c6cd06961c629dec3ff20120e12906c3f924192f6e3358bdaa7770d641da813f07054ede20181cea75f1a2c3af916aa41f0ffc90753a187fe098c6b6538d84de228a9bbc22d0ccd18be31783e6a5e30244033832525e149ae048858124d54d663af8454a6871c9439683a8a3e30ff48f84a29a35228a406b533d957a1adc562526580ce4992870c73721c14c6624f85f2a6271b4434751e5879247928ddc40123753c5e3038f168d031b0434052bb83fe191a802c14b200a228a95bc26f02960e1295ad38d00614a461fb8e78990b1b4c64252818e561c8c1d3527f8ace07ac40d5271864e49c25dbc3fd08b12eae0fb93a097470c6c3868356973f2e7c5d58ba3176d228e1ad88a2a4cb08f49114b478c1618445a3525d8d2e15ba92dc03700de1e243eb8238a4a31b4c83351078aca138488350e789e6496a85ec0ff21cd1a9685e815485030e2c14042cf859e4c0c16446a18d421a943975249a60620741f750e78636439a3d6c0e300dd14f61c587ad0a7948ee38685cca17b42f403a5239a5020b3a918c6a32177161c26e45db83f6058208bc067073a1cbc43d8117204a176a7e2c6fd1f8903de03180f701ad0a1685d8284a44721ec92e522180160a0290ac3210b060014298802f059e4224164520b82ba0ea2491c5491245084619a843b03ba0842901c5ef237248da8fdc3530e3203e415a51e78e82108c1f98e8c9efb1b341a48f7c9deb259c77a51d98dda0ad2861c3f5218546d666b843b19b9276e5a689db024e29e2869d0d3113d46a631b916ea34f3994720869b1b99463602b84ba8a9f014439987350a9d461e02a814c8a9f11ac2a747d98e661cd400c87d89c8717e42fa8d649b9f357471d8d391ebe087a6e2cdc50d2e1a647214dc59b9e1a546e24a0180a22802890cd4f09d6141467044c7801a131a861d06d03ee0f9a84ec21b0ccd418e10d8662a01704640cf49b39eba0e0a4bac4ed09c23b5a4b5c4f7201500a6364866b0dba1cfc01486a68cb319ac36e92e70e7e19643534963a6e20a54157495d86a20ad24a5c2232401250e0bf918702ed229614882b2818f0ed48fd4015915e0052012c50d0d4d00560458025002a023445280c71286053483181d0928f0a4415840c7914a009400a80c7029a250e94d897a818f229408f80c7044604f44a392b50c52031c4a1820112d625748fa894a92bb255484e90ce928f25d48f98946914b44844bd80c7253626cc4b18943018a02ec11988cd114a4aac94d88f921862572452c8f9218622924d9d29f1365258e83192129287250c303861112c5250e4a1860b12952366394872511b145b62cb865ca24325ec89088cca187104c8615121811602340e6889f25362554063812723e6181c4b550d3919a049c4aa50cf8c0e178a861c091011e02341f7872d0c493ca63678f28a147129491885ec9e5312ac794508f8da24062831c3f711f119663d186c90cb21c42821c08b004a0054046814d02de07427dbc3f11f6d24061a487128053032401486dd0e2216f426a48af9fc623e2063c9ab115e4bac1ea8901018e0314047808d247210d48ed83ee92034bac480445389e6114a457c0c7018a023c04683bd0eaa404c3938739115d40f616f8232a06f104c47c4e7b8e4e39ea80ac3ef1671404e47c8fe5811e02347f24fef85221ab439583a69fcb0fc41f54fe3811e02341f992149f9f1b3c8f34fc984c62dba7d1c4ab1236037a24cc4990a5646327c2c5290c62187a12fc66f04be037a7bec3ff04c60bea7bac12106e1353e6788d4f1ca5216687b8858985713b427c8c2a9ec31d6c38c4f3d8b06187a615cc2b1c81353e2768e40956f404c55986b7156d314607380e51be931161a48f0a987b08a43314c2b9c66015c5004c1789fa38ca60ac3090505087e10f8cbe97e71554259454f8a9e12ea5c3c5190a363dd45c2c5551e792cfe2868e3295431ccc39887371572049c50b4a9f81ce488254dc22f2701278e09389e2951b1d6c3894a298b862faa50fc7310e6a2dea307c7370e621cd454687330c1e094c6078b3f18e52806399873510f927ee39987310e6a303c61086bf170127e639987310e6a25fe6078c210d62305a4b8c6e50e25224639987351122248635b86bd18112246399873510d330343598c148d6b287c3588a28843f047c399871d0e361cc439a8737043e2a845fa8971187a25bc0938a030d6a02047d1821510d2313c3588c451122155c268851b11ba1a9a448c7310e3a1c6c14786a90dd232a2434c73101023e8c4b789710eb621a42ab83410e261b9462848698eb616b438885870a351f361a0828d05651ad6398896f0e6630f44b8871d0e361cd45bd8b8d04461ad435f86630cd2353c6228c4f03f242dc14786e10d51087e399875b17e6184c10f891f12422e1435e86b317162e1c8948b8e843f047c5f986110c26177c399875d0e6a087c040889102fe05dc1df9259039e) (ReplayFast.packedGroup 6 0x122c54585b308c113161a18a91065a2ad436c869f158e1b042b24343836a29d42658aad041227149be8aa4865b06d453a84cb155a08244e281b7158a1a7c1a18a91027a481400184cb155a06d453a8343152208244e2813d240a2a0c54e81b7158a1b2436c869f158e23244669143157a0cb443a8819225213142f8847d09562b7454544c58ba22a921a1c1b7158a1b240da8a7509962ab410489c50d3e2b1c46488cd0bba082c3148aa506863a4c36c81b7158a2a74381883109962ab42f0847d0f462af4196886d107221d440c81b50d3e2b1c2ee820b15921944867811f0d9208045419129098a1804285814f00d605da381c6d910de0cb236cc4cb155a1a7c8578ac6865b1a7c3a68ac684fb0cb436c8702836f1a7c56381b709962ab44158a910c223a1c539874910ee2124552811f10a621bc41885e10cba09f46cf8ced02e6382a429c1b514ea132c556820104124c5c4e241b78d3e2b1c2658aad10562a4430886f7036a29d489c81b714622a2c198859714e604a44e28209114d20ae37b869f158e2324466882b267a445c35e8ab5094a151412d826d204a41da415ca9d0d3e2b1c2658aad0c161d2443788770f76212442989c510be2a2c4158a7290bf1a7c56384cb155a182c3a4886f0f7621dc4248853138a1a7c563874910ee212443a878309962ab40da8a7510be408c32e8a31040204f4927485f89962ab42c6859b1506127c230485389962ab434f8ac70c1606d453a8209131e197431485970b362a944c08a8b150617440c0849f207d20ae34f8ac709962ab4305874910ee21242cb8655154a18a4747481b90aa4aba3b3c6cd1e81186630c81288d3f4bac56446198da61f520dacac9119223340da8ac714e60f4e1e98f42836b2a940da8a730bff1cb43928fb30c323b720dac4cb155a2a7430581b50d3e17fc99e87670f4b18a483c47678e7e3ecc53945ff8d3e2a742658aad0c1606d4562874910ea21dc3c188490caa18a488185fe8d3f2a742658aad0c1606d456285971516432c43b88490d3e195c314861f12a229ca34fc201079e2f94539446188c229ca34ec3b927a117fe6b58770836f4f6499e41b5959206d455a805f119a23240da8ab5036e17fc37186e50d920d4418287191d264da413f80171e7602c480c82c9110629ca2ffc8cd119206d455a9143157a2a7436b8a8321561a74563427f8d923e5a0dac1b527c62a720dacac90bfe2b1c54e84cb155a06dc4e288c711962324466876725be4b9c5368abd263621bc43a887710a6212440d862b0c5a2a943d2865d036a28c45398413163106d63dd86b30dee29cc20991990ee206040cd86d71fba06d48c8869f01b2025413f882a9037132c55685ff158e1d9c9738abd263621dc42486570f4b080453983f127011d9e2ff8ac709962ab446488cd0c522a94539863d0c760fc42099085233611621a5d33527aa0d2a2ffd3df0ea906de26581b70c522a943b386cd0bfd1d9e9a68a72836f2a740db8d6b159106de1fe81b721b117fe0948a72836f08049f184cb155a421c56385ff036e29ca2ffc6cd07fa3e822fec63b22dd159696b8a2a88c34cec094427d89f22a0c2c6806b08fa1472105ca91153a132c5568611118e232c53a874d274621bc43688770412082c10288310ff620e442490cf0bc217fc2fe87670caa010c230812b0aca1e9440787a90ee6206c883885f04fa4c2a894c8c9119a1aec8948abca7b7147489f851aa7b32b1435e93d9222d432e86590cd0e922a0c9ed8abca7c7132c556860b24822b1a9f0c141094e17c29efc7391591492e9708160a47748ec7c551578666455c2f751f187fa492c8f853dd892a17b2380c28d05221bba265c4cb0e0144e6562933d0d7a44e278ac2911e294f6e35e93d9904e2ad29aad2291246472a992c2230cc91c063808ac89f831ccc99247018cc61c041178a749ad7104c53947018cc216346b587010cc2198c4d088c9119a4e7c7e08d2b158d3f0646688c91342198c330939f25ca35ac9aa933d1f814e7e2be9270a6ab3ec43314701958a35143b893c3158e1b5c99e8700a27325b455a4d6b95924d542658ac925ce2af489c8a830d76198454e84db0c1a4e7a3ffd35b0b6e1b2c10d822d1fba1dac3b887150e361d0418c842d26b616dc365908902a635ac2ae805101e21ffa28fc51f0f4548ee42a867aa27316f42658660a15f182c54e44cb959218cc5524157886a2bac1f340838afa48ea006c0db006644e43c487a9101e020c02d81e90ae20afc2fd90af001a055c13f84ca876b0ed445a813f213d4f5e18182f907ea328a9eac57d07f64d8c8ee80fd24e13e7e7cf8718886b0c8c14a423b83ee10d2043c23b010d476e8ed837ea7a71e140ba53d1a78e1dba9d8c413278e3eca79bc22b279d21961f88f368e0321943804b9da5021aa25c7cbb9173a182c5c74bc183aa07341fb93b085c70b8c5bf848717814f3e1a7845c86c71cac1b2836325964c9a9e6c73f0c6e1b9c3b553cb8942389a9e4c6b321c54f1e22b84551df61db2888c069222106960cf81a503f2187a9e2c47509a945861919160a66700ac01793331f9e12e20b3c16707494f0e39f876ea21b44343b747c589fa18243e287aca233041c096404d83a201340e7477ba2321dea9e0c05b061242ba8d8c0bb018a08ca854c22b2151464630691b09367))) (q (ReplayFast.packedGroup 6 0x8c009851b0a3216c43b086870975010e0318065000226140be82010bba23a44878067074a4c34203820d0c0e4702000c6110c961e340218105117e4e8c000813b245623b2000c90f00d2019c0328063209a3cfc7b98f6f1d2e000487e41058086243c3c682010412019403188bf112a04ec0ba40438c220194031874d10de20c42f1811f1de218443a6886f1062178c2f08043023e21dc424864b0f1a032c05e806500c64e8c32e8b85153e1e2c85c8175046606a429f812b020a041c77b81bd1e711e363c6891e9c3b038c07290fc970b01a403280631d0617ec761491f86da177448f933f130a23a6032806311d1247e3ac836d0bba0194031896f02fa2e14111898b1c1523a67a9817c8b43019c0318f3685df4d147a582ef04021d6491f890f1dbe001c3a685a110de387441888e92456247c08f90ce9e9708047a585729ea7088c5c24f4b823e243c03380630286387479bd0e51fe116863a6886f0fe2019c031836f0b4243f2778c20102e92c766ab8917963a01a40338917071617e47ca4b1d80ca2c747a385f91f953b7e76f86130c1a250276fc91f0c0e247258ec06900ce019448b8f528e77033c066806900ce1cec7f44b1b8e824c322bac5750bdd2c1e02a9348960b17448144a9d87e2104c95993b092eb18ec4c048a79e764f42412c3cf1e6d1ec6115845c8eab1d547748f4b20190c7e18f8a9c8d030fe40a183c5212223e434092ef24491a06778872d02861a042f847558f6225d476f4681878a050c8058143241a015c1e2909111f23bc4393835f0e5a438434088a70286483402b8ef106be1cb41e29091255a11ac24e910315222c72340cb1b078a424477887270eaa2cdc0a1920d00ae0f1484888f91de20d7c393872d21c21a044538495104a182c58248a78e6a00c4453806502f520961e2909102860fe49068ef111f21a0402b9111049a008c24a8893206a2c2c359938126c62c1c11588250dbe49c2881c3f902860f1484f934b0442075492c93d28d0311f412686150d012c6e1e290910286485c58d50e186ba3bc2485c6cf1215436639a810f0bd61b6286bc1ff25ca10ba1ecc245103a0f6418150cb848a0bea85acf6d1922498c6524f1f811a3c7a857c73516f6396a854cb7b1fcd40fe3ae845ca0231dac21b496b89ca25aa270d0032022138480d4117873a406408b503987ea0f9a81bc6cd05f90ed681285f0860f024418383b4a0331cbc23bc5d908ed404e11193b688ef175c018430788ee0c1a641c1f10465313e6248b998c0e306a5a1c0fb08960d5a088c1111cd92bf633481f30cc127863b78afd0cc51fa68138c83189e180c61045cf968627841048b98866b0e2c19a830b0b9e1fa23d9c0750f121ecc0c4500f85d63eb2805c3ff258518be31783ee9d9b3b3485a83a69f93176408e4e9d811e3a727e2c5f70d3d0f8e0fb83e320150cde072833723393e862098f9787e20f9a7a1c15323952a8e09781cc952f2a8c3038a969df715a47e24a5d94ba299c3588a589d1f1db477d876e8b9b03fc2e643b1a5be10641d893c68c8716dc38c855d01e6190a73ec7270e561aa2321c55d0c86156273ac75f1201367e2c68f349ad71d04319876e979b10a48bb4a0f8ebe0d2438984030ebe099c5e68cf68eff00f486b877e93ef283c30889f699ff099c1a4931d0e262f3689384bd11924f5a5d1c57908612e7e016801b02992e16009801f00c605340bd4b1984ae09940184af9a0e6461a563c0e3130514f60f3853c8e1749dc3854ac5944e32047918c1e957b06d44ea812716212ad6979861e955b099c98e4aa5830247da54ec7270e421cb491c4a99a4e6285208ac1150bb52a460d28624951704cc0a08030950703f49cf47c5879e42a2188c0390f890a06188828094eb40dc809497589d625d2444c0e500e9214e36488888cef00ac429401d8cee0072428c85120fd20ae068882a810703fc0414a6d8da640e2518c5bf26ed27e636990e0938b0ffc95b49af81fe2e8a187c3c91f91090e121830e912322444fc4935818a2a62466c03319fd20be18c882e911b0eec44648cb838e2e7a0fac1bb1799069e0fa81a6919303d45c248c7884a2be2453c063243d220e1fb939c91030d94884485f8d9a4c02429c01723f9214698892849057106c9cd47cf81ca46823d5c0171cf911161f88444894718f4428409f813e128a381d05b229a1572226d1d9056503c6078844c8db3014c440469f83c224d2300c21908b5173e3d587cf2442461204bc2d5012d159630d90588a171c9473a44cb8b5a1b2436f84d126a513160a3813512bd1186250855886874b9c8b0907e865b1d3c437884f2552403c33d420b891618449a041b58d3e2b1c0da862909962ab454e860b0416421a0dac4cb155a1a7c5638a9d0c1606dc5628ac9036a232446692e7157a1acc35d8ab515061b247498977010200b426e89af0a62173c0db8ac50d3e2b1c0da8ac925ce2af43598ab50d921aec54188c9119a3a4c2658aad0c16082c32e8aa50b1a17643138faf26f606647ee41b5959229cc2658aad036a29d434f8ac704162a7430593310c5206dc5628aa502a6429420391c90edd082e5648343065a2ad40da81b7158a1a7c56384610d662af49738629041511862628a8309962ab41a18a91065a2ad436c81b514ea08244e281b7158a1a7c563934108fa) (q (ReplayFast.packedGroup 6 0x25344ac88bd12ae1af487140bd8076010c04d80cb00020f54126806900c6146423e80bd137626e49338998817b00ec034809b0002018c28c849f017a033c28d85cb049a0f241ea8043019611f408282df23724c240338e7b0e6a033439f85750e5e3b9469d883f11e9041608281bd0306499c35b90e3118506f64ce92671319041646789b7132a3d544cf403b802600041e4809b0042010c065827705460f54126806900c6008c00f90370d9a003c01d93110cea041439a8f410a320bb42f590890da904164a68959117a4f244a740cb80020f241ea824d030a256445e80cb26520414290418580d2018c96040cb80d2019c4ab8959117a438c35b895b129e1cfc983409b8002019c0328063003e004c0ec809b019609541e482af030a1b4467b84a503790956065809b03b200040328063003e004c1e481bd00020f241ea806500c605dc08f825505de233c4ca83710fea210c33d897d08fa48a2177c74b10de213c3f88371118619ec23e92291181095608f806900ce018c157851b065216344d1806900ce09541b887f50f061c1436b86ab05de265435b898c85df1af4358899e84ab233c35e88c28197026c0ec8001040205bc12a92170bde48142f9847d0e5a032c00f81a100020f5416f897d121e019c03182ef055e0ca4221880310e20f344ce86bd13190f3635b8f2713250bbe48790a50e96101c4378879109e201c17783cd0307060c4c943cd921e0dec0c188ad260623c2177c67b13190b7e394872500d2019c35642558402026c021800100ce018c4ab83d512b2095435e86b7055e25344a7896d030909564ac890f00ce1d2c43c880708860ca47d6409b85be00041e4809b03b2243c03480631156146c17683290b1a16f44d7811f130a003c01d876d0ed6101c314843d100220143f8884906e21954467860b117d076606780cb00d2018c0ec894b04aa4df48dc86410e4a1cb48dd803b11560b7c28d89af0ed509560ec825505bf0d24455425583b2010c4a5812911d5076600085dd03b2010c000840304aa0f3409d838516ea256212ac1d90086000412a83d512b109560328063027a4df40bb8223007625f406580cf26fa018c032813d02ee088c32082551a56221c7a041d983b2010c06780bd00d2019403185e505be0bbc45e89570e761d2c35e86b7129a25b44a7473b921e21bc43c87f1100e0dc4221811f040223ac98b89448bcb00042eec18511550db65e091b885df04f47ab8177044624fa12ad2eb0e75083620180ad0da60c0a021c001079225a41068043130a00041ea85dd131601a40328063134e474443788771062212492385e1023e11f40bb91cd0a29010e00083d500ca018c1118177023e095402188ce84ab01a403186070e9a21bc41893a90bc9010e1b887f7106a01a40318042841b09541778895121e000410683c91ffa22fa106c5dd00020194031801f0026080410642ef85de181c3a6886f106201a403192330a31095600083c905de09541b6465b849a168699481b486db1774009801f029a0ca406580bd00ca018c0bb823306da018c034851908fa0c4c483436d80d2019c031851b055e16c413380a885df095400082ef07aa000448788a10b420db410083c91ffa233a1b6c00106da0f24467436d8bba0194031801f00260db40de45a191421a4c2ee800100ca018c00f80130f8622cc1e4814d119e049c1b887f70fe21efc40089bb02ee243c45080cf019a08040d9843f0302101c47e93030dde4d72177c2550bba0004034806500c6007c009809b133e0bbc3e188b312da0f24054814d0a3616c49bf42ef921e026c45085dd00020194031801f00260f240a688cf02ee049c1008ff085db032c05e806900ca018c81e817685bf0f2400042558bba0414826800100ca018c00f8013041b0f240dec14d02ed04ae30891e11f390416034806305bd026e1ea8000801b09ac1584001801a026c4c28001020a25048e88879100e21dc4248521121e01a4033806500c605f47ea8f4d1d8e3e5410085fb0cb6039c4c1843e820b032c05e806500c615cc0be813d0465026e04d81050256018c032817d0ae6047c0de412b8ae6050c45f4105813600044a0409b80c601940be82230ae6003410682ed020a050c095809b04020bbc487806900c6245c20391c10bf217dc12a8fd682570bbc034806304aa1682082c001019a02f445e8b1b11ae041448b85a1025623aa176c00112b608342b9814311a10836031806505de05f41118573023e01a417685a1041a21aa2d0c06900ca3d247a685f51e9d0bb6034806304ab3b8428d420d921e080483d806700d2018c2fc85f71d863e447eb8ee11fa6039c4c141bd921e08042d0400d80021d64032806312b215cc0be81430402233c4b7800d04aa238c0de8407163906f608f907b121d00363ac89ba80030bbc3ac890f00ca018c3c68001119e00342b9817d023e080421f806900c620044188043a752179a006c737080e23f483083f31cfe03343b082ed2359000600089850bba15cc08f804323ea0bbc2b988e902761cdc031806502fa032c0068407037a25cc476876f0ee24f0c7398e7f1efe1c9464492150c3d06f620380cd017a25cc476812b9a7639ca006c2ef00d2019c0328063020a3d1c7e38f8f1d822e1c28d8f071dc200347e641058e6e0bbc06680cb085a41841f9806900c6) (ReplayFast.packedGroup 6 0x3ab23f0c0010fc122b60008a408b4b00042d248ab80023d72450c0012469225600092d0912700044b0488780023f3a438c001259521ae00092da90bf000488a483f800224e2411c0011e5d206e0009224900b00048894803800246f23e1c001216d1efe000919e8f67000482a47958002448a3c6c00121091e1e000905684c3000413040d78002035a3c0c001205d00c600080308ecb000481247638d9a214239dc74108463eec0c1932f0ed91c165178f2b14791b561269396867b0d6c19e469d879248aa33ac37b204608046cf46558c0e468a2f2c0011205090631989050482188a2eec0010e821dbc21591c48b9f460431145998e820f82292c13b249d11460da89df25562eca1f0c00108321a720e5c05103950f4e1268b6e87a31b4c0568300879b1b3448042ef87f20bba1d8c0010e824bfc8ac876a85df00043a083b0840b41f4515406380c62ed202cc3f700b232820f1c81b1e2d07868ff861e80cf088c98b4065849a047c4514063a5d60f445d982b700022ecc1e88b7d00c62d04494892d125e2e4403281e117521cfc8a186dd25ce41fc5d0831d0c52101c5cb8b8923461d3403390791cc2200c4378205087a20c418693ab1df507860328bb307a22df40318b4117222c240f086290c662e5c65d81e3174211445c886330c522ecc1e88b7d161206d41f08127023e0f3403341e396124d1c3598fa5266215442cc41e180ca2ecc1e88b7d17222c243a6886f106217842f1811f03c22e84364934d13be049c0da826b1145078608f8b0921d63e9412686cb11464d3441181b480cb2ecc1e88b7d17220784177873f1712019431481e3107a12fc5d641e387a22e44032863d0c7618a45c48b7d05de1a4c5d9892f16121da43748e21107a1494724861b1af639cc0f181b507c2048c1e9452588ca13242b5852480cb0bbc03293c28b3308244ef42ef97622ecc1e88b7d00c62d045c88b091752433435b88771d0e212408f82ef0c5218cc5cb898f0cae0f364ef8201262d0bbe5d98bb117521adc86688750f0601945d8806316822e44584876f0ee21c9439386d70c3e33cc0029039147d07865d98b09174242d481a87491d0e0934437811f114641f40da8b7326ce049c51f8f0d13bd019603283cd03c20bba2bac1271f010bbe1e882ef171a27745bc92ab14f915ce5c08b77174914a61fb92088a43108c87a43d187a2485c5c8445187e63dc21e8d2eb07a10f860da92a917650f465c883d10c664d5433043d18286047c0da8bb3172e2e2430592a883c32e449be8b9116121f041fb8195069a422c0d48427084a2dec6bd8d6303c2042478783d10c760f4c821921287a7000406b80d900fa1ecc67643d187a63aba1a6c0010c664a7c4f0831c85df0bbc0328407069a10fc40088070fe20f8415b92a4869b08041a6866316f50d3603283d1150e0d345c090a107c10f460328b090846101c22892a507a21e1a228c9cb15b23cac53543d187a20f4e1e985fb1cb10f4672c85fb07a10f86543834d06e10f4e82d8e3c87a3201c71e82ef080e2e44311861f07c61c7c39285d7278a13649e689df21362e5a1e6cbb300ca0f3470582ef080e2e4403183d10ed218cc70b8b7b0ba2485c8dc811f06e23a043f88801087a10fc37d85ce87a3382c584842708462e447078b890bee17d46ab8e0524b20ccc82d8626879b382c584842708462e445438a7d0c16181c53f8a7b0c66455c70785f71aad0d364f18b8085df018c5a0425582620612032cbb104aa01944a48bb280cb2c240318b4106b6101c177873f1752019451f833d87924622177c40700c62d045c882ef063b18cc3b542ef972e2c241ad8ef30792277c84882090316470212acb0906b60fcc3b2879507920dfc13590b51c250616000902c815308cc738406999e6094c1f040658d6e3d6a031c06300ca18cc5c8406597220194031862916122e5c0348bb309821d8c998406980022c242098fe507a501960008b0900ca1cfc1e78a9c80cb42ac5d9800100c618f431d86291612104c7f283f100ca421422c820100cf2e5c260908680cb2ea435b8bb080c72c245c88fb30e361c9420993c30ee20fc4174861f0ec22544365921480470f3c22d40218c66198a00fc633120a418c901401380023aac8f582c308ed003e9d681d4801b1b3c2b0400780021b340568301041a0cf41a6924f03a63c7c2d48c850b0214a4003885f1146054a003c02b05864eb2000c001000e0f443ac8007934e0c74000806900ca018c0118013000e003439b83c50d0209540be8985001e0bbc25c8ea10799003e000806900c6146c28c845101510036003831d0002019c031801300420d141e782770561001e18e800d000201a4033806500c6007c0098351079e4e2c2b98255089608840a6800f074a061498380072726235449386b71ea10036000806700c60f1400643cd863a0004033806306a20ac4498824d04d6224c492432b878a0fe41178456863b00040338063079e0aca177c6150c222472065c0cb07090bb62cc90c4837b06f41c242df891248ea12ac00100ca018c117817c83b30d6c7d041bd8e5a17ba0c1c3f7126d0416377876a819f1e043a640cd865601c2065c72d0be102f63688f408137098c8dd403b839e3b8c0e6400180020efc01d831c8087182c843403b81360934021800107920f54065803b017a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c1b78a92897f4cac859414f90da20e409c805702ea145c0a784bf1cd23122566c22d120d28f623a851885df28f41778acd163104de09b80309633325c51ec2ef0d6e28f458c8c8c96ef0ee400a822f010205f40ae8b5b0f02478c849866722a6133489f4b5b882a0cfc0114a3d85de005451e93cd179a2d6c20c92df0c72035c1188b7587720d3c22d4b5b8d8628f403182ef16af2f345ab499f934e1e044cf4b578e8600541488ea3077e020458d88a50562253c1ab90450b7e19a2595c6690cc618d43c04a3d947a0ae45974a9d8e860a441dc8b1b045e005475185a701021ca438e82b10db205fa518ca9d146128f63618a3d00c52c9e24a894c947b0bbc51e8a319d460a443a18015077e020458d88a50562253c58e8357105228c258ec743163928f651e8a9d9d460a443a18015077e020445282b1153a2c6c455894f1cda05fc8228b1d86320c6c5ce4b1b86ca2d5a54ec7350ba2485c09986d8947b0bbc51e8a9d159b2b3462c4a9d953a1adc1778a3d16333154566c741069928f654e8a3d192d2a7658c8a9d15992c6664b8a9d8d861d0c1778015153a4f345e680631006315c3198f350ede10ac3c04ad98bca269c3c0422980c60ff411483b908ae105c20a845d069e1e0458c80d6953b2b6454e4b1989a23a443d9918a95b33b3c3618a9f00c52a7636182ef00c629061df822305221d0c00a8ea3010205fc0be88a5056204e4097815d115a249401890b3180a1aa411f8327153a134442e915d01ae199c0ca882885df0bbc637454183263f22177ca4105de2cac1fb8ad90a82325a56cc19518b12b362908b2a95471ba437380d694830bbc7678a40953f0a443a183fd002a166411083bb0102229415883450b4e1ca438e8673225a3aec09c81d48b4f0eec04088a5067e0a442d34a7d8102018a520ca41164e29041778a7d153d033e19480ce94fb1b0c0318a7d052200541df8081114a2a8c308860b159a208c0bf813d17d92b3624891b917d92a8e1df82910d86018c04082b1049a4ca45394a9f94822cba54ec291002a3a8c04088a5056243c418c882f21e60d5c7338aa3129d29061df82ef14821adc54e842319192a760c18c5494831b0c03182910e860d841d5815b05de005475180810562253c09442ef96520bbc5208c70857310341dc82b894831adc63683bf0572108c63a42ef877e0bbc5204a8b841243f43a68ec710ee21e470e80751092201c3c4865d131e426c185927e9483382c3d5c60b18750bbe5098b290d6e005452083b327421eac54582ef19192a2e52a8b5b04120cc46c68deb12764112520c6b714820efc61b8a878c16382a520c3bf16521b0c03182b90846107c3a1836105220eac0ad8291002a169c394892527c229046084a838bae47ba3d5d06104d24e841f9873706c200543a1829107561eac0c2892508ea301203dca7d1d460a443a1807b00fe22b41d383ab085245a253ec4d10dce462a2d3c7430d5229f4602409f9d460a443a1801508324b7c742859922ee3fbc78a83a70922169c2c4875f03fa41a445680d71522027c6864a7f980a11d43d34a7d89a21bc253dc28904b20ac2535c269277529067918aba947b1adc6464941879e2502517c3cf256128ae1b881b494530d4490387170d960eb24f1c6cb1ef527861fc8f58804708bc01149dd8b6e19a2481c143242d003e00780ad1205272e1148bb69377049c740494184524a744a08c3c908f104c7d982e1209e07e4423844493730d840fe81f924920eba4ced2e7133a41fa4dbc735207526ce3b38128934f18e483149a399fa1db24acc3cf0e7e25624cfcbeb01ad255e4ab876a803f174400f499d83fe3ed421640cb87fe17c406585d50ba609bc12e803093330cec1a380d69277030482447af8ee207c43d74903a42e17bc2ea893a8237046c481444b88962542481c9030edd265647c88d693274a6485689858c721dba007d2170bde17cc2ea85d3096e2614028800e9207472c94c414587ee02b40e9819124260514451825d120526360ca8eb512ea3ae24c5c36f06e20f5e126811f07ad261658384b687af493c1eb820c87a3100c1e8497da21a2eac3b749738e524c7a4b7d293237204f411185f30cd2198c0288555023600ea478c3f108262422170c4131f723eca0ecc35b03b20f145ee886505c2407245fc34f11e1045e9738639117d02d607980b48003000408b4969800243621dac001076925860008e9c92bf000478f48a78002229a4adc001203111de000847692b3000454e495780022782183c001060d1b6600086d892a30004747494f80022c624a6c0011515131600084c4928b00045414941800247c249fc00127a11ffe00087fe927300047cf434b80020d2a49bc001223924c600089b286c700041b1492f80024ef2496c001191524a6000926a924f000499949258002257a48fc0011451247600090d4922f0004911490f800242f2483c00124e1240e00092b4920300048a048fd8002474a47ac0011f2523c6000911e91db000474548eb8002450a447c001111d23a60008d6891c700045cd48dd80023e6246bc0011e751106000844091ab000446e483b800220ea237c00108dd22d600088b491a300047ee48cf80023a4a441c0011105155e0008556918700047c1424980020922460c0011a0522fe0008acc917b000480448b38002) (ReplayFast.packedGroup 6 0x19bc4a645a98b7616a406b429386a212f204fc0490d9200543a187a326e219ac02b82930092027c28f429386d60a4c52d409f813e0122476c0d304651e9e4f292ab1705060e4a28176813f1e8c335849b0f4d012604f8049030610c447649858c662c7a4b3c741085626123dec735027a088c4b785f30cd20fdc844873b90fe0752218c5bd2126478c218913e86970bbc36585b71d62190a0c1c34b013e060c3de873b16512456215863d0edd1cee3a084231f7626e439d48ed8092018c46ac6c10d76321a1a5c7bd069631ba446c57f21dd0d2e3de8a130f7a4bdc0c1834b0e821d3443b88791092201c1e0434b86962d743dec1830d82018c3a0809f002a0efc04087cd0f7a108c80b92ff0c5a2344371841506a6245474647bd80921acc59847098c1618445f743c1931e0f0484d41838e12060c63a47b18af61c42246d217164e48a20c1c709132e266c1a58b63091a1aec5d38183077e020461f860b151628649be8c5a8cab485c480922908d625320c1c70918ea1c248ef834b0f622d8c60886550e9a47cc43c811f100e060c62d46558e12123435d8ba7010230fc1a58b6306c20efc50c8f2b157648ac1f993a114f6195408f87bd040e06049c4436d9ce648ac0c08f2c83070db40c147b1965e1c26359848d80920efc6238a8718f5105600a86cd100a1c621a5c09f06960fc420691ec87430d4400a875f122a481c2be848c80470d44011434b9482027c024801507760e8434088d50832105420b834b06a21c243d88a310b0e424a384c0150e1215f44a280d701f247ec159839f051205d40a0827687430eec520809f002a223446a8415082e23cc3d8858706a24da40408f610566145c15a8399074244ac93248d59482059c04f488d8776027c024801506a223b451847c5882a22341dd80150afa035c3e280f92215059e1a8888d0776116c46a87cd064a059a46ac01512ce235422d4a419d0a2ce2518ca31174e1aec6464a318d661b045d749eb9302160448049d7a6b21c4a4b9c22f0cd11ec600a878d01ae24543d84967922a1152480c5d10e172a44086862485270a4c38548f3882e105431648bb885610a4316484ba0e204a458248398e6a1744397407980f2129c28c482f892a11ea262c729098a17ba385c7350eca2402316c5ad0b82035a2f5c52b006105ae1d3816b075d10863af8712883f107c21080d68297175c2ec8531106e188a09bc14b026d12b62e98765129a12b42f945a78ce6169a051c0a301ad169e3948671097f25342f7448d8b86035a21ec6ab0d5216148e144338d96278c079824685df1b2c75942b980ae4cb2024c09f05720124067cc930d822ed2024c09f0572012417780ce86eb0d2481b431f90064802189c6df09a21aaa177c5bd154e00541df831f0102424c45284d106a6208c8b4817c80930ee41a888a513d601241488743002a2c6c18f888d00fa249420a88bb01ad0ae61488743002a1b74973907f085610a435486ab0ce2161426a90a701ad033e15c80cf062610ca15cc0cf1d461d0c1488015077e2c6c04082b111562b22067cb6b013e1d1c15c80cf171e1854360884a819f0ae4067831e85730c7c20383bf05223a8c04087cd114a0ac4194834906a6093421e82b910021fc41ba811f05dd10ce54486c115750c7e1df82910e8600548598fef074a39f42c3815d0dc2035c49b807d11490c4e1df82910e862c6c00a848c819f0efc70482911f2a1d0c58d8389002a101c067807d00ee24943d38c050d52134c23a86e122d20d8418f8b031e9a3ea48328f64819f033c45242ef990605fa15cc743002a04a4417843302ba0eac0ba81391159090e0ff80d6813f027c17786bd0d66326a114d3cd179a267a04fc243045206a404f82ef0d821d1c15c83bf05221d0c58d801506261c2c246c73706b229ac4928a7e8487090c04f82ef0d820ae62468062848708a40d4809f05de1af4360824306262e2a121c2ef0d7a1b0404f822903520a443a18015077e2c6c1898f2b16fe25cc2f785ed028224943d38469180908a612182b905de1af404f822913ad12365ad8015153a4f344cf422985de1b0400a822886db3ec498b432f8e9a21bc418836c8487090c04f82ef0d7a2a64189cb571461090e04f824305de1b040314243802a29045e68ad8829f4b7c2c48e84813f0bbc35986bd013e326a066c2090c164e8c18990fd19b618b4315848d065e033204fc2ef0d82018c0a781a90e8600541488ea3077e020458d88a505622c74455894f013e41141ab80bf01fe090c39a894323c617ac36c424385de1af425f8c31155e3cac601409f9d4600543a183bf05222c6c04082b1129e22ac452809f0b4e1cac940824311e6105c268918b121e145a04fc2b9013d12fe0d48743077e0a4458d82b11cda229486e8b1d065241140ba82ef0d7a1d1c3f484bf258e29da25fc74705de1af43f48a6905de1af43a387e9077e06a4290918f12ce4aa21b6c5e10cf24ca203dc291002a01ec158414f85de1af4511874305220efc58d80151d460204158894f114a2c7425f8e6706ae411405f814f027a0db225fc74305220efc58d80151d46020415888ab153d053e177874305220efc58d80151d460204158894f114a2c741948357208a03fc35e8b670e8e1af43f4874d077e2c6c00a8081056222ac126886f10f21fc440384bf115a)) (q (ReplayFast.packedGroup 6 0x8c024874716f60d6409c824d265214d216dc49b0a9504e603d804900461d1c5bd83590e820ab41ce807702720b6a0cfc2b5168605f203bc3bf002a2c6c158807711f904e6156866d077e1d0400a828d07621d7c4d1847907c210ac211839f027219dc086890a827323f40cf8077027205ea1d8c28d055a19b41df87410d220374858804b02f60e7c4d1439d8092008c03d8359055a1cac1df87410e661b3c1ec815b163611b414684190856108c58f851f0ec20054202834701ae08cc2da92f902f10d1e1a3807d05690ab61df87410e66005477f868b0d1a1d7c36783e1073a0ac4156807d06ae0c6c214876c873b1d0414689a3073e0e6443d84b486b30efc3a080150d920ec41d2826d06b223f40ad8b1b08da0a5c14d84bd128a05f21acc3a504da1b241d886e3060a0efc3a08733002a4c9c23983590b52245c1ce8471085619143b7435986ca0d62239c3a504da1b241d886e3060a0efc3a08733002a256c1b285a9073a2454238c6e3002a234449b93b4873b0a5c14d839d097a0eb40be43a58d920ec4371864d077e1d0400a8fa723f61cac06b83a38856482a03dc0230092350437486e7002a01ec4b380d70e820a4498383bf045a01f4452885d0cd101ee03d80230092350437386e90e820a44983866b0e6600541df888107b611cc23883a508560e8c06b807d114a03ec0be43a58e821dbc83483a488e30054024807b0cd6008c3a0873305220efc44083db1d4623ac98384690a9617143a38b7b08e211cc2908d410dce1ba4548861f0c4a06a431e80d700fa49347638fd11fbe14fc784407b804601243a082910a8a1fac1df807a849f093c98345998e82005474285990776268c192875f25021a22441c55703a91fae335930708d2296a1d8c0150e220ec43894393856a0e4c15747cd81ae1e9e1a9827e8f431d041d7828d1345194e49b85c309790b6e2e28c5305b6394225ac3bf096a42c4025817505620ad4146904487b31b3c1ec464d88521b9497f4513894a144a29ac5350d6e2a0229aca850d762afa289c015069617b42e985d507b5031e53583bf002a09ac06393af026223f2011c5130d6e008c64f451f825e1502011c6c3004601245da8d410e860a4498385870fd6005432990b28a27008c65344cb8ebe233a25fc4770c3d107e00a872b06ca21c434643db84da096c01843ab8eca12fa1d0cbdf0a250d2e34687290bd90916336866f026d04469948ac8813f030406a85ca80470124364809f004616f488082fd002a0d8c088843082bf0f6c98e411186a61b24467874326e2132c14882a302be035a011c0490d92008c3268049048a1b2404f81c900461d1c00185b70b8602c41a48a0f13a1008e1228049013e1b2401187110222162433041118d922e54364836b1135008e024809f0e8e000c12286c90b6e04441b58023042e00541828765113600c42f785af0696170c00a810d0756107c1d043ab8f360e862028e7886970b243d083150e2509163a3804900061b2467f824482bf057c1d5424580921b2404f8747000609141a58111056e1d1c3d34023802a0ee41a8805f004612f41938945082e0e8422e42458e861e8c33582910a3e126c52d4167826a17c204fc09f00921b2400a88cf005a005c182853502ce33dc1a48a0f04ce0bec12285110e31091600a82af056a0e4c44182448aa702041df82b4832704a459c41678a6a012404f81670d920054467836301020efc0ad812f0f9a05d40948553268604740c98b228a6b027c0248081077e14d41a48267056923ce308935e90a723b499f91f5186914d604f80490d920054467815b077e02040b389c911e605f429a885291e7027c024801506c61b2446788f3077e02043e691ad02b618b40bd817d021a07c480a48f38092027c0b383bf01021b2400a88cf02b61a2c4cb846c82cf00541a8805f097a23cc0b349c9813e01243648015119e005c18283630e661d0c335895b18c926fe00a887111fa1a224dcc4a50c39214e429871693370eec20b815d074923b67b38c06910f2d1c5a8860716910d660ad83ab0536043c0bd4111860a00541d9835904d6410434583830cda04dc858409f80921b241828111013e1d1c0018015077e221c476836b042e1d944a688ad0062056c08e890b82f205ec03e89c891db1d1c1df8b7b1c15222e309928a8f4f000c561888b0d761e9a445cc1925562882443c6c906a2017c841902a90a724ec84188ed0de91f1644582fe8e0b0054348868b096223f22d4c015006223f424d932687b30054348849b110d04463a3804900061b2400a85a9093612bc4568305077e00c40ad83d90e0a04440bd817900fa0a6c4e4850b0239044602483d90f8a0a9408884bc8f8b1d1c02480030b5212bc364801509361c14182803102b60efc0be8111097a14d6364890b0a69044602483d90e8e1b242dd85a9095e126c00a8003115a11bc69f8111023e09345bd85490c4a401a382c6c906a2017c38c87c502cd0f6602485a9095e126c00a86c9060a00c40ad83bf115a11bc3a3809f00061a2c429872308da2c6c4cb829f0e8e1b242dd8003097a1d1c5bd855507b20be47808a5f0d7626fc3828a3a932f0ad40be890b86a6320a2d4c0490d92005471386890e561c8c91e83bf11fa2c6c0ad828d052e0a6c0be83a903e216a438c45bb802a0dac255890b0d12) (q (ReplayFast.packedGroup 6 0x6d4361842900ce0f84011842f0e8e0d9421e80030d9225c4000801525524ca408f824d263a3e9c39191a91006028c31c866510fe25f221ec6bb0d82019c643442f8d76019c0008ad08853018c03386bb1116019c46a8a730d862cd435d93290e9a0934437931d106211f42f083b0883f093423e931c87c3019c35d83b12552049c4e943b180ce304a130c6df01ad091e2ea8260847b240490b41118dbe1c5a033c06300ce25b41d8406787c2019c1d881110cd6005421491b906d64d440e48725118208f452d41118d8604441f0806707621f7c33582470e7e4f3420f8c6087c718cc1f14429827a0d2c2f9441f8c66090441c83e387c61dba1f0c3b112da0444361841f02221b0c63e811108520ec4033866b1d4e1b0c1f081290e9a288c5b38be110ee08244248f78885709ac5b7442987c204443618959194d107e306861518610f8608886c316690f7e30a874d10f2201c43b884921360824204840b21fa19742ce85910fc90ec608886c10d86323a088c11112da0ec21ecc6291e850ec63608111023a324a1d2c45307be3b4427b8ed8873b437c76284f31fa504460338111002a1b241b587a309620e4618283aa8147005405141118002005408883a5073a0444000812907221cfc36e92e7068610f21cec111000200541ce83a587221cfc36e907f25ce18e421e8323022e10b21cec11107221b0483f8407073218546374399a54a201c5ae8c6f2136284a1c8c6c119250d961a889e30e9a21b43fd89cb080e0e3413c93292552093408f82af0f0a1df21acd21718ad04463608c9311e22ca2067c001002a214457b4067819e25b40338b7d0222019c3618c1a80cf019c03142ad8e6643ea033c067019e09ac06786130559063e4c9818f0c6644321a5c75f04461cec558406780c60444361834b0c261b0c08891f3023e318459a806702510d1e1268346869706d43098288868f11f42a242ad9132151214dc1b505134aa40938a22848f1b0c6534111856e033c9b8826b019e00544759371049a0442067c0cf1ed9067e49f88a708824f3a067c0cf00c6067c00a885125ce1b2c31484b30d8230e441e84e51c5d067e360860d0c262fb208ec0150ec5043e2428bd6809310bc1fc82dd1536086421b80d50dc228a2011cb330d762c2a000c0490002008c00a811d04da096c3b2810f02d7127483b410f84da096c3b287410e660f6c456810e823b0efc00080230e8201243998015069612c424e88ad023a1b44341872f0eca0a2412590b308463b3208ec04900461a2c1df80010e0a056c2368423163e01240008023077e1a2c382815b08da108c1a5849d002a0c1425888ad0a3e1952087c94d02b61cbc74f811d0d0a10ac2119211271e068a063c64d0e82259c48f40018092031c00040f18e5218cc55a831c80f712f43df845a80ef338c157400180f6008c3a080490e6600541df800112ce01dc12d80f102d602045bb83590852108c3c091e321261a1443884972176454c08787af212d05ae0248023000201dc123826d12ce0efc3a08733002a05ac343917523fe0d8414d842907360ab40bd807d01ae18dc3b5857d264a0f8c0cf42ad802a2be411186630cd21ff40be429b80461d044c2876e82d70124011807704da0efc3a08015055a05ac47e815b16360a6c0bd416b855a012403b8023000203c403d826d048e05ac211842904b61d043998015068e0e6c1c843478092008c12d826d12ce0efc3a0801502f601f414d80d70a1618dc3b592610b0611ec58d905e855b012403b8023000203c403d824d023e0adc93a853482d70efc3a080150ede268c1ac863322a214cc146816b2502124423d88ac848f09b413383bf0e821ccc00a86cf0ec2091c342849b115a0f6c397815b1636043c7c483a9053605d420c82230809091e39986cf0ec2259c1df8741002a1a24395866d11fa056c58d83a9051a106421188b3080a1564992812f0a824162078c9670e82005432691a90147194c06b4077804600044b383bf00f6005403b808105620a343c0909317464f6a03bc04900460e940008967077e01ec3a08015055a1cac3368077051a268c20c8423073e03c434180a3068e035c31b8138833f241458f4139802a255a051c3a512ce1ccc00a84b50ec222cc1ec84050446199409785410c6e028c12340f18092008c3a0807b074a0ab403b828d13460e7c4b383bf0d221b4400a819f12ae01f431b80d680030efc011874100921ccc00a800104da096c078836502b60ea421181390d0a0e464ad8b1e827303c4016807b0272020487f4363a55206d20a7d0bb22a61daa078c049004601ec1df8139000209b412d80f1029e099c0408741002a0f6c438835908520d8c159835701fe478a1b1c01510e21ccc1cc8a3c86b31d044d1876d051a0c6c159414f877e1d0400a814f08323a142cc8701163621c2078c741002a1b241b189bf02b62c6c1d48297117612f2000c04902724f2c0118741074a0004394807b0102154c1df82b1051a0a24336839d083e056c236841908561ccc211923906b21a0c1d883470722005c0bc811d01e245c41194391821a0e4458f43b18102067a1acd1f906b10e763a08015119e21c43af86d107c20d661ab80c301fe45ea000c081077e0ac4144841f051a154c39980151dfe1a3439784a9000221ec9a1847720a62d0c0bc413980f6) (ReplayFast.packedGroup 6 0x35a0e4c1530c45059e3668015100a2344389415784de04fc45141118222008c0ab824b02ce072421480150b7a179437283410e2d092e0ab81c90222008c00a84530862092c364836b094a233c3d3897712e214c47c680d706d21312125c0230222055c0e48015058a09d44bb86e3096a1d7c248835b02be40144ba85fd0c760674391877123960f9429688ab0062061414e824a84eb0b1413a80230222055c2858260858b008c08883670a160b121b3c4a90222055c0e4815f0c763d0a162c4a902ae07240888023002a057c251848d126e035c4688367058a109421083e68a17170403f93da898b118458f44b58b5a1b8c38b44618c7a472a0afd36d18ad055e0e4802302ae1b244bb8111002a12d44678971002e057c3d380d7016636ca0afc6c90b66128478584610afe057a25ac1c90046055c3648977002a25c43e681c90046055c3648977096a0054467802d0a6225c418282c906d2131458f436986d2109c0cb83ee898b176431e81990c4d12d636485b32796128478590dd0ac1055e0118157129604440ab8429825212420abc111004610c421481110392008c00084a907e60d6c00a83c9010248ac830813120e209640c2815705660d041a98231084e24dc4688c890c5a18ec29684cd0b1512a60888491a1da2cc2214c1110852124424dd21b17f9124635984738e1231da214c111072306d499483910733302c6378f2314250e46359867907210c4e3a6886f106217845fc41c988520c4c1cc41678d9200549dc84a503921ca40b388fc88df1cac1ae835f10e24c9a13ac1110046000413a446d9a1a248c28c44298046044421485bd07321b244c38b950b0e16f48494429804610a41cc86c921450e66088839884c30f2413044538d9616cc24f888d226110a6214842f983e1844640442982221d34437883107321b2460f85e10bc6289c23e812720822b221cccc9f0d66324a1a1caab151d09d60408193879e045e1a882b505661bb4192832313ad04460118001002a04440c981170e7e09d409493b30b7a179213ac4290dba1cfc00a8343098a1aa208bc0230222005408b85bd04e90c7e31a893686271ccc36487d51671064e0888193004616f400a8275954e0c7c36f84d10db5064e08880230002005409481930732045c39f88510dba41fc1a1875b0ebe101c86b842d06261aac3548937154e133c13a8729133a0abc33b824d135a22ac36c81d5040210bc443854d14e510be8e08b008733008c088812908522ce21b9c0150d561c5c147862c84770d449b1845d03e210dc370828f0a1e2a9a0c9c0150d96214408bc1930223045c0118001002a044411d88510ebe0f24973907f03fe1b74853873f06e60d6c9d99061245620fc83885fd19110dce973907f03fe1b7439f8343085a1aa43558319154e19c413a82b28477044408b802300022ce41e4801506b60fcc830922b047641c408686e1051e4bd445542618102050c0bf817b03de08ca11dc35b07e64184118823b20e108c61ad83f320c246b41f34025802a1c5c2f785f30b4e1c940124111822e008c1fc82dd078627840f88351002a020441282b3051e18b408880d6822f06d40118117002a4dc412688eb251e08c49948c1f0c0e2812118c023022e4dc412687a308fa0054475928f06de15d460f4117836a09841b982311426008c00080150732045c217867f138108c6011842904610e6622989c084c30dcc0118001002a11b436e907f04c2101c08b842f08de19fc1cc8471a5ee31ba237ca3914a23c843058a4a88db0dcc6498a6508a7094c9ab8c6508831fd442193a5245108c6649802304622994640927d26cd10f63058aec885f41fc97381ff11b21744268864088531b7483f8261883a10ba118c351002a16f49008afd154e1c5c118826086e706d41b989f106e6008c000801508521b7483f92e7080e07fc2178117087a0dbc2a18c0a887b1fc44008b4b21363002214cc1f06e70dcc0da43a1879e4af21b9c023000200541b983a10dba41fc973840703fe10bc08b843d08524ca221ec611141510a61cc825313810e8651383738742008c0008015085220cc3f787fb06e61cfc36e907f25ce429c20381ff071a10bc13c811706261aa4355893701ae1ca43398d0d1f5a109413b8641002e2a421b9c833024e0e841b98f808853008c000801508521b7483f92e703fe10bc08b92ab0c222bca08bd07f25ce07fc2de8117116d10be00a8351083618b438b442980022bfa1d0c023074216cc365849f226215843ba8517245e2f7a1d0c0150d96214460f80150d96214451381b51066049c3fb8835074211f42f343a1804616cc9b785b31d6d019e2d9849f226248bc1d0402380c6019c01186c30d76326a011c0630046005421e83e184d63e9c395846e87231d3443788310bc2304a011c0630d761b0c033802319350836987820c8047008c21e86c903920dac00a83908047008c03143b18d9a33fa1b2c7c505f5008e03386c30d76326c011806706ca100c7b8843c86cb1b3435d86c107620d9467f8c0887631b3435d86c119fe2aca1b2c6cd19fe184c35d86c125562842011c06300ce1aec01186131825008e0da86bb0d86019c64d86bb0d82008c033836507ee3dc4643436586ca1aec1d843658d76019c81892a88047008c03140f18e4603c2011c0670d76008c3098b0e8047)))) (q (q (ReplayFast.packedGroup 6 0x260da8009042a008c05883418d6e39ac144c4a524523172058c215004a008c1a380b0823b1b3c2dd40b1804a02c4004811c8163002410a802301621adc73584a506823172127c11f242102c601282150b1a31841b98c7c801300940118009104e085491780b10d7a315a058d22f18c100260da802501620214011821500120a2435e873f08e21294937854523d248a43af824f0e5a13442e580bf10962c7a1a3c4a5068748a46304289801200941454009842a008c1a180090d7a0094042873f002a0be41448b288013021439f800886871294472854480130094042858d002a002459a828987e20d0a10ac1b500460d1c2d88391042a0e641b386b7141218444f742158722085414486b714350a26012828913e50e4601183470b620e441cc83670d6e11ca1ccc0230b62009441380788723008c1a385b1042a0d9c35b8398842b008c1a385b1104e08521a3c1b504ea1adc1c883cd068e27bc30389fc868f02141a383a1079b0e4413a86b7079a304c3038c40879b02141a3873f069a2fe47958c26872302141a382750d6e0e4450d83a18e7e0d34503439184ea1adc1c88399a556304a1c8c085068e1cfc9548127069a2fe21a3c1b5068e0e447f98c0087230d1c0588e6f13e22efc52380951a350d1e86d827525560e4435b874d10de20c450d9329068e17821c8c29b04e90e36627816686cf00940cbd02702cd02160118085032e4b4c63241979592289c60f8f2b189902c60cb83670161065e01181970b5602c42df8015010a235c6cb41978162065c1b3d1f91192423a0cbc3670162065c39a925086cf0d9c05883fb010a1af40128015165239ac39f834286cf065c39a80b124a20d9a1b9c7a526a90d9e0128c8f0d66021464d80b1004a0fec00a873f166a0d0e04f84131f661efc2bd927b08b10a6e35e8190832f009403c815f0d7a1adc058858d010a06445548ab30e7e065a12bc57b0afa40420cbd0790c523ecc5384191a5523ef4605415f804a01e40cb4159849a0e82058c0230162064412b815900cf008c033829b02bd019e00a873f12ae18e43c086e922ee0c8c03386ab0e5224cc2f6429b8c664d5212bc02304ae29b40c8825705361af4011922f18ad0d063f9921084af064401181590681047608e86b304ad0d0614d86bd08e20be635e874d10ee31bc5ae8a1317aa2124104916c853700942c68009051731f43058c4884af1eac6384009804a1d3443b8b6718fa288c42480088323008c0c885b114da095a0c8c0b1004a008c0008015051625b48fc8eff04ce232439181910676465414d8781134607fc3b5429ba32a1c8c012927b0af61daa145c28b1cd609d2145c73f04ae09d435e834d18ad09d60cb8025189d099660686071875095e0128079042b065c35e8399036d065e01281678536306a058c0b1004629b404240b18162008c0428159894a47e208ecc430c1631e2058c0b10046000400a8085224e099c8fc8eff10e2232449185110e5204740b3819106761e0410d815902ee1c2c632419185f22bac7d64167810a1b4439991c6823b021477f872923f2248c23e80251022187c2178312822305fc085817c816325b4042409b8afa1bc2042c025194e1af46494079a04e1af424d4077894a4c72012c1110d9a0d2438c80230b6604441a4802500ee1b34000801500f2021408e8fad15d60c9417c829500323b8a03cc3cd0221019e35586a912664232012c0770046019c088834902ce008c0888025069201dc366801500f2100c1b3834104ae1d942f78135129e12544474079804a044401185c100ee005403c808584ca095c3b285ef27ba253203cc3490d9a0d047d68e7505161a8c9eb80790161009608883f5004617041a480770d9a0094131835b138a0c0c04d80b0804b0444011837500ee26cc00a802300ee044436685c106920fd4125802504ca16b41b2808510d60b048b4862d03fe054c3b28b170266253449284cf105d02161328765032e253c49284cf092a11ec2469382804b0d2436683031f5a02c45c980790d46009203bc111004631140888077061e044403b8403004600040c88343010906461a486cd12da099c08e408582220d2404281678d9a1c62042c0850922008c08880850b5a01dc10a834906ce0dd400a80130322059c323419183fe064210ac08502bd06460c6840300020fac13a821503a104767d68aeb05f50216088811d010a008c1ba842e819f18447f940858222021408e8b38810b008c2d6811100ee02141a4801501ae1b8414782c106e639f47d684cf20da06444a740858222008c03b8367010a07ec0ff81f102a6033c126838d21860bac5d5811f24ea06d21c6c0150e5a1cac45084cf08f639ec288829902f9033e042840702220d24366802300023eb413c811d0e9a21bc43688310ff60e340678ae915de3c5c571408580ee0634011811106ea021439087f886cf100c0539196868702fc06185c1082909d6575900e80ef000408886cd002a008c1d8827510a2311403b837506ce126c35983430e1230b44428f2b17fd01de1a486cd07fe01dc7be436782221b3401183b104ea0054428837507210d068658fac80ef2bac131807684eb044401183750102479413a874d10de1fc4162cc1f159220cc513427593ee23b454b812710a5092e00c82572641065e1fa802d002e238c44a82c1032e) (ReplayFast.packedGroup 6 0x109e367800326b616dc319863908661e1a12ec42707ee25ba01dc5f3007609740de40a78446100c0ea80a7249e46e497185f28853088c58b9259039e07349d386630cd207f4771801702c1109e9448223237204f40ea81cf0be6496425884ab02ee1d948938784884317448ea8980882b06d41ccc11f1d0109e63b2872d07320b0c13c90f920710f8e04a83e287f74d5c59442898512284a1f2c00918a6315c1058bca87c716542a343cd8e6e1f521e0d23323f10e8618b8294873718b438c43998eca0b0c98242458956389a06fc0df1e5209147d1437390ea2064284806284ab0ffc96782f926261cac4e2414986b609520a2c14902890cce2098994800f100c003409781b6025a013c02706650cbe26f832e84771c9c11d4029805223aa1afc02d0ced0b6e33682da822b0e6c08a435d8ba64ab21a5c3d502f10d1e07293c086870344463406d806e01b2199c019124d08460748210865f141461542f99db624b214dc00915ea4a8c51a428b910a18444f442898012279c10289f0814b1b4c0528f3084eb11ec39286ac84c3240429880d3246e27aa11dc72d07c624120dbc0550975057e40181ce826f1b9c453412f88ee14b43df861e809322bc1a882dd07920fe49b1812f04760122097c6dd25ce106c3df87168257260457840b180121d245aa80b1149d03368eb9210816321e440388750f060cc47998cf2810b109c77c93c280f30f2445e834280cf0f240048e128077129c24a81370eca17ba00fcb39003e2c7a009d3170a52080405386570c52004a012c21d15fd008e0948ad28013009435e80230076315c9be8903001100ee01180250d7a315c5948e6b18160a246378611053604a418781b725521d3408f8877262e3c34424820122da2f52011c0230a2601e401d808500ce06d4058896d02522c543058b24816319ac994874d049a21bc2a28efd106211f409485e11621021603c866b00763c1417c8023002a10040948b11164a09ac1ae9385070a11f408f812a80f3008c01286b700760e640338b310162317201dc3990012008c00080150a2601e4335882712da06d411183c10076047c09787f7119e20d455886630b7e4b540fc8781051e021460f90cf1899021639f815e80f30e6400480250d6e327c5988c5d0f820d3201dc66b06e20dbc08f824d0a8a4d4477e834a804b0334042803b004a098463081b5191e4df460d8079065d0986012808502760f249158b34819b021401d80250046318459a80b18252065477f8a6d08f1021601d80230002002439b8275010a03340a1868101020f2413092c902fe02fc07d80fd06660584159909306be1a82042c0090076008c0008081079202140a1868104c205fc06080fb089902160048275004a0f240118081016200ec042800110d218441458347041243f4194844d127636321a1c8b500560612145c0250516002213ac01500460e44004403b804600041d08009044609d430e8f57027a129c58b925922ae00ec0fe909c84eb0e84004822300464e9c01283cd04ea00941a188690c0e47841b943cd8742002401189b900460f340c8c5b103210f360118001004a0e840048015036a0f0408f8c4f25510f060408223162e05fc92c908b0ebe233c334801700750e860118001074204ec1118401039e496496443a18732009400a893107920be41a18b991c150e660118015072309ac1ae83c907060dfc09884ca86e700943a38bd306863c5c647435d8e560d741af887127090d9e1799252868f2d7c3598b64868730ec3598c42868300b4298419f8e7e4f340cf42f98012008c17c829b06821af41444341804a09d414d425587920fcc12a922a86270f24117832b1ce207ec9c5429b8012008c14d82f98cd600541e48215270a225c24b88bc8537009403c80090792382a066c0251446009460d802500120334145cca703b22cd2066c02301020f2401284df166a323c4d28c7d16ce312419e80cd14c102de134813f2419002600481b4816302c435b8ea480130a2c00480b70682008a145c0090d7a02dc03380230a260a26649815918ad002603380b7004600248f1849f004a008c8498d0d194e318431991ca816f02dc14586b718261adc004802323c60a2450d428b8046009400491e305160a24511428b804a306a144c47d22bd09d6653815918c1057e37486a8816f02dc033800902be411c13a415f8046478c23e915f04e902de0af896d0046209c10a80b70012424c68682891ca2346c29d8e488513019c954812704eb307c0ac8bf8842b09b45ed415f84ea1af414d815f254e27b20afc2750d7a008c00491e308fa457c60541598e7e0d32033c1b502be019c35b802302b20a240ac8e6b00cd05660ac80230a26057a0acc02302be00240ac849f23c505660ac80670d7a11c20acc0670d7a005417c815919262ca41e7873f08962f920acc02302b24ca20afc15f0369064625091e282bf019c35b815f1826286c7918c7682bf057c0c880cf819e434460041918cd61ccc011801526524aa43a692a5049a2b144378877100e15145ed8abd0e7e20c4424847d092e456c2f083130e5e30044f885ff07822d2a0afc0670d7a009403c819080cf019c0118367094a00941a1406780ce06d2042cc710d6631e2033c02502be0a2c95489b118c100260118009042a144c0428067042902c650e86b31429)) (q (ReplayFast.packedGroup 6 0x21b43fd805d0082184444e80090e9621bc418853905a2178496b8a070906277c3bb877901021e2c3cc87b70fb6207c039809d030e0af42918cd51986332c67382c3015606742f540bd80121d2c437884f036a3a0408f92170be611f405e4107836a00244ec8b5d020e26ec5a5410780123a0408f931916822d4c3068009065a17445aa40118022041c1ff86d10e6e1d82083c0090e9621bc008842f1062041c5ea8bbf161a491412688a3023e433c5e3410780121d2c4378011085e213c19e803a8197047c41880090196302c8678c3881974914126906102de008201dcb11255e2ca2008c0070076032c00886d10e6600243a5886f0fe206d41b891c715790046004874b10de1fc40da81e306e2434c871804110da1fec02e884f05a2041c7ba883312a6302c128867b157a0b145fc8481090e18cc251877300222df43c487dd010201cc15e866119aa0b043c0410780120a2450989f10bbe19ea065c03b00121d2c43787f1036a0dc408f90e3049a21b43fd92170bde17cc23e80cb0962007c4bd8278819700243a5886f109e02f600480ca807702f400381b5007600243a5886f0fe2041c0de81e393ce20cc5df41bd80121d2c43787f10da206d443b8849037a20cc6008bf104123f0c305916d0cba0ca474a838c837b00243a5886f10620a2c1e089f0820f00ec00481b521c609343a5886f0fe20dc408f80bd0da206f443b8849000e078c4f38bcf16e6041c104898f0cba18a45868bcb0b363d0c5f041e3807600240da90e3049a1d2c43787f106e2047c05e86d1037a1ccc0038877109221d440c80cd00c6495c0a28989185e314c6408b250ba24844934908908fa12c42108c7d114206741b9889318ed05161048144837b129448d868e828b13047bc8062819b1ccc004889f13fe282c5138a070ba24844934920508fa12c44ea84211142277c0ce889315ba286a065c67b18ad02f6003803b014f00243a5886f0fe206d41b890e3008221b43fd805d10f2201c43b8849109e029c0658f751066254c6008c0b17e2082484d867b04a2182c0a886570cba102431580bd177d032e1458288814f00243a5886f0fe206d41b8811f109e029c5ea867b08fa48445e540a780121d2c43787f1036a0dc408f884f014e485c004874b10de1fc47ba837121c6010443687fb00ba21e440388771092213c6138c5318ae25e430581510412426c4c7867b04a21974204862b017b120417640a794260334503403b8076029c1238b4b16a60024303879f028900ee5a28b5d122600245a980a703c60ffc0a180cb0bde00ec0de85d304de12da053c007002727640da80091d02047c0938b55242e2d2a003c009000e1d2c43788790fe2201c1068013131606d420182f9001e493c1118403015a074c36980bd014e3c348828b24814f100c05686d3220a314a009c0a7002600243a5886f0fe208348098b0d032a2f2a053c013014e00243a5886f0fe20834809825d02af00243a5886f0fe208344188429056e02f42f0848500c5029e004874b10de004c3f8820d2026029c004874b10de1fc4106883108520adc05e82050bc212145d040bd8fc62c42009c0bd002600243a5886f1062055c61786070781055e36880090e9621bc418861102ae06d487182cd0bc1055e30880090e9621bc4188157028a2c5212ac74b10de20c4871841f0bc1083608f813b1455004e05e820d178e23cc004874b10de20c45e79247023e2f3c49e80090e9621dc42483e500262c32106c0090e9621bc41880bd041a30bc78b8c6e841b00243a58877109221bc41886110416264461c9247023e2ca40098c56817b083405e8c0117e209cc21581b4841b00243a58877109208344aa8c0117e2182c13981b502760952139c60b12aa00243a58877109221bc3f88371023e09565fc80131621083609e80090e9621bc427820d04e6095433d42739652263462b425588fa1872106c13d242e3192003c00916a6001c5ac8223041a095420a924e841b100c7e0820c84bf047c437883120ea10a45a0420d968a2d4c0038b5900122d7405381e383c62d2a003c00716ce2444489890d080606a4004860b0e9221d443b878310920e145a286d3015a44145a5813d041a3e8c255825f04e60ed2106c00716ce00243a4886f0fe23d5c0078b41036a166c4b2832904190e168b685971d324efc0ef87070c560c343e840078d9a100c5a9800704464de44a587bd16ba2d2c15b916513ba2d12003c6cd080600245ac860b0e920e145a280ad000e44145a5400788063dc4305813d001e196c003438580122d64305874910de20c43b38b4b041617845ae847d15590be613886d3070a114c39592dc827f047c09f813105f217a2229c2711db60e14497872b1c9d0d762d893a70cc2219c0b6863306ba156a12ac2230a49091e0a18254828b09c412385e0801f050c98c8401028a003a225cbbb1779041e08386150c1a2f12083cb6d0c162dc2043c107010d081e4c78aa5040d0e3e2f787291f4d029e09e8429014d05462058151071d10ce23e921085df3ca412f84ad2721091e867847d023e091c98942db8d920b6c32182ef13c6160c49b8537043618d49ad435d97be14520abc27102ae228c08f81311f3a0be623e82f8848f1cac90740df8956037c1ae82470be1095676d827104aa483c93484b1117910be0a183c92015) (q (ReplayFast.packedGroup 6 0x10e0038aed00122bcc305874910de20c40218adf014a2b947c5907515ea2b84399855115a5029600387670045010e003804315ca4df45784043800e0024579860b0e9221bc41885e108fa010c2d9933b0045010e0038af30c1600243a4886f1062178423e8ae104162bd43648691049a1684003800915e62b841058af515aa182c3a488750f0610041388042812b4d94120861f0e4a063a02ec3250ed901060a1931915b500ee255813d24da4cec93492112041004e3a7886f0f7649e401e81b8800f019c020803b000e00240da805d002602548718e81049a047c7d180a5014e00243a58879100e21d43c1886f0fe206d405882c4814f27040938a46814b06d400480071d02047c01d90e3049a3e8c86982db008102560da803b0012276474081b5024e04745a54013836a002400990e3012a1d2c43c880710ea1e0c43787f1049a3a0402e80410076029416280a7016302c40938bf90cea306a058c009140e19d451140a78162049c0538bf88163281c053c0f11f4d02960da8009000e3a0408f90e3049a00ec90292170bde0e3c0318c2718ca1c94630860d016102560da8009000e3a0408f805d1382049c0524013802601760da80070082192c01d80090e8e06a411180950d9e029c871874b049a21d443688790f061fec403805d102e23e451b88f703224d44584842716622cd41bd8cf320462c5413e85690b3e054486040a784460024740811f16aa4c5c58040958082088c00381b50076002404a90e30e96093443a8783014e28dc58f8b3901e23cd47d3858d20462cd2053c03b008206d40048e81023e097411183f7262e073c0ab8bca812b010401d8009168a2d4c12e8b4b0c0e0d8c12f874880cb3ca40a180de8083001c03280410076029c04a80090e9621e440388f9146e2754592820906f60f8459a40a796020256020939900750196020842b0075010e0948a37164a2c347b880cd1669010601d8007001206d43a58e8110de047c3f8882106de09340218065008210144ea8a37164a3f0c1988f711669019600380090e9621bc3f88043036a00ec4188b0106de093443a8783146e2c940328b110c22178423e931d166a408c2cb859b161a4f2c584406580862c940038a3711f22c7c004874b10de1fc40da803b1d02047c580836f049a21d43c189b91f4648440318b0d06be12c42c988fd2046029c59a4043800e00ec0da80090e963a0408f886f10421fc41b7824d0252010443687fb00ba21e4403887710921eec0218065012a032c7ba883312a6300484d8fc3017a4f2c205818903161ee44c78bf10c560b1a065c00700761d1c0da80090e9621bc3f8836f049a3a0408f8821008221dc4248043012a21d43c18831141627c430893cb0bc2114423e931d22ce059a04ac0090e9621bc3f881b510ea1e0c0f18107106602546008fc30662032c0cb4107836a002450589f10c2209540b380cd8b2e408a032c0090e9621bc3f881b5000e00ec740811f10ee21241b7824d0252208402080431f4601946298a0717963f0c04a833118c2032e98e92191a4101960da8009000e3a0408f803b0e9621bc3f8836f049a3e8c43b884902522084020804310ea20643dd929b242249a4902847d096210840318181033a23f403280a7017a2f3c1f18c7c817b3f0c16c91a4814f06d4004874b10de1fc41b7824d1f4e00ea032c0cd13cd010e52889c11e46291c7d18a43240a0512020ca3916b227647918b4b1f462d1404a8b552422481423e9147168100ee021804100762ca40048c571926240c3a5886f01961a7201dc0070086010403280bd00121d2c437884f248a4bb458f8b39049a11f4481823b00762c441e4848907060d740314065808601949c38b288083010c02080090e9621e4403886f0f76001c0538107142631bc104843f080e2ca41e4836c820f02f4004874b10f2201c4379245146e2754592820908860f241698d8d1baa24ec16540bd80121d2c43780ab80121b5492240a7800e04a45948065808600243a5886f07a6491201dc03b1619010e004874b10de1fc400381b51d02047c0218065014e284c41983591815029e0048e81023e1d2c43787f12546270441980a5948e485c527406580ca0024740811f04464c5c62b800926d5010e0038041036a01940048e81023e1d2c43c880710de1fc40528129014e284c52b8c6f041220cc1bd8c0b191e30e462b83d90085029e004874b10da1fec02e887710924a8c4588a5113823c8c1048a47263228fc260925f07bd029600381b50082019409480a680cb00243a5886f0fe20fec51b404196ba010458080a5169600245a986071d0e019481a40a592062d5204ec14300123c444514041800e28e4008c009254606d2003c01113f200440038009036a01041778e81157a0fd41564041836a001c00880091d0202f4020809d024e2c440da80091d02049c3a5886f0fe2438c12686d307ea02941628bf90ec208ec31984a30e3e1c6c3b78f851f7e20fa04ec0bd1426275436983f513e200243a5886f109e06d4740867b0bbe32ec3b04041836a0024083874b10da1fec02e8879100e21bc3dd90e31d02010412686d3013a0484093895318163004128909b1f86101c205832916220fd41818093015646940c0889508be1de43db8188813b2754004874b036a284c4f88a0b1d02048c871825121a6) (ReplayFast.packedGroup 6 0x78c0ec906104b20d6c1f9918902ce4ce439b803b04d60f1c10282310406030405480810966018c8a88fed015d08161ad83f30c66198410184250fc1080e11886e50ee1078e1e481bd20c20d6c8c4825924560fcc0c341d9a12a06f61e481bd00fa4b8409540ab815615ca0dec949025506e62c1876a80bb0a5421a805c83470d0441b4197834607dc0fc876e8323160c2e741378a3204da0c7cb030c7e1882082c6410209062e39291831209062626c8136830f4e24644816781a20b241f381f707d9055e1e4807c82a3498426d8710828b18144fa4143800e2cda09fd0991ce1043e171810e80ff01fc1a9844c8137026c28b413d8ce209d209dc31b06ad04be77c864680fb00ec3ac807c815f04bc7fa80af1ffe13a47fc412f825e138209bc0b100c504be4b58ffb09d63fda057c4f509c64032055c0ab015e303a091c8691841045e1349000816f0ad41d082b0815f12142448bd88157121c2448bc2814b001c635407d800e32a203cc0071679012606880bf06ad00ee08b884d00760204055811703b2012405b83f9115e01e401d8391104a02041e1812304c602bc0978493026e1c9c39f8381014a035403e40a591ae115419f80a4826f24fc453841b083a095c293855a825f00ec04083f9104a0e4405b80790246098c39b83c68247045c1fc803b07861cdc5ee812f0e5a1c9c3958345114e133409183c6814f18ec053407d81a6149c03e40a591ae035c052845703e61dc2098c4bb21fd045e0339241195101f6249807c809300ec04083c30092045a097c3c3056901f62d2807d0ab504966348c5f0d62316a091c4930a4e11ea08dc0091951043e0878c0c822b296435f8a6681e319a433180ff0e1e15ec2e4404181e2010428384fb0a023b4a058cea105761abc05840f1808203c427e84f51dd103c676b85031ffd033601684b88083010406684f709f23bb2066cee709fe406a05ec5870ed502ae110813b015500ee340803a80fb4374874406581ce01d2021c0bd00c501068018ffb0a0a3b5201dc03b07f20f140218065078a0fe415280412562117422a807d213e48ac1c08219115e1c9c0668717064e234421b40cd928a28a406a857b2021010e1e2803b12ba00ec02183c507f224241a8825901e20334426840d167103c61fc8909078a0d44159832305ba086412c882506ee46240298131114a22bc02488ab01ae41c426986df03ea04bc9a74043878a0fe40558219008502ae1e283f901e2115a053c52d0c4d01961c3816d23b9010e84f8124807700ec1fc83c500ca010c95880ab023632a2021c03b00ca0f141fc8043016e01f40538bdd070e22bc0b6807908ae117418c829f023604547f38ca517661ae464e40a78086019413590b51cb901961e28758807700ec053806700c900ee1e1803b02464184095c067166d048e021803b04d642d4091403b87860fe497587530eae0ef445c872706fe490c12c811f019a0ca45da803b194d04967c3817a82470f0c7f3411b878a0fe4091916b20c200243a3833f1fce2dec19580ab023610da091c3c500121d1c1fc82a5256242a2090c7371fc60d6c4ad411b83fe418a08ac7271cfa39ec09b84d30de1041e2bc85cc81e30e0408a817481bf00d40198cf8819b0acc21a84548197038c10940bd874a1d52058c2bb098502b61ce8ec91fc213b47ec40ab87f20f14958832b063208bc426841d06260a9495c8727115e067c07b86370cce46543b540a787f20f1495892e123b60a9418940a586361bba04ecfdb1f361a647f54065966e0764654404380862e245be8603172d010e0218f6b0c0a30ba021c203180100ee01d86bf0d72321a020c16d251900ee01d8c2f18020b7c637403b8b361c1c43188310076491c60f81d9162100ee5f892d9187100962ea811a8047108c6b540138e820c72007c5d1084211ac31240078046001c56a800f139a2bcc1048025002600ec0328ae50c222384004874f10de21e44188807008228d41bd83e115f501061ff813f05f100ee0098025000e003c4e68af3001206d47918ae509560914576824d0c1649e41278af08027001c579802515ea004c01d8ae50c2200243a7886f01562b4a01dcaf5001201040a1874900762bc2009c0250a72001c579800f139a2b5400481b5254610f47918ae50412236c46f80090e9e4bec437887710f21eec42488070cba263c221856701da18a40f5830b0f3a1e5c00981250f9646940c0812a804b001c56a800f139a2bcc1048ae1004a02740528a3500862b943088209001246ac97d9315080e06047398ad2814b00241238ae50c221d3c1238ae511c221bc43b8831109204fc8b68f79241e2bec2378ade813b00940038ae115aa003c4e68af3036a3c8c572804395da082430591d115e221bc43b85d10f7621241038f79023e481456f4025800e2bd4012800915c22bcc1058ae5013a2b4a01dc43325d900960038af5036a00245708af304162b94576860b15e21744196400f801e008e0038024801f001c576800715e6182c004874900862b8400780230d9e100c056803b014d003e0038af30c1600243a48879100e010c57080a50046100436980ad001e029e8828ae4814b001c56a81b505364aa41eb93288087001c0218afb15e62b5457685970012182c3a48af110ea21dc3c188492046197451a8201061e06d4569840f2551))))) (q (q (q (ReplayFast.packedGroup 6 0x24479a8633253e16bc2ee80948297044c0488a4522aa199209cc37d1cd903c677a8a248193001c63140a383b2318a014c0290122198a014c6c9060a028c4c381570b7a08c41ba87a70b120c6c69380290dea4dc43d1913d042a0a5c1518497019203140fc81ff058e0a6c03c4029814600a421840a38d9203c431b863912e2028a078c6c9019203c40018759243a44f4151814a81e3044c36480c903fe07e40e48305003a024439983b11a4e05ac0f082b102f21c4c07881e5080a1cac1f740c98272032432441798d920c1408983b11a4e0074048873303f207fc0fe82b10e2603c420283ef0e5605e434441e18d920c141d88d27039200740488733042e0dac334910f018a07e40ff81e10ec105ae08983b10d920c1469381c9003a02449b887a3227a0b141368007135604e40fc81ff03fa05ac0bc836b1cf2078614d840482f32be40bc416b84da0074153816b048d07261498351221e07fc12e414b85621c4a09cc829221e1e1a089c09113b902961838a6e81231b24048865f002a24e2048c6611ee2024405280151289029636486611ee202442d78713002a208a048d1cf13421b2433085bd0b5e07240488223045e029400e8305141e349c202879b12be044c9ba40a5845e086c36486610b5e4c8c00380a50ee21c4c4de8936814b26848e786610b7a1b240e48015264608bc003821b11a231aa048c6c9239e19842de81c901221dbc2279323077e0292048c16f0436088c227813906f219842de91cf01221b2439287270e46187c2f7868903ca41cc38981a111d20fbc133840482731b2490e801d0272076465441398272086c1168faf06da234209cc65f02960d9c09c414b8d9216dc32f85bd029607269aa846703c1052e36482230296086c2db85bd059a068400b80dc829707641118c6b0cbe16bc2db81c9029618821b6c1d913550d9e3918fa6849309247cb43638ec21c841f34361805e006c13b4301956e0c0208bc0cf022d0d76401835b8c660c74193876e813b36fc422809c86b3417434540e981d2446a1a0c4bd054a3e9a19ec0390f590cb62c480d685f315a417c432b9a921d8218fcfc10e661b448338eff0e461d4418f824180120904003431f87ea2cda189cf1d15950c3e0ec8b3c860f273c0938ae6848715ec121430181362ae217eceeb005e48c217cc6f90b4508f611e8a3285171ecc0ff85c30c8d01ee1dc807a80770a2c01d429b91420fba048c2f901221b2425e87112202160c97993270d1614bc02b82fd0c360a6c33242fd863e188412d847685f31b2423340a981522f0a177c67d0a6229142c18770859704a416542ed83b231aa171c4d722e61c4216fd1c906990b7682d84db1152156215fc7a9101e17ec2b884c7057d0b6e8358fec819b005c066415b8056005c13b402392ce008c0ad416b87561d940b542cd960a32242f742c78f6616e43c342c58e860b143d1404f809e3dda162c2910fd501ee3268351083201ec96f42c39186157215bca25024e307211eca49024e270a04dcacb0d622b02047c081003a1d0c14882b7114a08f4047899b06a20cfc45f84d108fe462c462809a811f0a444cd8e850832023c55142c1a0b61c0c2af42bd97d2122c61142bb91e6112a047c22b16e9022e047808b05fd0ade3a1829116363a8c4a7823c85670234047808b1d960c02158c0d101a61bd214dc0fb12bd0a2687b88cc84fb0a7435441b9925206e213cc63b0dce4b9213acceb10c23462137c26f145d09ce0ce803083c708bc1e7808103c509c604080f90b9109be1a7833f14ea035a053c5d7014d09ae95087fe84d3484c44142638e6242ba12fc0e524b509761e7860084b303e48154255918612fa128c49d09624a6c456835f11fa20e2127c3970569056e3a0836108464bfc3d089a302b60c84317400f833a003a123caf902ed07660ec8009048109165cf918721fd09061df8e12847b02044a3423b829a05fa118c35102ad084e2588030841b08f490b922908d60982105c27b2451081e7448973047a443a102c4190e8224fa012c7250049080e31e88d083b3001c00481d883c704fc33141d9879e384a0dec399242d062e42c914a831307e406b40bf817e4e520c3c8fd12b506162d2851a82cf14640c441578d920bf20a4c04f06cd04f620d917682571e0433440a981522f42090cf1b181d045e6258c7f0c063072085c02103160d32057c0ff0b8d02a63018bc880cf18cc330403b941a27d43018a02803b1cdc00e81bd1fc60fcc1ad803b07661d0c1489373213e35b40858259122e06141838475027900ee0ab801d0e7e06f41ad83f31fc60f2419e81491de6045c915802f0ce204840c3401d80760edc00e403b803a0f2c8258156803b019c095801d19520ecc9d091e6803b00ec09583f30e6e4e34095803b015e007436983cc803b04ac05780a900ce00ec00e8c90815f04ac19e80a902560d6c1f98067015e059c1e4838106fe047c1268c91183a32746528c4b18fe3bbc42a924682cf055c095835b07e63f8c01d83c902920e0401781870c662a0a057d095025502a69cc812a80ff1d041d1407da2f21dc201dc1bd06b63bcc1e4803b00fa019c9b0403b8792412c0ec81e3079206f41ad918920c209ac12c83f300ce00ec39b933902ce0f1c10280af084a080c040807f0151080e25980ab16f63f42057c1bd0792) (ReplayFast.packedGroup 6 0x1a42012c00300be047406a86c902320dac29880af2202050c021836d009e3dc405682cb252207140d3802502ea4e3c1a084b101b902b62e8862508c248440e280f704a20382027c01d0042047406a86c906d6017c08c853106da02b42e88e790c4a4844007840507ba12c46ef804e815b1b2402f811901aa0dac26a814300860db4031811d0d920dac02f8119000602bc05a81d90e22440407880ad032e0a941a080f70d2219bc84083690425050e364800300be04640108023253646c494888ee80870aa4364836b023a1964171800300be04640578043023a0354364805f023212c47b882a31f4e07643378d2706a64a0c4d580dc82331b8c3d8916e81bb23f41a9811d0042000c00e80af1f5e24dc03d8db30809035602f875080f723f41b488d080bf008402f87390e82032202fc7230d920dac34586891d4e008400e929b1cf20f6c007c00f01b9008602f84ab094a0084391807b0d921a2c00182a504b20d0203dc0210e821cfc0c9402180be050c25586c9136e127425280030e66055c0108e79084217f49748189034a06643c6811900561c4c81587190d0a1b9407c807b12c500860c884130322107420c800301aa055c47586c900420d5438c80f90325008606b88d100421c420c8c05f094a000c255876f05b60a4a0abc08d088a23e20a1c49d094a12ac36480030e521cb40ab85d50d16050c47c83da83131b2497e844705dd0466255849d084220e42fe81191cee069202fc6c9136e1ccc02f92e924221744385867d023a098202fc0030d9203547c6805f0dc62c7c7d08727108d035606880d508361b947894069952a01a45a64137826e0d1a038c13700e102e609b80b8830f04dc3f2416b82d638220bcc5890ed24aea051c17925d6028a0bcc1d9264631aa0b6c16d05ae0b646e8416d9b420b546d1416b843e34ca0b3c6f70d26056600486c6829718ec79e8770827b04f413c80d682873ecc17083f11df104fe2bd8188826f076499189a882470fac21280d6817b02f49084011803a0042089c03111423c62063cd330ec103160f9832c80b3463487f40239046254200fc007079e044c06780071d1225cc117801f07e22f9440d80c52536443a00fc01f0c1a033c0038e89045e008c0fe8a7d02f9008e08980cf000e3a244b9857b045e008c02c845b0666106407c813e80b3033c0038e8912e615ec2c68009065222fc1a8896511f5008e4a08e8912e6443c02c92970419007e0678113000e008c1f8801e8047033c0038e8912e615ec62689a704dd001e0038c4d019e001c0028c26800f00743068007019e048c0028063163e25ec06380228247044c0048c65037a2b22011c2290045044e09180cf189a00140894123819e181c60f800517f1033e067801d0012105490b92948227309c3038bf882171ad450b40fb824624844bf40e9a4aa074206ec35f080902f62e88eb523d609ec7868128813b077407440959f6e0922010c0d3004101f627e833c80cf100c15940599282081a027c733030d008606a825680270fdc3ea8059032a14a475f83ea800b05640028020801b33c472084e71c65001694f8633000a003411381bb120a188c392835b03720d72006c0050216001400e86331b0a05b4251834d0e4a187c4828661134205bc41d84250ee2003497893551cda0aaa002c0051ad6004c3198fbb12ce4a7c111819115990016002804f00ce013c002929f0dc62b32033c1f1003a0254319831d0e4a187c4828153085a03540a9826b0446068a027c01d000a4a7c319876f0ee2003439286e30dca187c482880302a620dc01689e30a6100160028633009e35143b787710e4a187c482857f0b0649640f6822d25e2019c491807d013a104409b85b104e102767a8821c80fb248c2bf8173026d013e116929f0c66013c4a28660809f07c40278323084a0c7439289050c66187c2bf8d2b000a025490b8223106e01f40b98007013a327203ec02d0cc2059c2a4912a809f0c74392929f11fe035a006c0fb0c661dbc3b887250636187c2c1800c802f04ec03e40058c660b7c04a8633000a0c743b88725120a005c41d8066802f088c00e80d5084a20dc0168531002e0ab2002c0030b060014377400da53e18cc4af890722662412002c31f0b060d6c39289050c6646fc3918727064a0c9c0018005001a14c4330809500064a7c3199135009e0ba40a1404f805a132a006c01d012a4a7c319852b055a1b3c0df8405258a013c006892307b61a3a027c04f03961a3a006d29f0c660034257825504b646ca04ac22f004102460048c9c8053161405e4017863e1012001c0912402052c01481130d92055c30f863300521b2408981570296189430f86310c6a3c0c00187330ec202440b59259002e00bc016801b0cda0dac54880dd0d120fcc1ee8e6d122e24dc25e87130f861b841a58744802f00a4364811302ae052c30f86310c6a189478180030e661d8404884d5003a0c145078937097a1c4c3e1828b064a07240bc8095002e067483980dd080a02c4153845a812b0c1404a82b90061072610b8273041905e60ec93231771052e364906f029505ae0ec9360812b1a44344866d07b5000e04886690e661b2404a80290ec2044c1af80910b7a16bc001936502ae40cc312924b038648743ac82a702ed055e2e891fe812b1b24014811306be1ccc3b083fd0faa)) (q (ReplayFast.packedGroup 6 0x104674808f9c7213cc7294049804600a4168800100c600ac890804180022804000804100c500ae000875b0f0a00ac82d8a010ab100ae1548e030552000403184eb1c2100a600080630e661cd43ad8d150052343c25982c10aba344423584ed0972012c66040298002018c27b8d1e8047008c04982d10002018c39987350eb60124047802b004e0b042598029013202b466f409989fe13dc67440298e661cd4000875b01260b440118049011e00ac01382c109661cc415480291c01009e03187330e6a1d6c71c84f70a0a38a40138ce0805700040318099005638a427d8e3a81330c5400093372291023e024809300021ccc39887350eb6390416084b3005238ca024c00100c6012427984e7005638ca024c04900ff33c4032c2a91c21009e25980cd004e012c16140498002018c27784e51c5a00ae18a80010e6a009c16440238126000403187330e3a1c6c39887350eb6008c25980cd058200ac02484f3004e019414f804b0d5a230c20880090aba32743868dc480cb334c16b8cce8047024c00080630eb6008c03282c100561394024406580021ccc398873501560024024cdb705ae3792015cdab05ae376a014c1d90155008e6d482d71bb10006000873106d9006624d8120802f06ac6bf40018052001c000871b0e6200642c18581002d00660008731003232a431d8c6280331c7c30f873118c5005e3b58ca8800f001c0048e5a8003076400088dd1ec600a4390875d002e0cec4cc899f0436418c5958ef91645005e38d87210eba1cc402491790276217c3b683e71679000601487330e361cc439b8001126e266400c8629048200ac011801701fe01fc0da8c7314a6094c032407f995a194465c4065995e0a8c65a402b8e6232a200cc1d90052000449b8999010200ac00c808122f203fc0328cb5053a01fc7728cbc80ff1c7438d86a927b501961df8cb480331c6c0118001126e00a43908065077e0e9c1d488570031019639887210eba01fc92c806480ff020400089990e6200a449b87370e36008c3b6890f0276036465a829d01e60c6c39a84df00fe047c47a89db014a0c4c65b8d4700ea1e2c3cb811f01be102c20480710132260c6a68d5f011e33ea04ccd831b8e3414047c58f013101fe0408001133200a449b871b0eda04ec06c8cb5053a01fc6918d2d198a260c69a407f810200044cc8731005224dc399871b0eda243c3b7813b01e61cd4390875d0eb64f6c849851d099e06dc2ae856500cb0fa459b402b8e621c843ae875b0c8e33bc0158fab1c462cf41b18d1d10be496406c8d651306372c14e8e0c80570efc706400180521c6c39087310e3e034401583bf202e057403f8e11075200040c78c6a805700a404084df0e3e32d414e82a3005607fc0fb8621014500ae0ec802b0e361c843ae873100ca1dbc77c863d164101e6399873116590196390875d0e62019477c8b3c80cb1c843ae87311c4633bc6e58db5167a00dc11b83e900e649643c48d65218e0a02015c71b0e621c7c314876f018618840cd807880531d741e78029117e086422b841703c60322014c3cf1c220d4404087330eba1cc40158205011e00040148c9d1c061a543758e148057034c708834f068a0cfc1a887330e361c7c06a80290056243c48e87950ed60192014c7330e361c7c2bf80290b0a019630f81248057336426f8e0700ca1e4c416878901ce034c7088e030a2e02dc01587d902c214e46aa82f9057e38542c48e0c816f1ccc39b88c5016d0356069871d0e361c7c26886ad1d7a162455192f10c3e030a064c3cf069e1c6c3ae871f117e229c10c8457257607dc31080c38e620bb205dc4f71c0102e63998731193102d63988735184502be7298cf100c6353c89284f91c6502b62828e2a80ab015443e406799a2338434d8cf480330c5c14f801906ae030c07f93da80330a74088817f015a0a5c399873500ce2bac1e8801880cf0e7c03340ad8e6a1cdc1224067869202b418b87330e621cd414e8291052e384403380010822382464e812b0fd21ac409040ad8e361c8414e920a815302a40ec92eb183902a600e81b503b24bac0178c7e80f7184c080404f809e2f92017cc4b056e3da200cc0b7003200bc098405986c2016203bc2bb0151013e2098fe500ee17fc0a5804e80ef104c1158221045e3d1403b87271f423b7441581a10056365c164407788263f941f88fb30eda0d0c062405f822208ea027c3cf009e3d145f2404f879e22fc432404386ca092c6514025804a4bac5a7402583b22d32010c11901ae234438983190ed9003e0ee830b013a1f1c05c400381aa0db43648025000604741b589770a621c4c372800f2772420413f93b9042e01ec58f400fa53611841cd4003804a047402f80210d92000c00e873306d640ac05d804f0ba239e402192110962003c47e83590061013e01286c90e320474001902b01f21c4c372805f05b61dbc0278fa70cde0e4c4b1404f800600943648719023a40ac07c80bb00be04641d6836b01aa00841ed8043212e0322012c05f0d92000c1b58119004a49bc2528077029e112438680ff0eda1dac0ff831904864a6c3204025804a013c364805f01aa0db4021c36b129a19bc34489690d150096364811d00be0dac9488f71004a051c09a81c3084223bc47e8fa712d21a22012c1430d92047402180250399010e0a480f32506) (q (ReplayFast.packedGroup 6 0x47c00a87310a3205dc2bc80fd120e002464e86971cbe177c71a400b800e005401584df196a000414c800b01fa05bc0b48519198a34c46968d230af2039444489830f1234d4863890710d6352c92e8d2e801732d4005802b002e008c39982990e6e137c000873521fe00b41b082d1004a05945cf81a9196e00c466b8cd1199a0cd46634031800200c46a98d89158e36f2018c0e511121e3c3e3809d1a9a260c6c14025962e07f44a14023802e001c38d876f0e62046a00bccb5000e002c015801703fe1ccc1df83cf0e6e1d7439a851921fe15fc0168361128604e4004802305d603a2011c73100021d743ad871f05fe07043128c62802f002c65a8733077e0f3c015871b0e6a1cdc38f851921fe198c2bc857f005a0d8430f85db02ee2e7c936809f0b9602fc0828d168017001c00a802b196a0004399871d0e361cc439a82990d5232ac0b2816f0016335c6fc8d531b1236f407189831bda005c33180251bf5002e65a802b000e0a64655816f02ca1c7438d86a90d26005439987310e6a002c6758cc7199a008c00b866319de00963f480190c9e17dc35e8c32804733346688cc700021c6c390875d0e621cd41d78cdd08b246d41c5853d004a181c56b4017864e07fc0958178801732d401584df0092133c14c8cab02de0594029871d0e361aa434980150e4222243c490c7002e0b44011800b047e0c841758031079e0efc086803f00ba3b94167405d8e621cd43318116807f366413a8d19035a35e2005c0e500021d743ad82ff1bc236ec6a88d8701ea30544c181db0016375c35287b30bee378a011c56f1961005e02987330e6e09dc11a8c151961001e01584df196a00043ae875b00ba2cfc6788dfd1cb600e4003832b05ce1e243c58797079e1ea48638017000237f40b28d67053237340b78d9d0fa60e2407289831c4a076c184805b0e6a008c0aa869f020635fc09c81c124aa06a468f80971bc9008e2fb857f1cc6392c77291631cc9005e0008dfd02ca359c14c8dcd02de36743e9838901ca260c71283090e3a1c6c34986a90506002c42d83cf0bee3b9473140078056017467880011bfa039459f803909be32d4399871d0e361cdc0378789218e001c1b0829921fe373435486930ade46bc6f240078056137c02e8cf1167e00e40008dfd01ca396c037878f10161e2c3e487970bbe15e465a82d1002e43fc2bf845f1c96123c1e7803f0a72347c07a85cb0c96001c30b40178eba00043ad808b1cb6087c59f85df023e33c46fe80e5007215e426f8693099e017c09681a9002e359c0bb85f701fa398c32f8ee103e6414409e9136802f00046fe802302d2496400b8d9c80bf1d74000875b0116040c4a7405d8a3200aa024c71d0e3648b2011c1690e6a0e241dd8397072a008c0128dc10876360a015c0630056030c678402b8056018c020c4ff01a500ae66f8063019238b2014c7330e6a11ac2a484ba804f1ccc39a850d10f9008e184828505cd003638d873100ba32a2000c001004600a4031805f004e00342c3914501a6337a014c00d0002009c495845f003600b42c3914524c21a4c82d80290636005438d87210eba1cd43ad8737054a0aa407b802b00921c34041827124da0b040a682e50de2430c00281971c0236fc6e98da51ae2031c022808680570aa47038001001a009c1548587228a017c05d8062804f00a402f800d00460004399871d0e361cc4356841106921c340208ce11c720a9401580268083003400087330e62017c208870d0046018c275804119d100a6011802880bf008c03f400d80460034014c29f053a3362006c02900021ccc398875b00be0aa4006815108223842006c029001a000403187330e6201942088dc5069232743608a5480cb019402fc05f00460024678405f8052008c00087310eb6327402f82dd00cd00a638e871b0d5200a475e405f8046000439987310e6a017a014c75b0002008c39987310e6a0a7c14b8cf1199e002401482c100bf12cc0558cde8053002401180010e661cc45008cdf0cf23242011c0010e3a1c6c3ad802300520b74048827d0002008c3ad80290582280482d80a524da1cdc00a85590af226648a4873500360d24083806b0436017a048c00100c6024427f80230eb6416c01482c1140215648a4802d0e3e029493680150af2266439082e52186069417980ad0e6a006c39b814d08be0b74349875d0d4637341958d7f010e3792052c02300021d6c82d8029058228042ac809301a1024601180010eb600a41608a0120b6156404987330e6238cc0688349216900a63998735000212cc066402380d6003400080630e661cd417a84b30a72008c6a785550316347a011c7330e6a00042598539001a018c28284f31c7215540c58d10801b000403187330e3a1c6c39a873705a2008c1b082a5259a0a5c52d84d90019008e168802300520244052893301a2337c000806301ab33c4069c4fb19d5034600080a51266033603180c3818603262838c16818738b405bc4ff1cb502b601c80371b510296048800100c6029443f800d801a02b43da8ce0815b13942798cde814b347c68884f31981024614f82a900921c6c38e86ad00021ccc3988e1108221c346e2809080930aa414f801500021c7438d875d0af2136c354831b0e1a26bc041819f0de100a6024802900830aa470340298092008c014800100c6) (ReplayFast.packedGroup 6 0x137c349802c801f001c00082af0082137c003800d002e039465f806f0f222034007869310e600ac37d8db91c6a19e4016c0090d8900ae34984df02b1003e02084df000e003400b8cbf0e661cc439b83010012003c37d830d192a239c1298cae801f001c0078cae80530004014400f800e000402084df001a005c072806f0f121f5c11c800f0053154c575400f80be379a006c00d1246391c02084df001a33ac0008df9000e36c401b82e70f12203c2868e3b00ba32fc23287cf21ce1a4c02f8e5e801b32fc020850d00ba003400a8001009200a401687d9001e01440718d890f7e00ec6fd400f8eba001c0158cbf008214345c381a901ea00b43ec80290092017400684df002a003c01b82e700ce1e3c3e38033006a38fc6e786091b2600040b482b4806b15ec09f815f0b9500ce0d480f5038e364c03686091c36090c71f400f81ca06a407a805b0a1a003426f80151b5615ac03380351a52071c6c08889001e1e3c6d387c7048618246da402b805a1f640148049000e32fc020850d00ba0034015805100d636ac680803300cd01ae3ad80010eba0c0c399873522561f6400684df0e621cdc01b82e70f161e5c0338d1105b244bc0d4918703b208f469c4067800201cc3e74051800e32fc02e800d0082137c0008df11b4600dc3bd91a10bf21a4c6a9824f052900b60148049000e32fc020850d00ba003426f801500021ccc39887350a7216c42aa81850056075c0168df11b4600dc8d087e90d620062016c02b005a36ac680856b006601c43e7877b061a0c2c34985f51b72369c3798db4805b00dc17387890f1620243cb803d05ee3442014c0490082137c0038001005214e42a485551b5a37cc0168d12805301240038cbf0082143402e800d09be005400087330e6a00a407a8b870a9e01440d48e371b5a37cc25d803705ce117c3c4878f101e1f1c8738e4d0afa172c06b864b1006075c1078d9480531ccc39a912b0092001c65f80410a1a017400684df0e6e00a48c381d912461d6c000875d06061cc439a87371b5a37cc6898d3d05b208f2014c02b000206a40148dad1be6344c8bf90f7225d00a6399875d0e6a11ac01481b700cd01260038cbf0082143402e800d0e661d7439a804919ca11ac2a78549005206dc0358067960e20ec0ea400d8e3a1c6c19286a700190126033800119ae01042868049002a01e407a8b8710fe172c06b81a905a2192c4018ccd0cc608440ff8cdc80f3019c3ec80410a1a33840038ccf0002335c02e84df198201ac0d4912f0f32204c26480738d26154c14a406b999e000466b8cc105b21d6c3ae83030e661cd489587310e6e461c0ec823d1989019e020850d19c211942b58007199e000466b85390aaa3304044803c808332fc003800100c60abc035804100e61554033407399be141c716406b997e001c0008733055e018c39a84b3016215e42e480f500cf1d6c000875d06061ccc398881d03b2018408a4065999e19e466f4061800205b46848d0105a6341a02fc32523250036143828d0012003202ec007004d014e07e886a8093338467587310e3e15dc2bd85ab19de187c06785f51851011626f80728087018c39a807b0c1d00fe2bc8063228a032201dc00101ca00ac6f888cb0bea087c6984031803e31aa016c289007900ae00080e501b63422013c001055d00961298a78802f02b466f8045199d001e0038cb505321c6c38e8057004e1ab4398801703b2327400586eb0e421d742be86ef1f7e00c200bccb5000e0a6438d871d00ae009c356873103b2327400586eb0afa1bbc193876f0e421d747df8321018200043ad8e4119e237f47128de5002e00942e585551a3e0bfc16a8a62804b00046fe80e500ae009c72080291c9615ac03087330eba1cd43ad87370b62197c46980431b3a06a4007401780c613c472d400b9b8a469a003c007001232d41df8017080e002c08f80070e661c843ae87310e6a1d6c01280fb016a2c4c0428363007e0fa2012c02b000e14642bc8cb5077e008c00b84070016047c00a87210eba1cc43ad8025005a3274018836307d203ac0c6803f007602e201fc71b0eda23a4112403b8e621ac463340318e622cec3588078805b101c38e871b0e421d74398875b0d5200b459e836307d20c8492c855702ed00b638d875d0dd21dbc134855701ea04fc0e74025805a0054399871d0e361cc439a810b0d520094516402d802a1c7438d87310e6a1cdc0d481271542026c3548acf004b1ba44cf80a880470a6465a4017996a0a640058007002a00ac65a80170046009444883bf006243fc01685da8063012470c402582d2000438e871b0eba1aa41df9259211600946f68e191c3e363c6b980e503564462012d25909be1ccc39887350e6e07ec2ed83272276056c09580f505a200fc0d7803a804705a400a87330e3a1c6c3ae87310e6a337c6668cdd19d60e540fd85df01f61aa492c83272116332409581ab0075005e0058007002e047c00a8dc31b82008c44885df1b91008e38e871b0049005e005811f000e0054015871d0e36008c6ac8025002e3562011c00b000e005401584df0002008c6f68cdd1c3222243c487a9218e00c444880498bbe387a018c11f0e3a1c6c34986a90ade375c70f81770642205407e80c51c45008e005811f002a1c7438d8023004b060c35440238016001c01580179122)))) (q (q (ReplayFast.packedGroup 6 0x5dc8c381a9003235946a68d5d0c9e390c612401980023d7c7878d6f1afa35dc4448011857e1e22006c4df004e009400380010eb61434389800d00220c9c00c8d5b1c6237bc71681e9002a17dc072862d0d4a07dc0848d74803316cc2de87330e621cd400c8e5b1cc600b46b3401980021d6c38983270e3e16b42de85c1002a241c31681d703ee188400c8dfb1aa637e46c485f70c9e309200cc5b30e3e18845f3803900021d6c389919d0f121ea400c8d611cae391c6bc856d219204dc1c482fd1b91006639a85bd0b661ccc398801900ee122c0ec8bfa80230034012850d000e16cc2de80270e661cc439a80110042356470c802d1c3d0086006800700021d6c01287130a1a008401380291ab637bc0728983077e0bf46e14029800e0094013850d001a004438d876f0b6616f439987310e6a00a472d8d670bee006403b848b17ed00a60038025004e143400680110b6616f400087330e621cd40148d531bf200b62fb801900ee122c0ec8bf48053009c01c8007004a143400881eb0e361dbc38f85b309be1bdc39987350e6e0394185919d066e01c43c882d10ada20340b380590afe36b430f867918b5004638d876f0e6a16f42d986f700021ccc3988dfb1cae38c47318e230616006419b80110579003600380010eb60094389850d0b82008401386f7005200346fd8e311cc6388c8ce87910fda0ce40b48d9a80530e54943913a801b001c37b8025004e00842e085bd00021d6c389800d005205a46c74029800e1bdc0128027004217042de80010eb61c4c0068029004200b40b48d9c805b009c003800109be008401681691b1100b601c81eb01ca0c2c8ce80710f2215b4406816702d215fc6ca40298a1a05a46c8400d8a1a137c00080e3001a37bc00a913b00ea386448c8790801b00040068df91cb600548ce913b0f22246470f400d80021cd439b864f00fa0c4460081b50f1e049c3e3800d02ca34c421d8d35002a44ea010c027004a001c37b80010eb600a46f48e0d0042362c01685c10b7a16cc704864f00621434700871300fa00543c8913b0fda0ce46ff40318e6e06d439a8c011c12383439987311c0617d400c8077043e46da016c0630042009c39987351c1213f42788e011c0601540bf4021800e00940138029005a3824010806309e200fc70140219c1207bc07e8e0d0e361d7439887350eb616f41198163018e05ac90985f51c0624cc7008e110042177c0048c22805b0004390875d0e621c7c22a903f01fa00b42d68053012a08848c78e0906661884018402d80021d749588a1f1c1100ae302821e805338346aa8027004a001c39887350e6e1c7c0148e0916f605f40bd84df0b66232c68588cd0f121ea47e28d7103ea460c0a9861e80531ccc39a85bd0b6e12cc0318e0109fe3842013c0250e621cd46778029198e33ac2fb821f198a00ac5bd80270cc500ae10f8cc5000e1cc42de8cd902de333432781d9186500a666c8cef004a1cc439a816902ca33ac6668663198a193c10f8c010bea177c5bd8ce10a1a337a012c007002f00047b0400d83be032a003c007001a005c65f86ff19710036000800d055e1ccc3988007004a018c0ec8c950e6e06d4126836f0fea210c9d2851c804f05bc66c4025801a000415784df0e661cd4012802719be001c67492cd08d233842758cf0804f001c0128ce909ee33c2012c007004a009c71580991ca5009e003802509be023c3998735001a000415c887c804b0cbc0068026801f1cd439984b30eb6003a011c7330e621cd45508c0e802f0004659400f94020b02006c00d000e000439987310e6e003c6fa8e53060200240118017004a094c1698c951bba0cc457583b916c100960008007001a003c729802305321d743ad802900560bea011c0071c0e003e0068023004a003c015802d195e000400487310e661cdc1808253192a1bfc659402d800237f46db82d31bc9003e012800d001e00ae1df8aea801f008c0008007001e3144006875d0eb60bec0148dfd1b6e379401584df015e1f9c732402b800200343ae875b00460bec0148dfd1bca003c12f8db680531ccc398800914b9009601180010569006e39987310e6e00945b0400f801e0a6466c400f801a33c400487310e66000466b800719d21bfc64a89b50e6e0c04076875d0eb60ad466780650e7a094c18182fb0a9e2bac6728393072e158c66e8cc70616079c0c3400d997e00046598693000e003400786fb0dfe395435180071c7213cc03185170002314400b803722fe46843c58e450f2e160c2a78d15007a14e46fb400f8d260034003800f09be056442087931111005e6d782991c0d003e399873500c6026427985051c7238ac43e86a30966280402b8e550a7234540078dae801b001c399873519d21bfc0068063013213ac66f8ce10966280443e86a30a72330402b8cf5199e003e186877e801b001c67486ff19d6005400387310e6a146c26887e915fa3d8c14780d6800f000439987310e6a001c65f8041001a003c66b8ceb00ca0abc00b887319ea1bec1328c94802f001c0008cbf001a003c66b8065055e1ccc3988009192a1bec02f8cf4801f32fc020800d0a32001c00b8001001e37e46d18def0cf201143c8880d055e00ac0008da30cf215e426f87330eba1cc439a875b0afe137400c8df3003616c42df84631a1200a417d80b28057) (q (ReplayFast.packedGroup 5 0x18c00b87330e623af42088e4109d2394a007c063002e003c70184ef1c21003e0318017001e380427d8e10802f002400387330e3a1c6c398800d002a396c20886a90542382200ac009004100460078063001200043ad87150e661cc439a8411244e39946fe8e531c66156437e810e8013003465a80070eba1d6c03181710012350c19584ef09f634e40078d36801332d400380170eb600043ae801506060bec077801900121cc439a801b0022287c3318961134e308a008c7350e621ccc60780011b62396c4fd86791ec20044716401b80c600ac65d4017854e001a00ac007196a05c400c80630012000439987310e6a008c00a8a591492122400b802b1cb638b408a80111ec1005e6948d431a6e010c0088668802b00640038cb502e21d740118775039e0f3c1df8009000200546948d311a4a006c169843b1a5e495469a40158032001c65a81710eba008c3ba81cf079e0efc02380ef0166018c00486d70e661cc439a8737002a006c00b80430056277460789fb00d2308200bc0011bf2005c16992551bc100560318db1002a36dc10f89dd0c0a27ea011c007196a05c400c806300121d74398873503aa00940308027004636046808db10362051410f40238eba001c65a8171003207540048023004a018c39887350e6e094c1df83cf152a271c53c81af24aa00ac00b4027800234a469882d919f1009603187310e6a1cdc524823d1a8618145264019996a05cc0034009801a002200bc0011c3e37e421d8d988013002400b80631cb6183410f4017996a001c3ae875b02e2002419540118e661cd45f9400d8102001e008871f0032001c31280a2800f009c0068007002e00942de89350b66170438d876d040614ca013c00d000e005c01285bd00021d6c0bc87128023001c0008f61001a07e40038017002202342e085bd11a245f2010c001151900660128017000e16f4006857b0e421d740978731061d005e00b80290032018c01384f10a06001c01085b71c71005e00c8027000e00fc00b4029943e0062013c063004e035466f4027804a006400387330e621cd425985b716f50066675800d0032009c8a78e2c804f02dc031402180c61ccc39a84b305e9006671d806309e6396a006c0070e661cc439a8025004e0034031801905ea12cc2db8b7b1c7613cc1314019801a018c01380c31266009200aca1f1b61003638d8731001a1dbc0ec8c6b000e009438f85b308da187a008c001151a001a006c00d004a001c2d685c109be009c000875b002a1c4c89d8907064e18b40fb80191ac2395c6cc8e3b002242fa00cc00d0a32001c01285b30e3e18843998735225616f426f80270e6e) (ReplayFast.packedGroup 3 0x47c1b88f690fee307442492bf130100060ec89ab000a04a41fb800f094600341af8015032a2f8c63f81c701420bc405e80011d52045c2128243002500560ca83f7009a074408980a105e2029c09140138b2e3942008c3cf009d00060008012801f00043b0400d80021862005c001211100260da8ca514c63c945b44007800a028a000c00d002e002400387330e621cd400780150002012c43e8ebd0542007c0058c9c8003003c00480070e661c7438d8731000200642084001801e001c0008063002e002438e871b1c66138c720801909b500060078009000e1c7438d80010022006615086a880030024000875b0e2a))) (q (ReplayFast.packedGroup 2 0x24c4c0862502261264105400383b200740da8a63001a07640008a250412007421c800318c626c4004400d83b2324412993570882318a005c1d9166d00160038c7e8003076459b80a303b20014094800b194a07646258005025231fc0ca83f7003a06d44d5800d001e128c5f1835f0b2e0054100800103a6) (q (ReplayFast.packedGroup 1 0x76400281d9003a06d40008003005e3072001c1d9000e31fc0ec8003003a06d40058001144a08244d58c630ba2485c08f813302823a6c0d9901f0302) (ReplayFast.packedGroup 0 0x30eb20002001c3d50003076465481d900022da40088b368003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35340 : (runProg 6 (evenMask 217) (s35340,get4 s35340 0) p35340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h107 h108 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s35340 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R Z7812 u108 108),(R u1 Z5 1)⟩,⟨Z758,(R Z5026 u107 107),Z758,Z758⟩,⟨(R u126 Z1545 126),(R (R Z5770 u53 53) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z6538 u28 28),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3881,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z938 u20 20),Z5358,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1718,(R (R (R Z5849 u53 53) u63 63) u117 117),Z1718,Z1718⟩,⟨(R (R Z2586 u54 54) u58 58),Z6753,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z386,(R (R Z4420 u29 29) u63 63),Z386,Z386⟩,⟨Z1127,(R (R (R Z5517 u29 29) u53 53) u117 117),Z1127,Z1127⟩,⟨Z1835,Z6046,Z1835,Z1835⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6955 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z599,Z4650,Z599,Z599⟩,⟨Z1337,Z5670,Z1337,Z1337⟩,⟨(R u71 Z2018 71),Z6294,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,(R (R Z7484 u108 108) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z796 76),(R Z5050 u63 63),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1591,Z5786,Z1591,Z1591⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R u61 Z6587 61) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,⟨(R u84 Z1004 84),(R Z5388 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1750,Z5866,Z1750,Z1750⟩,⟨Z2655,(R Z6804 u116 116),Z2655,Z2655⟩⟩,⟨⟨Z446,(R Z4480 u107 107),Z446,Z446⟩,⟨(R u71 Z1171 71),(R (R Z5564 u29 29) u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1893 u45 45),(R (R u61 Z6095 61) u116 116),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2953 121),(R Z7080 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z647,(R Z4706 u63 63),Z647,Z647⟩,⟨Z1385,(R (R Z5694 u53 53) u117 117),Z1385,Z1385⟩,⟨Z2050,Z6354,Z2050,Z2050⟩,⟨Z3386,(R Z7616 u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z5256,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5807 u53 53) u107 107) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2449 u107 107),(R Z6646 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4282 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1051,Z5410,Z1051,Z1051⟩,⟨Z1767,Z5954,Z1767,Z1767⟩,⟨Z2680,(R Z6839 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u76 Z481 76),(R Z4554 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1215 84),(R (R Z5594 u53 53) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R u61 Z6151 61),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3057 121),Z7195,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z683,(R (R Z4933 u53 53) u117 117),Z683,Z683⟩,⟨(R u76 Z1430 76),Z5714,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2075,Z6414,Z2075,Z2075⟩,⟨Z3469,(R Z7714 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3825,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,(R (R Z5307 u53 53) u117 117),Z899,Z899⟩,⟨(R u1 Z1663 1),(R (R (R Z5832 u45 45) u53 53) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R u61 Z6699 61) u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4356 u53 53) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,(R (R Z5460 u53 53) u117 117),Z1103,Z1103⟩,⟨Z1819,Z6002,Z1819,Z1819⟩,⟨Z2858,Z6868,Z2858,Z2858⟩⟩,⟨⟨(R Z545 u107 107),(R Z4594 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1274 121),Z5641,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z1976 u110 110),(R Z6218 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7297 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4999,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,(R (R Z5747 u53 53) u117 117),Z1484,Z1484⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z6478 u108 108),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3530,(R (R Z7761 u28 28) u116 116),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R Z7821 u116 116),(R u1 Z13 1)⟩,⟨Z774,Z5037,Z774,Z774⟩,⟨Z1558,Z5774,Z1558,Z1558⟩,⟨Z2247,(R (R Z6554 u28 28) u108 108),Z2247,Z2247⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3939 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),(R Z5362 u63 63),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1726,Z5854,Z1726,Z1726⟩,⟨(R Z2607 u116 116),Z6761,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4438 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5528 u29 29) u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1839,Z6058,Z1839,Z1839⟩,⟨Z2907,(R (R Z6997 u28 28) u108 108),Z2907,Z2907⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4660 u53 53) u117 117),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1341,(R (R (R Z5676 u53 53) u107 107) u117 117),Z1341,Z1341⟩,⟨(R u71 Z2023 71),Z6306,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3351,(R Z7548 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3679,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z800,Z5054,Z800,Z800⟩,⟨Z1597,(R (R Z5794 u45 45) u107 107),Z1597,Z1597⟩,⟨Z2401,Z6602,Z2401,Z2401⟩⟩,⟨⟨Z291,Z4206,Z291,Z291⟩,⟨(R u84 Z1013 84),Z5397,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1754,(R (R (R Z5871 u53 53) u63 63) u117 117),Z1754,Z1754⟩,⟨(R Z2661 u116 116),(R Z6814 u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z460,(R (R Z4497 u53 53) u117 117),Z460,Z460⟩,⟨Z1182,(R (R (R Z5573 u29 29) u53 53) u117 117),Z1182,Z1182⟩,⟨Z1899,Z6114,Z1899,Z1899⟩,⟨(R u121 Z2961 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z652,(R (R Z4715 u53 53) u117 117),Z652,Z652⟩,⟨Z1390,(R (R Z5698 u53 53) u117 117),Z1390,Z1390⟩,⟨Z2059,Z6370,Z2059,Z2059⟩,⟨Z3422,(R (R Z7648 u28 28) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),Z5275,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1638,(R (R (R Z5811 u53 53) u107 107) u117 117),Z1638,Z1638⟩,⟨(R Z2453 u107 107),(R (R u61 Z6659 61) u108 108),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4298 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1072 u117 117),(R (R (R Z5414 u53 53) u63 63) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨(R u126 Z2809 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z485,Z4562,Z485,Z485⟩,⟨(R u84 Z1221 84),Z5610,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1951,(R Z6162 u116 116),Z1951,Z1951⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z7250 u28 28),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z690,(R Z4951 u63 63),Z690,Z690⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5723 u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2079,(R Z6434 u108 108),Z2079,Z2079⟩,⟨Z3489,(R Z7736 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),(R Z5311 u63 63),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1689 65),(R (R Z5836 u45 45) u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6720,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4374 u29 29),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1107,(R Z5472 u63 63),Z1107,Z1107⟩,⟨Z1823,Z6010,Z1823,Z1823⟩,⟨Z2869,(R Z6876 u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4606 u53 53) u107 107) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1280 121),(R (R Z5648 u53 53) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1987 7),(R (R u61 Z6227 61) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3257,(R Z7373 u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z723 7),(R Z5012 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1496 u125 125),(R Z5752 u63 63),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6494 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3547,(R (R Z7766 u28 28) u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R (R Z7828 u108 108) u116 116),(R u1 Z18 1)⟩,⟨Z782,Z5042,Z782,Z782⟩,⟨Z1582,(R Z5778 u63 63),Z1582,Z1582⟩,⟨Z2254,(R (R Z6562 u28 28) u116 116),Z2254,Z2254⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4070,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5378 u53 53) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1735,(R (R Z5858 u53 53) u117 117),Z1735,Z1735⟩,⟨(R Z2612 u116 116),(R Z6775 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4455 u53 53) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5547 u29 29) u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1857,Z6074,Z1857,Z1857⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7043 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z631,(R (R Z4680 u53 53) u117 117),Z631,Z631⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z5683 u45 45) u53 53) u117 117),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2035,Z6318,Z2035,Z2035⟩,⟨Z3357,(R Z7590 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z804,(R (R Z5204 u53 53) u117 117),Z804,Z804⟩,⟨Z1602,(R Z5799 u107 107),Z1602,Z1602⟩,⟨Z2429,Z6618,Z2429,Z2429⟩⟩,⟨⟨Z295,(R (R Z4239 u53 53) u117 117),Z295,Z295⟩,⟨(R (R u84 Z1020 84) u116 116),Z5401,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1758,(R u61 Z5903 61),Z1758,Z1758⟩,⟨Z2667,(R Z6825 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u76 Z469 76),Z4502,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1197,(R (R (R Z5577 u29 29) u53 53) u117 117),Z1197,Z1197⟩,⟨(R Z1920 u117 117),Z6126,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7163 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z663,(R (R (R Z4719 u53 53) u63 63) u117 117),Z663,Z663⟩,⟨Z1421,(R (R Z5702 u53 53) u117 117),Z1421,Z1421⟩,⟨Z2067,(R Z6386 u108 108),Z2067,Z2067⟩,⟨Z3430,(R (R Z7683 u108 108) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z873,(R (R Z5294 u53 53) u117 117),Z873,Z873⟩,⟨Z1646,(R (R Z5816 u63 63) u107 107),Z1646,Z1646⟩,⟨Z2463,(R (R u61 Z6675 61) u108 108),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z330 71),(R Z4310 u63 63),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R Z5426 u29 29),Z1076,Z1076⟩,⟨Z1797,Z5978,Z1797,Z1797⟩,⟨(R u126 Z2816 126),Z6856,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z512,(R (R Z4574 u53 53) u117 117),Z512,Z512⟩,⟨(R u84 Z1226 84),(R Z5618 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1960,Z6186,Z1960,Z1960⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z7255 u28 28) u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4966 u29 29),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1438 84),Z5736,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2115 121),Z6450,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3503,(R (R Z7744 u28 28) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z908,(R Z5334 u29 29),Z908,Z908⟩,⟨(R u65 Z1698 65),Z5840,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z6729 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4398 u29 29),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1112,(R (R (R Z5484 u45 45) u53 53) u117 117),Z1112,Z1112⟩,⟨Z1827,(R Z6022 u116 116),Z1827,Z1827⟩,⟨(R Z2875 u117 117),(R Z6881 u116 116),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4616 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5656,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1995 7),(R Z6254 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7437,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5017 u53 53) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1530 126),(R (R (R Z5757 u53 53) u107 107) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2187 u110 110),Z6506,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3564,(R Z7780 u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R (R Z7838 u108 108) u116 116),(R u65 Z22 65)⟩,⟨(R u76 Z790 76),(R Z5046 u63 63),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1586,(R Z5782 u63 63),Z1586,Z1586⟩,⟨Z2334,Z6570,Z2334,Z2334⟩⟩,⟨⟨Z269,Z4102,Z269,Z269⟩,⟨(R u84 Z998 84),(R Z5383 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1743,(R Z5862 u63 63),Z1743,Z1743⟩,⟨Z2623,Z6786,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z430 65),(R Z4467 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R (R Z5557 u29 29) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6086 u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7075,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z638,(R Z4690 u63 63),Z638,Z638⟩,⟨Z1378,Z5690,Z1378,Z1378⟩,⟨Z2045,(R Z6334 u108 108),Z2045,Z2045⟩,⟨Z3375,(R (R Z7595 u28 28) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R (R Z5243 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,(R (R (R Z5803 u53 53) u107 107) u117 117),Z1606,Z1606⟩,⟨Z2437,Z6634,Z2437,Z2437⟩⟩,⟨⟨(R u7 Z317 7),Z4262,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1044 u29 29),Z5406,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1762,(R u61 Z5935 61),Z1762,Z1762⟩,⟨Z2672,Z6832,Z2672,Z2672⟩⟩,⟨⟨(R u76 Z477 76),Z4530,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1207 u20 20),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1924,Z6142,Z1924,Z1924⟩,⟨(R u121 Z3045 121),(R Z7178 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4726 u63 63),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),(R Z5707 u63 63),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2071,Z6398,Z2071,Z2071⟩,⟨Z3446,(R Z7694 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨(R u84 Z892 84),Z5301,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1656 u128 128),(R Z5825 u45 45),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R u61 Z6691 61) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z334,(R Z4334 u107 107),Z334,Z334⟩,⟨Z1088,Z5444,Z1088,Z1088⟩,⟨(R Z1815 u107 107),(R Z5990 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2832,Z6864,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z520 76),Z4582,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1265 121),(R (R Z5634 u53 53) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1971 u110 110),Z6198,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z7274 u108 108),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4987 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1475,Z5741,Z1475,Z1475⟩,⟨(R u121 Z2128 121),Z6462,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3519,(R (R Z7752 u28 28) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3864,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z917,Z5350,Z917,Z917⟩,⟨(R u65 Z1704 65),Z5844,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z6743,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4408 u29 29) u53 53) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1123,(R (R Z5499 u53 53) u117 117),Z1123,Z1123⟩,⟨Z1831,(R u61 Z6031 61),Z1831,Z1831⟩,⟨Z2884,(R Z6922 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R (R Z4635 u45 45) u53 53) u117 117),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1325,(R Z5663 u107 107),Z1325,Z1325⟩,⟨(R u71 Z2010 71),(R Z6278 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3321,(R Z7464 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),(R Z5022 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1539 126),(R (R (R Z5764 u45 45) u53 53) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2198,(R Z6518 u108 108),Z2198,Z2198⟩,⟨Z3570,(R Z7801 u116 116),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R (R Z7813 u108 108) u116 116),(R u1 Z6 1)⟩,⟨Z762,(R Z5027 u107 107),Z762,Z762⟩,⟨(R u126 Z1546 126),Z5771,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2243,(R Z6542 u28 28),Z2243,Z2243⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3899,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5359 u53 53) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1720,Z5850,Z1720,Z1720⟩,⟨Z2592,(R Z6754 u28 28),Z2592,Z2592⟩⟩,⟨⟨Z387,Z4422,Z387,Z387⟩,⟨Z1128,(R Z5518 u29 29),Z1128,Z1128⟩,⟨Z1836,(R u61 Z6047 61),Z1836,Z1836⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6978 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z620 u29 29),Z4654,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1338,(R Z5671 u63 63),Z1338,Z1338⟩,⟨(R u71 Z2019 71),Z6298,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3335,(R Z7508 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z797 76),(R (R Z5051 u53 53) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1592,(R Z5788 u63 63),Z1592,Z1592⟩,⟨(R (R Z2345 u110 110) u125 125),Z6590,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z288,(R Z4118 u63 63),Z288,Z288⟩,⟨(R u84 Z1007 84),(R (R Z5389 u63 63) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1751,(R Z5867 u63 63),Z1751,Z1751⟩,⟨Z2658,Z6807,Z2658,Z2658⟩⟩,⟨⟨Z450,(R Z4482 u45 45),Z450,Z450⟩,⟨(R u71 Z1172 71),(R (R (R Z5565 u29 29) u45 45) u63 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1896 u45 45) u53 53),Z6102,(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨(R u121 Z2955 121),Z7081,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z649,(R (R Z4710 u53 53) u117 117),Z649,Z649⟩,⟨Z1386,Z5695,Z1386,Z1386⟩,⟨Z2053,Z6358,Z2053,Z2053⟩,⟨Z3388,(R Z7627 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R (R Z5264 u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5808 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u107 107),Z6650,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R u71 Z322 71),Z4290,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,(R Z5411 u63 63),Z1054,Z1054⟩,⟨Z1770,(R u61 Z5955 61),Z1770,Z1770⟩,⟨Z2683,(R Z6841 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u76 Z482 76),(R Z4556 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1217,Z5595,Z1217,Z1217⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6154 u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),Z7220,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z684,Z4935,Z684,Z684⟩,⟨(R u84 Z1431 84),Z5715,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2076,Z6418,Z2076,Z2076⟩,⟨Z3470,(R Z7716 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z5308 u53 53) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1666 1),(R (R (R Z5833 u45 45) u53 53) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6702 u116 116),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4362,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1104,(R Z5463 u63 63),Z1104,Z1104⟩,⟨Z1820,(R u61 Z6003 61),Z1820,Z1820⟩,⟨Z2859,(R Z6870 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z573 76),(R Z4596 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1276 121),(R Z5642 u63 63),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1981 7),(R (R u61 Z6219 61) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3254,Z7299,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z719 7),Z5000,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R (R Z5748 u53 53) u117 117),Z1485,Z1485⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6482,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3531,(R Z7762 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3627,(R Z7823 u108 108),(R u1 Z15 1)⟩,⟨Z778,(R (R Z5038 u53 53) u117 117),Z778,Z778⟩,⟨Z1559,(R (R Z5775 u53 53) u117 117),Z1559,Z1559⟩,⟨Z2248,(R (R u61 (R Z6555 u28 28) 61) u108 108),Z2248,Z2248⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3959 u53 53) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5369 u53 53) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1729,Z5855,Z1729,Z1729⟩,⟨(R Z2608 u116 116),(R Z6762 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4450,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1137 7),(R Z5529 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1843,(R Z6062 u28 28),Z1843,Z1843⟩,⟨Z2908,(R Z7018 u108 108),Z2908,Z2908⟩⟩,⟨⟨Z626,Z4666,Z626,Z626⟩,⟨Z1358,(R Z5677 u107 107),Z1358,Z1358⟩,⟨Z2024,(R Z6310 u28 28),Z2024,Z2024⟩,⟨Z3352,(R Z7550 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z801 76),(R Z5055 u63 63),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1598,(R Z5796 u107 107),Z1598,Z1598⟩,⟨Z2406,Z6610,Z2406,Z2406⟩⟩,⟨⟨Z292,(R Z4218 u107 107),Z292,Z292⟩,⟨(R u84 Z1017 84),Z5398,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1755,(R u61 Z5883 61),Z1755,Z1755⟩,⟨(R Z2662 u116 116),(R Z6816 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4498 u53 53) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1184,(R Z5574 u29 29),Z1184,Z1184⟩,⟨Z1902,(R u61 Z6115 61),Z1902,Z1902⟩,⟨(R u121 Z2962 121),(R Z7141 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z653,(R (R Z4716 u53 53) u117 117),Z653,Z653⟩,⟨Z1391,Z5699,Z1391,Z1391⟩,⟨Z2061,Z6374,Z2061,Z2061⟩,⟨Z3425,(R Z7663 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z859,(R (R (R Z5281 u53 53) u107 107) u117 117),Z859,Z859⟩,⟨Z1640,(R (R (R Z5812 u53 53) u107 107) u117 117),Z1640,Z1640⟩,⟨Z2454,(R Z6666 u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4299 u53 53) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1073 u117 117),Z5415,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1791,(R u61 Z5967 61),Z1791,Z1791⟩,⟨(R u126 Z2812 126),Z6849,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z486,Z4564,Z486,Z486⟩,⟨Z1223,(R (R Z5613 u53 53) u117 117),Z1223,Z1223⟩,⟨Z1954,Z6166,Z1954,Z1954⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z7252 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z692,Z4954,Z692,Z692⟩,⟨(R u84 Z1435 84),(R (R (R Z5728 u45 45) u53 53) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2080,Z6438,Z2080,Z2080⟩,⟨Z3498,(R (R Z7737 u28 28) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R u84 Z905 84),Z5315,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1692 65),(R (R Z5837 u45 45) u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z6723,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4382 u29 29),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1108,(R Z5474 u107 107),Z1108,Z1108⟩,⟨Z1824,(R Z6014 u108 108),Z1824,Z1824⟩,⟨(R Z2872 u117 117),(R Z6878 u108 108),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4608 u53 53) u107 107) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1282,(R (R (R Z5649 u53 53) u63 63) u117 117),Z1282,Z1282⟩,⟨(R u7 Z1990 7),(R u61 Z6231 61),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7381 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z5014,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1497 u125 125),(R Z5754 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2171,(R u61 (R Z6495 u28 28) 61),Z2171,Z2171⟩,⟨Z3548,(R (R Z7768 u28 28) u116 116),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R Z7829 u108 108),(R u65 Z19 65)⟩,⟨(R Z783 u12 12),(R (R Z5043 u53 53) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1583,(R (R Z5779 u53 53) u117 117),Z1583,Z1583⟩,⟨Z2256,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z2256,Z2256⟩⟩,⟨⟨Z247,Z4082,Z247,Z247⟩,⟨Z958,Z5379,Z958,Z958⟩,⟨Z1739,(R (R (R Z5859 u53 53) u63 63) u117 117),Z1739,Z1739⟩,⟨Z2613,(R Z6777 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4456 u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R Z5549 u29 29),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6078,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7058 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z632,Z4682,Z632,Z632⟩,⟨Z1372,(R Z5684 u45 45),Z1372,Z1372⟩,⟨Z2041,Z6322,Z2041,Z2041⟩,⟨Z3359,(R Z7592 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z808,Z5206,Z808,Z808⟩,⟨Z1603,(R Z5800 u107 107),Z1603,Z1603⟩,⟨Z2430,(R Z6622 u116 116),Z2430,Z2430⟩⟩,⟨⟨Z296,Z4246,Z296,Z296⟩,⟨(R (R u84 Z1021 84) u116 116),Z5403,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1759,(R u61 Z5911 61),Z1759,Z1759⟩,⟨Z2668,(R Z6827 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z470 76),Z4506,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1198,(R Z5578 u29 29),Z1198,Z1198⟩,⟨(R Z1921 u117 117),(R Z6130 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7164,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4720 u53 53) u63 63) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),(R (R Z5703 u53 53) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2068,(R (R u61 Z6387 61) u108 108),Z2068,Z2068⟩,⟨Z3441,(R Z7689 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,Z5296,Z882,Z882⟩,⟨Z1649,(R (R (R Z5819 u45 45) u53 53) u117 117),Z1649,Z1649⟩,⟨Z2472,(R Z6682 u116 116),Z2472,Z2472⟩⟩,⟨⟨(R u71 Z331 71),(R Z4314 u29 29),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,(R (R (R Z5427 u29 29) u53 53) u117 117),Z1077,Z1077⟩,⟨Z1803,Z5982,Z1803,Z1803⟩,⟨(R u126 Z2818 126),Z6858,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4575 u53 53) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1227 84),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1962,Z6190,Z1962,Z1962⟩,⟨(R (R Z3119 u116 116) u128 128),Z7258,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z703 u110 110),(R Z4974 u29 29),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u76 Z1439 76),Z5738,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2117 121),(R Z6454 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3505,(R Z7749 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3861,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z909,(R (R (R Z5336 u29 29) u53 53) u117 117),Z909,Z909⟩,⟨(R u65 Z1700 65),Z5841,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6731,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4402 u29 29),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,(R (R Z5490 u53 53) u117 117),Z1114,Z1114⟩,⟨Z1828,(R (R u61 Z6023 61) u116 116),Z1828,Z1828⟩,⟨Z2876,(R Z6883 u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4618 u63 63) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5659 u53 53) u117 117),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u7 Z1996 7),Z6258,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R Z7446 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z740 71),Z5018,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1533 126),(R Z5758 u107 107),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6510,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3566,(R (R Z7792 u108 108) u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R (R Z7844 u108 108) u116 116),(R u65 Z23 65)⟩,⟨(R u76 Z791 76),(R (R Z5047 u53 53) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1588,(R (R Z5783 u53 53) u117 117),Z1588,Z1588⟩,⟨Z2336,Z6574,Z2336,Z2336⟩⟩,⟨⟨Z270,(R (R Z4106 u53 53) u117 117),Z270,Z270⟩,⟨(R u84 Z999 84),(R Z5384 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1744,(R (R Z5863 u53 53) u117 117),Z1744,Z1744⟩,⟨Z2632,(R Z6789 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z431 65),Z4470,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R (R Z5559 u29 29) u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R u61 Z6087 61) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2949 121),Z7077,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z641,(R Z4691 u63 63),Z641,Z641⟩,⟨Z1379,Z5691,Z1379,Z1379⟩,⟨Z2047,Z6338,Z2047,Z2047⟩,⟨Z3382,(R Z7596 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z5248,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,(R Z5804 u107 107),Z1614,Z1614⟩,⟨Z2441,(R Z6638 u108 108),Z2441,Z2441⟩⟩,⟨⟨(R u71 Z318 71),Z4266,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1046 u53 53),(R Z5407 u63 63),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1763,(R (R u61 Z5939 61) u108 108),Z1763,Z1763⟩,⟨Z2674,Z6833,Z2674,Z2674⟩⟩,⟨⟨(R u76 Z478 76),Z4534,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1209 84),(R Z5584 u29 29),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1928,(R u61 Z6143 61),Z1928,Z1928⟩,⟨(R u121 Z3046 121),Z7179,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z679,(R Z4730 u63 63),Z679,Z679⟩,⟨(R u76 Z1426 76),(R Z5708 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2072,Z6402,Z2072,Z2072⟩,⟨Z3452,Z7698,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3799,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),(R (R Z5303 u53 53) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1657 u128 128),(R (R Z5827 u45 45) u63 63),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2479 u64 64),(R (R Z6694 u108 108) u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4353 u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5445 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1816 u107 107),(R u61 (R Z5991 u28 28) 61),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2848 u53 53),(R Z6865 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4586 u63 63),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1268 121),Z5638,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1972 u110 110),Z6202,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3204 126),(R Z7276 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4989,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1476,(R (R Z5743 u53 53) u117 117),Z1476,Z1476⟩,⟨(R Z2131 u107 107),Z6466,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3521,(R Z7753 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3866,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z928,Z5353,Z928,Z928⟩,⟨Z1706,(R Z5846 u63 63),Z1706,Z1706⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z6744 u108 108),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4412 u29 29),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1124,(R (R Z5503 u53 53) u117 117),Z1124,Z1124⟩,⟨Z1832,Z6034,Z1832,Z1832⟩,⟨Z2885,Z6924,Z2885,Z2885⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R (R Z4636 u45 45) u53 53) u117 117),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1326,Z5665,Z1326,Z1326⟩,⟨(R u71 Z2012 71),(R (R u61 Z6279 61) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3323,Z7465,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z748 71),(R Z5023 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1541 126),(R Z5766 u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2207,Z6522,Z2207,Z2207⟩,⟨Z3572,(R Z7808 u108 108),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3618,(R Z7814 u108 108),(R u1 Z7 1)⟩,⟨Z768,(R (R Z5028 u63 63) u107 107),Z768,Z768⟩,⟨Z1547,Z5772,Z1547,Z1547⟩,⟨Z2244,(R u61 (R Z6543 u28 28) 61),Z2244,Z2244⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3911,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),Z5360,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1723,(R Z5852 u63 63),Z1723,Z1723⟩,⟨Z2596,Z6757,Z2596,Z2596⟩⟩,⟨⟨(R u1 Z389 1),Z4430,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,(R (R Z5523 u29 29) u107 107),Z1129,Z1129⟩,⟨Z1837,Z6050,Z1837,Z1837⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6988 u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4658 u53 53) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1339,(R Z5674 u107 107),Z1339,Z1339⟩,⟨(R u71 Z2021 71),(R u61 Z6299 61),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3337,(R Z7518 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z798,(R (R Z5052 u53 53) u117 117),Z798,Z798⟩,⟨Z1594,(R (R Z5789 u45 45) u107 107),Z1594,Z1594⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6594 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z289,(R Z4120 u63 63),Z289,Z289⟩,⟨(R u84 Z1008 84),(R (R (R Z5393 u45 45) u53 53) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1752,(R (R Z5869 u53 53) u117 117),Z1752,Z1752⟩,⟨Z2659,(R Z6808 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z457,Z4490,Z457,Z457⟩,⟨(R u71 Z1174 71),(R (R (R Z5568 u29 29) u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1897 u45 45) u53 53),Z6110,(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u121 Z2956 121),(R Z7103 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z650,(R (R Z4711 u53 53) u117 117),Z650,Z650⟩,⟨Z1388,Z5696,Z1388,Z1388⟩,⟨Z2057,(R Z6362 u28 28),Z2057,Z2057⟩,⟨Z3412,(R (R Z7628 u108 108) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z5270,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1633,(R Z5809 u107 107),Z1633,Z1633⟩,⟨Z2451,Z6654,Z2451,Z2451⟩⟩,⟨⟨(R u71 Z324 71),Z4294,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1060,(R (R Z5412 u53 53) u117 117),Z1060,Z1060⟩,⟨Z1773,Z5958,Z1773,Z1773⟩,⟨(R Z2690 u20 20),(R Z6843 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z483,(R Z4558 u45 45),Z483,Z483⟩,⟨(R u84 Z1219 84),(R (R Z5604 u53 53) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6158,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z3069 u107 107),(R Z7223 u108 108),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z686,(R (R Z4948 u53 53) u117 117),Z686,Z686⟩,⟨(R u76 Z1432 76),(R Z5718 u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2077,Z6422,Z2077,Z2077⟩,⟨Z3471,(R (R Z7728 u108 108) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R (R (R Z5309 u53 53) u63 63) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6710 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4366 u63 63),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,(R (R Z5469 u53 53) u117 117),Z1105,Z1105⟩,⟨Z1821,Z6006,Z1821,Z1821⟩,⟨Z2860,(R Z6872 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u76 Z575 76),(R Z4598 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1277 121),Z5644,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1984 7),Z6222,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3255,(R (R Z7358 u28 28) u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z720 7),(R Z5001 u63 63),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,(R (R (R Z5749 u53 53) u63 63) u117 117),Z1487,Z1487⟩,⟨(R (R Z2160 u41 41) u58 58),(R Z6486 u116 116),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3545,(R (R Z7763 u28 28) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R Z7825 u116 116),(R u1 Z16 1)⟩,⟨(R Z779 u12 12),Z5040,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1580,Z5776,Z1580,Z1580⟩,⟨Z2250,(R Z6558 u28 28),Z2250,Z2250⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4058,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z948 84),Z5375,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1732,(R Z5856 u63 63),Z1732,Z1732⟩,⟨(R Z2610 u116 116),Z6768,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4453 u53 53) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5538 u29 29) u53 53) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1845,Z6066,Z1845,Z1845⟩,⟨Z2914,(R Z7020 u116 116),Z2914,Z2914⟩⟩,⟨⟨Z628,Z4674,Z628,Z628⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5678 u107 107),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2030,(R u61 (R Z6311 u28 28) 61),Z2030,Z2030⟩,⟨Z3353,(R (R Z7562 u108 108) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z802 76),(R Z5056 u63 63),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1600,(R Z5797 u107 107),Z1600,Z1600⟩,⟨Z2408,(R Z6614 u108 108),Z2408,Z2408⟩⟩,⟨⟨Z293,Z4230,Z293,Z293⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5399 u53 53) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1756,(R u61 Z5895 61),Z1756,Z1756⟩,⟨(R Z2663 u116 116),Z6818,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4499 u53 53) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1191,(R Z5575 u29 29),Z1191,Z1191⟩,⟨Z1908,Z6118,Z1908,Z1908⟩,⟨(R u121 Z2963 121),(R Z7154 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z654,(R (R (R Z4717 u53 53) u63 63) u117 117),Z654,Z654⟩,⟨Z1392,Z5700,Z1392,Z1392⟩,⟨Z2062,Z6378,Z2062,Z2062⟩,⟨Z3427,(R Z7669 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,(R Z5283 u107 107),Z864,Z864⟩,⟨Z1643,(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),Z1643,Z1643⟩,⟨Z2459,Z6670,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4300 u53 53) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1074 u117 117),(R Z5416 u63 63),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1792,Z5970,Z1792,Z1792⟩,⟨(R u126 Z2813 126),(R Z6852 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z491,Z4566,Z491,Z491⟩,⟨Z1224,Z5615,Z1224,Z1224⟩,⟨Z1956,Z6174,Z1956,Z1956⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z7253 u28 28) u108 108),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4962 u53 53) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u76 Z1436 76),(R Z5729 u45 45),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2081,(R Z6442 u116 116),Z2081,Z2081⟩,⟨Z3500,(R Z7738 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3858,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z906 84),(R (R Z5323 u53 53) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1694 65),Z5838,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6724,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4386 u29 29) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1109,(R (R (R Z5477 u53 53) u107 107) u117 117),Z1109,Z1109⟩,⟨Z1825,(R (R u61 Z6015 61) u108 108),Z1825,Z1825⟩,⟨(R Z2873 u117 117),(R (R Z6879 u108 108) u116 116),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4610 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1288,(R Z5654 u107 107),Z1288,Z1288⟩,⟨(R u7 Z1992 7),Z6234,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7393 u108 108) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z5015,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1498 u125 125),(R Z5755 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6498,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3550,(R Z7772 u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7830 u116 116),(R u65 Z20 65)⟩,⟨(R u76 Z785 76),Z5044,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1584,Z5780,Z1584,Z1584⟩,⟨Z2259,(R Z6566 u28 28),Z2259,Z2259⟩⟩,⟨⟨Z267,(R Z4086 u107 107),Z267,Z267⟩,⟨Z969,Z5380,Z969,Z969⟩,⟨Z1740,Z5860,Z1740,Z1740⟩,⟨Z2619,Z6782,Z2619,Z2619⟩⟩,⟨⟨(R u65 Z427 65),Z4462,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5555 u29 29) u53 53) u107 107) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1866 u108 108),Z6082,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2928 u128 128),Z7071,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z635,Z4686,Z635,Z635⟩,⟨Z1373,(R Z5685 u45 45),Z1373,Z1373⟩,⟨Z2042,Z6326,Z2042,Z2042⟩,⟨Z3372,(R (R Z7593 u28 28) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R (R Z5218 u53 53) u117 117),Z811,Z811⟩,⟨Z1604,(R (R Z5801 u63 63) u107 107),Z1604,Z1604⟩,⟨Z2431,Z6626,Z2431,Z2431⟩⟩,⟨⟨Z297,Z4254,Z297,Z297⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5404 u53 53) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1760,(R u61 (R Z5915 u28 28) 61),Z1760,Z1760⟩,⟨Z2669,(R Z6829 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z473,(R Z4510 u63 63),Z473,Z473⟩,⟨(R Z1203 u20 20),(R (R (R Z5581 u29 29) u53 53) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1922 u117 117),Z6134,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7167 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4721,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u76 Z1423 76),(R (R (R Z5704 u53 53) u63 63) u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2069,Z6390,Z2069,Z2069⟩,⟨Z3443,(R Z7690 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z887 u20 20),Z5298,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1654 u128 128),(R Z5823 u45 45),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6686,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4322,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,(R (R Z5439 u53 53) u117 117),Z1079,Z1079⟩,⟨(R Z1813 u107 107),(R u61 Z5983 61),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2821 u117 117),(R Z6859 u108 108),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4576 u53 53) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1228,(R (R (R Z5628 u45 45) u53 53) u117 117),Z1228,Z1228⟩,⟨Z1963,(R Z6194 u28 28),Z1963,Z1963⟩,⟨(R (R Z3120 u108 108) u128 128),Z7262,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z4975 u29 29) u53 53) u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5739 u53 53) u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2119 121),(R u61 (R Z6455 u28 28) 61),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3506,(R (R Z7750 u28 28) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3862,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z910,(R (R Z5348 u53 53) u117 117),Z910,Z910⟩,⟨(R u65 Z1701 65),(R Z5842 u63 63),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u117 117),Z6733,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4406 u29 29) u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1116,(R (R Z5495 u53 53) u117 117),Z1116,Z1116⟩,⟨Z1829,Z6026,Z1829,Z1829⟩,⟨(R Z2877 u117 117),(R Z6891 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4624 u45 45),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5660,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1997 7),Z6262,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,(R (R Z7449 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z742 71),Z5019,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1535 126),(R Z5759 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2194,Z6514,Z2194,Z2194⟩,⟨Z3568,Z7798,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,(R (R Z7849 u108 108) u116 116),(R u65 Z24 65)⟩,⟨Z794,Z5048,Z794,Z794⟩,⟨Z1589,(R (R Z5784 u53 53) u117 117),Z1589,Z1589⟩,⟨Z2339,Z6582,Z2339,Z2339⟩⟩,⟨⟨Z272,(R (R Z4107 u53 53) u117 117),Z272,Z272⟩,⟨(R u84 Z1001 84),(R (R (R Z5386 u53 53) u107 107) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1746,(R (R Z5864 u53 53) u117 117),Z1746,Z1746⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z6791 u116 116),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨Z436,Z4474,Z436,Z436⟩,⟨(R u71 Z1167 71),(R (R Z5560 u29 29) u45 45),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6090,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2951 121),(R Z7078 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z644,Z4698,Z644,Z644⟩,⟨Z1381,(R Z5692 u63 63),Z1381,Z1381⟩,⟨Z2048,(R Z6342 u116 116),Z2048,Z2048⟩,⟨Z3384,(R Z7608 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R Z5249 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5805 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2443,(R (R u61 Z6639 61) u108 108),Z2443,Z2443⟩⟩,⟨⟨(R u71 Z319 71),Z4274,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1048 u29 29) u53 53),(R (R Z5408 u53 53) u117 117),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z1764,(R u61 Z5943 61),Z1764,Z1764⟩,⟨Z2677,(R Z6835 u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4540 u53 53) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1212,(R (R Z5586 u29 29) u63 63),Z1212,Z1212⟩,⟨Z1931,Z6146,Z1931,Z1931⟩,⟨(R u121 Z3048 121),Z7185,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z680,(R Z4732 u63 63),Z680,Z680⟩,⟨Z1427,Z5710,Z1427,Z1427⟩,⟨Z2073,Z6406,Z2073,Z2073⟩,⟨Z3454,(R Z7708 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3800,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z5305,Z895,Z895⟩,⟨(R Z1658 u128 128),(R (R (R Z5828 u45 45) u53 53) u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R u61 Z6695 61) u108 108) u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4354 u53 53) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5447,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1817 u107 107),Z5994,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2856,Z6866,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z525 76),(R Z4588 u63 63),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1270 121),(R (R Z5639 u53 53) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1974 u110 110),Z6206,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3206 126),Z7277,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4993 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1479,Z5744,Z1479,Z1479⟩,⟨Z2136,Z6474,Z2136,Z2136⟩,⟨Z3524,(R (R Z7755 u28 28) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3868,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z932,(R Z5354 u107 107),Z932,Z932⟩,⟨Z1712,(R (R Z5847 u53 53) u117 117),Z1712,Z1712⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z6745,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4414 u29 29),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1125,(R (R Z5504 u53 53) u117 117),Z1125,Z1125⟩,⟨Z1833,Z6038,Z1833,Z1833⟩,⟨Z2888,(R Z6936 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4642 u45 45),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1328,(R (R Z5668 u53 53) u117 117),Z1328,Z1328⟩,⟨(R u71 Z2013 71),Z6282,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3325,(R Z7470 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z749 71),(R Z5024 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1542 126),Z5768,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z6526 u116 116),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3579,Z7809,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7819 u108 108),(R u1 Z12 1)⟩,⟨Z773,(R (R (R Z5032 u45 45) u53 53) u117 117),Z773,Z773⟩,⟨Z1553,(R Z5773 u63 63),Z1553,Z1553⟩,⟨Z2245,(R Z6550 u28 28),Z2245,Z2245⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3919 u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z944 84),Z5361,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1724,(R (R Z5853 u53 53) u117 117),Z1724,Z1724⟩,⟨Z2605,(R Z6760 u108 108),Z2605,Z2605⟩⟩,⟨⟨(R u1 Z392 1),(R Z4434 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),(R Z5527 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1838,Z6054,Z1838,Z1838⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6992 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z624 u29 29) u45 45),(R (R Z4659 u53 53) u117 117),(R (R Z624 u29 29) u45 45),(R (R Z624 u29 29) u45 45)⟩,⟨Z1340,(R Z5675 u107 107),Z1340,Z1340⟩,⟨(R u71 Z2022 71),Z6302,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3339,(R (R Z7527 u28 28) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z799,(R (R (R Z5053 u53 53) u63 63) u117 117),Z799,Z799⟩,⟨Z1595,(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),Z1595,Z1595⟩,⟨(R Z2347 u125 125),(R u61 Z6599 61),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z290,Z4194,Z290,Z290⟩,⟨(R u84 Z1010 84),(R (R Z5396 u45 45) u63 63),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1753,(R (R (R Z5870 u53 53) u63 63) u117 117),Z1753,Z1753⟩,⟨(R Z2660 u116 116),Z6811,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z459,Z4494,Z459,Z459⟩,⟨(R u71 Z1175 71),(R Z5572 u29 29),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1898,(R u61 Z6111 61),Z1898,Z1898⟩,⟨(R u121 Z2957 121),(R Z7124 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z651,(R (R Z4714 u53 53) u117 117),Z651,Z651⟩,⟨Z1389,(R Z5697 u63 63),Z1389,Z1389⟩,⟨Z2058,Z6366,Z2058,Z2058⟩,⟨Z3413,(R Z7639 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R (R Z5273 u53 53) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1634,(R (R Z5810 u63 63) u107 107),Z1634,Z1634⟩,⟨(R Z2452 u107 107),(R Z6658 u108 108),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4297 u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1070,(R (R Z5413 u53 53) u117 117),Z1070,Z1070⟩,⟨Z1787,Z5962,Z1787,Z1787⟩,⟨(R Z2691 u20 20),(R (R Z6844 u28 28) u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z484,(R Z4560 u45 45),Z484,Z484⟩,⟨(R u84 Z1220 84),(R Z5608 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R u61 Z6159 61),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3071,(R Z7248 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z689,Z4950,Z689,Z689⟩,⟨Z1433,(R (R (R Z5721 u53 53) u107 107) u117 117),Z1433,Z1433⟩,⟨Z2078,Z6430,Z2078,Z2078⟩,⟨Z3472,(R Z7734 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),Z5310,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1680 u41 41) u49 49),(R Z5835 u45 45),(R (R Z1680 u41 41) u49 49),(R (R Z1680 u41 41) u49 49)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6716,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4370 u29 29),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1106,Z5471,Z1106,Z1106⟩,⟨Z1822,(R u61 Z6007 61),Z1822,Z1822⟩,⟨Z2868,(R Z6874 u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z577 76),(R Z4602 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1279 121),(R (R Z5647 u53 53) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1986 7),(R Z6226 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3256,Z7367,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5008 u53 53) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1495 u125 125),Z5750,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6490,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3546,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R Z7827 u108 108),(R u1 Z17 1)⟩,⟨(R Z780 u12 12),(R Z5041 u63 63),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1581,Z5777,Z1581,Z1581⟩,⟨Z2253,(R u61 (R Z6559 u28 28) 61),Z2253,Z2253⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4062,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z950 84),Z5377,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1734,(R (R Z5857 u53 53) u117 117),Z1734,Z1734⟩,⟨Z2611,Z6772,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4454 u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),(R Z5546 u29 29),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1851,Z6070,Z1851,Z1851⟩,⟨Z2920,(R (R Z7032 u108 108) u116 116),Z2920,Z2920⟩⟩,⟨⟨Z629,(R (R Z4678 u53 53) u117 117),Z629,Z629⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5679 u63 63) u107 107),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2033,Z6314,Z2033,Z2033⟩,⟨Z3355,(R Z7588 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z803 76),Z5196,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1601,(R (R (R Z5798 u53 53) u107 107) u117 117),Z1601,Z1601⟩,⟨(R Z2426 u63 63),(R (R u61 Z6615 61) u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z294,Z4234,Z294,Z294⟩,⟨(R (R u84 Z1019 84) u116 116),Z5400,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1757,(R u61 Z5899 61),Z1757,Z1757⟩,⟨(R Z2664 u116 116),Z6822,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4500 u53 53) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1196,(R (R Z5576 u29 29) u63 63),Z1196,Z1196⟩,⟨Z1919,Z6122,Z1919,Z1919⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7156 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z657,(R (R (R Z4718 u53 53) u63 63) u117 117),Z657,Z657⟩,⟨Z1393,(R Z5701 u63 63),Z1393,Z1393⟩,⟨Z2064,Z6382,Z2064,Z2064⟩,⟨Z3428,(R Z7671 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z869,(R (R (R Z5288 u45 45) u53 53) u117 117),Z869,Z869⟩,⟨Z1644,(R Z5814 u107 107),Z1644,Z1644⟩,⟨Z2461,(R Z6674 u108 108),Z2461,Z2461⟩⟩,⟨⟨(R u71 Z329 71),Z4306,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1075 u117 117),(R Z5417 u63 63),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1794,Z5974,Z1794,Z1794⟩,⟨(R u126 Z2815 126),(R Z6854 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z493,Z4570,Z493,Z493⟩,⟨(R u84 Z1225 84),(R Z5616 u63 63),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1957,(R u61 Z6183 61),Z1957,Z1957⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7254 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z701 u110 110),Z4964,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5734 u53 53) u117 117),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2082,Z6446,Z2082,Z2082⟩,⟨Z3501,(R (R Z7739 u28 28) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3859,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z907,Z5325,Z907,Z907⟩,⟨(R u65 Z1695 65),(R (R Z5839 u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z6727 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4392 u29 29) u45 45),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1110,(R (R Z5480 u63 63) u107 107),Z1110,Z1110⟩,⟨Z1826,Z6018,Z1826,Z1826⟩,⟨(R Z2874 u117 117),(R Z6880 u108 108),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4614 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5655 u45 45),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u7 Z1993 7),Z6250,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7413 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z5016,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1499 u125 125),(R Z5756 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6502,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3563,(R Z7778 u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7832 u116 116),(R u65 Z21 65)⟩,⟨Z788,Z5045,Z788,Z788⟩,⟨Z1585,Z5781,Z1585,Z1585⟩,⟨(R Z2268 u12 12),(R u61 (R Z6567 u28 28) 61),(R Z2268 u12 12),(R Z2268 u12 12)⟩⟩,⟨⟨Z268,Z4098,Z268,Z268⟩,⟨(R u84 Z997 84),(R Z5381 u63 63),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1741,(R Z5861 u63 63),Z1741,Z1741⟩,⟨Z2620,(R Z6783 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u65 Z428 65),(R Z4466 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R (R Z5556 u29 29) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1867 u116 116),(R u61 Z6083 61),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7072 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z637,(R Z4689 u63 63),Z637,Z637⟩,⟨Z1375,(R (R Z5689 u53 53) u117 117),Z1375,Z1375⟩,⟨Z2044,Z6330,Z2044,Z2044⟩,⟨Z3373,(R Z7594 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5231 u29 29) u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1605,(R Z5802 u107 107),Z1605,Z1605⟩,⟨Z2435,Z6630,Z2435,Z2435⟩⟩,⟨⟨Z298,(R Z4258 u29 29),Z298,Z298⟩,⟨Z1023,Z5405,Z1023,Z1023⟩,⟨Z1761,(R u61 Z5919 61),Z1761,Z1761⟩,⟨Z2671,Z6830,Z2671,Z2671⟩⟩,⟨⟨Z476,Z4514,Z476,Z476⟩,⟨(R Z1205 u20 20),(R (R (R Z5582 u29 29) u53 53) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z1923 u117 117),Z6138,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7168 u108 108) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4722,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1424,Z5705,Z1424,Z1424⟩,⟨Z2070,(R Z6394 u116 116),Z2070,Z2070⟩,⟨Z3445,(R (R Z7693 u28 28) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),(R (R Z5299 u53 53) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1655 u128 128),(R (R (R Z5824 u45 45) u53 53) u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6690 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4330,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1082,Z5441,Z1082,Z1082⟩,⟨Z1814,Z5986,Z1814,Z1814⟩,⟨Z2825,(R Z6861 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R Z518 u12 12),Z4578,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1232,(R (R Z5631 u45 45) u63 63),Z1232,Z1232⟩,⟨Z1966,(R u61 (R Z6195 u28 28) 61),Z1966,Z1966⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7268 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z705,(R Z4976 u29 29),Z705,Z705⟩,⟨Z1474,Z5740,Z1474,Z1474⟩,⟨(R u121 Z2126 121),Z6458,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3517,(R Z7751 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3863,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z915,Z5349,Z915,Z915⟩,⟨(R u65 Z1703 65),(R (R Z5843 u53 53) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6741,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4407 u29 29) u53 53) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1118,(R Z5498 u63 63),Z1118,Z1118⟩,⟨Z1830,Z6030,Z1830,Z1830⟩,⟨Z2878,(R Z6907 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R (R Z4633 u45 45) u53 53) u117 117),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1322,Z5661,Z1322,Z1322⟩,⟨(R u71 Z2007 71),Z6266,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,Z7463,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z745 71),(R Z5020 u63 63),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1536 126),(R (R Z5760 u63 63) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2196,(R u61 Z6515 61),Z2196,Z2196⟩,⟨Z3569,(R Z7799 u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R (R Z7851 u108 108) u116 116),(R u65 Z25 65)⟩,⟨(R u76 Z795 76),Z5049,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1590,(R (R (R Z5785 u53 53) u63 63) u117 117),Z1590,Z1590⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6586 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z286,(R (R Z4108 u53 53) u117 117),Z286,Z286⟩,⟨(R u84 Z1002 84),(R Z5387 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1749,(R (R (R Z5865 u53 53) u63 63) u117 117),Z1749,Z1749⟩,⟨(R (R Z2635 u49 49) u59 59),(R Z6802 u108 108),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩⟩,⟨⟨Z440,(R Z4478 u107 107),Z440,Z440⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1871,(R Z6094 u116 116),Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z7079,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z646,Z4702,Z646,Z646⟩,⟨Z1384,Z5693,Z1384,Z1384⟩,⟨Z2049,(R (R u61 Z6343 61) u116 116),Z2049,Z2049⟩,⟨Z3385,(R Z7614 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R (R Z5254 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5806 u63 63) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u107 107),Z6642,(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4278 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1049 u29 29) u53 53),Z5409,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1765,(R (R u61 Z5947 61) u116 116),Z1765,Z1765⟩,⟨Z2678,(R Z6837 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u76 Z480 76),Z4546,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1213 84),(R Z5589 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1937,Z6150,Z1937,Z1937⟩,⟨(R u121 Z3055 121),(R Z7192 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z681,Z4925,Z681,Z681⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5713 u53 53) u117 117),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2074,(R u61 (R Z6411 u28 28) 61),Z2074,Z2074⟩,⟨Z3456,Z7713,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R Z5306 u63 63),Z897,Z897⟩,⟨Z1659,(R (R Z5831 u45 45) u63 63),Z1659,Z1659⟩,⟨Z2489,(R Z6698 u108 108),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4355 u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5450 u53 53) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨Z2857,(R Z6867 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z531,(R (R Z4590 u45 45) u107 107),Z531,Z531⟩,⟨(R u121 Z1271 121),Z5640,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z1975 u110 110),Z6214,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3208 126),(R (R Z7288 u108 108) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4998 u53 53) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1481,Z5745,Z1481,Z1481⟩,⟨Z2151,(R u61 Z6475 61),Z2151,Z2151⟩,⟨Z3528,(R (R Z7759 u28 28) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3875,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z935,Z5356,Z935,Z935⟩,⟨Z1717,(R (R Z5848 u53 53) u117 117),Z1717,Z1717⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z6746 u116 116),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4418 u29 29) u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1126,(R (R (R Z5505 u53 53) u63 63) u117 117),Z1126,Z1126⟩,⟨Z1834,Z6042,Z1834,Z1834⟩,⟨Z2897,Z6938,Z2897,Z2897⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z4646 u45 45) u63 63),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1336,Z5669,Z1336,Z1336⟩,⟨(R u71 Z2016 71),(R Z6286 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,(R Z7472 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1544 126),Z5769,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z6534 u28 28),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3613,(R Z7810 u116 116),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35340 ok35340)
