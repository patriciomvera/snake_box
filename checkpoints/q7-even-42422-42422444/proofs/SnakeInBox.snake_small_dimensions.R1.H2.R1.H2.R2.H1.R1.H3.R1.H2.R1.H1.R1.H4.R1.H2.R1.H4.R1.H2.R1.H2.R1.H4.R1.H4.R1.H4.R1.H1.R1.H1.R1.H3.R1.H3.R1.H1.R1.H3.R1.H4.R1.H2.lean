import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s32008 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 891813892429758502) (lf 90117)) (node (lf 864778000343957648) (lf 1080987066072694808) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 12953575583) (lf 963875881829974080) (lf 12953575583) (lf 12953575583)) (node (lf 65427854647335) (lf 6272523563778688778248) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10268778629) (lf 10200743943) (lf 936856480538820676) (lf 10268778629)) (node (lf 11879637157) (lf 1026938373254447190) (lf 11879637157) (lf 11879637157)) (node (lf 127007486173379) (lf 15436824678) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826572574827) (lf 999900281473581064) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14026940553) (lf 963880280480464968) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 123156846067756) (lf 12819243183) (lf 12819243183)) (node (lf 1513254010252492816) (lf 131956428750960) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986667575) (lf 7674755338759085572108) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346069) (lf 1080949682677350424) (lf 48929945346069) (lf 48929945346069)) (node (lf 30239992635415) (lf 105565330604086) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066955) (lf 1103478676735262756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 747680007421476886) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1138823) (lf 3391845) (lf 792726998811541546) (lf 1138823)) (node (lf 15235063971) (lf 900814493943660588) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231119024) (lf 9150639008433912496192) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 135805189808295) (lf 7674512142180183867400) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887652990688889487364) (lf 1277963) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1515657) (lf 1080992563899269226) (lf 1515657) (lf 1515657)) (node (lf 44535120437257) (lf 128658296356966) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317645164718) (lf 8191291192222633558024) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403111059) (lf 15301640203) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 8855256909476329340980) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728595) (lf 1080992561886003306) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 6051225691885624573972) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 8855247886883911794712) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 128655075131446) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195679) (lf 1103496269055787046) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 891809489148756016) (lf 1409392645)) (node (lf 11611185315) (lf 864791194482769974) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 8634040106774604464200) (lf 15235375299) (lf 15235375299)) (node (lf 2040009) (lf 6125012661583527231496) (lf 2040009) (lf 2040009))) (node (node (lf 385031) (lf 900818890580885556) (lf 385031) (lf 385031)) (node (lf 26941055131685) (lf 8412535047308448284716) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175328513094792527882) (lf 9150621006130030886998) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16174948529) (lf 8191020978444014092300) (lf 16174948529) (lf 16174948529))) (node (node (lf 6641530511650192507012) (lf 125358956437604) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607889) (lf 9150485879449511854132) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 1103503963624030216) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 7305676346494193844244) (lf 3162371) (lf 3162371))) (node (node (lf 86321998758028) (lf 8855301930079440338968) (lf 86321998758028) (lf 86321998758028)) (node (lf 16711622839) (lf 8486529194683838267446) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 1103503966308384816) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 7305676349792728727578) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1105927) (lf 3539321) (lf 936857586492899398) (lf 1105927)) (node (lf 1368103) (lf 13423050824) (lf 1368103) (lf 1368103)) (node (lf 125357748953220) (lf 1035937873914544200) (lf 125357748953220) (lf 125357748953220)) (node (lf 131407411765419) (lf 747672310840082440) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 1035927978913873974) (lf 1433759) (lf 1433759)) (node (lf 1062946280693907596) (lf 117659287601196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 125358956331108) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 6272640659568023879692) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 1053968765702455398) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466515) (lf 1080983769416859700) (lf 1466515) (lf 1466515)) (node (lf 999917328870719638) (lf 134702523645972) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260681) (lf 909808494495481876) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 128653061865496) (lf 14966579351) (lf 14966579351)) (node (lf 12752142506) (lf 8633977051981774651456) (lf 12752142506) (lf 12752142506)) (node (lf 15772442787) (lf 134703328460868) (lf 15772442787) (lf 15772442787)) (node (lf 3440961) (lf 936849888569327652) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3293521) (lf 999900283486847014) (lf 155659)) (node (lf 1008911880251703440) (lf 8634103130781108699160) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12819292319) (lf 1080983770222166080) (lf 12819292319) (lf 12819292319)) (node (lf 15504007367) (lf 630578720528236552) (lf 15504007367) (lf 15504007367))) (node (node (lf 13490135177) (lf 123155503964184) (lf 8191291226307494019142) (lf 13490135177)) (node (lf 1450151) (lf 117658214187094) (lf 1450151) (lf 1450151)) (node (lf 8486430125394151096454) (lf 1785982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076833839) (lf 7674728314962298044424) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1204243) (lf 1053952273028038728) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 9150620983040286703660) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 9150621013826612281444) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781975) (lf 936825694213242892) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573011789929414664) (lf 7084324427007554584600) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578646) (lf 8855301946572114755638) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244874) (lf 1103490771363348516) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162395) (lf 765694405930991638) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3539301) (lf 7674737340853250474026) (lf 1204363)) (node (lf 12013887651) (lf 1053936881274535980) (lf 12013887651) (lf 12013887651)) (node (lf 5570601027) (lf 1116998269160849472) (lf 5570601027) (lf 5570601027)) (node (lf 1892581) (lf 6051207670890045292552) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 126454307315814) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 131951865348208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614661) (lf 131957099724906) (lf 114912455614661) (lf 114912455614661)) (node (lf 202317723713616) (lf 5682263784414951669772) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161240211) (lf 16107233392) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 7896071253637961613364) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 1103463281693196296) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 7231817312605183361044) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671595675) (lf 8412535036313332006936) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651925142) (lf 8412679167994082541622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708973774) (lf 134702523826218) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162411) (lf 936831191771381782) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 999895880608448560) (lf 4630814725)) (node (lf 125906229436579) (lf 1053942378832674870) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530236715075) (lf 123159933681736) (lf 55530236715075) (lf 55530236715075)) (node (lf 61030076604459) (lf 7453178234893030866952) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 963869285364187188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 105564659515436) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 981897982089117834) (lf 1053959969005453398) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 6493929530858903093260) (lf 974899) (lf 974899))) (node (node (lf 810733704834072708) (lf 125359358771207) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (node (lf 52232641470487) (lf 1103472078054785036) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260675) (lf 7453277320681902964756) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 7896107267041817853976) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184565) (lf 1026920779055136822) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913024067) (lf 134703463465030) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 7453277323980437848090) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3359103) (lf 936859785516154954) (lf 581639)) (node (lf 10847144907794593103878) (lf 1053952274437324872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 1080973870188331080) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071986469458493610) (lf 7453250292487068925960) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187857) (lf 900825483422728203) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 136350985551916) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 1117024663613931632) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 765688908372852748) (lf 2007269) (lf 2007269))) (node (node (lf 118207768879251) (lf 1080992560946429963) (lf 118207768879251) (lf 118207768879251)) (node (lf 169328347856916) (lf 1080987067951743028) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076798001593970114710) (lf 1103512760522489876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 6272586621870053474326) (lf 3195149) (lf 3195149))) (node (node (lf 12953313433) (lf 1008923974476415000) (lf 12953313433) (lf 12953313433)) (node (lf 104465551409306) (lf 14631305280) (lf 104465551409306) (lf 104465551409306)) (node (lf 195719848542244) (lf 1103496271203270726) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457347) (lf 882795692824231972) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 548883) (lf 3359063) (lf 882796792335859750) (lf 548883)) (node (lf 2885984291) (lf 8855473066865280729112) (lf 2885984291) (lf 2885984291)) (node (lf 21475369022) (lf 8634103152771341254720) (lf 21475369022) (lf 21475369022)) (node (lf 16577781959) (lf 6051198663690790535176) (lf 16577781959) (lf 16577781959))) (node (node (lf 221195) (lf 83571944439832) (lf 999913472794493008) (lf 221195)) (node (lf 12416589989) (lf 126458870857830) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 16107962480) (lf 1646665) (lf 1646665)) (node (lf 132507192090831) (lf 891787498916200456) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1080958477025542188) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 1053967665586847844) (lf 123709085524113) (lf 123709085524113)) (node (lf 2039929) (lf 6124994653782087483412) (lf 2039929) (lf 2039929))) (node (node (lf 84122774184073) (lf 8412490000317058220056) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 8855337975369133785142) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1103503965503078436) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 792716003695263766) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3457383) (lf 891813893100847152) (lf 1597587)) (node (lf 29140078338083) (lf 900818891990171700) (lf 29140078338083) (lf 29140078338083)) (node (lf 13356277955) (lf 125357748158536) (lf 13356277955) (lf 13356277955)) (node (lf 2040039) (lf 828744803935240200) (lf 2040039) (lf 2040039))) (node (node (lf 774698310208405636) (lf 136349911933048) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234467) (lf 8412526040109193527340) (lf 11611234467) (lf 11611234467)) (node (lf 13490512009) (lf 16107159664) (lf 13490512009) (lf 13490512009)) (node (lf 132507192107217) (lf 6493920523659648335884) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3556974613) (lf 1032199) (lf 3556974613) (lf 3556974613)) (node (lf 11879686289) (lf 8633941016587685855284) (lf 11879686289) (lf 11879686289)) (node (lf 5973368853) (lf 1103478674856214536) (lf 5973368853) (lf 5973368853)) (node (lf 1720444884026638398) (lf 6125057704176870785044) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14698127515) (lf 7379562404179991855128) (lf 14698127515) (lf 14698127515)) (node (lf 106115288719541) (lf 123159933534262) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008928926440472734) (lf 1103503965905731626) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309867) (lf 6494001596149522546714) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3539315) (lf 936853188446388286) (lf 13221568645)) (node (lf 12148056197) (lf 900825489059938368) (lf 12148056197) (lf 12148056197)) (node (lf 11953940559313576148996) (lf 1117015866312949832) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1630361895557480490) (lf 738665111585325064) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433745) (lf 1116991672963498036) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 864785694911365164) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478159274122) (lf 125359359737956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023669) (lf 6125012663782550487052) (lf 2023669) (lf 2023669))) (node (node (lf 47830433718291) (lf 128657893703691) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282405043) (lf 12080627764) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631495) (lf 1103486371706159116) (lf 122609976631495) (lf 122609976631495)) (node (lf 3449251) (lf 882806691967041556) (lf 3449251) (lf 3449251))) (node (node (lf 1302683) (lf 8855337958876459368472) (lf 1302683) (lf 1302683)) (node (lf 12953526425) (lf 9150639002936354357302) (lf 12953526425) (lf 12953526425)) (node (lf 15504023779) (lf 134705074077790) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 8781532969282489057306) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3473791) (lf 122058139484248) (lf 1630343)) (node (lf 11745419427) (lf 1786012) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 125358687682646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726117) (lf 7305703361494888349704) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288473609) (lf 1035933474257108999) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 9150548925446248644652) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1080989269927788644) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 909828289194442764) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782210711) (lf 774704908015599640) (lf 118209782210711) (lf 118209782210711)) (node (lf 99517816152213) (lf 1026919679543509044) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882121) (lf 134700241453078) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 6125057705276382412822) (lf 3162383) (lf 3162383))) (node (node (lf 15100780697) (lf 8855401009271242670104) (lf 15100780697) (lf 15100780697)) (node (lf 69823350956079) (lf 128655746220096) (lf 69823350956079) (lf 69823350956079)) (node (lf 15906676901) (lf 1103503968053215306) (lf 15906676901) (lf 15906676901)) (node (lf 3227975) (lf 828755801064947750) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3277151) (lf 8191246172719034187814) (lf 1138821)) (node (lf 3422904355) (lf 9150666008041444212760) (lf 3422904355) (lf 3422904355)) (node (lf 12953575601) (lf 8855473088855513284672) (lf 12953575601) (lf 12953575601)) (node (lf 127008828350631) (lf 828743704423596040) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 100066028216374) (lf 1269899) (lf 1269899)) (node (lf 1351817) (lf 125354795581540) (lf 1351817) (lf 1351817)) (node (lf 48933703852103) (lf 128658162139236) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080995317913796814) (lf 909801897425715208) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10134659219) (lf 1835015) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 7896026217641687826484) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080978823360086160) (lf 9150639029324633423974) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 25233924184) (lf 7231799298206673846292) (lf 25233924184) (lf 25233924184))) (node (node (lf 10268876937) (lf 7379508360984463310872) (lf 10268876937) (lf 10268876937)) (node (lf 101717107859607) (lf 14631223350) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913288357382309134366) (lf 134702523793446) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3227941) (lf 101165136805910) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3457387) (lf 1071957878195994672) (lf 872488965)) (node (lf 55528894275589) (lf 1035926880811532340) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624729795) (lf 136352864600136) (lf 13624729795) (lf 13624729795)) (node (lf 2040037) (lf 7674521149379438624776) (lf 2040037) (lf 2040037))) (node (node (lf 647185) (lf 1026915279751708683) (lf 647185) (lf 647185)) (node (lf 15772016811) (lf 100067101294636) (lf 15772016811) (lf 15772016811)) (node (lf 14027399305) (lf 1026943874704900182) (lf 14027399305) (lf 14027399305)) (node (lf 141303419363505) (lf 7305577262904345001996) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 86321931657349) (lf 1035945571099918422) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030833297) (lf 109963242962996) (lf 132503030833297) (lf 132503030833297)) (node (lf 729109) (lf 1103490769484300296) (lf 729109) (lf 729109)) (node (lf 17248952545) (lf 828753600833699860) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361557) (lf 1008911879848329240) (lf 10537361557) (lf 10537361557)) (node (lf 12953526455) (lf 119858982273078) (lf 12953526455) (lf 12953526455)) (node (lf 17248821471) (lf 1103489672657010736) (lf 17248821471) (lf 17248821471)) (node (lf 3440941) (lf 747682206444732442) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 936856486981271620) (lf 11074183301)) (node (lf 125906229502117) (lf 1035933477881299008) (lf 125906229502117) (lf 125906229502117)) (node (lf 109964384813188) (lf 9150611991234194735176) (lf 109964384813188) (lf 109964384813188)) (node (lf 130307900334283) (lf 7231871349203642138632) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1695883) (lf 12214255627) (lf 1695883) (lf 1695883)) (node (lf 130304007577741) (lf 8486403088396713525292) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 15034171518) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 8781343810401557757964) (lf 2023651) (lf 2023651))) (node (node (lf 30238650327059) (lf 1053967664244621323) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499315) (lf 9150548929844295155764) (lf 1499315) (lf 1499315)) (node (lf 122609976533143) (lf 1103464382010146836) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 1071957876316946452) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 14630977560) (lf 10671579287) (lf 10671579287)) (node (lf 9150449853405433594008) (lf 109964048269376) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15772475619) (lf 134702925807678) (lf 15772475619) (lf 15772475619)) (node (lf 3244351) (lf 765702102512386084) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79791760533807327459983364) (lf 85772108619800) (lf 8191246185913173721150) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 15704752234) (lf 15503581351) (lf 15503581351)) (node (lf 127007083520195) (lf 136353804124246) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676909) (lf 882806691161735176) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187981) (lf 13422362631) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 1053962171115716652) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1080992568462671978) (lf 16040714439) (lf 16040714439)) (node (lf 8523800663) (lf 882782498684698636) (lf 8523800663) (lf 8523800663))) (node (node (lf 7896026205551489900678) (lf 963856092365504536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002839869819446395028) (lf 8855491096656953032756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973286937) (lf 134702523695130) (lf 5973286937) (lf 5973286937)) (node (lf 3293455) (lf 6494001593950499291158) (lf 3293455) (lf 3293455))) (node (node (lf 12953264273) (lf 1053962169773539352) (lf 12953264273) (lf 12953264273)) (node (lf 11732417495893667069982) (lf 8412679173491640680512) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 1103512765488545886) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 8781415882289246978086) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 909828290939273254) (lf 155653)) (node (lf 1008893188419813520) (lf 1117015863091724312) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 106115691372719) (lf 1026940574693621824) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012121219142) (lf 6493884492663606050824) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 13490004101) (lf 10201653272) (lf 999906875724726340) (lf 13490004101)) (node (lf 12416508069) (lf 1035945572509204566) (lf 12416508069) (lf 12416508069)) (node (lf 127008023044291) (lf 15705260138) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826572574823) (lf 1071957875511640072) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1450129) (lf 119860190306376) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 8634103141776224976940) (lf 16040468655) (lf 16040468655)) (node (lf 12396716465226540187664) (lf 136354475262072) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130791) (lf 909804096448970764) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945346057) (lf 1116978479696379928) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307581975) (lf 7896071254737473241142) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 134702523777060) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 8781397859094644441110) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3424613) (lf 936849888971980842) (lf 1204359)) (node (lf 11476983971) (lf 11544002604) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1053947874377547840) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 666607517547266056) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1206973497100812292) (lf 117658214260822) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 828759099600830600) (lf 1117021360918298730) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 131956831289446) (lf 48933166948361) (lf 48933166948361)) (node (lf 1076488969238724782) (lf 999873890375893000) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333661712) (lf 819754096684089396) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 712787) (lf 1117021358905032810) (lf 712787) (lf 712787)) (node (lf 2105581) (lf 6125012668180596998164) (lf 2105581) (lf 2105581))) (node (node (lf 1270031589404983306) (lf 810731504266543128) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 135802505322647) (lf 131953610063926) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025162959) (lf 134701315194918) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260711) (lf 891795195497594902) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 8191246178216592326704) (lf 2483134469)) (node (lf 12148056227) (lf 12215091254) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 8855401035659521736776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1117024664420122824) (lf 6272586614173472079880) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 385055) (lf 12080701492) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 8486322023603420708908) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416439491) (lf 1035945570495938646) (lf 120410416439491) (lf 120410416439491)) (node (lf 141303419117745) (lf 8781316788803793485836) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 702645114753925252) (lf 14630838398) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8855301943827497320592) (lf 117659824472116) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775721031) (lf 1103512759717183496) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 765693306419363860) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 9150449835259330035736) (lf 1302559) (lf 1302559)) (node (lf 136901614297241) (lf 8634103147273783115830) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181475939) (lf 1103512762401538096) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 7453250302382673575962) (lf 3309873) (lf 3309873)))) (node (node (node (lf 73735) (lf 3187075) (lf 108863999901766) (lf 73735)) (node (lf 56628540137507) (lf 963880281889751112) (lf 56628540137507) (lf 56628540137507)) (node (lf 1630279) (lf 8855491107652069310536) (lf 1630279) (lf 1630279)) (node (lf 129207851638955) (lf 8781397851398063046664) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 1080963973643681803) (lf 1695903) (lf 1695903)) (node (lf 1062944631225090188) (lf 14631141420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 1080990369036763238) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 828753600296828940) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279848181766) (lf 1080990363466727526) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 119858848055348) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 1103486372243030036) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 936830092259754004) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 131951596797976) (lf 14966841503) (lf 14966841503)) (node (lf 12752142490) (lf 8855337980866691924032) (lf 12752142490) (lf 12752142490)) (node (lf 8634112179769926238370) (lf 1103503967650562116) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473729) (lf 101166076330020) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 1071957877524906022) (lf 286731)) (node (lf 1008911880117485712) (lf 8855464059666025971736) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 864796144030826654) (lf 119859653361728) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007335) (lf 8781280757807751200776) (lf 15504007335) (lf 15504007335))) (node (node (lf 7379382255801213173892) (lf 1035911486239457304) (lf 8781587036667273412678) (lf 7379382255801213173892)) (node (lf 12416508041) (lf 15034171548) (lf 12416508041) (lf 12416508041)) (node (lf 8486466154191170060422) (lf 15302656100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826438324303) (lf 882780299661443080) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1543675923) (lf 1080973870792310856) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 8855491092258906521644) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595529) (lf 1035953267077333092) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577781943) (lf 1071933684510818316) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261056275853262856) (lf 7379472332187444281368) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11437512780695877238806) (lf 9150449851752004452406) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244826) (lf 1103492970386636836) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195163) (lf 8781415873493153955862) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3359079) (lf 891806190613872682) (lf 1335435)) (node (lf 15235113123) (lf 1116987276057837612) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 117661166649416) (lf 5033746499) (lf 5033746499)) (node (lf 16712081639) (lf 6124994647185017716744) (lf 16712081639) (lf 16712081639))) (node (node (lf 95118293049477) (lf 128653330300939) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994736874783114616842) (lf 136349911859320) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 13490512069) (lf 136355146301546) (lf 13490512069) (lf 13490512069)) (node (lf 202317723713584) (lf 6051198665889813790732) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7748434236364146507923) (lf 16107044875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 981890283963154484) (lf 12953460911) (lf 12953460911)) (node (lf 14698569923) (lf 1103472077786349576) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640414) (lf 7453178241490100633620) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 120407194837147) (lf 8633895965198249279512) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 8486466144289054965814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265145767599913156766) (lf 1103489672254357546) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195179) (lf 1071939182068957206) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 1071953475720118320) (lf 9463472261)) (node (lf 12148121765) (lf 1080963976596946998) (lf 12148121765) (lf 12148121765)) (node (lf 6778560579) (lf 1117012567778066504) (lf 6778560579) (lf 6778560579)) (node (lf 1630363545429098570) (lf 7674539163777948139528) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187979) (lf 119858848161844) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458380) (lf 981890283426283564) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1053955576127045770) (lf 9150666042126304673878) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 811059) (lf 7453160222693544607756) (lf 811059) (lf 811059))) (node (node (lf 810733705035423876) (lf 125359359058020) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 1103473177566429196) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 7674638249566820237332) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 1008916277894905880) (lf 4228112407) (lf 4228112407)) (node (lf 12416622745) (lf 8855473083357955145782) (lf 12416622745) (lf 12416622745)) (node (lf 6913024035) (lf 134703731900490) (lf 6913024035) (lf 6913024035)) (node (lf 3424565) (lf 792718202718519322) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122439) (lf 3383707) (lf 111063023157322) (lf 1122439)) (node (lf 10847144912192639614982) (lf 1080973872201597000) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687948871) (lf 1117002667207360584) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062978719843958954) (lf 765686709349597192) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1140957193) (lf 12886007872) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 11543756844) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 131956026097776) (lf 14027448519) (lf 14027448519)) (node (lf 2007221) (lf 828759097855049740) (lf 2007221) (lf 2007221))) (node (node (lf 118208171548823) (lf 128651317035019) (lf 118208171548823) (lf 118208171548823)) (node (lf 1387137825643986964) (lf 123157382938676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973401673) (lf 1103478675795738646) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 6493947550754970746902) (lf 3244301) (lf 3244301))) (node (node (lf 15100797081) (lf 8412679151501408124952) (lf 15100797081) (lf 15100797081)) (node (lf 1564735) (lf 15033958464) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 134703462678598) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195205) (lf 7674737337554715590692) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 7453376409769309945894) (lf 548899)) (node (lf 3422855203) (lf 9150620972045170425880) (lf 3422855203) (lf 3422855203)) (node (lf 21475369008) (lf 8855464081656258527296) (lf 21475369008) (lf 21475369008)) (node (lf 15503777959) (lf 6124985639985762959368) (lf 15503777959) (lf 15503777959))) (node (node (lf 352267) (lf 94568470110252) (lf 1071971067906162768) (lf 352267)) (node (lf 1450149) (lf 1035953269090599012) (lf 1450149) (lf 1450149)) (node (lf 44535120453701) (lf 16644833400) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090799) (lf 8191246156226359771144) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422740499) (lf 14362001419) (lf 3422740499) (lf 3422740499)) (node (lf 62125695688749) (lf 1116987274044571692) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353681) (lf 9150666049822886068324) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161176) (lf 6272568606372032331796) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10268893321) (lf 8633850929201975492632) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091751) (lf 9150485880549023481910) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364418639) (lf 1103512761596231716) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326235) (lf 882806692101259286) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3359083) (lf 909828291610361904) (lf 1597603)) (node (lf 55528894275619) (lf 12080873524) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 126457259802696) (lf 13624713411) (lf 13624713411)) (node (lf 1892553) (lf 7231799291609604079624) (lf 1892553) (lf 1892553))) (node (node (lf 774704907479523466) (lf 900814492534374444) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 129204227498147) (lf 9150395803058917769260) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027399365) (lf 16644030584) (lf 14027399365) (lf 14027399365)) (node (lf 132507192107185) (lf 828743704692031500) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3556941829) (lf 1106046) (lf 3556941829) (lf 3556941829)) (node (lf 16174686381) (lf 8855301945472603127860) (lf 16174686381) (lf 16174686381)) (node (lf 680005) (lf 134702523547656) (lf 680005) (lf 680005)) (node (lf 17249018097) (lf 6493992585651732906004) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698143899) (lf 105563317338136) (lf 14698143899) (lf 14698143899)) (node (lf 12416639157) (lf 1026940574022533174) (lf 12416639157) (lf 12416639157)) (node (lf 1004422578034032798) (lf 1103512761998884906) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326251) (lf 828753601236353050) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 104465953390654) (lf 10000375941)) (node (lf 15369412773) (lf 12886179904) (lf 15369412773) (lf 15369412773)) (node (lf 125907571876035) (lf 123158725115976) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407546245347) (lf 6272640657369000624136) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1695889) (lf 900819990092513334) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 109962706092076) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 128657894621290) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 6272586616372495335436) (lf 2007267) (lf 2007267))) (node (node (lf 30238650343447) (lf 136354475335800) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482931) (lf 1008923976355463220) (lf 1482931) (lf 1482931)) (node (lf 122609976631447) (lf 1103489670241091596) (lf 122609976631447) (lf 122609976631447)) (node (lf 3482023) (lf 891813891221798932) (lf 3482023) (lf 3482023))) (node (node (lf 1302679) (lf 9150485864056349065240) (lf 1302679) (lf 1302679)) (node (lf 16711688377) (lf 9150666024534118629430) (lf 16711688377) (lf 16711688377)) (node (lf 15772459235) (lf 134706147819630) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 909811793030365210) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3539327) (lf 130854232637528) (lf 1122313)) (node (lf 12282290339) (lf 1835164) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 126458199326806) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906726061) (lf 7453277314084833198088) (lf 15906726061) (lf 15906726061))) (node (node (lf 5435957257) (lf 1035933476472012864) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 123159933452332) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1053968771675144294) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 936849886958714892) (lf 8121147479) (lf 8121147479))) (node (node (lf 6715326495144419672198) (lf 864776900563173400) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973625493) (lf 8855473082258443518004) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106505241) (lf 1103503964563554326) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211535) (lf 7453223278585886048278) (lf 3211535) (lf 3211535))) (node (node (lf 12953297041) (lf 9150548914451132366872) (lf 12953297041) (lf 12953297041)) (node (lf 69823350956063) (lf 131954281152576) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369543845) (lf 134704133767248) (lf 15369543845) (lf 15369543845)) (node (lf 3260743) (lf 7305676356389798494246) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 909818390100131878) (lf 1204357)) (node (lf 11208532131) (lf 1080947481909264408) (lf 11208532131) (lf 11208532131)) (node (lf 17248559295) (lf 9150620994035402981440) (lf 17248559295) (lf 17248559295)) (node (lf 135805726941383) (lf 7231790284410349322248) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1400971) (lf 105563586388032) (lf 1400971) (lf 1400971)) (node (lf 12416589961) (lf 1053968767111741542) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 131956697071716) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317913796782) (lf 8191264170624869285896) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10403094675) (lf 1835143) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 981884786404933684) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069898670224) (lf 9150666050922397696102) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130745) (lf 7453160227091591118868) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393365) (lf 98966247473176) (lf 12416393365) (lf 12416393365)) (node (lf 135802102669479) (lf 15033876534) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913288357382309134366) (lf 1103486373450989606) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3309861) (lf 999900282413105174) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 7305793455477668479024) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 1080962877085319220) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 13422805064) (lf 14161600707) (lf 14161600707)) (node (lf 1876169) (lf 675614716802023432) (lf 1876169) (lf 1876169))) (node (node (lf 253963) (lf 1035922481355735084) (lf 253963) (lf 253963)) (node (lf 15771984035) (lf 7896026213243641315372) (lf 15771984035) (lf 15771984035)) (node (lf 936859236700815496) (lf 1117015867252473942) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177937) (lf 7453151215494289850380) (lf 16175177937) (lf 16175177937))) (node (node (lf 99516339658901) (lf 1117010364392734806) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460881) (lf 7896107282434980642868) (lf 12953460881) (lf 12953460881)) (node (lf 5973254165) (lf 1103492968507588616) (lf 5973254165) (lf 5973254165)) (node (lf 17248952513) (lf 7453232284685629177876) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537361549) (lf 8412580072309605793816) (lf 10537361549) (lf 10537361549)) (node (lf 106115288719513) (lf 1026943872557416502) (lf 106115288719513) (lf 106115288719513)) (node (lf 17248821457) (lf 1103490772168654896) (lf 17248821457) (lf 17248821457)) (node (lf 3522861) (lf 8781397861293667696666) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 107764488273988) (lf 13221666949)) (node (lf 125905692565637) (lf 1053947876390813760) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026930679425286276) (lf 1026930674659786824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307900137643) (lf 7305658325498614562824) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302663) (lf 963870384875814966) (lf 1302663) (lf 1302663)) (node (lf 130303739076749) (lf 8633977040986658373676) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1035953273251348580) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 7453223273088327909388) (lf 2023635) (lf 2023635))) (node (node (lf 47832447049751) (lf 1080989262411497483) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 123159933517876) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 1103472078591655956) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178761) (lf 7674737328758622568468) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 15033630744) (lf 12819095707) (lf 12819095707)) (node (lf 12819259563) (lf 7896107289032050409536) (lf 12819259563) (lf 12819259563)) (node (lf 15504007363) (lf 1103503967247908926) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 792723700276658212) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205138888510980100) (lf 85772108652568) (lf 936853182003937342) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 16107405424) (lf 15503646887) (lf 15503646887)) (node (lf 118211393167559) (lf 14362329174) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080994218402152620) (lf 891813890416492552) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11879456909) (lf 13422878792) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 1080983768879988780) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1117021365481701482) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 7453376395475658784780) (lf 8523800631) (lf 8523800631))) (node (node (lf 7896026205551422750854) (lf 1026906487148806168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1098977826827436180) (lf 9150666023434607001652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901657) (lf 1103503964831989786) (lf 8120901657) (lf 8120901657)) (node (lf 3326223) (lf 828753600967917590) (lf 3326223) (lf 3326223))) (node (node (lf 15100747921) (lf 119856969007128) (lf 15100747921) (lf 15100747921)) (node (lf 11732696719070564040734) (lf 8486466149786613104704) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 61029808365607) (lf 5460866824533992112136) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162443) (lf 828759099599880230) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 936849888703545382) (lf 286725)) (node (lf 1008911880251736216) (lf 123155503890456) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 106115691372703) (lf 1035947773948379200) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400242012121219110) (lf 7453115184498247565320) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10268844169) (lf 963853892201398296) (lf 1071964470836396100) (lf 10268844169)) (node (lf 1368229) (lf 1053959971018719318) (lf 1368229) (lf 1368229)) (node (lf 127008023109831) (lf 16107913328) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826438324327) (lf 855758701897170952) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1712273) (lf 1026930675263766600) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540187664) (lf 8634112179761805312100) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130775) (lf 8191264172823892541452) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945329673) (lf 85772108546072) (lf 48929945329673) (lf 48929945329673)) (node (lf 65424633159703) (lf 8412580088802280210486) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 1103486373316771876) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 6494019608349008805910) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3457381) (lf 101166478983210) (lf 1335431)) (node (lf 12013854883) (lf 1026915283510263852) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 9150666030031676768320) (lf 4765294659) (lf 4765294659)) (node (lf 16175128805) (lf 8781316786604770230280) (lf 16175128805) (lf 16175128805))) (node (node (lf 9887652990688889487364) (lf 125354795655268) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1400875) (lf 128653330464874) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 136354877866086) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974385) (lf 1071931485487562760) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 15435874315) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 7379562419573154644020) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 1117024657439916144) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 6272586620770541846548) (lf 2007277) (lf 2007277))) (node (node (lf 155032951603210) (lf 100065759117336) (lf 155032951603210) (lf 155032951603210)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245099727) (lf 1103503965637296166) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309863) (lf 8191246163922941165590) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3441009) (lf 909823887658270768) (lf 4630618117)) (node (lf 15369281699) (lf 123157517402166) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 9150548940839411433544) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 6493947543058389352456) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 12080021515) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 8855256905078282829868) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 8855491115348650704982) (lf 129207314800843) (lf 129207314800843)) (node (lf 9445818464107209818288) (lf 6124994649384040972300) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 810733705035423890) (lf 14630764555) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1466419) (lf 14631206964) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1103463281961631756) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 8781415872393642328084) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 864774699795087384) (lf 2080595991) (lf 2080595991)) (node (lf 12953526453) (lf 8855464076158700388406) (lf 12953526453) (lf 12953526453)) (node (lf 6778806307) (lf 134702926594110) (lf 6778806307) (lf 6778806307)) (node (lf 3326257) (lf 765696604954247194) (lf 3326257) (lf 3326257)))) (node (node (node (lf 188423) (lf 3219847) (lf 999907981276201030) (lf 188423)) (node (lf 56628540203047) (lf 123158725361736) (lf 56628540203047) (lf 56628540203047)) (node (lf 56629748359235) (lf 9150639012831959007304) (lf 56629748359235) (lf 56629748359235)) (node (lf 1071986469458690250) (lf 6494019600652427411464) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695919) (lf 100064618856502) (lf 1695919) (lf 1695919)) (node (lf 1062946280693858444) (lf 15033794604) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 126458467958886) (lf 7449731143) (lf 7449731143)) (node (lf 1108019663920054450) (lf 7453232280287582666764) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84023517546408279781031942) (lf 1117019160485757030) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 29140480991253) (lf 1026943872423198772) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108003719927611542) (lf 1103489670777962516) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326217) (lf 1071938082557329428) (lf 3326217) (lf 3326217))) (node (node (lf 12953313437) (lf 136349643374616) (lf 12953313437) (lf 12953313437)) (node (lf 12752076954) (lf 900825487046672448) (lf 12752076954) (lf 12752076954)) (node (lf 1876069) (lf 1103512763743715396) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 1071957877390688292) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 7305793449980110340134) (lf 548875)) (node (lf 1335331) (lf 1026904286380720152) (lf 1335331) (lf 1335331)) (node (lf 1581121) (lf 123158188245056) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 5534689829625983565832) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 1080947482513244184) (lf 999907975236354118) (lf 1138699)) (node (lf 1515687) (lf 14631010430) (lf 1515687) (lf 1515687)) (node (lf 8486466157489772093574) (lf 15436873830) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 110620845065368920025317422) (lf 7453376393276635529224) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 1117002667811340360) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 1053936879261270060) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353743) (lf 8855491123045232099428) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577650871) (lf 5682272796012252938260) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261056275853246472) (lf 7895981166252251250712) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015777091763) (lf 109963377180726) (lf 105015777091763) (lf 105015777091763)) (node (lf 122060489179290) (lf 1103496268921569316) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244315) (lf 7231916392896497319958) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3408231) (lf 936842186887659562) (lf 1597579)) (node (lf 8338730055520019054755) (lf 94568470003756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570650179) (lf 14631370824) (lf 5570650179) (lf 5570650179)) (node (lf 16175128777) (lf 6272568599774962565128) (lf 16175128777) (lf 16175128777))) (node (node (lf 6346382602072256233604) (lf 131951865421936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994736874783047434250) (lf 7379508371979579588652) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027399367) (lf 15704506474) (lf 14027399367) (lf 14027399367)) (node (lf 202317723467824) (lf 6124985642184786214924) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 8412580087702768582708) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569875) (lf 1103473177297993736) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 693635712381304852) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10537361555) (lf 8855256894083166552088) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651826838) (lf 8855401025763917086774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708973726) (lf 1103490771766001706) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244331) (lf 6125057707475405668378) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 882809992917844030) (lf 10000343173)) (node (lf 11611185285) (lf 1116992773615976502) (lf 11611185285) (lf 11611185285)) (node (lf 6778593349) (lf 119860190232648) (lf 6778593349) (lf 6778593349)) (node (lf 1630363545429098538) (lf 693629115311538184) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187975) (lf 1080962874132037643) (lf 1187975) (lf 1187975)) (node (lf 1351104630041640972) (lf 8633941012189639344172) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1053962173398212746) (lf 1080981566769725526) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 679987) (lf 675616915825278988) (lf 679987) (lf 679987))) (node (node (lf 1237015) (lf 125359358771211) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 128654940913716) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 1103478675124649996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 792714904183635988) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 8486403077401597247512) (lf 6375596055) (lf 6375596055)) (node (lf 16711622837) (lf 9150620988537844842550) (lf 16711622837) (lf 16711622837)) (node (lf 7181459523) (lf 134704134553680) (lf 7181459523) (lf 7181459523)) (node (lf 3473717) (lf 909828290133966874) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3408255) (lf 114361558040656) (lf 1237127)) (node (lf 10847144912193109417990) (lf 109961632792648) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 14631485526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071985919098699946) (lf 8781415865796572561416) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473613) (lf 12885426187) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 981902378054369324) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 136354072608888) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 7674638245168773726220) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 136347898544135) (lf 118209782161559) (lf 118209782161559)) (node (lf 169328347742228) (lf 8486529193584326639668) (lf 169328347742228) (lf 169328347742228)) (node (lf 8120901719) (lf 134702523662358) (lf 8120901719) (lf 8120901719)) (node (lf 3293453) (lf 693636811892932630) (lf 3293453) (lf 3293453))) (node (node (lf 15101075615) (lf 8486466127796380549144) (lf 15101075615) (lf 15101075615)) (node (lf 35738356211743) (lf 125357211287616) (lf 35738356211743) (lf 35738356211743)) (node (lf 195719848296484) (lf 1103503967784779846) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162439) (lf 891802892078989348) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 7674737338654227218470) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1035911485635477528) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 9150611986836148224064) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 6272559592575707807752) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 98966516588596) (lf 614411) (lf 614411)) (node (lf 12416491657) (lf 1053967667600113764) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964805) (lf 1835134) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411994831) (lf 8781541966586139164680) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5570224147) (lf 1785863) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446959) (lf 7379517383576880857140) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080987069898670280) (lf 1080989263351119972) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 25233924214) (lf 6493929535256949604372) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416393367) (lf 9150359763266782461976) (lf 12416393367) (lf 12416393367)) (node (lf 105015777091735) (lf 900819989488533558) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364418591) (lf 1103475378334548006) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178789) (lf 891813891356016662) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 936849889374634032) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 963869286773473332) (lf 29140078338053) (lf 29140078338053)) (node (lf 14161584323) (lf 128656283091016) (lf 14161584323) (lf 14161584323)) (node (lf 16175112393) (lf 7305586267904576503816) (lf 16175112393) (lf 16175112393))) (node (node (lf 139275) (lf 11543085067) (lf 139275) (lf 139275)) (node (lf 15772000427) (lf 810742499382820908) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 1117012568717590614) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248952559) (lf 7010429357724455305228) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516071190675) (lf 1032203) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766673) (lf 9150449850652492824628) (lf 106114751766673) (lf 106114751766673)) (node (lf 679957) (lf 1103486371437723656) (lf 679957) (lf 679957)) (node (lf 17249018081) (lf 7305649324896429572116) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111123) (lf 7896071238244798824472) (lf 14698111123) (lf 14698111123)) (node (lf 101717107974297) (lf 1053962171786805302) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345490641) (lf 134702523875376) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375405) (lf 7231871359099246788634) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 1071961177267748926) (lf 11074117765)) (node (lf 15369281669) (lf 119859653607488) (lf 15369281669) (lf 15369281669)) (node (lf 125907571875973) (lf 8486529204579442917448) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407546245323) (lf 6494001586253917896712) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1302667) (lf 12214255623) (lf 1302667) (lf 1302667)) (node (lf 130303739125925) (lf 7896107278036934131756) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 131956429504624) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 6493947545257412608012) (lf 2007251) (lf 2007251))) (node (node (lf 47830836387863) (lf 15033417739) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 8412679166894570913844) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 1103496267310956556) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 936849887495585812) (lf 3514795) (lf 3514795))) (node (node (lf 1564831) (lf 900803496814116888) (lf 1564831) (lf 1564831)) (node (lf 136902151184537) (lf 1080963974583681078) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369789635) (lf 1103489673596534846) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 8781559990880253329434) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852209157) (lf 109960223064075) (lf 7674737351848366751806) (lf 40133852209157)) (node (lf 15503515811) (lf 15302099044) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 128657222615126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177957) (lf 792708307113869320) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 1116998268757737479) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 1026940573351444524) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1080990369439416422) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 101164465717260) (lf 8121147447) (lf 8121147447))) (node (node (lf 7895918115861830975622) (lf 900805697582202904) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098979476296319140) (lf 9150620987438333214772) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882073) (lf 1103472078994309146) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 738672808166719510) (lf 3244303) (lf 3244303))) (node (node (lf 15100780689) (lf 963853891597418520) (lf 15100780689) (lf 15100780689)) (node (lf 69823216672815) (lf 136352327729216) (lf 69823216672815) (lf 69823216672815)) (node (lf 130307497435301) (lf 134705073340504) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293511) (lf 7453250308979743342630) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 936839987864404006) (lf 1335429)) (node (lf 11476967587) (lf 810742501396086828) (lf 11476967587) (lf 11476967587)) (node (lf 12953526449) (lf 1035933475868033088) (lf 12953526449) (lf 12953526449)) (node (lf 135805726941351) (lf 7305577260705321746440) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1663115) (lf 109961632866376) (lf 1663115) (lf 1663115)) (node (lf 1515697) (lf 1080990364876013670) (lf 1515697) (lf 1515697)) (node (lf 48933166964745) (lf 136354743648356) (lf 48933166964745) (lf 48933166964745)) (node (lf 8855513644349823500462) (lf 8781559980984648679432) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 1835019) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 1008906384169156660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8855446076609906933904) (lf 1117019159881777254) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17249018041) (lf 7674521155976508391444) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393353) (lf 1008905282778464280) (lf 12416393353) (lf 12416393353)) (node (lf 135802102669463) (lf 125356540198966) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195735) (lf 1103489671985922086) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162407) (lf 882787996242837526) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 882802289893998640) (lf 2483101701)) (node (lf 10773348927599370608674) (lf 1116991674104348724) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15235342531) (lf 1008923977697640520) (lf 15235342531) (lf 15235342531)) (node (lf 2040049) (lf 8781325793804024987656) (lf 2040049) (lf 2040049))) (node (node (lf 385035) (lf 1053936877918584843) (lf 385035) (lf 385035)) (node (lf 8633859947400709554314) (lf 981884785868062764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 8634103164865969160278) (lf 1663051) (lf 1663051)) (node (lf 132507057660081) (lf 7674512144379207122956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516071190661) (lf 117656804900950) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174817457) (lf 981894682009731124) (lf 16174817457) (lf 16174817457)) (node (lf 565269) (lf 1103496267042521096) (lf 565269) (lf 565269)) (node (lf 17248821441) (lf 747678907909849108) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 8486367048604578218008) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184567) (lf 1035951071812173878) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589668560) (lf 1103496269726875696) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178801) (lf 6494019610548032061466) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 999906881764573252) (lf 13221798021)) (node (lf 125906229436549) (lf 1116998271174115392) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026930679425286276) (lf 8634112164368642523208) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962059) (lf 7453232278088559411208) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 123157517230134) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 8855337969871575646252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 1053967671760863332) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 738667310608580620) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 1117018061242564708) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 1035947773143072820) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1103473178103300116) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 891794095985967124) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 125354526933016) (lf 14966579355) (lf 14966579355)) (node (lf 12819259547) (lf 981894682815037504) (lf 12819259547) (lf 12819259547)) (node (lf 15504007331) (lf 1103490773510832196) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 882806693040783396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 819738704125280280) (lf 7674737355146901635140) (lf 9740205143286557491204)) (node (lf 127005875298467) (lf 16644276344) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023060679) (lf 1835226) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 936849886690279432) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 13422362635) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 119858311184428) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 128657893867626) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 891789697939456012) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 1035913686403563544) (lf 1253401) (lf 1253401)) (node (lf 1098979476296204436) (lf 1080962875072053300) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426767385) (lf 1103473179177041956) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 7453232285785140805654) (lf 3162391) (lf 3162391))) (node (node (lf 15101075609) (lf 1026943870544150552) (lf 15101075609) (lf 15101075609)) (node (lf 12953575607) (lf 8855401031261475225664) (lf 12953575607) (lf 12953575607)) (node (lf 56631493189671) (lf 5534653800828964536328) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195211) (lf 855785095410728998) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 101166210547750) (lf 548869)) (node (lf 1008911880251736208) (lf 8486529178191163850776) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12819292335) (lf 1053962172457893952) (lf 12819292335) (lf 12819292335)) (node (lf 13208400238163494748198) (lf 7674476113383164837896) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 13490069641) (lf 119856969113624) (lf 936857580050448454) (lf 13490069641)) (node (lf 12416589991) (lf 1080981568782991446) (lf 12416589991) (lf 12416589991)) (node (lf 7896134315035445444742) (lf 16644784248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61030076833871) (lf 7305793433487435923464) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14027202705) (lf 1035937874518523976) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 1026915281496997932) (lf 12819226795) (lf 12819226795)) (node (lf 1513271052884049936) (lf 8855473108646722584676) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16712130743) (lf 8781559983183671934988) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261056275853262868) (lf 6715389545532692463640) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11437512784544503578662) (lf 8486367065097252634678) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 1103489671851704356) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 7674611229068567592982) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597575) (lf 3506533) (lf 882798991359115306) (lf 1597575)) (node (lf 15235080355) (lf 1035922482765021228) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 1080969472141819968) (lf 5033730115) (lf 5033730115)) (node (lf 16711999717) (lf 5682272789415183171592) (lf 16711999717) (lf 16711999717))) (node (node (lf 1206988890464952330) (lf 126454307283046) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 10994466657705893576714) (lf 1117024659453182064) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12101460473106039095304) (lf 15436071014) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 62129856716849) (lf 5534689831825006821388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 15704342539) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 105565196386356) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 1103458883646619656) (lf 14430134467) (lf 14430134467)) (node (lf 17181868268) (lf 6493947549655459119124) (lf 17181868268) (lf 17181868268))) (node (node (lf 1270031589404983306) (lf 981884784525885464) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076653869361651925158) (lf 12214845494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245099679) (lf 1103512761730449446) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326247) (lf 909809594007109654) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 936845485422542896) (lf 2483200005)) (node (lf 99517413499043) (lf 1026920781068402742) (lf 99517413499043) (lf 99517413499043)) (node (lf 4899512387) (lf 963880279876485192) (lf 4899512387) (lf 4899512387)) (node (lf 61030076801067) (lf 7231817306008113594376) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 647215) (lf 12080734260) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 7379562415175108132908) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314768067) (lf 9150639020528540401750) (lf 129207314768067) (lf 129207314768067)) (node (lf 974947) (lf 6272568601973985820684) (lf 974947) (lf 974947))) (node (node (lf 810731505810817156) (lf 14630871166) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691421747) (lf 15033860148) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1103464381473275916) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 828759098391920660) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 109961363914776) (lf 4228112411) (lf 4228112411)) (node (lf 106115288703129) (lf 9150611981338590085174) (lf 106115288703129) (lf 106115288703129)) (node (lf 7181492323) (lf 134703329247300) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 7231916395095520575514) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3416479) (lf 1071965575314260038) (lf 319495)) (node (lf 10846928735012479320070) (lf 1035937875927810120) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151028807) (lf 1053952272424058952) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071986469458690218) (lf 7305676339897124077576) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7600842271574581133446) (lf 900825483422728199) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 126455380754476) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1080992568060018794) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 7453250294686092181516) (lf 2040053) (lf 2040053))) (node (node (lf 100615582834835) (lf 126452897923174) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856932) (lf 1035951071677956148) (lf 169328347856932) (lf 169328347856932)) (node (lf 1108007568553853078) (lf 1103496267847827476) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178765) (lf 6125012669280108625942) (lf 3178765) (lf 3178765))) (node (node (lf 15100797085) (lf 10201579544) (lf 15100797085) (lf 15100797085)) (node (lf 11946770586) (lf 117660629778496) (lf 11946770586) (lf 11946770586)) (node (lf 195719848542276) (lf 1103492972668338246) (lf 195719848542276) (lf 195719848542276)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3490133) (lf 7674728331454972461094) (lf 286739)) (node (lf 2617548835) (lf 8634112137980363456536) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028272) (lf 8486529200181396406336) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911015) (lf 5682263782215928414216) (lf 16040911015) (lf 16040911015))) (node (node (lf 106507) (lf 1116976279532273688) (lf 1071965570348023878) (lf 106507)) (node (lf 1368201) (lf 125359359230052) (lf 1368201) (lf 1368201)) (node (lf 8486466157489704943750) (lf 15705309290) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192090855) (lf 7674737322161552801800) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5570207763) (lf 109960223506504) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 9150666019036560490540) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353737) (lf 9150639028225121796196) (lf 132506252353737) (lf 132506252353737)) (node (lf 1117028512710705334) (lf 6051207677487115059220) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10268893333) (lf 1008900884731887640) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957927) (lf 8486403093894271664182) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410617757850) (lf 134701180977188) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277083) (lf 7674638250666331865110) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3424615) (lf 1071950177185234986) (lf 1335443)) (node (lf 1351717) (lf 864790094971142196) (lf 1351717) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 15034024008) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1974503) (lf 6493929528659879837704) (lf 1974503) (lf 1974503))) (node (node (lf 702640716170477700) (lf 131951865454704) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745468587) (lf 981883686356418604) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 136355548954736) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175194349) (lf 6272559594774731063308) (lf 16175194349) (lf 16175194349))) (node (node (lf 3556941843) (lf 16643981323) (lf 3556941843) (lf 3556941843)) (node (lf 12953460909) (lf 8486367063997741006900) (lf 12953460909) (lf 12953460909)) (node (lf 5973368901) (lf 1103475376321282056) (lf 5973368901) (lf 5973368901)) (node (lf 1720444884563509310) (lf 8781343814799604269076) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120407060603027) (lf 819738703521300504) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 963870384271835190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708908190) (lf 1103492970789290026) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260715) (lf 6272640667264605274138) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3473779) (lf 891817192172601406) (lf 11074084997)) (node (lf 15369347237) (lf 100066028142646) (lf 15369347237) (lf 15369347237)) (node (lf 6778560517) (lf 1053965471529648200) (lf 6778560517) (lf 6778560517)) (node (lf 1630363545428901930) (lf 8781343808202534502408) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302673) (lf 1116991672695062580) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 8855301941074556616748) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053962173196812426) (lf 1117010363788755030) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1666396739890462770) (lf 8781325796003048243212) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 30238247673875) (lf 126458870685798) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405331) (lf 131953475846196) (lf 3691405331) (lf 3691405331)) (node (lf 103367511405016791359471638) (lf 134702523580428) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326211) (lf 8781442893991406600212) (lf 3326211) (lf 3326211))) (node (node (lf 6375858207) (lf 8633977029991542095896) (lf 6375858207) (lf 6375858207)) (node (lf 136901614280857) (lf 1035927978309894198) (lf 136901614280857) (lf 136901614280857)) (node (lf 7181459491) (lf 16443179096) (lf 7181459491) (lf 7181459491)) (node (lf 3522869) (lf 101165405241370) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3441023) (lf 1071971072872398928) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 14362574934) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 15034138710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177963) (lf 828759097586614280) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957261) (lf 963875882433953856) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 8855401020266358947884) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1053967672163516516) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 792710506137124876) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782145171) (lf 136347898544139) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973740181) (lf 8855464075059188760628) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401625) (lf 1103490770423824406) (lf 5973401625) (lf 5973401625)) (node (lf 3326221) (lf 8781343815899115896854) (lf 3326221) (lf 3326221))) (node (node (lf 12953297049) (lf 8634040080386325397528) (lf 12953297049) (lf 12953297049)) (node (lf 69823350956087) (lf 126456722931776) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906676933) (lf 1103512763877933126) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 936838888352776228) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 891803991590617126) (lf 1106053)) (node (lf 3422871587) (lf 1053925884144992280) (lf 3422871587) (lf 3422871587)) (node (lf 12953575609) (lf 1026926276613275712) (lf 12953575609) (lf 12953575609)) (node (lf 131407143526567) (lf 6493920521460625080328) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 98966516621364) (lf 1155211) (lf 1155211)) (node (lf 1515685) (lf 1080989265364385892) (lf 1515685) (lf 1515685)) (node (lf 40136939708425) (lf 126459138850916) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994799) (lf 7674755336560062316552) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5570256915) (lf 1785867) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 100067638165556) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322158224) (lf 1117018060370149476) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161176) (lf 828744804740546580) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101715094462601) (lf 7084360455804573614104) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505339063) (lf 117659958689846) (lf 135802505339063) (lf 135802505339063)) (node (lf 1576312102153994270) (lf 1103478676869480486) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3195173) (lf 936849887629803542) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3441003) (lf 101166881636400) (lf 1089541)) (node (lf 55528894341157) (lf 1026919681556774964) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235326147) (lf 131954818023496) (lf 15235326147) (lf 15235326147)) (node (lf 1974501) (lf 7453160220494521352200) (lf 1974501) (lf 1974501))) (node (node (lf 253969) (lf 119858310512647) (lf 253969) (lf 253969)) (node (lf 11745452195) (lf 7379517379178834346028) (lf 11745452195) (lf 11745452195)) (node (lf 13490495625) (lf 119861129756758) (lf 13490495625) (lf 13490495625)) (node (lf 16175194321) (lf 7231790286609372577804) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516339626131) (lf 123159664713814) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 864790092957876276) (lf 132504104607917) (lf 132504104607917)) (node (lf 729157) (lf 1103489669972656136) (lf 729157) (lf 729157)) (node (lf 17249018049) (lf 738671708655091732) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043492070650799079562) (lf 981890282084106264) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136901614297269) (lf 1117012566570106934) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321425) (lf 1103486374122078256) (lf 15101321425) (lf 15101321425)) (node (lf 3391789) (lf 7453232287984164061210) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 891820490707484740) (lf 13221601413)) (node (lf 99517413499013) (lf 1026926278626541632) (lf 99517413499013) (lf 99517413499013)) (node (lf 125357748953282) (lf 8634103157169387765832) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407546245291) (lf 828753600028393480) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433739) (lf 12214919222) (lf 1433739) (lf 1433739)) (node (lf 130303739125901) (lf 981894681472860204) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 136354476015736) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 7453178237092054122508) (lf 2007219) (lf 2007219))) (node (node (lf 47832447000599) (lf 1035953267681312868) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 8855401024664405458996) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 134699570364428) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 101165002588180) (lf 3547567) (lf 3547567))) (node (node (lf 1826975) (lf 117657945423896) (lf 1826975) (lf 1826975)) (node (lf 16711622809) (lf 1116992771602710582) (lf 16711622809) (lf 16711622809)) (node (lf 15369789603) (lf 1103490773108179006) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 828753601907441700) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9739988966106397196292) (lf 117656804573195) (lf 891817185730150462) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 15436316774) (lf 12282355879) (lf 12282355879)) (node (lf 118210990497987) (lf 131955757547606) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175177901) (lf 8781442887394336833544) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940489) (lf 1116998268757737483) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 1035947772606201900) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 126458870612070) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 1071957875780075532) (lf 8523800679) (lf 8523800679))) (node (node (lf 7896026202252887867526) (lf 10470227992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098979476296319124) (lf 1035926878798266420) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120901705) (lf 1103473178505953306) (lf 8120901705) (lf 8120901705)) (node (lf 3260687) (lf 6272640665065582018582) (lf 3260687) (lf 3260687))) (node (node (lf 15101075613) (lf 123159933288472) (lf 15101075613) (lf 15101075613)) (node (lf 69823216672799) (lf 12885934144) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074083391570215076) (lf 134706147213400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 765703202024013862) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 999890383050309670) (lf 1597573)) (node (lf 12013838499) (lf 819749700650844204) (lf 12013838499) (lf 12013838499)) (node (lf 17248559281) (lf 8855491103254022799424) (lf 17248559281) (lf 17248559281)) (node (lf 131407143297191) (lf 7453151213295266594824) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 1277959) (lf 1155085) (lf 1155085)) (node (lf 1450121) (lf 126454307209318) (lf 1450121) (lf 1450121)) (node (lf 48933703852101) (lf 15301853284) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080995317913600174) (lf 936823495189987336) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14161191059) (lf 15301927012) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 8412535051706494795828) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069898621072) (lf 9150666053121420951658) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1153058410315284664) (lf 8781325800401094754324) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828746454143238280) (lf 8486313005409049673752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642841239) (lf 126456051843126) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195727) (lf 1103490771497566246) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 8781532967083465801750) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3342703) (lf 7674737344151785357360) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 98966516514868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161633475) (lf 8412679177889687191624) (lf 14161633475) (lf 14161633475)) (node (lf 1974473) (lf 6051225685288554807304) (lf 1974473) (lf 1974473))) (node (node (lf 647179) (lf 1116987274916986924) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 1008906383632285740) (lf 1417261) (lf 1417261)) (node (lf 1486230763019452426) (lf 8855464093750886432854) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17248952529) (lf 666609716570521612) (lf 17248952529) (lf 17248952529))) (node (node (lf 99516339626117) (lf 125358956118027) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686353) (lf 8486403092794760036404) (lf 16174686353) (lf 16174686353)) (node (lf 1531272257321074708) (lf 134699301928968) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1157561459784024256) (lf 6494019607249497178132) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10537312397) (lf 8633941001194523066392) (lf 10537312397) (lf 10537312397)) (node (lf 12416639129) (lf 123157517156406) (lf 12416639129) (lf 12416639129)) (node (lf 1859683) (lf 134701986283568) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 7231889373497756303386) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 1071964475802632260) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 105563586281536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125357547602052) (lf 8855473093253559795784) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407411962027) (lf 7674593206973476683784) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 1026920777309929483) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907620) (lf 900814491930394668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 1080989269525135460) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 8781388846397831544844) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 125352782102539) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 1053962171652587572) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951430) (lf 1103478675661520916) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227913) (lf 8781541973183208931348) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 126454038577176) (lf 12819095703) (lf 12819095703)) (node (lf 12819194011) (lf 8486403099391829803072) (lf 12819194011) (lf 12819194011)) (node (lf 15772442819) (lf 1103496271069052996) (lf 15772442819) (lf 15772442819)) (node (lf 3408193) (lf 891813892295540772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205143287027277830) (lf 900803497418096664) (lf 891820484265033796) (lf 9740205143287027277830)) (node (lf 8486322024707295297670) (lf 1278078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393151171) (lf 15302606948) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129856929895) (lf 101164197281800) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187977) (lf 13422911560) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 1117015864433901612) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1117024664016584816) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 8781541968785162420236) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 1053928084913078296) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 7379562420672666271798) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495359512) (lf 1103475378200330276) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211543) (lf 7674593214670058078230) (lf 3211543) (lf 3211543))) (node (node (lf 15101075601) (lf 1053965468308422680) (lf 15101075601) (lf 15101075601)) (node (lf 12953575599) (lf 9150548936441364922432) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 5682227753418909384712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244363) (lf 882806693175001126) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p32008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177c01a51d380a644a28adc0f122b544ee03681d3032605ca76dc2c305823b6a3d5d13b0f5543262db90c8a3a3012c07b9128815f025c07c80aea39f17cc22d448f80e2123a3ecc7810fb147362d785b1230314942c7478fa3021e3a8e5c1050a3147260e5911c90031f74400478990c61e228bac08f01da0b1c02180a08f4b00548ba87a4a38f02640ee91bca38b01bc0e9839902e5470e0e980e68eef11f42b244b580a212d2134c06704d103263bb80c8a383012c07b912ca32b00548ca80a0a37f041c27580e6a37b041c8ddc4ed01cd46568ca876aa37300c422f51b78656039a8dac6a70a0546ce0499160a3631fb43ad51af8f161fba8d6c3bf074d46ae3528518a35312cc28c482d8c06213441651a788564642899d13301914436178910ca3431fbc3fec8650ff944d604d82fd01cd1dc603180c90ee2218c3ad807b000a443a19cc33901cd166e394859a8fe3032489a815e8eeb03243b8877510c6214c3ad87f1234211b2268c09d09a1469603782ff01cd468e2508500a343001c03d44cd813a13cc266519f870644728cec38322c1029601c80a4a3371d7c3d6519789aa018c2159196a333018c8cbc49b08dd448e89180a0a22b4454064517780c600f4108917705591dee3bd80c8a32b214c3a343fb8e520fea8c9c0c90ee2218c3ad807aa3231924260518f8ebe201a8c6c7710191443e8878268909b219c42686cea313018c8c4518b8ebe1f0203fc06300fd462601e8076a283018c423511d80c6450440d87a504ce003c002911ca283018c3b18785228144ce899826c8fb720ec3ed514f8f021e32890c015019244843a247b190361ec23fbc7dd0fed448e8a780c88ee71dcc06441a38192448c0d15187a2f6104a8c2c06301d6028403c91838ebe1daa153c093054d460641d87aea2ff202c3ee876ea2fb1ec440d876ca2f721643f05179826225fa8bbc7b1002a45d640d874aa2e712b428c485990b621623bcc77901912036433880ca1bf18bc35147a98f52437c18e5171853a0e9a8b7c281074d45b687f8366a2d71bbc38a486990d621a4397516989de039a897c0f7225d459e03681df072a05ca8b2c2a9019244843d5516390c61ea23d0c8530f411d7e429875ea2b7019c8ad516180ca032489a8164a2bf43fc38a515d8f5644ec18f50dd809a43728adc03b00ed440688087148ed321943b447bd8f7a0c7a058c09701614566850881ea22f1b3c88b881ea28b024c0338215228a0aa48abc79f22ab21943d55133a2661e82058c0fd0161454e0339144a2a30274266514f8ee2218c3b3514d81da0b1c18f512f812e012c056479d809601340e0474d813a13a426647438f3a1e943a1874d0eb61fd4897514b8eea0322897d12f00f5452642987f0a28f1e9440d87f4a28b085413451438856152c23a514180ee000c0ae513f81420c7489ec769227721943df5139813a44de27480e6a26344c4064478190a61e0289ac7812267214c3ba51318eee43640ae47c38e9a1f0a897c00708dd44b604b80b08efb218c3be484780ee0324423875aa25720ec3c744a98952116a894c097015d446688c879ca24f07140ae512590c61e723c5c8650f151fb643187eca2471e2c890c8650ee5445688a8778a23f04640b947838f0620ec3d1511d82ba01dc88dc77d2233218c3ad511790d6212a88ac26722271d343d2511190da20d64338834a21f1e94064874d0ef1443610a8266a2170c743dec0c90f7a211e43187708ea71d4c42351098dde1d6439650a584a6438a3ebc6ef21491d5e27b85bc844f1d5c3eb4225844a089c37247598eb221a2883c16d0755441637887128e5f1bbc39751038e2e44061b490ff90ae1f2643387c8a1f71bac87d475190b21d443f0840e8eb31d6442a8716a1fb0c4420750fb86a20dda1dec7070dce1cdc1de871ea1f31bbc38b50f7843e00d287ac6fb0e5d0f3e09d83ce8fa321ac3e843cf8dce0d4c1e783768f971f2c20887510fc143ce1a383688f0f055c1c447558eaa1e1a408c86b102143c61f183e506be0af21a0c85b0f950cb61a0832d01cd178e01780310bc543be1158309057943b618d8412a1d70c1415e451f90d221ac42045158a2a034c28f43878df60fbc1c350e9803600c422c4ef99df20b1c81e50e787c60f9c04d821d060e0af2095c5590aa204aa2b3c4390acd439604e84f108721342871c6eb078a0dd2870c79d21bf218c3de50dd80d603fc0cc808aa1b71fcc86cc83b0f05435e24490d58c12184437250d386a60dd2110c0d901be00d210fc21f04421b92868c07109e2121a867c0ff03a6064c10050cd89f6039a865c6d90dbe158a864c4ed03ae16aa863c0ff03a6064c10150c5831e082e08c8142840b082c0678204a18716dc860c4ed0a3942fe0818342a17b14043f68863100542ee18186a08acf027427884c88ac3159c36d8560a17316ec39350b5813a10cc85a45ad89d601c42548431091116a62d680e30b5142de0eb85b709da16ba25ac06b020212d404550b589d21322859c5270a521b8c36a8375216309741248034a15f1c542f490ad90ae20864338820a1571b8c36d83bf04f60eaa854c6e30db607640ed83a8a14f142428880e6a14b1c5439690a390aa42864358868a13f1bcc2ba8716a13b04a40db509b8dea1c5a84cc7170d920d9a84bc223060a09fa84ac3170591) (ReplayFast.packedGroup 6 0xf8a94fc70d02da158a94ec1b10b154a6e42b8716a5331cec3935295a52a0da294bc5d70baa00d294ac6c90e2d0ce61948338a5271bcc948c717251f45ec208528d83ea079c07342cb862e0b2a945c3eb08214a2615a8666a50f0ad41f05285843a0af2941c095012649f2940c859106d49fe1978420a4fb170c328527b80ce1fd48a491132296002c1345279812a13843fd5277812e03e4073527581fa015c8945235820a48d2939c4f70b06039a938c7690fdd3bb607980eb01e23bb2932c46f0b5746c403d458389ee07442a892650b0607d42d551bb83ae04148dd50db80ca152c42590db02c949be2ec8664a4db46c403c503ba4d64104251903aa4d7125c24e903ca4d33c1c2ff8efaa277048489d52678a4a1622932c583213948060e5838302b93a76178821522b648043ad47b38a4a16742c445058f5a1ecc8a4880b08e614142fc85ff0d4a482c74e51d985e208548ec521d8ce24872931c0f501da3c028f1c76922aa478a8aec2c104224572930c05722594456048806705ee071c88a525f83a61064104525d807a01ea8eac5e123a9496e018811d023e123c92cc6150c361b9292bc3010685495671b81811d31494e21e843b0dc949463fb846c8347024c17981a28e971e6c3a5459990321662927c43708b1107e20f8726a49b13ac244520583aa4812925c20f23124464133524986a20dd2923c4ab091149162db8208a4870afc059524180f248fe8c180a2a47b1d9491dc80b0a0907860f08172a47348c420551c3865e44ba361c06d23851af636186bd0e4d48de075803900ed48d62db8206a467071c0d3523186b20f9a917c67705c548b620080e6a37b0c040f191bca457078c86652298286052c08e8374a44f1a8434f85d90cd54896212846c8d231a4407352238ea61fa2910c43708b9487e27d920a885f10bc3f450cd861e433290ec5d30cd5486e16191d88f8f148c3e3521989d6121a90bc3670f921f7c207474982be43643a4521589d6145a909c6bf0d761c9a908c58f0b650b6e16d8726a41f00cc22d520d8a960592905c30f0d414826017825ea3cb04dc12180349d37134c26c84d709b63a6c7468e9d03c601c48f2520782be453c0d34edb8862123a702c2c31db60a547025205837e066c1005203842a48068b182aca3ff03c48ad807700723aea8fec55510c947ee2a085f9091d1e3e0d3878f055947e610f825ea3ef01ec88c910c9ec33d840bf81851f4d47d63af807a9ec33c6c0c18f60a3e713e48f8c4310911463607884a52319477607882e9058247728f7c6eb0dce0f623e3c74f0f8d47b6086821500ce0ba404982c10f52011c41d82a90f5a1e643d08747047e08ec13385c9068e1bfc20887df1042213421485e6a3d719cc16f515d85d2457415451e9886212ac22e51e781f244b28f2c30f01cd478e050800505514786218845ca3bf03f428c51dd842200f4154919b00ed476e33982e0a3b302848be82a88f53024c16082110f5147160828202a37f138c2a1846ca34f466c03d51a38fca104221bc437086a1b928ccc1c90ff5464602a82db2259463635384db0a054616187840aa2cf459c09183e6a2ef0bac8a3c0ed00860b1c86b5145875a05d28a1c373227f01640a340af80a602ba1d6c70d074d0e961d286dd075944ce136910fa28e11ba3d4c2e90f51435e047913e90d7019c887486780ce44ca432c07121ad218e026814690b7024c8bb474380d21d0a429c0f32345214604a9190909f02548d3459b89ce166a425c4df228521260479184907f01c48df483d89ae4662052c08f014920ee178914480f7018c03d407780c601da03ec06300f901e6031807884cf019c13342a981260aa20d3c091034d11c6034847088df01a423740a1811e0282236c06908d911d6034847488e701a4239426b80ce09aa137c06704dd09b6033826c82cb01940b2415f80ca057a0b0c06502c1058e032816282bb01940ae44bf812a12fa051c08f0145029e04780a6855b024c15644c1812a1302155c0930555069604881a4905f06548e2482390b620ba409c85b10251f5642d87d4903b216c41147b790ce1eda3a3c8530e8d1e6642987988ff7218c8c6474190c61d023f3c8630ff51f963f387e48f9f1f9c3e747bb8fce1eea407c81d101d10be424842e9073212441c4831909220c23fcc8490ff1209642488248e9f21ac3a7483390d620ca415c86b10551f763ee883e902f1f7440b480b8fba202a40dc81b10791e6e40d879a903320ec40c4815907620523a2c8650e891fae43287ea8f2f21943cb46cf90a21b3a3f4c84f0d9d1d3e42586ce885f1fa421740158e9e00523a5c74b00291d263a480148e8f1d1c00a47458e8a00523a0c74100294436033910ca24f04440329126a1df026c87750eb813643aa861c1052185132604e84c886f31bac1bc437b8dd60dea265c09d0995133e04e84ce84ff01bc13f42bd81360af2244c071091105ce036817282f301b40bc417b80da05ea045c06b011502b604b80ac8167025c059417780da05da0bac06d02e917de37485f686ef1bac1bb437d8dd60df21bac6eb06e91c7e373871ea13b026484e41b7813206da245c07109151236038848c890f01c424350d38dd6434a868c43921a1425e0379096815f06fc05747a98f520aa28ebc06d03a606540b9511f83a601b40c7911ea3ab)) (q (ReplayFast.packedGroup 6 0x4bea08bc6dd0dc6105c0ea83db07ba390c8b38563230a16dc14e82971c9e392c7228e3f05ea03bc353804325d102c636e86e3082e07541bf819d033606542b1856509ee01c4981918507ba1f4c058809f022e159c74e8e371c92383c7218e4f00820bd4324930906160c047208e451c730854076921a9c6f05f40ce819b032a1b8c36e85630aca4c0c1bf81d5082e46141ee80b1013e045c2b38e9d1c6e15040ea84f700e21f4c1bf8417230a38e497c8e1e9c734be40e2811102be1dfc3fe91551c2a389417a864909c23b2271bc1d509ee01c43e98e371c1a38f471680411d9e42dc71c4ecf89c2192417a80ef01461d9c8b187e71d93130400982ac9d8f3e2c78f82271f053b1601c80a29d3b02c4075803902fa48fc03b4647a306028208bc1d5260902c60588647022d1f4e04d830701cd191e0be85410222481a298c0f100ed045e05884170dc61b740ca8563260615940cd819d0a620c2c08b453187b60dfc0ea83dd230a05f429893051d8a0c0408b453186be0d841ed81d507ba461403884f702fa025c93b83010fa63dcc01b80571c8e10bc03884f724ee0b9c0be80f10a6247340f8864700ee1d6c8b18e9d042a490c1534e9d9d923c92323cfaf1f763edc7d6864923b914c676386450c8e14c479146479d9e3a743238fbe9d9f3c948ee8f208c8f3a743234e4780e213dc93b82e700ca3ef47228fb11e4e3f2c7e38093042a042c251807d0eb6458c3a082ad084e19147638fc8885f383c726853b1c8d05660788065085e3ca47968f2f1e4a3cac791803f0946109c049821500f21d6c93c81590e8110be2178ec99f7e191e29d8fc4885f042c298915b0eb600ec0328093042a3a7421787411faa109c7e845319f7214ec7da442f812600ec08580650c8e19247db8fd322b60e1410a875b0e8214ec298842e9d8b3b4c76a8ea91bfe3b6476892fd1d39045e1bf930681630dfc0ea84170dc61b740ca85630aca01c427b819b022e06940588ec90f1f0c0420540b1a6061b7437181950aca01c42b184f7033a105c0ea927706020c1c7178f910f1e03cc7c78ec50162015c29d8f8c816316dc76782df01613b3e89686770a353b160ea923503761f4e02a86d70dc61b7410f809703aa0d847b9478f832a067436e86e30aca01c40ea856309ee49dc1808e2f00760c1c7c2830b1ef20b9c0be834507d60f747b5810d0b93024c10a806700ee1d6c892874122a6108c2e485f90dfe12241c487d3095621342148f8c834b075478a8ea7060249da08bc37f03aa105c37186dd032a158c8c293030aca13dc0cd819d02fa1b5c1a283eb2612035c173830b060e06947888ea71e26383478f80f11d8a081c2dc83dd0e4e3c343c781169d8b0dfc0ea8417230a3c7c03884f70dba1b5c1a286e307d606ec7868117006e00f401f8f0f1e32087c2188e2986c200d208bc077022e1d723c7c03d23223c3a08bc093042a019c03b875b224a454c2fc86ff0bf60e243e9884d022e1d142118429091212ac78c41a586fe4c0c0d2442d8862015c896867908bd089e01d806322b608543ad9163224a454c37f8389044e0ab404986450b8e43943c786491ede1b3c086842d0e811e3e7d385310d9d06960cd81950dc61b742b1856526120c1c18582e703aa105c8c2819d02fa0f740d28ec5016e03c47168e271c563b3c08682150f1d06961af836107ba0f6c36e86e3032a15942b1819b033a05f420b81d507d64c2406b82e706163b147148e2d1ed23ddc086915b0eb61e240d24f7f9f1216dc7c384a50d4e136c91e8f7c9c531b8c36e85630aca3dcc0be8ecf1c513dce03884f7006a10e48e681f1225138a636e86e30aca158c27b86e1006e01547b987ad0f5e1d7c8958f7f239a16dc7be8e271c5647b47144f7f89ee3b1c333866f0ace167428d8f7d1c4e04340d24f7da2b601e47bf84a51f013dce15692eb042a3dc2767c6dd0dc615942b184f702fa191476391cd03e244a4059803700ae015415f8ecf1c6e3dcc7be821123353b3e04986491c7a3e0c7b78f9f00c6456c10a810d084e1d143ae4ec789ee10e42654ec59bfa3b3c7638ec522b608543ad9163055a19143248ecb21ca4c162ce9304a613105c983c1d508154c160e08206a607105c0ea837f2603034420552ff85561ec43b680a0a5fb191432490e51dad4bee97982a71c7e08541418e408fe301943f852f98216481e0e29206a337456c8cd82a6a5ef085415352f580ba00d2979c211058a0a9a978c1831e8e0a8470b52ef8bb64bb638586e48f570ba418e87ab054d4bae174821105820aa2974c2c7014244f418f52e78d4e0c82972c1d9024205ea971c4f709194b0e27892c2a5c3193496fc3eb054a0f8296ec3dd24714b6e16c80fb22594b661fe835907c14b5e2e085e8a5ab1814969c82b103d488e91186aaa5a304ec1bb52cf84960dd2966c7370e4d052e292858a828b052c00d8144a5971a0439652c9860e102a963c66f0e4d4b1639b83d587aa1c7a961c43909114b062f392bf903a20da230c7330e4d115e22b801f08c14af602b843308b14aee3e78366a5731b842fb52b786a60f9a95ac25906f54ace1e3837ca56306c40e052af8e1a0ea2956c25306f94aae39e85bca5531ce43934833868e0fbc1c447b590661ed2953c70d02da0ea2952c2b507cd193e340864ea547174c33252a187d6) (ReplayFast.packedGroup 6 0x3b862e192c10c953b6633f85c70c953b56229845500693b4600d91b89d9b0fbc2084ec988420c443554ec7903a211274ec5c30bd23a6e95d88289d33025c04d867904b20b8a74bc24b05b93a5604e80990b193a3635b851c9cef42843964e738cd619b433786a09ce319f43964e6d8af604c48814e6b8bd239a641287cc912f025c04c81c08eef1c243bb487b90f604c444b47878e021e1a733c3d71c9d399633b82e09cc7170c2f44e5d84960b8a72ac6eb0e4d394e04e80992301393e382871e9c9b446c0ae422b845208ac3724e4b8dca08ac1f34e4981260ba43bc4e4789ba10ac23a91a109813916033820f0e81390e21892469c83138421585ff08e938fe04a84df0ff538f617b81cf229538e6107823a9c6f04f41be4e2f8dee1cb2716c1031c4f07540734e1f8206385e0eb80e69c2b416c250906c9c1f3d542508f509c1713e42464e058d8213ac28c4bb588221f7c3f087c910b242624fcc04f011521a64348854934f17b442dd0ad0e29069603681a4902f149494e45eb8b8617aa282c7d301ce02641f340a7814e0f641a981d504020a5c1bd81b925920f9a217d2810c990aae35582278ea62172058d28f2135029e0ea820104121c1439a871f044e02c437186e1014e0d4c1ee836122ce0a7432086310ac6159496184f7230a16743368489003e051c0e0809f134e0aac71b8bb485570f7415082ab1c9a389c0c08e0e8163089c38281d504121cd4100871f0e2215041f38099037206ec0d881ad23ae102c072830b06020c3c05885650ac21b7c29385b70c461e4426882a1085e14147388e2f1cca395473b8e171cea39cc2ff81810c92283a282c5411dda14144fc885b0076205c82590210c92411240bc817093a129481f48178afe205c03c485b9e923d3c3248f3e8a0b38e478a92f11e9910be0ea82090b6e102c187830106160b9c072885b085e14147768e0b1c0a406c7fa90131e76387c7724e059c0a47fc10a875b22c644941539153058649a2705c7111c16192470a8f5f1dfe422c847803b058612944244e159c5a424c785849b00723852716c49d0afe205c03f4e1f893a00ec70ac2c31091382e7028ee11fe63fdc01c842b09ba1274936846c9c0b1c4470290291e8240ac2528e0a9c0b1c44702902f1e8a1274705ce3f22b538162ff8a150d0218f45084505885e14147168e051cda394c73385ff13bd381603280950c92382c74a8e631c4a03b402082c30856085408591948a0b39a474b8e9b1c0a3a3474c8e5d24c6126428292f6885f38dc21792551c3d10be71b8e2d085e38543248e24885f06042174e2d9c5a192471e4e379ec238dc0bf81851f5619247c44e379c6e060c78986491e3d38de7a186491ec9216e4fc885b1c8200e401d8dfd9d7e060c753485b90b610bc0c08dfd1c5a010471b485b90b638746fd8e151c4a3884709800709ae03b416185ff08ea478c3f74e419c8a39040c18e429c8b05fc0c28e448f23132433640b18e0a082439a871f23ae1e442de8551016139167668e371f11390e7538e371e25390675f8e371e8538fe2bf8817902e1d9271cc17f030a3e4271bc0ed05864bfa42dcdfb1c2a38e4709479184121c142db84ad0ac6149c3188488885f38247308ea51cd63a640768041058619248ec422783aa4b220d2c0710ac1056608280f91d7902c638286e70dca159421e864110c9029e2a0841703aa0dfc1f586e3068a1b7405883db06a60f741b083d923ae380405381591c6e080410485630aca13dc8c2859d0b6e159c14b828d0c8218c4205848905ce007c21181470382027c0d2822702220674903842f0f22060c7a18f3d1e6e1ec410a85c985820a9a113c0f10b6e089c78e8f131e3e3c3c78d86a70c924572113c091021a089c7b081851f123eac7ba864910b5089e01d80f10b6e018c7be8ec71efe1d6c113874104223dc20d2c07107d638fc0798e411f0a06947bc8f91007604340c285c89c830444903842f03063d3271fcf8f085e3d2a71bc4171c0f07549804e0385de3fe26ffc4a509423e72217c10d02fe481a0acc37f082e02c40ea81591c6d10b630f827e82b3029c1bf84170dc61b74058835307b20d848eb8e0107ba0f6c150834503aa0fac2b1856509ee46142ce828d0c8218c42b3840b09120344173801f086208040a381c102b23db47868f691ed63d9c0c2822682b3118c2168f2d1e4e060c0ac442d88c605fc01d81591c8d029e1bf84170dc61b74058835307b20d848eb8e0107ba0a8436b81d5014e0aac6ff80f9240a082439a87270aca10b42174e0183aa1e3a155c09105421b74371841703aa0f6c1a9836105560824074810501f237f47018e011c0e01940e2819d05d244ac06484db230a382a155c41707b206842a081d50ac6159427b91850b3a0a5c32086310ace102c24480d105ce007c2188201028e070471f8e430222481c0ce87910f6244b472082bf030238547128e1f0c920aaa721ce331c7614ec7064e419d4a39447358e990c924baa71fce2f1cea385c0888181240d029e05886e10dba1b5c371841703aa0dfc04f80a7034238fc1ed835322ce0f6439a85630aca46142ce829d052e18e431e85670cda1c9c16e867a9c7f0dfc058841703aa38de9808208833b071408bc111034d029e1508117082e075410480e902060f6c1ee8e431c8a0b0c17480a722fa))) (q (q (ReplayFast.packedGroup 6 0x386c24e8f950a8a24da70dc591034a01c4037806d20c63e6480390730a9617fc31789389c2738340389153092201bc0358027002e384c831849720b6473c1514e1380e21244251849d20ae37248484e0d8b6a16440d2849101be0334038806b1c1a39ec73f8543092a39e428c806f00d6395c0388e7b004e005c35b845b1eb63a0a706ce0d207e066c84992129c1b16d42c881a50922037c066807100da01ac70e8e0d1c46152c24a8e1b0a3201ac0378e1300e2387401380170d6e116c7128f5b8c4a459a2fec0710bfa3d8c7ad45fd80e201ac2fe8e1ca2cf17fc49c51538922037c066807100d60a7483c91531cf639fc69984950d7a39e4848851ca2a741e424880df019a01c4360851d22a6418c6e484a32122415a8a9d0790922125c24e8ea120b642467e990b8a0f301c48ec9079093a422624d906ca0f3418c83ac4a520c13a4e6f584a31bb937a62c881a500da01ac71d854b126d252e14e905a8b6b3a4c6f485b51295412610a886a9f7f08dc1b68fa59cd217b22dac491092e127475085b522ce3e92750cea11bc13e9624e84970936124401380171be63efc8404de992963a4c2da849100e2009c00b8fa52092128c252907d1bd23efa824c0710922009c00b90871bd612847df907ea0870bc48a94fd381be03347e985189f4b3a4c4a585b71f4940660669018a07f0334248901981be14627d2c49101be0334038908d1bda129484590888b6b01c47d2901920ea40fc2da829d208540fe038829d207e129482050198936127480c85b5205e41b280cd071053a41227d2c7390922037c0668fa5093612742dc851921213e96038806f20ea3e9480c85b51f3541d68319065094a16d48304fa5a0f20bac7d280f100e241d414b8feca0eb060c25290750396467a83ac7350e7a037406d807120ea102c8dc91ed077e223a8dcc3bf112141e61758fa501e21cf406e80db00e241e40c184a524960dfc1c1840b20e93e96038806d1f463e9425285b51f4141e62dc908ca0eb41d42da90789d27252c248807100d63a4c8dc91e31d223a3c24f8e870b7201ac0388d3923b9478e0358e930922009c00b91e31a7e3a7c2498e8b0b723efa8f1c06b1d26124424c84951d1216e48f151ed90d245aa8f1c06b1a7a477601380171f7f3efc39351d980e201ac73d8e7f093239f28dcc94b0b6e3a4a8cdc4591d0d46563cb87bea32319dc393517da2be43ca750c027002e1ba422e4e9380d601c47498ea309323a846a091678922457606f80cd2115424e01180170dd6051a814c1b11eed3a9635d85189297457474089530922037c066806f00d615dc8148e6120963a2c249844d1d3e252c28e8e8d0c4a3a944a750299d02254c2bb915d0922009c00b8459092e126c24880df019a01bc84090112052424c28e515d9d02254c24880df019a01c4035904b0aee3a4483f84a1089a421c4a586370a393e1e3868f86a2ab036c06680710336080c10481bf081a45dc77e510390ae1f248794f9b80e201bc80b8f9b20293fae7f684a51fd53d6e7ad84a51eb9424e2ff862f129d3d8e24e849b1ec5422e9098518a0971244710c027002e1162300c74f10a917f671184991c41053e3f9914921b2452c004815e822b1b7c36c856482270bac03087730ef23df43a291130c0217f4089811504ce1d3c0a788550e26223a822c2f7233d40be14e9046a05709a41bf8fa69e1301bc80e82eb01b603340be8203041206fc20691471e1140a68408e8d2109406e3e4836ca02700e44234ff9892e41627fbc4911f1d3fd679287189fe71bbc3954fd5841e3df27e9c027002e19d422d4fd1885612fa7e5c7c906cd3f262e085e69f8f08dc2f64fbf8bde116a7decfbb1cf51fae009800524c9114622887eb0eb9053e0a9814f22413eee24d84a120ad3ee63ad87ed08d93ede93880a29f6b19e43934fb1a3121d6c13287fa9f5f0d1c90b4f9b80e201bc0358499094a396a740ce8107ae3e6a7d6ce9b25ad3a96038806b1d4a17fc7484faba3160c7a7d3c0db00e201b47d49087070617fc83d918521253e6e7cd80db019a0822788c0df01b601c403685b11f4e16ba715c06f00da01ac7d58e2b030a3c427d5c06f00d6060c0c08e129f370f4c740c06b1f563a047d5806d00e2158483890651f3612742a3864112013eae06f80db00e201b42d885af0e0a3e9e29285649f3f09bc3c181649f1f037c066851691e723cc1f789669f1b103c7c5c7e510e53e263e483689e533ca443c4f8786b20eba7c2c67904b23e0e95c83749eff01bc036835107553a3606f80cd1d193df6175886a8e871d0c1344f798dbe1b8c1164f7786b20f8a7b9c425092a11b27b8c20f1edf0be41344f6d88de031c1344f6b8a023d9e8fa88068097012c07b808a9ecb08842444f6189f212227afc5d90cd93d3e21984c887f7073c17d83fa9e97071408881649e9301940e687789e8b149c7a1c4410dc93d060c781749e7f16142b34f3b85e209ba797c1cb02c93cb62de81a5214d3cae51b813112f53ca609888949e4f01b40ba802901cd3c9642b88210bcd3c8e2e185c7192d3c8638686e49e3f1cf43934f1d8e0e0f0438f4f1b889a3c662e185e69e2b0ed487d4f138a4a162496185689e1b3c3441285e90d8e1b2c38a90ff06d53c363e6885d06d61b2438a4f0b83aa1f4a77fc64b22221caa776c70d0abd) (ReplayFast.packedGroup 6 0x313e2bb8c4ea4bf1b7c36c855ea4b71a0c88443a9875249560ec8121036d1a7e27a869ea2b70cbc8ad524b8dee1a0c3954e0f9c1e386262fc6810d0a317a67ac6810d0a33d24c2c1311309406e80d8856a48f00d41b092438a521b92903c5c3240e3c6a4b9c13112e5385670a8e7ea1af0bb486b44618dce118291ec6d10e4d48d619a82e4a4371b9c966521781c20822903d2bf0ca14816205819b075521a64348716a40311a430147598d021d628ffc32f05c9317662e8c62a3eb1a048845103a206426a8f2c83910e21cb28f1c85922d547763418e2ea3b3074407351cf866e38d28dcc31105c9466e12785f6a3234a048825167889a269a8aec6ef215d456e12782e4913b018444e5155a502193a8a9cb730d0a2df2896c3090d3d3dae0798f6aa24701c493950f584a247920d1c1c70345435e07690d68e3b1bdc38e50ef81ea4b9a71ec0671c79436e0e690daa1d713e492d4ea58de63a92746c0971d1935be3398d6ea19b040c92f4e39807a38e2849c0ef014538160838e049c5b0c04716485189c22142427c4dd109d166e0e7859a909701a4425484980722122719c4d51c651ec60ee87b09e83074c7a0442d861a10b2848c3ef21e9422e0f19184a107075c91a507b878a4ab283cc0eb014941de1a983e0a09719c4951503f8e6a393a78ac13b1e2940ee32f90eea05f3e6c7fb912ca05718bc31f8488a0334544265843f25393fde00e801f1fd70af407284ca9fa717fc3a14fa7836216327d0c1b11f3b162c37183e69f37034406982bd0066132a7c7c4fb1efb0c240734f6f8dba0f827b1c237059922e67b188b90ce222f27b1c6790ce625627b0c359074d3d6e37183aa814f105c0534f4986a60f8a79dc42508e11fae27a83090cc21a723a1c7eb0e853c9610a8f3a9e1301640a44ea58ada148c2a74ea18dfa1bcc37c8d1c9d273174630867f18cd3176341868118b90b3e1f382cf21cd3a3603580f721993a163c181629d03083c17b82669cc3013408c8191028539262ee80348eb31bbc3ac4e358e761b12719c427097d38963068f609c43040425c808a9c3b07c494685a302e9088e11190ea9c371ce48c84531807614c234dc01f1e8a0d440a3421b843609fa34cc69901ca1a6a6b7c2b505bd254e2e092d70d064b524a7c49f01de135c2b790bd1ee5252e4038500926f014425b808a9223080c78f820091bb1bc42e08f250e29228e30087148d7f17fc7b7406180c21afc03688a3093a125c8258f9c914701b403584911c7612547108e328eb31d6439548898f3e099a3d8c585036d044e15387b11c91018635f88a3093612744448061022640bc037901d02fe042c078915b05d61d6c3be9125052e48047f7907b2496083c20b902a9113412c44485b7034a0184451817f0d7e125c24e806f2022420c4a58e1b24d5222624880df019a145c03088a302fe1afc24d8497093a044c2489081111201bc80e8027002e11741e883bf0c5223747d3894e91471afc4888495093201ac451904b1d11228e030891103021afc2a38d6f126e16dc0f881a5114524de49b807100da15842c88e810aee254a6b7c07100da22142b085b71111244603586bf12223a7c249904b1d15244624880df019a1afc488851700d616dc0d28ea30a9622140f888a2922301ac08986bf00c2124406d80cd02fa412c74584931d3e35bc10485b7034a3a8c2a589109adf38747c7411380d635bc35f904b022639fa6b7d04b1add38360e6854b02bd35be35f8497093a416a35fd04b0d7d24ee163820f05d6451c49d840d0ed61e643d08e3904ce0d8c1bf83d88d7f35bc03886bf1c19388e18b84128d7f124406f80cd1d4a1afa70ec1fd03ee0f1479446bf80e2124474986be9c2707240d346bf81be033435f4e0d9c1a1294251907c9c1b41fc25090869bd3072c8224d6f80e201ac0308e910922009c00b807100d614ec8cd46558caa132a49dc2c70141232642e871890ef083c133471d8d06180a2fec68307de38ba2dac6dd0ad10e160898e7b0946415a089c49d092a39e203ac6f30e2d01862da8591034a01bc036806b22a60e1483c85fd00c2044c27180751cea3a7c71d8e6101ea0bac2a58877052e3d247289113041e099c1bf83831d0a37a470e85bc80eb044c2c881a50a8601d2089c07100d616440d2806d1d2238d42a28075926e16f438e819b127615f44424061a0f216440d2807100da01d403084a51f42060c2a2819b110901860388f9b0b2201b484390411f4603cc26c82eb039a0a5c7f5803d22aa036c066807100c216f439e819b040206fc77e808f058e448a03ad0790b220694037806d09c6127424d901d1f52411c14b81cd0a9603c470d8fef10ee05f403a820f1e123df42de84650e3a044a1c2c3850922383424e84971d4245721c2c49101be0334038806f070a367c84543858922037c066807100da0e146b7908a870b454c706849101be03340388385207636ec7e986bf8e4e1afc28c43859c1a124406f80cd00e20e140c18deb21150e161758e0d01e216d40e68e131fee16440d2911d233e0dfc1c283811c46151444283d7079624ec88088c89c4712440388deb20ee387439386bb2031387606e80db0e7a102a70dc4e300c207342a58877000703c417587fb0fe21d6c00180769c2738342da8591034a124406f80cd00e201b4709851d1d1a)) (q (ReplayFast.packedGroup 6 0x163480c8f9b278f038c10447e38ea61f8a9e2c3eb054a41da9e1c3cb25a14f061a990a4a77f0f1c96853bd8a4e1b929ddc68126b14ee60de837aa76f439c1ba53b58ad615e44f453b3828e479a9d8c05703814ebe340926aa5930f9c96483e2a75b0c5c3555379803a00bc9bc53ab905621029aec67f19ed3fce31c8ff2a67704c41b64ff3968e324c63e81b126ba4c4431b8c8f19222e6c1a386f5267632542c886811fe621b443787c910b20da429c8716a3c7478c7f950f1881643c29b0c5250e1a4d829aed35d19254ea627984caa74f132c2c7533b83624cec2c653a58b22205a9aec637191e2b9464a8c910d024d729adc68126b54e8e152864ca7434d5c1139104a73f21744188604a73b0efc883539b84221d1c3d682a6a73304c44e951e7a3ce07029cbc6810d514e5600e803308b14bb637485d125d94e4e2c89312a7230c5c3a8538ba716280a9c7c5770af6272a217c42f0e29180637885c70c0244129c6c5c70d0a19329c5c57918a14de60a39378a69303549a4538989e616c243fc06110fd008604c802126e94e1e71483e0a7074e0c2b6857718794e1604c802b269547267cc90071cfe40dc7ab905305ee0e0c0bf80f123914e0e628856b19754e0637786f50de22f3a2ebc5d7048a17da9bfc06111f54df62799364a6f7171c33f864ca6f34dac9bbc1d507c54dd61f183e5013638a29b9c09901360f929b8c1ad26954dbe9b785750afa30f29b7c9cb0ae227a2714c35f1c514db637a86f317054dae0e080f904114da618b840ea6cf0bf415e53658866132a9b1c6811fe54d86374835f0bae1b92970c5c70d0a4b8471753198e164c629afcf8d0e594d765f5935b862e4d66155916aa6af1a0c354534981c2078c8784f0d854a4d224d3c237134e14f4786531fa5b20ff498f535588d21c729a9c2370dde45ac7e5d0af10ae1b2c7e549a7846e269c7e38e9b8d923a6a9a8c1b9036d4d3e3db88568bbb1c2c2ee86e4a69b088c1f0427d8dbe1b6c13e52f986b24be408d83e6a6970f9c1f18307057909f613e8622a6930fac1f253478dc20f829a2d0ad0e254d0e02d845aa6831c24372532da65a17aa99fc6851fd64444717533d8dce0d6438386e4a39f19dc8e747518ea21c5297dc40b07c13ebe1f78fae90b7216c78c5191a3223faa8a8cf6f22a149c6098901a86530ca497d874d24e14c4e34286f70e554c361a3884d25354c0e13d930ca5f70ca463e52f986b20f9c97c81b686530ca433b933b14f24cfc99e83290cee4cec25e92fb268219d453a823714fe1bbc33a931314e94bee33a8a75046e170c97d9302a68318ac53e533f865219dc99d867714454cf6194867714664cee1148fa0a66f11a42b893370e2d4ce64158854a66f21744188602a66b170437890aea6670d1c37f874ea663171c3429200a1fb0fac87e532f867a1082996ce6906d94cae38583aaa65314947765327826225d2992c23722db45b484d53238e2e215c41087c90bd64c8629e836ca63f088c7b04e35867a38d298ec70908fa157a5b3cb6b0d0a2d9a98cc27b235939ae7358ff6a40b1bc438a43298652481498c531b8b86457298ccfa1146618dc7d08a7f14f24c6431e8a7ca63329d43778a23262f08dc989c5c3215d4c0e53f8feb14ed40be11b8ff7868e0d9a7a1c43f1e8532e62b68cb89fd7171c342864a84533fac7fb902f0446027480c81b1102e039407184c30442162c0e090f104521b6c0a38f41033607bc98d52fb906e20742f452058c7a4c0c9028a7925f6323a981ca7d19264bee0d887392625481625e82a5065240bc7fb8feb0c6e4bec93e88370e22481439d9315260548168178ff71fd64c5c111809d263240640d8881701ca038c26182210b16070487882290db6051c7a09204a6370eac205531990b20d0451182372133426429c836ca5f729d497d8c8aa62f28cc97d8b46a62b06c4989c7270daa162a988c35907fa0f8a986c70b1ec14bee0d881c121bf07c40a34feb805e00c47f5456980c2234a194d2fd25f612f4988930d0652437c2308a7314f229fc53e8a5325521bbc36b86e907c229d41f585c326261c5c2b6856914dd4c4e39c885710c220d43f2864b081e19f418886c505be0b84289805522514c4697e92fb097a0a942308a7314f229fc53e92a90dde1b5436886e914ea49f441b88590e2e15b42af8a6e86d739a41b5530f86220b7a7b7c4e90b7915a677685690abe102c7b7432981a2039419484cb05c2007c89450df8e760cdc98482df05c2015489480d101fa437a986c6e30b0e0f9a985c0fd225130063798c00a61313a427a86c4a60b14b40da858aa607216453e916b14fd4c0627484caa5ff0d6497752fd887213c426552fb8362162c7ce86d50a5a10fc15892990e4e132c39c80d301c6088405581c1027208228cdd1a310e516d6219919a8ad315a40ed81df0b6a0f9a2b4c3e107ca1b740ec8568a5f30d6420483e0a2db0d1c8b650dfa1be473a978c7030c454ba63848622a037406c38b52e78d96194296ac1ad03814b36071840aa5830ee41d252bf906e207478c52bb80c2243a95cc3ef01614ab60308908a54700c400f814699b71a1466d52798dce1cd439352738a4e00d28c3d1870e2d49c639c85bca4db0ccc172526b8df60fbc39652658e7a16f427f86a89147171c37888a2a4c7492c8f1d1e310dd) (q (ReplayFast.packedGroup 6 0x232646492ca96c72d8c2bc856f18892ffe50c856f1995270e5ff856f138533363408cc987de1f5a620c53710b5308e2bb857b13152ed62bb857b139d2ec60148e52931b15b42bd898c96f315dc2b68ad496d715dc2b68c4096c7274c2b589f295e32bc42b7899496bf15940f0855e966f125c0c44b318dde1bd45ea4b1d8362163a588c1e703724b22586c7351e392c2e18582a295a310c424545058a1a144c2824acd8b86192a397d3810e2508a61b581f704520d641a98b1d1d362d14397823715c51cbe8b68b988e2f055c7cc422984521c5c5d88c828e2f3be4641422984522c7438b8bb115c62c74114871717623224377931716891c5e77c8c890dde1c5c42b8855104220d48508f1b25c230b43168c8087872dac9644229963a3bfc11483c315f6339c5b08237215a1bbc67543c384522c7477f8f9b0e5e0f0c38c885715fa20d434091f511934b7c1e743c38b860f0c18b8f0d16c51cbe5af89a715f10f0e11b88c884533bfc58e836b0362205c1f183e71a020fac152809f04520f0c87c885727ae1edc5bc8f6316150f0e5be8b111a42333411b86f3215908a61b58b1d1dfe06c440b83e307d60f9c1528d01013e2b341e18ad121f22154850872f0b2208a2568cb0d176a33243798750878706c41f183eb23ea2bac0d883e7054a0f0c5a84acd95a22cc46118acd1ec64d3c87c4ad1a3ea2cdc1e18ad09dff2c7477c8c891f3632145718c830d020c5c77f50dfa7a20dd280cc3ef081d3e6e6058c0718121a0488490f907d6215c9f083e09e1b1a0477fc2ab21f13be69c281b121ce0f8c1f38375060e2dac1d990f0976b348418b8c22963b2ed458e8c871d370d4c1b086e306d606c494e858f0b3e132c00f90df23cd394e00c8147112d392e33f9200902f167440b4e49961e08dc5bd4d019c960dac9a581c1003a437a579c6fb07de2bca61ecef91fd12ed658e8bbf176930360d88c86977f07dc1b54bb5990e06c45b592c926e22ec61b58b6783622d9c9a54b6b86d6038c2d08b69a0323e9a5b3c1f127652c761b593cb24f12c0614283aa95e71a0455fc31726bd20161f7919b24d51d663fe88048bd7034c2d94397889a30e21b5c36b187a322a1b5cc8f18fa1d642f58397068a2afc29b853906d52afe1cb86e30362163c25e929d0b22394c5808bb522d51d661cb835316b60e5c1a98e530bd615ec4ce81ef1a0117ae729839706b217ac3ac8af3046e45b45d847598bd6394c1cb83590dc606c494e858f0b2212f43ac823722da2e6a3accabf16021bd45df45eb872e0d4c5ad8e53072e0d4c1ac8b1d0dea2dac2e186e303624a742c78591097a1d6477f8b690c5e2d9a1b5c23706d617aa5dfc717176b215c42a8835214249f4786872e8bb73a6c2f445a58e121b941dbc5db1c910e5e6478c7d072e0edc72985a503de27a21cbcbbf1ca60e5c64a86ef17692efe1db85a51f36148472981b126220f9c15283e307d6170c1cb930d27b62efa1dbc3b718f92ed698b8af2876f0edc729839706c606c42d290e707c60f9c9bc934907d6101c1528223176a4e0c1df8089054618fc85f4bb5a7b62c04606823717694b462ee8034872f0e5c6474b5383620f8a1cbc3971ca64f642b68b530b4a2d6a1cbce5327b20e5c9df89e90b4a4f8a1cbd3d91ca60e5c1ba92d121ce06c49f14397a7b21bac729839702fa04ec1bd90e703624cb21cbc9e9072e4f8e2bd89f6872f06c429293d507c64d2c1f3839704554f669f18e5318fa1bbc0d883e307ce0fac15293d8a7c74f8c7298b6b0af64f0c50253e39ca62dac66c81b121ce0f8c1ba83eb21c60ecc60680b1177d4f861528835079d21a63778868919323242f453df85da03d488553dd87724cbe39d932ea7b74f5c87c53d98e2e4f5e42b8855106a428493e872f097a16442c653d583624f5440b534983620f9c9649349045116960d885a526954f562d392c8a7a3090c1288034a74f439c0dc8376a6e306c49b84e53876e324a2d2c1b10066205c29285a5274d34060d886e30dba0d647cd929d0b1e394c2d285a721e203446808208a73b1c349ce53cf8a4e4bba9b8d0e726c30ecc869535da2fe1402996d3c313ed4c8e3f387669193209446452bfa57e0f3a089c2e902254c3637a930ca15b4c8c29b8539265939de38990ad1cc527a62bd856d13d1210673b88408b2f032440c8596a69b0d649a68f609f1b0c5c7c64e4b805e4dc21dbcc7d076e205c373852503621c14725836106b216942d391cd279e205c2d2852503621c14680d2fd0996159400f818f23cd0ede0d883b726c24f4267accf526ba34029e9c34702620da29e8c1b11f361b8c9a581ef27654ede11b93b6a79f05cc38292fd0ac9482602c9208a3cb45647314731879e444439847bba3ca0f3e2e1864c878708dc16687bb1cc50ede0d88f9b0db61b8c296934b07ce0edc00e8223079e479c114934925920f0c7a083aa9c97392c9a54229836208a42c64f9b83624a742c7934927110ede0d883e721ce4de47cd90d326920edc96453cd87861c7a7e3c2371f8e0b343ddc7bb10514de69bc934aa79718f433d53b7868e3eb29dad253091d4ece00e802f27654d861a983c9276d3fce0298146987b4d847f949cba76a30f42b789caa6c331f41a981b121ce0dec09d90d307ce4d2c7a484171f364d24964820926c24f2606985b09f37) (ReplayFast.packedGroup 6 0x4fc2a56c6e908ad52ae37a928ea81f0efca0754a98dd24782a53c4571a6d3cb636886d503ae074c2b14a3d8b463cb244bc131147921ee09686eb112e21ea500c57b14012d6636b902093e72d6409889f296eb15ec4f54a1982622862509ca1302622dd2a52c70b075d47968f292caa94719cc2ec8666885f171c33f842ea9430f4c93f530f854a4c3aa4fc0a905c9160621f858109a1527615883e6a41f0074907549b81e24622a01d4030069504627d94109ddf077477753d98a4a4f62a4cc0392325525e07882e9042200f4160831d232a08eaa4ac2ed228d0096019802b004a00749c35493a8fe4622a48cf1b0aee4d12a47c6810c991a3e2ec868ea91b03cc03d87651016522e26d91b4a82b026c1849414998333042b78a129f3b1b6c7ce5489857a4fa4825825e9fa713947e94451807e109c228948781d601ea887c4eb0919204e3ea881307121b342a74f8b9f163b324aec1050b792346272910e8d5b089c35648bf92ba22fc11b88d0a90b04440af548389e63d3aa40c2c305d20c72a3fd18b063951f621584dd08dd51ee01c8078a8f3033c0718518a6cb13a49b25477897a1622a3ac01b28e93b4e04980911da51eae10882c10f5551d6018845aa217024c17482c1221551ce3399278a8e31904025546f81fe074c104546d83a64daa9f5c12127d551ae07f8208a8d313c421c848ea8cf0034009886aa87319c4a1c438b80ca019c1c554658d5238cc566546380960a8aa30c67705bd517e08c8176a8bb077c0bc545b82623e227b7c59f1ede162283bc3ff20ee44d42104fcb8b16163c279843307fe4dd22edcfcb0d8e176a7e5cfcb0e293eae0788fab00f5516626a85028e571bc4342872a88831b7c2c5858f08824ea2578c6e30dba158a4c7c57b131d26364c68af0a7e71bac9f94ec98d064b5c8ac882107d6210c7644ec78d523b1c2f354578d064b5c76386aaa7bf13640e793dea8ab0fac13083a6a8a720c4438545184a65122a27c4c70b1151360e783f5288d45668ee915925ad512e1d890faa8930ec4924544781ea136488554238b86209441c94230bd1511602e8fd8a88746ec275855ea8830ae4157836aa26f074404c8105226d46d607a91b4a327018c8c947c581ea0c7c281880b0f893dce2718f72a87f135c2a38f72a87b026c18280e6a8771374215846ca483128c920441b88361c9a906c1cd241944b6330912ca873174c3335437a00e0e0c829543581e201ea050c2bf014150ce3b08078a8631764944542f86b20eaaa16c1b111df1b8c1f1426584ca181246dc8ef07de236aa15c70d127950a6272820f221d509e322869c844f089c38a542580de01b437086d90755508e1e7822f054a0b7aa10d289056a4d1a944c67325111e9610787a51d01254e37b8952a1df0bbc877468f8cde1a3a746c1e31d1938162568e049e8304647a053cd8e0e1cd49e6493b81d624ea7d8c0671f6138760368e1ca2630194898520385e2480a0a7c065029d443e2ff910f0d7d507e250803f00f150763d1876100ee00141344335a5520daa193c335064e039aa0dc04d0115506602d8458a82f0d5c1bb5415820a45a2a09c2af07c94a3e9478714a8230c0c70f4c4f96d61674627540f82da067aa06cf571cfe05fc7cc5235815248d28bbd0371fc63bd48bb9006a817026404e858ea81305bc2b293bf0ac5501e0b783aaa80b152c8315403a45a4d22a00c099013a03548e68e94a7ff059c1d540218132026c06a80d7247200829fec2730459187630e86e4a7f7104c60553f98b1231f29fbc0d1242d4fd602d8146a77b00d40d69374a1630d648834ea18e1a4ef2661cea11985097612e90b0a7e70d4497753f18d26199a9f2c56d0aee2f6a921c59d02951a3e3478666a0bb1c2492150218132026c1f3405f8272017a7edd04d20ba1ca482f4fd9813a4f92777c1e307c53ba60d6813703813b7676e90211dde0b147ed4edd9dba0b041638ee89dbb3b741618fd8a30348b47904e9ba302163427685b0835f06bc74d4f218a4a3c829f7c2fd0606199a9f6cfe31dea0b1c81b53eb83b205d2849c04521254fa61a98376a7cf07640908172a7cb10cc01a53e38b2247b2267c4cf0baa10cc2fb53e18216057a9edc33705c94f6621f84c8a7af0eac1d381df02e94f2e3e583668bd7033c2f553c7a712163a351c30f0d454efe27b848890671bec41953b3898e412a8a2d14507494e9e82990710e5241ca9bcc52d035e4de49d4858ea6f316242c584cb035e08820d5c1ab0b1542c6858931726f14e16385922d0dc94de609b8376a6e30eac9a7c1250dc94d263869242a65b04dc01a531786aa0d5c01a522d86b60d7401a520189da145a001c067000534060b98560938734044e14d038e1a14a41ae86e498a7314c68151078e1a441a878c13b06f942b6776870d1f3b1b8c1d34c538aee314a7cdc11d023e1b92788c0d3278d3bfe0eb85b09d3714b42c54cc38de2330a2dac5d30ce60ad43338e9b0b6a06c47ce83e5061e078c91c4e9b8ba619cc15a86670cd613d404e86e91ca63a6c36e8ef91dfe16d615a85d30ce619ac33384f50b6a13221ffc3ff24593bfe72981b11f3a0f94788922a9df319cc78f4e9b813a0f9c1f081a903620ffc07380270991394e054833505c134869d383749997332c2bc856b13e934062b6857b1369332e623856f13a9))))) (q (q (q (ReplayFast.packedGroup 6 0xf4a9e46178052008c82280e703923b040ac8e1f2a29182e6a2904502fa05e4384860b0dc9030617386171d8600bc060861d0c1e09fa30ec0c1050e3ac41769522885b00c4017842d0c3e19741ae861c8c2f185c060461da69254a230bc2ef19f50cfe19f869c859f185c30e429baa8214b42d940c19d5a0bdc75a82eb1d6200a406080231c59030675682f91d8613d475d84f91d7210ac27d8ec100460bc475782eb1d620bdc75a80c7018202f40848031003600a471483df1d52384c3c687931002130432282cf1d56083c3a3803d05351776031807109b255648228d4522961fec3af8803283e55840be8dfd013a10e427885670b2e150424785dd02f2182400d852d270917760319559208a452c2cb875f0a8a507c753817d02e909f61ad827d0bb9558e26d84e509c23af475c8ebb013a20fa17dc4db05f6452aab0d5591d7613542805169860645a20a7c14f08d9557e8898f24aabb129475f555b803e022aaacc0f32a9d555e7218eb6aa9b124c91251279016140214dc29b1bf54116aa7904503aa3ad2822d04503a63a9a822d54d2a263ab41c191270f0a444ca898ead0706070c8228e8101e23aac1498eb0a237446c03f55559bfa37eaaa9c0f12a9d449e0e981d11d4e449c7545523aa463ad2aa8cf3b1d6d553ea828dfaaa9b074c6fe554b851637ea143c2871d6555262a28ebeaa5313e424750e583be05ea870c1030d853e7e26a8427098133ee1448eb085170a2c7594c4f9d621e4614e8eb2801f0c3c71284f9005a039a004c1cb00ca0e0c004914b22c21e84007826e801300240058f9e8d171a9c07a82e706160c1c7568eaf2a3a3aac82190e12a5118ae17382ff06023ab475a8215070609bc3c18f4a88fb3b0c07280d109b6139427384e11d7a3ae47608ebb090611f475f862b0bb21a3c3c8859d0a3918ae23e90e50b3a43043158c530d16313c67d534f82464d3a88cd11900f5551e6a284d509ae136475d8eb91d821544a34554582e63a9a2e4c2e90b9154c62a0854b2a6154cea998dfaaa870c2c6a2802f024e550c37293490e1209faaa1c02f0616185ca91827eaa83078c3309210aa7f1a9c18f553d9d660a0c7554295852a3aaaa9dc7f30fea4364889815f001e09a2a9cc1951d6554de26b84d509b63ae475d8ec30c1a51a2a9ad11904d948662569218a5eb099c88c807ea27710dc97a4f27841e0bac07a84fb09ea3b0475d809509ae01a4a958f270fea4524889914b04ce07340e4837f1d4e44ec7545533aa563ac407a803d00f61d6c3f695151d8613ec27a8ec11d765494a1d553182f63a9aa97d5030bfe1fd48898f709e4f10ac26e943b08de3c9c76185ff051e3ab2793c5412a5e445475381d31e4d44562a38ebe9e4f03fc0c9817527d605e4793801b1d520dfc181830f06120c347108eb11d6a3abc7568ebd01ea085488a552f89f65494760552d81e601ea14dc29b1d6554ae24c8ebeaa530b0418f552787323acaa92c5431d7d4ed69da8eb88b030ad419484f30b01548e1c98eb2a093024c82455219d5e547e1ef8ea8aa3b206ca8c551b8bfe13948a487a108de20ee00986be903703d417c849b1fa51ef6160883a87b70bac033886b0ef21ef4106821510360afc757868d07be19141ed934aaa3337ec14ac2951d65467e7538dfd233d545ea848eb2aa2b3ac417780f509363f4c756951505063acaa8aceb10936135c07a8eab007a01ec3b2880b2369544e1468eb2aa23077ca87817300363afc24c849d1d7a38846fd550f9d66065e0cb950d9bf6542e24e8ebeaa13070c8eb8195024205e475481c71d6a105c70380a6aa0f1afc75c550585423acaa81c5ff084a139423a459b8a8215642cd8ec0a29f3d2c8a7819ca71f12ac7125081a71e3a2c24d9080a71f124c24b8e9ea7174e3c9c5550186ea43ec02c8142a9ff19dc19994de8aa315442ab8224a8b3426c5e4498f931e2bfa4b8c971026228727b3c0f31ece5162898c093226153f602d8148a9d353a417154fb8a7234a28bfd17f0a0552a602b94a8a9f31fc40a78011802211b2a7bc3e703b60f8251cc97d026228e24c2c985147d53d6370865f07cd4bc62ec92f08b5f16bca0080e6a9e70404a0d54f1813a026c04c83e929df1b8c2c74e5d812e026c72e515b8cf2456a917c097013648baa74c019005653a2a76c0f50f553e2e7c59090a9d7025c04d91daa9d30ccc12f540181b25002898c2f322613d7e04e809b1ebd399604b809b1cc9489e9138668a463026c04c92309ce7036406b809d013639ca95bc09b01324ada8d7c84b235e384aa73c24b21e1118633b8460a9cb4d1478c42d185a20c041f381db01cd538e04d809d2439538615a8d6f05c603ec89454df84960b7aa6ec6e90da61b4437386430512188aa6dc30f0ccd2dee27a920a94331b9c3758a1916f5536607f89f8a9af4b5c302822f04c20a8aa6ac6230c85534e27a8588a9a3446c0b054cf882e422aa66c0f301e236f28c5d18b0641532e0858160842f083c10b8366a993083c135515f8dea457c7fb54c78d960d9aa62c1b12621530e8d8943aa9833cb40fa8a3ca97f0ad496c54bd9ade45e288bd1170bcd28f63908a3d01cd377e25184a51bbd52ee10794b985d609a2a5bc49d08ae3772a5ac4571b8d52ce14b8d329f6f03bc7db943aa963072c9f054af81e6507a9f8c6d30e4a) (ReplayFast.packedGroup 6 0x3b0a310c03f1ece3cfc75d44cb806205742478121052a37ec6fe9559091212442a08ea70212446c0af4295806205743c94001aab200c40ae848902423a9c0e684d9000212c46fd4001806205742448491091e15040908ea70182042414a815f0fe243640009432852b04846fe416187be3aba0aec1211d4e030408484d309ee13c42758ec11d763af40e680952ab2057421687f082bb048475384f72a923b0203cc1211d4e0304084807909a613dc27884eb1d823aec75e81cd012a5564aa4916080f3553c03c8eb12aa600c40ae84890bf2121c09080c11bfa0584137d0d9283a068e3098eac80f301e475e803102ba12242438023005241140d18107107e45a489a847c80f300c40ae84890bf2121c09080c12ab23afca828dfb099605846fe84a51d621e1486c829522261d847568079000a09ba265c03102ba121c75f812102c243646fe84a50ec218620aec1210922057486c87612a0a37ec2658ead052a3ac46fe8619aaa601fa14ac029208a35140d182ff234a20fcab182951d79132ea828dfb02ba43643b0878522261244060833f09963ac405c81a289971244060826d84da01ea19fd43504db0014133415d8922048475384cb1d6a057405b80c5038a3aa4a828127025237ec19f8ead02c209b4305c4ad1d7905860908ea7021215046fe816084db068c75880c10062351424785f924b209b476187a70d4e48ea19fc0b706160cfa0aec1211d4e04240ae44cb82423a9c08481cb02bb0574216d5052aa9068e0908ea700ca03040848031085a0bfc18082fd1d5a3ad475781cb0126068c8a595591d7a12b424384890a8217e479787831e4910b60118029208a0fa608180e6867f00a4011904501ce04847538109006235140e681c51d823aa4a828583024e37ec305848f091215042488dfd29a201fa14ac4d51d863aec30f842d067d068e3c087a102ca47ec792416784fe123c1bf85411e9504ae1c18266824304ac0b38ec306120c3c090812307d1059e09581a31d620bf417f8eaf1d5a0a543cf81670bf2410a0b3c2950f3e04ac0d18eb105fe3ab417e8eaf042a541c09581a31d620bfc756806702ce0484754809101820a5431087732ab23af40728031095a122214ac1211d52059c13cc1090f16069a0d1c2951d5a54146fd806302423aa4095830b1d6a0c147579553021209e431081a2852b554c0b3812b01ca048475480910062132c76084e70c3237ec3b88eb9052a17e43c9c4b109110a56aa982948ee3554c2ff82959faa0a5230cc16700ce048475480910182452c8a487792226411430c8eb90bfe1afc4338013000a0dfc23a88470a8205f40bc461982ce04847548091018204ac0728125024600c46a285dd0c2f124443245dd8ee2464c2fc803f2aad132e01884cb09b6139475e85dd1d71132eaa9954f02ce019c0908ea9012203048a5812b01ca00c42658eb92a16546a265c559091e121c2fc829b89221dc20b3c12b01ca03440908ea9024a048c0608031004600a405b81c9038e3b0475a922b2a0a0c2c7618dfb1d5a059c75c828baa163f4a0b3cd45051504ae0908ea9024a048c0188d4502ce132c75c812b03923b04145c55921aa123a095c029004641140b380e702b20a6c76190e11d621a9c26d80e90c2e3ad41458ead02423aa4048812b07b517762ac9218865b030430c412b89963ae41968ebb02ce048475480910246030401885f928d2122409584911c8612b42588ebf1d823adc75e85dd1bf5186630c80c889970a6c7618029004641140b380e705163ab406080e92a0a05641d1d52b1fa637ea196c29b1d8613840148023208a059c07380e905163ab403381211d52024409180c102120cb475c83a302561e4c76043a385363b0c27084bd0052008c822816701ce03a41458ead02423aa409280c1021220ec9088ec0865b0a6c761828b1d5a17fc67d429b824204940918d4509960a6ca7a86e48537059c89586a10d4a411409081230c2e3ad426580290046039c0748ea9018204241d183e7081610341968eb106421efc3c58e131d82156c14d512b9a8a04840918125099644ac75d85f924b233ec75c512b8cc20f9a265c1670c2e3ad409281230062351435185f924b23ae467d84cb1d7533ee0148023208a059c07380e905163ab406084dd2a0a0564a9587431bf520ee03380910f270724064912b1c25059e0b395051bf603c462741678c2e3ad40b38eb3072a54220b3c4d305163ab403381211d52024406080c90ef2452c895911322921e4c761816709e213a475c8ebd0bfe20ec269952b08dd059e0908ea901220304269828b1d5a019c064912b0f263b0c8a5914901a6185c75a810900363aec7098ec109ee13b475c8ebd0bfe10ac8cb846f1bf61244a88816701151e4e08484fb0f25186689586188f27384c760465d804600a482280e92ab2039c2778ebc8c43048c09084e709ca13847608eb91d7604aca3446198212069a30bc12107d6048c1f1428baa4e0494091802f1a8a09fc1458eb90c17186431086e4851735140928123005e09fc1678ec302423aa40608617051637ec32e860b03923b042768ebd0f1b0a24a8a465d81e233ea305cd45059e0a2c6fd8ec309ca01a4048860b0c39185eaa580290046411407380e91a8a0494091802f04fe0b3c76184e500d2048475480910182182c30b861d908e)) (q (ReplayFast.packedGroup 6 0x3afc08295530d6e13bc0ae81a11d5e1d6c8b181651d5a0c3409441a1aa0a37ec27780011a8a068403f807b1bfa00dc01f803d23ae3adc755839d072212cc2f992208343128c24e8eb71d721834721416580024494821910d0bf20dfc8eb8ea707063ad4187869d0c8a480a0aed5051bf6041435b84ef208a026c18494150d8601c40308ea71d723afc6fe854700fe46c4a1d8ebb0fd619842fc93652aa104a6822806f0c1e50f4142869d1d5e3aac32292ea824f10c49c7412180c6425c10d8eaf1d56024c179803d108d03060839168817300040158019005a027475d84dd1d7218342568f64800300c40008eb903423aa405c84d309c613740b28ec08173008c014904501723b04094815d1d8613ec073815902520574761829b01723b041968415024e3ab40008eb902423a9c03280c1004600a4a8294112a5637ec7588775036a1fd43fb91130eca0cfc0a9807e836b000475c952b02ba3b0c05c8ec1082a13ec0d08ea9006250ec0b2c3e91d75057609480b91d82008c0d08ea902ba3ac48e38ebd00023ae40938ead065a0304a8283a282bb000475c81271d5a02e47608129004600a4a8291bb1bf6206c75e4129882a049c75680011d72048475380c1025205740da8ec30bfe002475a8301060e3ac4757868b20863af43d387f71c82540c75d90b51d6d05760728415024e3ab405c8ec100023ae40908ea7021202dcaac95531d7a3ac40ae830305fa05947618eaf0f0a17fcaaf41b5882a049c75681211d4e0304084830f06123ad475781cb070646ca094c415024e3ab405c8ec103423aa40908ea7018204242c28ebb012a04a40da8ec3061e3ad40e5919c836b04a40d08ea901723b042c28ebb082a049c75680011d72048475380c10bfe00247238eb50c920c1c757412981ca105405c8ec102423a9c08480b72ab2554c75e8eb102ba0c0c17e81651d863abc3bf87fd03423aa40008eb90b0a213c75d412782423a9c0008eb9222a54146fd812705fe3ac4aa981211d4e0c2c75a81cb060a3abc04980c104dd049e05c8ec103423aa4094812702423a9c0608109004600a401790451a8a0cb420a83db1d860b3c14d84fb04fe039c1bf916103963ad4aa181b50bd50f6e1ed828f1bf600043c68eb8882b000475c8121222a3a9a1fdc4f307d3161426443db81723b04011802923763af2196c02300524114074955901ce13b475e40b981720a46a898eac81730cb476182911d62068475480011d7204847538109035a02e41808eb507060fec3ec920c81730a44758810300023ae41968ec30bfe048475381cd0a96068475480c1004641141ed955901723af41c191371d6a3acc75d8415109608040be953a87b7000475c832d1d8617fc0908ea7039a152c06081a2865b0a4475881211d4e07340008eb90a96068475480c102124114181865d05361fc48b0817d07063ad420c8103035a080214dc1a11d5200c414d4291aa9e554c0908ea7039a000475c854b03423aa40608031034617fc76182910537024c04a8eaf1d7613d433081b509a10a460908ea7018207340008eb90a9609be0848dfd0fe1068e93d946708e90686014829b1d62008caa9829103463b0c0d080011d7200c400d832d09ba135c75d8ebd0d6e44b4137432d85363ac4aa981211d4e0714048806506590a6e0d18ec3004600a482283030cba0fa4148c1a31d86048475381c50122000475c80650182134c27a84fb09de1dec75d8ec11d7a1fdc215854b2a5611b2137ce2907cd068ea898ead02423a9c0e280011d7203042ff84e505220a6c758955303460e0c1378eb485370a440008eb92a263ab42ff81211d4e0bf475791150c550a460008eb92a263ab42ff81211d4e04240118029208a0a44074955901ce3af427684e91d8246bc75d429180023ae427295131d5a17fc0908ea7038a024403280c10ef21dec88987f703460a4475887710d7e37ec009800508ea055c423429182423a9ca898ead1d66000475c84e5038a030404880650ef2444c2ff82911ee23aaa0d1c0011d7213940908ea7038a030404895131d5a17fc43340b980023ae40908ea70212008c014904501d255640738ebd09da13a476090db1d7501e63078ec2800300040d195051bf600042fc807902423a9c0188d45070602e475a80b7039a07140a98ec11d5213dc093812907be3abc82191250eb6185c03f40b982423a9c03c83831d6a030400085f9017209bc1bf90451d660a6c758841508150a6e00083db0c2a186c27c80c12aa602e42fc95051bf6412475781211d4e01e41c18eb50062006c0118029005e35141ef92471d52121c048829a87b70304aa980b9000217e48248eaf02423a9c03c83831d6a3b0c26583db0122547a265c0010c22182476180310036008c014802f1a8a1a9c75e9247243109be18083071d623abcaa990488173553c0908dfd099602e406284d3000217e40908ea701820424018807f0922121c2a0826f02bd132e06281211d4e04243ad877d02be150426595371d79132e01884d3021203140908ea70eb61df40af8541095a121a14aceb50fa63aba0aec1211d4e008c0149045237a041c75a91a507063ab2000c03102ba1224305803102ba122424881211d4e008c014955900023b0414a8dfb1bfa132c06281cb1d6a38b475884ab1d6e507c3b2880b0a061dce35286a7243e) (q (ReplayFast.packedGroup 6 0x5640e68ec1038a3aa405c80d3019a032ca828dfb000235142c1819703423adc31086a704361dca0d0c05d086200d4106821f04d2155c2fc8eda832f00240ac95052aba37ea0b2c00902b203a4a828dfb2aba01fa001c7911d62004c753800901d2034ca828dfb00c61fec8a5884700061d6c3d080050a8201fc134849108d217e42468eb88243024c04895208173004c75a800901d254146fd9513036a3ab203cc42d002700240818ebf2a0a37ec0048013094a0562009c0b900263ae42ac8ec12a0a37ec75880791d5a0024074829b100e048475e84d90a010486082800880273ac403c8ead05d602e42a081210eb61fb48928165032e0a2c134801308e1065e05c854102421d6c3f681651d6201e475682eb224a000475e84d708da004c133837f23ae3aca0b2d5052a190486a828dfb001203a40009045024205cc0be950f00fd0486a828dfb1d6201e475680b90a82002407480cd019600046a2837f0e1a048476085531d7e1274167807b00fe3aac01f838f043e44ec75b412185d654146fd800909c60564a958303067e001c92887a680f3000482280792a4e05ca03cc0b9001203446a2816d00f23ae42aa855d044a184c13f407982fa002407495051bf601e43ad91892a7901e605c817d1d62150400480e92a0a37ec3f68eb3032e0a0c75f8eab231204842fc847309ca01e205cc001208a54e40ba400980123af405c95131d5a313caa995051bf63afc252829b129504a601f84a12a59002609481a11d7213ac03895051bf6313ca898ead2aa641140b283910fa63abc13685f90b5a3adc01f80090ffe1d7c3d0807702a64432004c32d03423ae4275826d0bf2122421180091d763b0c822807102ca0e443e988511d5d09b60048ebb1d86068475c84eb208a01c4196816507221f4c75786492a263ab405c8c4f05d6410c3d387dd23561a320b2c0091d7602540d08eb909d602e40388c4f2a263ab41759553208a0594824826d0529059662795131d5a0bacaa980091d760254a828dfb0172068475c84eb0bba17e40b28ebe84db02e462795131d5a0baca828dfb2aa6018c000904510d6219c002837f0706211c1368ea687233ad427590450396073c7538ec10ab216dc2d8432d834212b475c400983423ae41c981a11d7217e42568ec3065a3ad40d08eb921a202e462795532a263ab4175854100123a9c2aa843909d654146fd8d4510ca0e3ca0e88190b350e3e000904502fa05cc1c88eb2865b068475c84eb00e254146fd8c4f2a263ab482287d31d5e12b496185f9065a410c75b9125007e1d6ca1a84a31d7d02e60d08eb9071e3af405c83991d86138475d8393895a4b0a1c7c3931d82313ca898ead05d6554ca828dfb071e06d475a81a11d7201c426d84d51d863aec04e922a873341140d08eb900e202e476184e11d7644e42698c4f2a263ab417595532a0a37ec1c781b51d6a1f4c23e84ad21a102e61c98ec1189e544c75682eb2aa654146fd838f036a3ad40d08eb900e202e49154393989e544c75682eb2aa654146fd838f036a3ad40d08eb900e2411426c84e709be3af47618ebb061e44e21c7c1a11d720004822953902ea156476084d909ce0e3c75e415386fe0004822817d02a65512145c5ff071d06860d08ebd05160e3e0948ec2851754146fd8c4f2a263ab41759553051506862318c4f2a263ab417595051bf6554c822881b0342126c26b8ec30e8617e41c78eaf01360c24073806d1d4e0e4c1cc809510ea3aec31f87ea8733018c3fd914b23261dd43ad87a1000a01fc0ab82668727072c1c98eb4871f544c75695051bf6313c17584d72aa6126c3a185f910363b0c23181a1042a0e3c75a86a3053619143d682ac872735140e68ec1243e1ad43578726871f544c75682150126135ca828dfb0936313c175955300c60004822838f0ff6452c3ba875b0f42150403f826702fa0e0c0ba8ea6871f135ca828dfb0936313ca898ead05d6554c000904503963a9c1c782670f4e44943ad943500fe001c0be81750a8249421c7c1cb1d4e0dfca8b432da3521a3c9b2430d857e0c7a181c49b2a590bee107803d2a5a08fc3cd8762850f01c4073802d091109bea64803d223109b60be817283433ae4756826d1d560684761881b2a9d09b617580692ab2134c00090452a3a3b0c27a84fb1d763b0404a842b2a5609bc3bc87fb2296444c3ad914908da54c41bf826d2a3109be0009045039a3a9ca8295251bf650ec3fa87f722261d9403f826d02fa09ba0d0c3111e4e54ca0b3c2871d7e129427b806f00c641146a28eb10342123c2ac85511d4e37f430c875b0ebe1df417d81671d52026418180e685f755641858305061a3ad47578ec30396024c17d41a188623adc01f84391d763afc25284f72ab201ec7b386a71d860c340d04303860600048228eb11d6604840be8dfd073205ca090c001024220bc75341218eb6458c1968eb50efa034c6a281cb02420dfc1cd838f02c615042a393b4824303a4068812104fe551c0ac432d81a20a0c755839304fe425c10685c91d5d0c0ea9e82cf807a03a403d429b85d6554c00090450ebe1e8403f833f02fa37f4137c37f02e5086e3068ec2836b3a9c0e5919e83431d94405875b0fce13547218eb7007e3d9c21391b509821a94a138ec282cb12742518eb90b5a3ada0aec5d30bed04a63c88eb11d66) (ReplayFast.packedGroup 6 0x144c36242a9842a0bc41544e71856a476a67cccf519f11b0e0bf86c29c8f072c1c18e850255390e04d8f8e9c8302448cc4e318a8a010a713cc33089a325a70ed09b214649aa70cd10525024dea626cc4d2195385e2628d44865b0cb44c046598dbe19642c74dfd9c524b226fdc0d9098a16342c7922b0dbe19b26a2c59f0b1931460c0906c8d9f4dbc6284007a0e63f8c8369063000e401a363c6cf0d8d21d643a91a1287534861d990fa99f7466c8ee4cdb856617849fe4cd9a2ea44f48a646c98d923e22264c4f50991330e208917b22d5313e018801f02912ebe00b802300d62eba626d3bf02292ee60ca81d313d12ebe0a4819e89bf024426f859696c70904126803493f743a4a7e49e992ba08024c1c4110fbe1f843e488592529225e44b8982939314942b142f385ee0bcc7f8494b8dea1bbc5d746af8dee1aba095c2f70255251e07694809287075c92247f7805e1fda114c5e504511f7604c87dc90eb13747e844758da611d20aac73702a921ae26b954c90cf0f2ca73485181d651ea427c33728c1212e01c9486908f064ca37484189ea44b241ec5431ee5008601680208fb31c443ec483b8cee4f6a23ec1b908f920be0478ed28d371c3434d481b86ba4dc240cc6f3266d1ff60eb8e1c8fef006c9bc47f186a634823eec1dd2245008600c80208fb31bbc66147bf8cba2d8a3d3c6650cd613e47be47a580b243da186c3d7207d010e0e29484800f010c0038ef48087083c35f91250eb6010c1818e7f0d720a7c81b4007841e1afc3d087c105f208bc1308007206e0a8c07a86a7061a470222dc0570866116a003c5ff1ee244943ad87a7000e0c0c3d247a78bfe3dc43d387f7107a1e9614f8e7e8f3f0c2433092848d670be435947938db63d6a136c26d2102127424c84951d1109b613687930946127c7474793a0fa1294743426d84da41fa3c8cfbd20c111d636c86e108e912a621884a8830f055c0c3478d8cfa478a3c2c7350e3d1e0e0ba93cd02f50aae155871487ab1a0c37b868a82ab1c0c1ea415182aa054489047818dd23ed23bcc5750e2d09b613690868ee7257428c85bc8ee314f446e4743846e3eb2367c6cf1a361a1468f46cf8d021a0c68c46c79a3a349433f8d228d87023c03180eb20251ae63cf876922e91ad68a281728d6713942ff91328d5f171c34286048b4f169c0d546a38362479a34ec57b13e91a4e2e0924b28a61c72348c66b0cca1a3e18486a08d1b1cf472a468b90821aa2112c683044919762bb857b0ada2722315c09322c918860818208845b0aec116461f83624d2a30ec2a3061609fa30dc73707920dd436e871e8c331a0c9ac415d8ce2057230bc5c110da21bc410882329ad089e37882270d51185611b88210f92531c2f4460b8b7e1b1c73886668bdb1ae435987268bd7170437e86ce8bbb016c951845c8b93494c24345ad803a00bc0a1459b827e04dc1db40b381f202ca2c1c681079d15be27484c88abb125c2a844bf89be12fa2abc30309ae3ee202ac05900aa07022a8c5ab287513ce139910689c3047c93944d18ce6486a265c35127e64b42260d29704b206d2247c11b036d11f608d81d1036d11d6929848a88e71ce496344718b4206aa216d3450bd910561e590f087d319cc15a82e287b7338466d8cdc84af04fc12b43b58cee093493643a3827e000a1cec6930d210e6e98b837a8733512402c944a86f30d441da813d06f10e4e37986f10dea1bbc376894319b232dc5dc8ce5128e0e4c4fd816d04f642ac1df929f0aca441c1d285a3090648b404083991c5a0a8a1c9c57b0dde1bc467286330dde0e4c67086c7189a11347fa41878e32061c3aa885e87330164027819e87271bbc378862919c90e461259360871f0d44a2483b122de108212bc25700050cfe18b93690fc61aaa196c13114750a562bd8294859f02742798e1685371c8c21042958ade32ea148cf971eaa05fc73e428b93d2280a141d40d05063c5c0c28e308507060c0c08e1884db42042508e90844b1704763421f86ae04dc95a421b8cfe1aa2106c35902c906d633c85f6834319f4a1c4165a53a059458e41978b864c320b3c34728b6215c84f41659dde4e220b0c1e30b61056633982b50cd5054e0e893e902364d42090c6e10db20e9a062c4d9039e1fea05cc30f1c4d01e608583830f49004e02b8fd880131a6435084f50cd500061488eb300020bac14e8eb08003004c00480e92a0a37ec00080b902b2136426d80791d823b0c75681b51d66533c75a40b980020dfc05c8ead018a004c753800901d254146fd8dfd223902e6004815900f301e475c95051bf6136426d8ec11d86187c0b340798012135c0ac400386a60dea000c079000605943ad916300263a9c0e28ea90172000475687911d620f7c757953d00ef08442e44003817200047568121001203a4a828dfb00c61872000d5051bf60004755820f001203a405c80030eb64494133807722c61e4475885c91d5e09a40098ea702420f7c7d881c51d5101de0008eab041e000c3ad912504ce02e400480e92a0a37ec031815302421fea001c0011d5654146fd803d002600240748dfd00ed000600995051bf637f405c8001082e3aca000c7911d6202e40098ea7001254146fd8121000607140e68ea91d8205640b2875b224a000475c881b1d86422c1bf910d02c1000600480131d4e)))) (q (q (ReplayFast.packedGroup 6 0x5c8534035802e00d2453ce1b08e608a2452c35307964b3a44ed0d10c45226637592c6912b0e54a2e4159856a4d1c0ac488fa85a2c72446c6e31639222e1e590d2910704b400147e3802e06c43f1929d027e3b5a43fc84327590e5e1cb8c5890f3005c756944f00691f8e00183530362015495291e68f273e9c98a865b1f411e3600b91d48d5b04d42ba40df84ae037a2bac01721bd089e00b824327a2177c75741a19c461f8c9d64187815239c20a0c2a50341037e00b8fa1253a0ac475640cd83a206e41004075802e04fc9964071823205d2035d34f02e9005e9bf8641002d018624b900e804f171c72540238526434a00bc91b00e2018443c80610046005c0138075078a050c4824027804e018443c4027804e005c0118061028201aa037c425285101b62ba818680d701d4036806b083a0a0a030c07503fa246a013c061004e01bc9bf407183ee01d2037c07501be033431f81f70a350186458887f0f26009c27f807500de01ac011801700c208bc0a488831e520a8c3c683b90c7e18cc447889500d608bc03782a30e2a215c4108075077201c445688a510f2229c44c857b0d5a3f2411381672a5e3d72441c07500da0f445d740618f26005c0118149004e13fc03a807100de01b403588830f1a0f4414b80610c7e18cc7948e111e663cc479a8f371e1e03c417581831fa62234113888a9107005c011814900da01ac5d788828f2701d4036806b078a246c0fe879311070a0c441489184b20b92447c6f50de218cc4704885a0c6401c2ff9072804f4dfc038806b10fe12ec013801708bd21fe31d937e8f2701d4011801703ee07f40a1478d80ea01841e883b9078a21fc46988c102ce2404481889d102e246a3b8c6730ccd1ab60378e2b1e79185e33f93ac88db44943ad943484df135c23641a7862a15a20d2c789034d045614b800281b71674789407580c2037c06686170f261e3403a89070ee2146408a407591d601d403086170f261e3406d80cd0c820a5c319888b12ca045427f81a512721bcc84f85750d5a217418a831b0ea61aa41378943110909be038806d00d609bc748854b1c7509be038806f00da223c80b8fa31fda055c137488f80de01b47e9854b1f012216038806f00d63a8c80f8fd3211906960d2859112ce01bc036888e8f1b242c31989628ee318c4319890c822b018430b88850ee222443c681150c66243a3c6c63312010456038806d034a04542c8878c912301bc0368939034a16444b3888fa3da0fac4798f8711c12216314863b120d1dc644286f30e2a21843f2888f0ee201d414e8617052e18cc45d8d6f12c1223e03a86f30e2a21843f2829d00c24ab414b87711ade22ca442c6f30c2e4dfc038806b0976111442d863312ad21f6374867921711e4e30b80610c5e18fc48346178c2e24b4320937e8c2f4dfc31d8617123d1dc671188ea8c2f185c03088fb0c7e24a230bc6a50bca1c442fc8643240a215c41085c10bce111442e875300e201ac25d84ff26ae24ca06dc075077e036a2b4c6f10ad1036e03080db11f515a633f82aa81b7235c2b480db0c6618ec461891f0dea1c5442b87c921e61dc4491456980ea0f5c496413b8cf249e206dc3cb00eb036c2b480750c2e233c4478ec1027622c230bc0db1106246c475806f00da3b043c9813b10fa22142b686171f32401c1c18898910b3b043c9806d00e22214448856111b5224644888db91b624f2448c3eb0b3a11f47a4488591d6330ca5588e490fb01b448d879311d601bc1d28f7f07d6185c661942a8c2f15b4949407581b615a44758617025a01bc0368ec1111e01d444281a50b2222448f683eb07de0e9443e40758de615b403a88610fca01bc036806b230e104418883eb2391185e1b180db0046005c792861712361e4c44281470ada3d5a3c9c06d0f25185e2b480db06c601b430b4f258ad2036c1b1806d1e4a185e4478617175d3c960d2859100e201b408a836312361e4c038806f0046005c0a388911ea63ce43c6888b0bfe478a06dc0db1e493c9ea1b8f989e4b05f4036806b0046005c0a3828292130d4c5a940db8ad2036c49640dd8e72395206dc90906fe036c066817d040224140dc80dd08163d22484c8eb00de01b446b83a51efe0fac376857b25212416036806b05051e4e0f88bae8c2f07c448d45698ad201b40378793284a4cf22b4c63d0c7215a432088eb00d63c9437d806112162414484926b10e21d4c35583110c62185c483490980e201bc33e86830d02241c97889089e4b190495d45698c8215a2775c5c108d2179c969871c9dcf08bc8694e558cee395276dc5c1273d1e36038806f0f1a4ba276bc6e31d5a3b4e15d83e69d8f016c9d84ec3856a4a941f286e106b2078c8c292889d8301ac036819e9d7f0a14a6a418da30e03c40c64ebd8132476275dc7210b793ae675c8ef301ea3baa75cc0ed01de40d275bc4f127b243420a7c54729f200340a74eb5811e025476b4eb3813242a4757848e9d53042c754494b8de6252a758c093011e025477342959d42500a145c29505153abe3728ead8a5a14ac01a4eaba0e61a9c81b443f887e4fca103c1d5040d3aa60e591309d4f040c20c834297732ee42b14e8f83ae16f2744c71510ae20d415582c10c991eae378867f240a10bc99a82ab10ba1eac3a980f50d5110be378842e9d0f056427a92889d0b) (ReplayFast.packedGroup 6 0x293e8658bf314964ae45544a498b86216c299874e9453132c3888949145218cc40b8e430aee08a466f4a2996621c4454b86331c865244550494986d629ea216c44d0859132e4a48a290766434c95b83b321f6090c1a8870b04f63ca41bc8f150dd6132c1db8baf269529162bb856d188d28a64f5894893df4f3c95b857493d70d4438583b304f60e9c1d581df256e434c79e816f86a21c2c1d9827b07561bac0b793cf11d5252631987111c86293c4a58949079627ac869822f03fa459c64549eb86a64f0c2e74949949e18cc3888e430dd629144f58949158e252c3898a2913de2f0c1148a4893df21743a986811d5e2e149d68ac092931c4472189eb129207dc75649eb929615c42be89f513d627bc757916a948b293c31987111c864dbc1b58ead129228a45224a4f8c661c4472192b71daa15dc4a490f910ae20845148ff504523c6c5244a29a1f221843f286ef149e08a47578a291c5a296a527d0f910c21f945288b031c5a30424a4c949179208a452749498dea1c4c42b8821129208a478d8aa492931bd438988610fca2c1c4a48a98999b0dac5394b6584a2016c1be4a8fa56e3f42528d1f51c3a0fac7ec4949982e0c5c5288ce08b9f290c53c8a53199a29fa0b3c16716dd173650489bb275e2832097cb6512922534677916d2206011c29a812f261a173c2e687410f2a08fc15f8a8ea2332fb464f8e1d8d023872124c24906f52dde5a68b2f275e2dda88ace6d13bd2946528840ea22714fc2918c72a1ef06c496450f58d0a3872870c9692506256a86fd1531699436e29f852318ed1ab61e586ad27d104f6128813d25652a062b68a80a1ab14942ce931ca19715b42bd89f082cf2f145058167197d42ce2b68cbea1531bcc37a8baca14f1a0468550a3941a26a41f789ba84eb0ac413a509f85d63eaa1dac0ab076906ce0d9909f0b1a1b8c777509f8366163a848c1451e563d5a846ceef2591421e0b58eef0ac141263789048a10315ec50a507f86a64b824fec57b13f941f633a86e92531315647d82510486315283bc8e516a523ee1ba837d027e23ea62ac07511f60dda1bdc35506f5273631b8c55139a15ec11450498de61bd45d550458dde1cb280fc3ef2595404e1f787baa01f115c82d4e6d8dea0d1c7364a8f86d62a3a7faca471776205c5d94fd994ae3f564848c029fa30f2c375835321a64fa41218251026a0edc7604fcb9f36050a294c5291f113ef612993609e5f1ecc97e8f2e9e6b07dc79a4fb984aa091401a4fb59fd61644a3b4fb1823e4fd2448c67911213e3e03a8d209a071ba42e98d029f131c34a044f878baa31327bfc5e31f352dd62b68b7493db15ec2b689ec9efb178c6814f79866635ba7b9d28b20513dc61b585df0529117e02d845e9ecf0ff49ee45a78a4a169a7adcf3d07553d2e36f85889e93033c9e44f3f880e10240734f3d86a20e540ba811906ed30fe2b68c3e933315ec2bb89988d3b15b434e4f35828a3d5a799c1e301cd3cc60ff80e687530d641fe83a9262102e60fd80b89e5f167499444cb8e1609ec1df8f290dd60de42654f2986ba4ffa792d3eb075d3c4e9c985889e1f0fac8144f0b87fa0ee49814ed790364f5a1bcc25106f13b561e293e906a6438c121825114d21bac2708ec10b4a166c2ec81351d593b0627093409d7b0a94a474eb38a4e1692757c8552142215c41a8583278a4b2a756c35321c60f1412890e727d23a8e08d81429c8730bc4478be183ee2982563c67b1e3d29a61a983c5259d29461f58908911f223c5288b8d111e2b1c535916b10c21f941f787d70cfa1a0c3409019062e2884533943114d12b1e536888f9c8630c461d8b8d1d4606c437a916b10ae20d47568be3164a4d4c5638eaf07d6223c1f284bd054a0ad493e8be09d5f45ac42a90a10fae4774965867d17be50c45f04ead90aa42840d890910b224a743718b5303aa4b22751cbdd19870fbc6614e43986200841a98c2d0362242474893d52592390c0f187e304513a460d883531212037c0f192c8939316744e44e4b898e1992721d38303e21efa5cac71522d61bd45ca4e2d862e4062715c6950d2e039a44ec89d24dd38a6192833101cd387e0e981789c23034c0718200864f06a4193427584ea3de22d6d3eb28d90aae18b82aa86f716b41bd49238676248a6fec22f25ad005e00b8ed69bf7005c7214c59802e3af25d7c0171d652d8e00b8eae947b005c7564295802e0a523d2c0170f49259e00b8b6292cb005c9ba4963802e37ea4b0c0171bf91e9e00b87a68737005c1cd44c1802e1302167c017059d138600b84e0876f005c1db45a5802e16922cdc0170b35132e00b84ca873b005c1ce400f802e003a4abc0172271004e00b8012927b005ca2240c1802e030205cc01701710b4600b82d09273005c51e4933802e4e12496c017252d16be00b85ae9253005ca604923802e46da48fc0172829246e00b9386864f005c193490f802e3f2a486c0172885242e00b9076920f005ca084905802e4ef2481c0171fb1240600b918084bb005c12e43ff802e0ffa47dc017262d141600b850491e7005c91648eb802e4f42472c0171c51238600b8ed491b7005c78548d7802e44d2469c0171c3d1f4e00b87d2919f005c7164339802e0ce2461c01724ed230600b928c9177005c8dd48b3802e43d2458c0172165039e00b80e6915b)) (q (ReplayFast.packedGroup 6 0x1114129821f05420a741468891043202ac260939508b2004c21a8881163a31b2440c15713c6009c4ef444584a60df47c2812d088a436c72191128f371e6c5358a6712ea098c531479b9d323a446164799842618a4097909b10ae1f244a5874b868e43cc88a85351145084e097806d0e222a3c321412f8c6e01b409786f50e9504be109812f04ea426c42a88110dea01b43cc9491192e27ac63884691d491e6642a90a110ae20d41a9822918b62732109c213025d1d2e530949114e904be03686370e221bd41ec83651b9e426c42b87c908ae04bc82d853d21e62a921b2c14521223d5ca48831fa64e28c2097c6f5185e5244097421986c60afc33c94df054a387c7ba8f911f0238ec10782eb1c7203c43ca8799224a1f04134842f063d084e13a94ff054a19dc84d8857106a25fc64685c70c9a1a1464a41a7975a2eac30b8aba83134124389885d0ea62e8c55c8617173d01b6109863f047a09d403684910c764124389885d0ea620c442b836306ca148c46c8ba31e462e745cf81a7085e086c42694e50896113c23582191ed614f44d288610fca217c3aa90ed02a206221b2d0490e2621743a9883110ae1d2c5d4421380da2e5c03689a50c7618fc11e806d092218cc29186f30e32217c3aa885d0ea620c442b8835173a39dc2e194e52506112c227884d162e2e8c46a8b9f06ca084c1a5846b043606348938014832f08a45ce406d80da275c11e806d032e09d431f84910c761e6a3facc730c2e2b823cdc363213621743a9883110ae1bd4638874b906a39dc2e194e5089e31dc6398617085e19fc76c82110c0650ec303c23b0f361fd20cbc06d2136215c3e493d3168501b611e819704ea01b431f89770a4618ec4ef8363213621743a988a3068a0d3c1a686071416185c217856913220a94188824b1d2e4ee41f34607a136215c41a86f51cee5394941844b089e08a4153c2bf047622043a5406d832e01b4096811527d1065e29186070c6618ec153899f032e281a153c5c7054d1eb650889a1068e228a303c63f047a18cc84d88570f924f4c2488b4f04c62d2a153d30d1335098e0ab909b10be1d5442e875310621bd42e382650c2e10bc33f821b0c0a098c15387ad00da062c3af803b2a5908f69b6871310ae20844e0823d16fe3c6c5c2862916fe2e0c9b6871310ba20c45c380270c6e2e2211ec71126da1c4c42b89c1104208f413a83d90c5e18a467086071bfa3c6c5fc46079e3626ea11ed36d0e26215c4e0885d0ea620c4410860717b62fec78d85c717f226d41b182530c6e2ff410d867f047a180c7f1849b05423942303d36d0e26270442a881110ba20c444189bd1362148c1c0c5c7114611a430383811d49220e9b6871310aa270444187111022055c6fe82971652190c2f28ea517c62fba59bcb370a7d2f8e1b1936d0e2621743a9883108d22f8c11e800328be3dd2594c63702ae1c4c42a88112142215c41a88210a463a945948bdf1e36303a594c8a308d20d149708be491071c441ec8dfd137a265c291888293832e04319849126da1c4c42e87531062215c41a863f13822fec5fe85c70cfe3b642b4821b0c061354a1d80f52179270631f936d0c762fbc3898855102227040ab8bf3085e0a943d585230a9a295c2c88fa1180526d64da8e6d165108f62e38265085e19fc2b4821b04223a2407a831d232a08f24e0c9c10f5626ea6fece1f0ef125fe37592a89107171c99946879bfa220a235c5c70d0e11ac30142658b8e1a241324883910625fa757ce4317212f3e389885d0ea64eb43408bce98b74b8462d4ea78452000c1298d049d0b0b7c172909728c5390e2e3842f0cfe15a4152860506220b7413094629107220c036490d81ca2432583c0eb160d1ab61a986ac99df53c483b45d18ba23e1a670c7111c851f8e74a87e281bf3a5406f4cc18e723a12623c3011d4d2f2639b94a0928704144a147f780621fda5e1c0911d69054603281508eeb01a43ba4b31843a522203cc06700f1243ea05890e8d3700c434d493b807224ea409c3512a010b4604b82d08e031c04409490d81b22432485d2b712152c1e02292408aaf126c2ab455d807e1572581c67329c127b64f68cc0958f03c4a49491b85f23f4a260ce9909811bf69b9891a804f1bf4013425d84ba23ea547c2750e220f643178629111e2a3c5638b032232059a581c6f529212b1e1a3871910ae2b1ca2d8a08958f115c226905a951f1bd45a69491151d2a964538b488b9b17345054aa1945e28ec70e8a3e951f2dc458f8b6f1c3a2cb24a5cb4f164e2c5c70e8b508b4b016c914442da8be505c0bb43a38af615dc4d842758c5e10b413a88670746166e0fe8a72874710b41c8827510ce173a13ac42d0496000c5348353256e0e4431486eb0c5e18cc2d283a3026e166c13a87110f7e4adc748894b18fe1c646448c851d5e320a2d2c42d0c5e0e4453485ce84eb3b0413a85a494a353dc97d4a4f886e117a216c6290859173e2e78a7a885b18bc21649eb973a31c40ab89dc929329d49ea8c7e8a6f29849ea8c2c899729fc9ea8c88885b10b44a48f15099629ea216c9490796132c38889eb215214dc1a990d3278608bc3198a97085a390a29bc537216528a62e18ee7215d14de854856d0a6e216c66249eb951e25264f584cb1452293c75681f71291293e8658a4f045234545e292b91825) (q (ReplayFast.packedGroup 6 0x1b6036815114f101b60b382750312054403686f50e2621548508ca9194217f465641678dea054438988570f922d34879812d0026059c40b8c8282cf334c2d381b126d504be212855680db054453c8637002601b4097822902cd04be03686f502a21c4c42b87c9169a43cc8bc8213205e04bc37486750669084e9e9899280db05440368a78832f3dfc0a1406d866639940a8806d1d22320a036c6f502a21c4c42b87c90e222d347fb822f0c5e01b20c4cbf102a3054413a81970312069e53b90f514fd06260cb8a5282a3065c0a881a70462062431486f50e262154850885d0ea6215c3e482131c3a2a7c10c8617143908c6388819702a2093c314806d0b9d069e37a871310ae1f240cb8a2f12e643ca0cbc1510dea004c0c4871310ba1d4c0cb81a704ea08c411a8e1d06d6205c57e861719c908d600981510312065c0d3827504620dac40b8ceb21ea338a118c6791cba08c470e8353099508c695c8e9119d5069e0cb818902a2069c31486f50e262154850885d0ea6215c3e482131c3a08645bb8617156908661a390f327a614d44518a148427084c87993d30a6a1eb20d3c71107b2065c37a81890e262154850885d1062215c3e48151049e18a431d874b0dea069c109d0df24d62df20d3ce4316ed065e37a81890e2621548508857106a0544009819704ea069c1b58353102e30149708c0a834f094c37a871310ae20d438886791cba069c109829d1f06097421987b317d1084e10f863b0cf22244a6f80ab054a130495e87b318124dec60241a78e7e1e020cbc013032e1bd438988570f92205c0d34197832e0daa0d3cb2b27a626da0cbc71107b21bd40c4871310aa428442e883102a2004c12786790c5218ec7428311032e30646138c09274a4c4a0cbce431e1a30720c4c63702a31bd40d38213032e1c4c42e875302a2086413a8a57152e289430b8a9282a3084c0cb8189031a2a8413a81511c3a29fa109c197042629d210cc6f50e26215c3e482308427065c37a94910c7e29820cbc6f5032e09d4109871310ae215441a90a1046a303c83f8c168427069c1144197834e1bd438988570f9208a40cb92b916e24f4c50641a7843209d410981a7046b327c87a8c9684633cac8798a368433084c10c911919350866388862f00da08bc8af8b488427069c009821304ea063437a94e51cee52442e1909b10ba0afc2a08219066619dc31f942318761a1471342198432329c70e8ca28433426c42e875310621bd487a8cb1009219fc217821b0c060844303886a8427063437a9491167218fc4a5418da136215437a818c834f06240d38a5704ea303c37a871310aa428460b86851c5e0fac7ea41a78dea1c4c42b87c9032f26ec9e98b2c8313062413a86f5032e52445ec41978c7e2fcc3d58bee83131bd4389885710423c6c0c486330c5e33820c4c189032d01b61ec863f00d9065e37a871310aa28bc0c6c3471491062637a871310aa170c5938bef266614845f48b1d097a46445fb416786a625220a8caa921ea2a72036c3330cee3a12009c06d00262e82036c01318ea004c036827502ce05445f889e10a46094c824871310be1d5442a881110ae20340ab8ea50c7637f431b829d031211a459b812d1d4e2a6a0c4cadb18c6000c18b945f1f21059e0368275002605440c6818902ce4124389818d10aa20440ab8ea5032e08a453c41979a0a11a462b418d997a08a45424189802601b413a90490e26215c4108151031218fc0c68a950d0e2a6a0c6d0490e26215485082291a0a34342fe8d10831330441148a5a82cf273c5078a09089a23720a8c01318ea004c4f0801300da09d482487130a46215440881570a9a164453c80df190504be9e98a0880db004c5d080130e32215c5a687c927a62782009c23d002604bc13a815100da18dc0c4406d82a204bc13a90490e2621744188857106a004c03686790c6e06340cb8bad02ce2eaa0cbcb9f0b8e2064013868517a906365c78b9102cf15a49bd8311054a537a0a8c12f04ea412438988571042004c0368213171904be009871100da08f41ec871910ba1d4c09786290c6e41240b381a7032e063459089ad02a249c20c6c71910ba20c40138bcf15850546291871910be1d5442a881110ba20c442b880d164226b44718bcb158a04c42e3846b103211a41188235031a14fc3448ea5088e05420cbcb8f156e185c5c841678c52412431b85e50e322174418824f0cf2059c5d68e431755059e38c885d106241240b38fe3057e3a1414f82891cfe401c01e820f047e1e54892826b10ee171c344881882cf3abc5c7412f847a1c6443087e510ae2084009806d025e065c6708f1b02ce388c5604197802604bc388806d07b218bc824819706c904be38c8857104201b4009812f19c2084e78d8b9c825f1c441ec8dcf0c5e19dc19990491c363a141178e771775004e036823d213621743a9812f0f3209d410982530026086413187f518ed098e84d885f0eaa2154408885d1062215c40682630dea148c001812d1102277c59b854e84c7148c37a83808433426c42e8753043230dc30b8c3284332b644c58ad504c62b72009c799042609d4097823d213621744188857101a1bd4036879b088a004c84d82530cf2217441882a1053a0a3416f8219054a220c543842f1505220e0ab8981004e25f2009c6f52136215c406885d1062) (ReplayFast.packedGroup 6 0xb1621680ad078a3e1495b825d003e00cc24081f7270617942a782530c5205747c1861d088e4b6c1448e7f20da3f8c8128ef5200e0b1417d454f815a0f1424081f70b49120605681f70e2e1452216c0ad03de1c5c21684810c860f142a7873d0b4a1a1a240c73d0a2910b605681f70e2e145405681ef0f7e190c1e2854f256e31543a58293084207cc240826d19c210b2240c48107fd1c5e375873b258e02b40fb8e5506d51b3e98883fd0d174fac1d24689894a126c77e45a78b4e1a2a324d0d11c16412a2e7c6891cad153e13d8648888f0af406880e101ca242a20ac67b08350ce619c86ce86f7153c20a4339a6de173a056c0ad078a0ce41be86eb06ea1b8402686dd0b363f2a19cc299015b02b437587170046166c1e280ad06721e64a24837b088e1cbc0ae86428f33094c22b879914c11e6e80381831ef51e6605683c50b360ce4128824b0f361e64136479ba1a2122c2468e0b08ea00c4072866d02862cc23ccc3c50672443c1c2c38509950ce61e290d30b3618c405685d9067218a422b86870f3209442cd80ad078a09b42ec86eb0c223f2c9f447998b3602b42ec83390c5218c43df83c50a2a07fc22b851909d6132c3434023878a008a3c8cc3b186e30cc7648c308e970f14869472f8e6e18c430e47178e764b1a35dd0172022124c80e468ba0c6422473f4689a002126c802468799c230e2334c0090ccd18b61e390bb0012177c11043c78cce19a404e878c815b0f1c05683c502ab43741be40ad815a0f1c1bd944902aa1cec1e2833d0c5e18722a6ce511fde126c7f643c7815a092c75643558d7642e48e242d385a60f9a056c3c7015a0a640cc837c815b0f1c0aa873b067a18bc0569449027b0dd41aa861c815b07f45328155027a07e412580ad050a18f40fe93830c5e18dc19e83c702fa18b42a68e0b08ae09b22a6c33d0d4a10342a6462d878e05f420686a50d6e15322d2d3831c290cee5b58cc70ad63192030c0610c5905560aa8a7886730ec42d241558dd6166c0aa83c50532438c1be86dd0dc201347e542498062007c0a1415582aa1c442cd87bf0d0e092413a83c504a641eca2890a5256e48a4371805b1f061c8c30e832b067629cc0f680e71ede1cbc42e883106711a1e38882750c8519d61a8820a8c930d4438583a7080a0d443858f5a8b93184492982210b91169637585a48c5b397c72c84931cb5018603084a109364032030c0612029153e749854e8c3b187421045e38dd6050c1ab811f0bc61b92303c6810d1514be3c8852f1ff239f22e7ca030ae632ea2e6d06f20d2192481145a78b4e39f424c8e7a8b4f127483a4557841e1ae4a5c415582aa155a216c9d3188a10b438b8b928b4b512c409870b1f35132e265905a8aaf29a4756454f98be31a20aac1fd14fa0f1c96281550dba1a641bb819919ea41cc7418a650946127482f8ad120cd15368398e7f206e401c77a82f901e2462c91b452f9f76124c73c451b820a146a105c37506ee016410544cb9cfe125c83144c1889a148c88b44478b4a0df220acc5d18cd0e4e386816d13910e0699c871486730e4c6368c89185a4cc464043358c6651a2109c1b11a8a230206ed2ef076e24ca009c21301ba004c0f88a42865308bc2ed42139736037606e8213002607c453c421381ba323a0d3c09b012e0b8a06ec1a701ba004c0f885ce81bb069c00980dd03e218dc20a40dd866a03740d38213065229c219ac2130b9d0b8633b809b012e53a417043298f66167419442138426069e539836b14e6004c43381a70dea1c5442b87c9046a2d1a0d3ca7306d629cc0098867034d08f61a993d4834f2d1c19a863722be08bc33c823c831b48bc19c949f01cd0376009838103e2037431b85ce81bb03740c68013034e07c420ac3cb0dea28a453a41a78dea32e42e190af045e105453940dd888e063406e8275034d111e1098380888b094c4454381999a0e0453942f5a5062b3493e82f527350e060098867031908662bb856d1675063610c818d0ada2d0a10cc6f50e2a215c3e490f30a7206360c682190b9d0d9625985bc831b084c539836b168e063433c821922be08bc11ec6291922323411e930f1c3108f664685691921086631b818d8026063410c823d0ada2d5210cc219197207c4540434d8aee30fa0c6c34d1466063453a434d84260cd6645818d168d0a9e1f6815b0711098e06580d70685037606e8a52842707c400940dd802607c45f5401380260374109857b1355084e06e8213137e330c50b40dd81ba084c4d240dd842625dc10980dd04c60dac40b89d884c7004c38887bf04c618ec5ba4263802608f637a8c40846315dc4e840dd842603744bb42198dea1c5442b87c9046243ca06ec6f5002608f438a88552142084c06e86370c7615dc4e8901f13a90376131801304320a9c06e857719c10a9e10986f50e2a21548508013043218fc2e686f50e2a215c41a83630b864a0c42d90af0092112c297884d069e0d3415342638426276a11ec2131365086637a801304321c5442a90a1042608f44cc89a307de49ac9658685134218b44cf423d80261bd438a88570f9208d629c90f2846314ec42d42198426004c38889c31372205c4db42138af6004a036c68128c9004e0368a430026084c03688171731084e0368b9a83131bc43a841678d023c348fa936327be1aa20a8c2ed288d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c5fa4659881e0c5c516461b94ee1a0c53d460982ca182430e861b02ca1874329c0ad079a321a30ec353036242343f1461b878a18440b28c8927021c5443087e510aa42846428b9917d240642fe831715cd18461a9816504960ad46b7832514a109c611682bb04e22942304c3c5015a0f340b28a7f14fa17c69c0871510aa428453b8a7b14a617f452145ef802632722e4ce91190d0e3e009838f0b92344c5828bc71a2e30547c6926a8bc7432c5ff43c58c6601d605683cd00ea190a1b7d2c323e6199208ac0e504fd01d605682a100ea04540564075878a02b41b7807502ca2c422e4cc15178e16ee1f78d16871f0e3c68943c5815a0a5c00180ad00ea0f2c1e6816506de1bac53e85c90026223c1e29479210616ec4f443c58bb209b430686110dca3adc336866505721c8c74785bd0fba4b2203ac0ad079a190c05682a1015a0a3414b8165079a1bac28a8457078a09b4304860d0c22324c0098f5f06a6000c116925300ea29ca2e4c24926851476028808a83ff17840ff45178c72115a241c4bd1dc107fe3c681ff01360f1a23bc61f190d0d5e4568356815b11dc056816506a62c449f44477815a4adc1a98c55259e0dac63e8447836214ac263858e888b0394966428199f233d41408cfc882b094c0ae425981a2034c35041ff8d321e3432f865301ae09620a9c29904d902b695b84470d5a0d4c37584150c8202b42238a73082a19040448445256e1ab445283530dd611dc28b863f0e1e10dc25d81530cf642e20a9c4470906434c53984150c8211dc28b870f256e1ab4018835302ca1bac113815303fd145e319841488ef4adc356803106a6059428e81ff0f66131c1e4441594e610541a986eb256e111c3569253087610e401881650c2211dc81f8735091a07ac7b781fe88ef1c3c0f587b303fd10562238477088a115c86986eb0532484c20a4477888e111422b8a7321a64adc356829908ee1cd438f86db0db2110c530826d09d2472a23bd0d3088e111422b8a7309064adc356803100660d4c0b286eb0c863f441e2851728f207fc29581fb2186472c2c480e512ad02b623b843b015914a626384428a4f0c5ca2b451d88ee421a28bc2990b9209b20a9c1d502a5120e1288e368903004c3638d1d183649ac5e64479889a3272223c16506a6434c12884471dde434c12893e902864c14538444786a64fa475192c8882b09b453043c9802629f21e2c88f18710eae07080cf068507fe0db92c882cb07fc0fe8164871f345c3408d0e85031a0c679415386a6054c1f141ff878a4fa40b281f7078a0e3c40980290046059439e874b06e2082c1408403080a22b40ff80e704a63b443ab83568503108414083a4871f05940fb838e86fb0fac1be438f8e9609440b28143023e046c1b8825300461bac319864114e2490c387868d0bc61964372437d94ea29ec53b915914fd05961e2816527d10d5e14c84ba86ab39cc14a42598bbe0f1c11086a0843f15ec50241658e964adc1b88251048629cc10f8c7d147a059210fc74b04964adc1218a7300ea0944270836b18fa131c58e41558cfe429a09ed3c70b1502b623c843d0e1e1b92016d3810e29008e0168023078a07fc0fe89f9011601341be402d878a29cc0f781550047008c0fb821f0c6e008c09e944b043e04dc056870d06a20e64375922104b200ac01680cb01b218bc7b2851704da23fa12cc023027a0f141a880ad0e1a1baca258c550a4e3d140dc858f18f9087e09e8391027a514409e80ad078a0d441cc94490dd6087c38692210196036428e802d185e09b4386828523fa0eaa10fc13d07320d44056870d00460f14375944b026e315475085df06aa1cdc20a838e827b008c0fb8023078a02b41ab83c9027a096410f8f851d3222c4878837511f610c436e8b5e87931cec72a413da56e0d5c011886706ae008c1e280ad18aa092c967832f006600c429386dd02790d5e9e083570e76111c011435780460f141a98377027e04dc1ba92b7015a1bac1aa8705243622cc29386e50bbe19ea1aac6eb0c863acc62a413d8e5e0a8c5af86130c85008e01180ad0e1a0f141a88a73027a0eac0fe827b102600c4294413d83fa19d2011c3c514e60d5c0fe81ed03fe008c95b86eb015a04f412583551d5a19bc1ce8e3486af0cf4011c74b14e60f1405692b703fa07b4240802306ee1b8c36e83570aca0f14056903f04a623ac2418642804729cc01192b70e9601641e281fd03da1204056903f04a6090c27086430e120f2209ed2b706ea1b74371837d0e7a04f488f83c98aca1bac2f7805906e2090c30483c88bdf184c15145a59f2e41441c190048a9f447c2b2454d90961d8c3e18321128e380a240d11f282e05ca223c89906d510b62e986710f4d0f2682e8eb300690bee7a7869084bb308c2bc899482ab53640aa40ad878a02b414c90d2815b097430d80ad0be2486a056c25d0e6e0f2430d87170c6202b40fb81ef139608bc22b85151c2a1e42162cfa91bfe38ea12ec0ad03de0f140fb825d08ae17bc2f9862913b609745b280ad08b210c40f7944921d205dc1be939503ee1c5c28a8339081a1bac1b180af083e456c151827f212e0b9c76e82c518722b543bc8ab6858b153417d82c5228e1a2470442fb9cea411c24d9040858b3a7ca4b902c84bb10b47de842d015a0f1495b825d0baa0b1439182530bed) (ReplayFast.packedGroup 6 0x94c09f40b9807a0c0a03ac0b90c5e09240d087f10342000c12482750e1a4fa4869835121ce046c95b8251048600d43758f4500ea1ecc5394275834209243f88249000602e40d0835121a6090c9f490e702364adc12880350dd63a8c03a8a3d0c7e115c539921321ce1ce42de92e30b0a167c22186d9269a07ec79f42718d160f8a0d0c271034202e2138c249017219bc37592a9047631f20cbc39d0ccd05be51e852882cb113453a413f8492434a09ac3c701361e347258034817304d4001835104921bac09f870b04f609d42ec881b017227bc76b40b984ea09ec38586eb0bb2206c1a883a70e22441c95b90d311d618cc92993830c461a5405c413f826a000c1a882490e220594375813f02de09c438692b721a64fa4873934d1efa15d412881970352101c21b925306d60d5c32142dda2b251544a942719dce09c2153c56d0aee310a09fc13500060d4412481650dd64adc869822f048609440b7827106aa177c62a813e84e31c4434e8b7513862634865852713d908ee95b844718a905be0018f15027f0924869822f047504d60018351049204d478a8375027e1c2c13d932b074e077c79e92b702dd04fe0018351049204d41ba8243045e348409f813702ca1bac95b8f8f054e08a430f827110ba1d4c66f8c0315ea0f6c9d642a78f1a111c14a87d90e26215c63f882125ae3202138d0f9220a342a09ac00306a2092409a827104f6082c9954271826a000c1a8824921a64fa4409822f02360df41f142278b82181209ac00306a209243758379256e434c9f486ad048604d4113870b25fe09ec9818275076e494c5d7801707d6188c33e91091519089e0b2824900060de49f490d3048608bc95b86ad06a21bac11392f900ea0a942ef82950fb21c4c42b87b714aa288c84a8a7a844f000c1bc92b70492434c9f48135045e0d4437582710e1a0e4c1138a911916323c3788e7684e31f6453a871310ae208496b8a7684971a0c9d642498766000a11dca75266a29da013c0b30001000e05683cd000618440b28013256e172411d4003800618dc001823b0dd6009c1b58165015a0f342f788a706a60f2c31f87bf27aa059401380130ca5009e0b286eb0476000c33792a9004d08f62b087be847702b41e68165000606841e44075a69601d424741a18dd611cc539407581c20af4a7b40278c3a31f2001c24900ea094c0018353015a0f340b281a10026009c6128d2517a6347c34c86c71a3649ac2e3886d106a08ec9d1824a847749ac43987e510da20d41f78d1f161e1934152840f07ce0b041618aa7037a3b7a013c0750c7609c411d92b702ca068400980ad079a092436382a71a3a31ac0138b131d2233b2013c0131a464eb44228ced104608f40138cce854f06840b28013015a0f3413892b70b92059405683cd034208ec138824900261b1c16e82a707d60fbc4848bb6854f059400983cd054d0b760098bcd09022c241f78f8c84e309c40d08165002602b41e68aaa84e306840b28013015a0f3411d861700ea094c00180ad079606840b283cd049208ec1a9829d04e222440298ea326ee4b22138c0130d8e09c4153d1dd10e21d4c9d68ae884e3004c65242498c5201d211dc165015a068400983cd17e906860b280ad079a068411d8aa70c3a33a211dc1a102ca08ec554861d19d508ee0b280ad079601d420a863b04a6174c1a98271034208ec30e8c848477000c02d835304760a9c3eb423b8006016c33e904b21d2240a0d0c075082a094c001805b02ca174c1a982710c22538c31d8629015a0f341e5823b034243a44818035086a092458e8cec8343059405683cd079601d4314841504a6184400185d306a609c411d82dd069e06840b280ad079a01d431484150c22094c00185d306a609c41e5823b15d10d3e3418ca485bb059405683cd079601d4314841504a6184400185d306a609c411d8bf4854f0fac75183e28477016c9c0871510ba21843a987e504760a9c16e8903209619f49d68aea85bb0d4c09b811b07c60fac32c42a780b6538c15380350492111c60542a7826e297a11dd3810e2a2154850885d0ea608ec15393ad24d62ae2153d38104761c5443087e500b60d4c33e86832096240c09b811b07c60fac2078317144d08ee02d835329c608ec3eb83eb07c6046c01a8249088e2fa211dc05b0cfa1a0c8258903026e296203ac3c502ca182400980ad079a1b1c1c7824b054a01d468f8d1b1a2630945e98d250dee404a03ac165015a0f3403a83c50c120e3c12582a5057e004c363849106c60b746918d1d12de345c4b68c2917ae171c1e792bf0dfe20dc41a881d0faa208c42192d704ca180c302821b0d56012421284d7041e0c6c11d87950fda39143fd826f069e0a9a16ec165015a0f341e28609071e092c15282bf06a64adc00986c707860b741fb85c90a3e185e1f78a4c8a3f1bdc3dd8aa287ef2f3468c86fb20250b766878d09178e171c9d79111291d092e125800306a6059452883e701a20c9416e81bd23a50f0e0098c21183630545c588f511ee0f0c4368871104220d43a992d726f6086c1fad4ed0d550f0e97091dd249620d41fb83f51086086ca2386aa871f0d4c00986c7071e0f0c68f8d1b184a2f4c69286f707de1eec55382a5181a0f9a1e1c01319660d4c32f80130a3e321c0d883c28a3f32945518a4d14564ebc28f86168cbf)) (q (ReplayFast.packedGroup 6 0x8f61218c2314ea08c69a98a3282cb05942f341598ce635bc1f49235012e02ac0ac83ff1d0e1b843c681ad2549082e77785b0826f00c409b839a82b30ad40ac83e5284213d419341d98ce60ad494494f71c5619a20aec1b1262a1c9c2c886d7254247b209cc629002d015e3408ca0802f1c4400b81d900ae18dc09c873f0f020daa02fc0ab00bd04e638886370ce2076400b83c281b70d6479283e2802f18ec02b80db02ba005c1ac81d9004208c409c87d90e2a21548508857106a32041058c88846306c422083e7036a0ac41e28ec7147905760ec80db0c6e04e43ec871510ba1d4c1188057002e000c1ac815d047908c615393e505564eb45bc415d86b22d9a09cc0170e1a18dc06d805703b20d6401081390cf205741558249036a1b7c2ea83c91f1208c4121892d015646e49ac42498cf218dc06d805703b21ba4388924f01560b941548311176a08c49dd824282bb015c40b80db027219e426781d90042005c386815d036a175436f86790bca21f47c4892d01560b9414e829f1cfe3bd4835905b1c2a11420aec1d90c6e1c6443087e501b619e402b8781002e0d6434c86e9249e02ac76382e305ca0f7c18885b927f60a749d3413980ae205c0ec8021002e0d64386863701b61ba411e815d07921b949ce83cd04e604e4270423d99121c6442a90a110ae20d4640820ba5c2320a0aecbb5074608c4121935b1845036e0ae80570c6e036c0ec85b50c761c4461187bf074608c440b831704ea104a0aec1d900ae18dc06d815d000616d40fa92610c761c6443087e521d24fd49588c8517d2388c57140db83e2015e02b820b0ada29ba02bc20b0fb2076431b80db057e000c02b8a6f14fe148c38a885d1062294c5198a7914f629dc1e58391113e180470c846b06360fcc1a4811280af015c06d420b94e6005c06d82fb00af015c0ae40db83b2082c19d80db0c7608f206dc33b01b61c4412486350f7d092619d80db0416005c53c8a7714e21c6442b885d10aa29fc41a883121420d6434286af1fd61cac8848261097a16441f582490b1a1b6c792433b8416005c53982fb9e5e29c206dc63b14e6082c0ec80170c6e08f4386816d01b629c2155c57706f508f638887d9073a4f9419d8b79148a0a9c34082aa841729cc31d81d90e220edc31b83cf03b20eec1db8637002e101c1ac815d272a19c42e9836f29c61ba43888f21052a0bec02880d30b460d0c105823d072a0df2105c20b0e310ede1dd815d000627ec0ec80170c6e0efc1e68c47076d0f361df90b1051e503a1ddc01703b20eec31b815d0ba619c43748711079a0f3e3df839c879b0d643868f210dca0bec071909d07c50eee2e9867103b20eec9f78637217d0eee00b835902ba000c4fd81d90c6e0efc95383b7873a4f945bc82a7062e14e47a3439d8fb21c4c105c85d0ea6294c53d8a7f0c36082a138c70d04e1076631d81d886fb0e84151437987760eda0ecc3790e2207640fb837c86f3076431b839d06f20c440fb8c91191e3c3464a43cb94f229ec7868a7e84470d641fe92d9044609c20ecc379065e07621e2c58f26fa162a0ecc379073a005c1ac83fd25b24c449b38223005e0ee496081d90b3645121bcc017078a0de433c82e503764c421bcc379073a0dac1e243b7876e0a8a1e2ca7306f3005c1e28378879305b42e843c587fa0ee414d43b783264b021d9d06320da39fc24d8c48873b005c128839d298a31f21cec25114e50df60f7938a869f15ec2b689d684a319c41bc401784a22e6c1a783b704a22e6c1288017173109461288c7d06fa0d3c1d9801304a219e491a81b1073a11040da8ec708b210d4487437d800609441d98629002641f437a871510ae1f245a38ff71922323c646856906fa10ba1d9c67104a21c4431b83b307871cfc374872687670ecc1288c7c87670d3c374867102ba06c42238ec7083633ba128c6e904a219e41e283c304a30d3c1db86f5069e1ba43388f1f0e2218dc38a88610fca05741e483b30c7643a412893e5148a2de471682a684a319c40ae863b0ba618a41b786e91e3e0aa412843c9869e005c1db43c59e3e004a1e1c5b5069d0ece1a783b3076f07dc00943b38ce21ba478f8637002e321437a871310aa42845f48c890bfa18a464040178ce20d3c37494e302ba3c7c0d884471d8e005c2388960873b1fdca0081b1088206d422a845311c20e5e472949c872347d492d8a9a86f31ba478f434f8c6e29cc53d8379069e29fc53c868122d6478c42e85910ea649921c7c00314650df61608ae484a3174c33882fb01c605cc128856109f6412a1bcca730ce21ba478f834e86eb13bc27d92aa80af2c0c02b83e8869f18a431b834e86af067c0e9817a869f17c453f4303841e1ae435f42a98e4e07c439f42318af608c213ac7e110b245ac644425185f6520c0718d00849343e442a90a114e229e47898a76848715dc2bd89d4847724b45b141a1a21a455c154418d8342416a0b7c5d9113902b633b818c80eb1b7c33240038dd6092403a92b706a6434c9f48c55259e4f0c1218251026e000c056816f207e3dc2001c00304920d4c96790d3048601d423b80750492000c11d8c8684a718f4649416f8e0e0a149eb40758492434c03a80ad14e64f340b7420ba75a288a0d0c479072d05be383835104162c0209fc16f006901d653e800380ea0e44001407580ea) (ReplayFast.packedGroup 6 0x190c6e7837502420a0c2ee92a30916132c03d875d0ed245d477a8ff32426047c10683b287470e8c31e833908ae06321cdcf570736284c23489f287470e8c13d86430e0e0dd41478289050a0814202871f0e4606fc172440593960a0e1419036874709ec1d18c8a87b707040e8946a85073d5c2d684011f320a0c0e281b11f9d0e9627786a086eb0ee404386ce831718e4649408786ea09ec043814503160e921e1d3ed21ad0e960fb8639298a335a1bac0870c7609ec043863907721efc7ab818b0c72225c0fb94c50801062e1428016824b1ae443b4087810e0ee43674087810e0f6c09281f70289049609281f704ee190444b828907723d5c32081ed1e8e22b4798863f1eaa0dd45ff86a71eb104960fb8121850a0052043c3db0c820ee41bf81250516021c431811f0232046c7cc8fcf051e0e94202813d0b5241c42589405229d021e092829f07720f6c320828b1eae373c092807308260f0c090864105160ee42028401010e100c0738083081a0a6471084b122ee001c74694d28243373c1e183a5024205349f581d3027a01ac66b86ed0e2627dc42f87550315104e147812587721b3c14483fd02490f0e36d83c2824b0ee409283a527d64c42092c3b907b619042488277024a0a2c82990371cfe3e6407882ed03960a0c0a281f303723f3c0f280e7015e024426994991de90a0e7cc8e7f06fe0a0c7ab853102163932092c3b90c824fac7a081d302ea049409e828b1eae10064fb813116b50fde41f8622805f00bc00d825e87bf4004271900887b70ef47858f670c850cb6262858885e30cb44c2868314710856033821505e218aa1aec70d06b90f3e9719469091610ec2c443cd8e0e1e121e5c6831a210cce9f7862c83b333d44ff419786b20ccc33b8e71250e4a9415a80a908120f2c0cb418786b24a1c95284070796076419881868797177c0d6878d12ce02ac1f44223a63e1c34111439ba7322d021aec35d280d0d6e1ad839a87934fac09e43c58e0e1b9c1e1c6df0dc63b5a1dbcfc9076e209a1ddc359250d0ede407853e876b177c62643a38746113461743a38a2a179422b8003185e0e8c0a9826d23820a7c64a8c91191a2b941ce8225187a12647f343a3a1a2122c971843b27f10e765a3823715c90e6e1208cda8723016412f438b86b613ca1c4c6ef18010df6159816686df0b74646433787fa3d82139c02f06b609cc9eb4329835a0f9a124c003001d059e0d782a6801f0dbc64a836f001e05942bd81ef13b5003e1948249065e0dbc007916b10aa1f44850885710421bbc15f8165081a2e6c1a3838b1922059c33994eb02b20ad419b822f07d6182c2f44167a2d62154850885d0ea624740b38c8e866f45ac42b88210ce6056415a9421045e394c1f292d7035238ac646432986de2d1a124c36f168e269c572415d86522412007c63f06de05940f7837d0bca09241708711271605745a889e7174e1bd41a3871310ba21543e8839107d60e243c3814d07220ed40f781f30802179422b8677066e1cec04583ff26120e6c8e7867d001e508c1368c668737485490085611f4e32da1c8c6770e760e420aec73b02ca092433b815d06de31f21c8c3910dae1c9a1c8c677265e0f8c14b81bb23fd0df60b2824903ee18fc0b281ef0e224e2c33b873b02b20a5c6e78726849309241b7836b02c90dbe0fb8164849318fc0b281ef0c5e4e0412481f70cde1cec0ae8c7c84930924121929a868708bc1a1433b856a2942194c2bb0df908c648e89190ef508b615a94310d2e29420b2c00302c9076e194801482cb005411785db146503ee1af822c802b0054118406d897a0bd200ac00314e629fc07d8139146629e42ed823904661bbc42d85c3114245ac42e875310ae20d44108855113e0594524844b14c20d2c00a863f100201b453d40fb867628cc4d38a2306b20fa458192a5250e35bc07d801b03b606dc743859f098a3d2a1a1d28721fa35ba19ec3eb06221d4219dc10f1486294c6618a7e821f043c53943278af6267217dc5c126a908f622689c6846304e453a414b8d062062087c13914ea043c11e814b046108f61dc873d07fa49fa118c10f289228ca087c1fd021d052e4d38a22821f04e40a5823114ea000c51985db046608e45218a790dea0d1c2e1871522fa216c42b885d10aa20d442687530fa24a0c087842907161d1c3ff94650d0229fa118c13914ea0e3c4d3800314861bd48be823112e1052e0a58a7a84630cbc6b7414b94e218bc118863f03fa19dc78f86d1047a19744e4859d27ce052a118c62f046108b62f0822c85c7538c21642658dfe0992168c6e3175d0aae00191f88553072426f4079808e01e2153ce9510f109d6069896281f703ec168423d8462213c84b833d1076474431f82a307a219dc15f86a5000604e478f814508ae08f454c89851a52357c6b28d5d007e113484f423d846219dc78f86d5109e20ec11e867d0612478c0f685910b1213d4461423d846219dc78f884f212e0cf441d91d10c7e04e422b82bf0d4a473c660850d2252007c01b8489047a08c44279097067a20ec8e882a307a2000c5198a4314ee440c34294bc847b350c6e18de51bde369c24b909e846329cc0fe8231000604e431f823c846329cc0fe813914ea4e043898857000608c4124cb510c2a2baa118c00304624e044b88a1f22fa28ca118c0030461))) (q (q (ReplayFast.packedGroup 6 0x3444698ffb01fe395c0c5825310920afc16382c31fae3fc402e824c84a7032c069823b01a2234c07f8e57200e041480280cf1b3205f43cd81851e7201c408c855b0ab2154c21b87a504a6400212dc0e90145094e7fd8fd70172460c8ba424d8be60f3a05cce5701723f5a120c75f109508ee113823181f23b8a113c105200a402426c818b01fe395c01c8f6a831704148029007094a03fc72b40df824e400206ec84922ea0afc1618fd70f3e3fc2043c3eb27c5017e0438beb00be000c5a380df1736062c648831701ba3ebc64a40dd844e324c001805f057e0e7406e422780062d1c06f8b9b00be269c113418b84a6000c5a3805f134e18dc64540df80062d1c0438beb18fa017c53980df192618f464883170316322c30a87df1e1e103a0c5c18b01bf021c5f58c7d14e61c4411888610fca3dca043c05f057e29cc0438003168e037c1248b9b044f114c64540df8802062c64580df2436324a06fcc9300be08dc63e8a7301be19bc64881b108aa0fac64a91590c62323206fc05f057e333202fc05f15ca325406f8461192213446478681044e2e6c37d87370f02322c2068bc907d60d52113c3bd01bf324c63e8a73298a09245cd8c8b0272000c117915f168d017e539805f15ca324c63e8227046221548509029043632541f58c8f0dde47b4965859119224a747d380df06e908c6649916b1929089e63e805f19262b945398013043706c415a82d280bf2b9463e83c300bd06ae0d883590b6a0f9c3fb8441056208ec12d8ec70369017e64881ab191e18c464685c700be2e6c0018b47068e32541408241185e18ec64582270b220934412883110721d4c7e4871d04ca192ca32821b0d56135c43a880101ea1654118424d8df629cc3f485212539090631881ab0502017c0018c8f17362d1c64a8c8d0df60d1c2e382410c72322c113859124ce113424142418c72322c2608c6e8357017c31c8631000629cc16e81ab06b60934120816686b719cc17291eb01560df20d5d401000629cc18881ab0a42322c6488b9b168e325464686fb068e1a0c2e09222835716240d584c51c510b762c88227991632445cd8b47192a323437d83470b82492c4368821109a14cc7e4405f80061c1c1e0863900be08bc3188c8b19222d1c64a8c8d05ba0d147d6405f8c6229cc02f8c95192218e4645940106b6323434185c10dee0dbc1fa871d044e118c130841f06221aac42188211f9211343208c2e883f0d6c33983c10e0e0b9415180ab28e23ca40ff813e87eb1a0c3398831104621c4422924b0d56164418881af054e02ac172436f8c82115a02fcc9100be037631c8c8a80bf323c1e087070dce29cc02f87f7048209341179401192a28f41fa834501ba0dba1fac0031d3a2d1a02fc6e70e0e29cc91881b120520d641f583e7054a0ac42208c9516c61a043988ec70f3a164402f8f1116d10f0e2308ae4875b3ed439543a98ada15dc61543a591e60eb2169cec31f4104de12b8353035a3ba4169813686eb16047d04355a59621c43a987bb23ca0fd43034327818a200a162c427097e4c8c05142bb89da3cca0bbc49104e62b44245910f006205dc162419d8de23b6c902418d8f120672007cbd3001e2f12043c01706d500de16789570b79005e1ac902100060ee4043801703ee07f41ba870d0f660ea200bca73298a0ef466b92d905724c4453981f318b20ee40f7827100060d648108375298a3d9c0438f0b07fa005c1d290b709d60a2414d925f0cc9005e1dc8a7303de09c498881bb07fa103400b90511de60a141448fe1292a40d200bc00306b2408453981ef06ea52fc96c83bd07fa0aec7b38f0b0772021c98881ad037609c415c81f318b24abc0c6903b09f206a46fd8657081a3bb414286d5002e107c1aa8037064e414c77a83c3206d0c9e19389fd134e263a0c6d04b031a13f423d8642831b15042ac82850512103414d8eb90cca1e3401b828f0b4e063423590551fca525477b446ba1de1a9c3e08a01229241aca1d9062831b39bc81885512065021e04394c508d61cf463e4087a6220d64810846b0e7a0ee400192d905720ff40c692c1255e021c0fc8c59098a2a2a0c6c46b0e7a1c8496c866306b20ae498892551e42161c262818d03f23162235c46b07720ff421081ef051209c2235c3fd07724c4421083592042074449184c525b2196c91e83a8866f07cc073427187fa0d64138833688b3078c3e9445587ca0f8c32d94ee88a710d48af4451849e04e2221c61510fd10ee38586e906b2493a21ac22f02710e361c683d8885b1c548b586f118c110a6034809509ba452a20ac2eb10ed104e1248012880b335c1248cd08803000c5a343cf843a000c12f43c98a4617aa1d9c3b30eb238ca1e2c60d1c150ece26a885280231df43f6854b09c6004470643a39e22096490b86a0873743dc2d943919e864c0219cce1109190a0e4c4899713764d4c4e24273891a122c069955a841b40dc7f1812585d604920c6c1d3079104860908631192504860908375041a09cc19c85dd031909ce0908375078a4374141863d1396418c2ee905b084a401c0a2837f04e6132c3599073030e1a62106c20d0672335c1cd83cf20c508361e289cb1eae1004106820484e71c1c139863d07220a8c1d58071285d0a0e23a933c82430e8c388936f051e39fc1428fe3007a0a2481b80f104f6) (ReplayFast.packedGroup 6 0x5f400d8e57200e1e6c0c281d31e72447c04c801904120ef49c5401980060064802801b1cae1e6c80381851e723d0488f806b02fa046405992430b6e402402e8ee3007203ac95193f51ffe0b142b79002816709c406640998036395c3cd9007030a3ce488f8019200a01ac0598509018602e404c8f3e817302e47fd801b1cae1e6c0e98019200a02cc284806b01861f4c7f882e90b6e402480381851e723d042a0911f00ba3b8c075806302fa36647d992430552400c34d856e8187006480280b30b6e402405c8ffb0036395c3cd9007030a3ce47a08541223e04640e9805d1dc603ac031817d1ffa1ad47ce90ad05da030a059cd9900d605f400c900500ba3b8c00d8e570f36074c80381851e7202e47fd80d11e82447c38680b30036395c80381851e7201ac0be879b03a6080c0dc82091e82447c386811900ba3b8c01c80eb003240146cc8403073e106c4ab8e9b200642dc80482c51ffe4fd452785f52491034624880eb0d4a143c2858209081a1cec39384210d621f4c2a640b9803240146cc86bd0036395c3cd81d3003240140be806b0172142446b80d10832233c10080031761034600c90050b6e402400d8e570f36401c0c28f391e82150488f811903a6017477180eb00c605f47fe86b51f3a42b417980c381d2162c2b38fb30552400a05cc01b1cae1e6c80381851e723d0488f870d003240140be90cd01673e74486851a8037006480284b9017202cc8038019200a05f403594f301163ce400d800303020c7c7bd857d03a605d481f889681730064802817d096a3ffc05c8f390a76401a05cc019200a02cc2db9009200e05f425a8fff29e606e425780031f6640040e4883d0fde09e443140b3803240140be80b31e7212e4a7940b786123fc2059c17d025a401c0c08f7b218e211c02e81c104e24f9a02ec05d037e3ce400c900502fa401c0c28e570972012a02ed1d102e500660688019016605f403580d102a20174100817f016e030c39e840d1b3200648e881e120020afc48882db05b23feca3f80b880bb034400c91d100b905fe068801901663664035817d003203440a881ed23a2395c079873d081a078480084d700d20b6c4888fd705ae0b6410e415181a207848008069003205f40358203040a070c0e881d703aa10347d990091ffa02440bf912f23860afc0a88ffa82ff01ac0be80d1040601760e98f7b0032395c0bf805c81a300640df8f3903f2034210ecffb22163fc20fcc01902fa06fc79c900700d624dc29d8ffe83c300640be81e10962012a0f0c01902e7034402ec0af1e71006602e80191ffe05f4035879b126e395a02ec0191ffe01747a081f880bb078402e81d302fa4f9c0b98031003625940e981730052106422288ce83c300647ff81e103f33ce40be806b126e03460688e5683c3150402e80191ffe3b8c0be806b1b3224dc0fc81e1013602747f890031cae00e407784ff1d8a3b3c3b5900b2292049c80085cf287507e672b80390a8213fc2198431200640042e78fb683c3016c1ae870d03a600d41d283010832000c0668fb1045648e202ec0191ffe05f4035893700b9062e5008cfe814303bc8bf80a280bb00647ff818b00063b8c077817d1b32395c15180392a5a01742f9875d0ed2401c3cd81851e723d0488f8fb10e1a0284155418b82fa01ac49b812f9cae013e252900680333b8c077817d00d6006424884930942400472b829901160a7c7eb801f1ff60b1c8ba8e250eda402c3e182ef2a7d0066771804f025e062c0018029003205f4463814702623ce20c5ce57008a048c7b5412f809e395c7fd8ee304821dac3ff880720f245d4a4582bf05863f5c8058ff1043a1e7c18482bd200619147cf404f9dc6078400f804f1fae062c14f8ffb22ea1dbc405948b2016389409741e19dc605f4035808b031712c4097d007129e4002091c4db09b2402c483900881ef000c0a240df8006051a068c185200d01ae07c8ee300d6089a038d35d212501ae06f80710dc21b740678d9901fe395c03580d301a2033c4618ee301fe395c0c588510eba1da401c825a80d705f4035879a81d308c43cd40df820a40142a080df1ffe03a407f8e57295e1d6c3f6877d0fce21ac80085591ef607e40218ffd1f6652c479c847d0b0a38cc80140e981fe150406f8fff020a401472b80e9200200fc09740e98ab21e6a06fc105200a03a426d84d701be402a074d00701d201c407b8e5703c21e6c0c2839f223e3ce207bc0710dba1b8c065805101ee159421888e481ef03dc77180510a8201c436e86e30316041480280cb073e048c2ac8b5f2002064479c80411f6e400c21988e483c303a40f08e568293000c0a441f98a8207e403841e18a8201c40c580d3019e03444618ee310a21d6c3be81e11ef607e602183dd1f650786038839f024607840fc8e0681d31504038818b020a401406980d101963ff407c8ee301fe234c72b8ffb05da03a40e381cb1f663dec2ac9001046221443ad87ed04de50ec21183fb200508c60be835927cd03a672b8039011e062c074919280e308c407f8e57200e08ec0829005019e09347ff825302fa1e6c0c2894f1e7240042ac807084a709347ff80cb01a608ec06888d31ff603fc72b900703160414802885110921d6c3b282bf058e0b0c3f3880b1fae3fc48c69285201619143308f9f2005093606580d30476)) (q (ReplayFast.packedGroup 6 0x30d42b88a8483db07840f685c3148a04448ae41ed83c2000c02f87110f7e08640f681fd002507b61bf857701a107860f0863b14e9078600a8a7914fe08bc98d40a7872a029c44a41218e2219041e086390241074600183d88287050c8ee41c5a75e0d1c37d886d0f92213429a90f2836b08bc08741379056180a05cd021017100a6014813681df03bc76241ab89d645ca0d2c017044506462ec83b4809b0414026418d877e0e2a0bfc6d505a105d62ec81fe82bf124412e401b808a006a068cb8d186218e40688c3906b2298409c8451048a057a0b9cc31171a034431c8a61186205cc1228139187105ce1ac90210dd205cc1278451036a312c36c81aa82e718a41ac86370d320dec30f8c4b027210b4117829710ae417c3e4932082bf187c6164133807a11b420a40d18c7230e431b8c3729c6005c2e983590dd204e4117824f04aa091414a8c2b0de6057c099862901a104cea7185d30dd20d6414a8637186e10ec61580170de61c5443087e510aa428442e8753026605cc7118bde82e7492c34191dd0c324d5c2c993ad05da0c6428088e911ce0c9a099cad923ba28847878ad681a31bcc2a086490c6e30dc33894e30ba6175c2fb8297053208bc12a815f026603443418ad882671c5442b87c90ce2174c2fb822f06ce1b2c1b6885521422174418813f11d22f7c9f286192742492c8ee871d026204cc29e82ed0632135c0e791411cf1057e5f2813f15bd054609686a282930ad436b93f10675050e2e0868310da21bc438882110461d4c7e4871d09261aa20a0c6ff0d060fbc55f413f8e2a215c42e87b70ea604be84a81412759043e197840d077a4c447858f6707fa0ee414d842123fe1cf40dd80f903a2080c1bc810f02fa35bc34c82bf0d8e3f9481c905505da2b1c1478e82824715e4505411f9f922084421881f21421a0c8ee8225249617f4a2686aa823b26540988ab28237225c0b28f2a822f39246894111845e005207bc68305f64eac35440f3802e0922074c3ff1e7e004a06ec31f147211a44bc40d195be478c2c88ad7260a04fa05cc3ff07c102de0d886810b062b3415284bd111a0f9a059c1cf07f102660018b20811738aca18405180a203fc045406b802e2d3202ec6f107021812029c0f125d600f48d3404f8e66393a026c5b72401006680380190a723ce2021c5f30966115a00dc4d70926028200cc04f00863dec00c90051cc2395c06e8ee300a6431200cc01900863dec00d8fff200e013c7308e570946034200cc099200213ac0218f7b00363ffc803804f00321d8440a804d0246121c2a08e611cae128c2bf804f00863dec04c9001090e155408c8d9910ca02cc00a404d813212b4800404380363ffc803805f0032013408d8fb3016e017472b803f00864014074875b0efa38c40bf404380ba395c026811b1f660264800801b1ffe00646cc8111295e136c3ad900b0efa43ac2a0804280bb013402780f701120264800806b009e00c402e80b8816f047c08e80310132400400d8fff200e3664248849f022d013600d8fff200e013c05b84a3009a395a05bc04f00be01ac05b90090b6e40140268e5701ba02e205bc0b71f66401c02780191c6243643b0815f01a3013c00c80d0816f019400d8fff200e013c09790090a8a073407981991cae02dc80284d9022102de02780f30332395c02f8099200200640358d9909d6316417380b7261642e4771808f10a203ac3ad8e3f0b2e400c27384390caa402a05bc2e70032014c02c8ee31fae023c42880eb0eb6165c8b184e725e602dc805412f809e1ec4801812f01e501360268148825f006c7ff805f0b6e066480283b31cad03ce0a2814300b2434a04cc06b009e474c7718099200a118c02f812f1ef603cc2db83de825f401c00d81751ffd03ce027900700363ffc24a80190a8e48943f990d9102a010c2bf8fb3002a046c0a84099a00e006c7ff849509ae03bc08885011cae201c0619149287e3dea00dd007009e017c00c8099200203cc80292751dc605cc801812f1cae006c2a1817f8b6e40220b9c0f3200a10cc259941881e702648009007009e0064035849901e6201c3af91d31dc621440afce57033203da079c0992002401c24c84d7025e03cc72b412f8246013c07b80892831048e0278003189d03ce079850081a321440688ee2813304bc027809881bb006480384a510a21d94405875d0ed203ac28084db09aa402c801809d01ba048c7fd412f809e01ac05c84310956017608c8f7b02363ecc0e2811f023a042480380191b3201740af90d90ec2437472b8851094a045e80284eb10c9044600c94af231e214a027c04f037e3b8a027c17f1cae00e40888fff00be00640dc8fb3009e3dec7a085412486045c0b9812f2009045e0f880eb00c600642db90b52012401c801801b05524004173888709d62302027c019038a013c2db9009200e38c43bf878b022d013e0c690051cae00643ad804f10a105fe0888fff00be01ac0f889368223017c08880ef01d6401472b804d03e23882088d00702223dec0bac17500322c1a0bac0c31cad04460dc8fb30222071402280a3034a1d9a0b9c85101d648fa0a8c0031e1103a672b801900f9037e27d80e681a301ac8e940c3823201340c880de8173474c77140b386e23c2204cc00329f901762a08545090e13dc804401b893a530c428401980d6) (q (ReplayFast.packedGroup 6 0x86c4504037806e022c11780030f920954462891706da0544450403792421edc0478093116a3d8c01b408d924e017c005808d250620dc035840d0026216438c81e122d63cbc4a2408d811a256405a863712d102d6005808d12b204e4035896b22d6215c3db808f01260b2c12788bc811b002c046883710b202568b58934811b02344928095016a18a44af4095811a249449586251241023604a80930b8e1942035c00b00d6023400588ed017609240358629001645ac4af40bb80d623b400587150de23c2c492408da40a2492035c8ed10ae20d4035808d017602f441a89212506002c12494c501e622aa05ec00b127e3d9c12440bb8016256c07990e0811b000c42b88350f92023483e800b119a02fc471408d802e3d9c4668969011608bc04a809325ce0d9a035c8ed00d6215c04680bb0016092442a90a1017a237c4ac895f0dea0ad408883eb03f22532088c72d23ba19f4a518924817f10d47fb40bd8016114404640bb8016092441a80950126193c4af87810e7a2552046c8b510ae1edc049808f059a08bc005824902722482045c139001501ae0058857106a23b40459283011a269c001806a811b23b442b8821011620d494180bb011a002c00b8b4d036a176a048c1110bd102360468091012a023c375839907620d44a24944b048e08bc96b85e9124a16fc38586e5017a3f3477881bd02fd02f638586eb1f3610fc01a40bb801603cc45e408b817602f405d86e9002e022c45c8f1f12a1022e42b87b70016023c049808a817b002c049842f0c52249205dc01712b2257c05ac00b012a024c8aa916a811710d4166403780062312005c8a1125e002c02f400d815202ac10d81a9035a0ad46b7808b024605d4199400b8122025404981ff24f2002c16b800d03763f0a006d4730e6a0874a3992fd24f20b5c04880930fee00342c285a10b3a1e0c7b48fc1012602447e285471225003639a94730376088a005d473001620bc0d88eb10e6a0872005c037012a023c39a8461011a3c0c0058f050b7a25740f3891f03563bec2a1800d1dca0c14456813a801b02540478efb016a02fc05d80bd24d2068a005c08f012a00dc5e1800b1df613dc0fa82af18b1002e5e1808f012a3c0c0058ee5060a06b45e180b5017e02ec05e808d012a023c0dc85b70ffa00047808ecb093206040a7400b97860774006800b012a023c0fa85b71bf63c04783849911a1088e2de874d260214ac2c5403783ea079c39a82af006d0876266915083ff07fc0018641118a088c0478093124222d410e88fc844749e431b86710c4e24940478093116a23b4495892705961ed49bd421d889a3f1a0ffc073125d04eea39813b012a024c47e8921240e249a0fccef90dae4a1a0bbcd671abe1a9c6b44115828a045204dc09b013a035c06c9226824700cc33985e10566048a0a9c3970069048e33384c90cd5045608d80f79ac21c9a06fc1d701bd01ce1e9807281bb39a47e440738c7a000c03983bd01ba07fc08a8073077a037459182230e6e393c58c805f0c822c5423480f7043a1a4a06ec07301ba08ec4cd40dd877a1cdc727863101ba088c3208153024601cc59c415380e61cdc7278b42824705f40ab84690ae605dc7d1945f1eb904560fc8073847601cc31e87370c8218e408a836301ba393c0a989cb03ee05147a88c37089a048a0a9c36301ba3cd4039863d0e6e04541b180dd0e3e1b6c3188e4f19aa054c1138f5682a7190461b8f4925c643040a9826d053e0a3ca38941b1e9a1aec0008f3705d63362113d29d0289045631e811500e60d8c11180dd0e6e18c472786410c722b446188cbf08d251d41138f5d19e207dca7e42278e6e393c2b58cbe822b17941b7407380e6190428b4073877a01cc5d38639044601cc06e87371c9e0ef43208227022a30ac0a183eb24fe2aec2268fbe822b0ef40398641044e04545c64227977607dc5234115844e088a039c6410c621cdc7278073022a08ac1c2910f1c16385474184a320bd08ae5f0805e822b01cc1de87370c621c7c36c82230c720d1c1b180dd0dda393c08a80190bf608ac61587c721e508ae06e87370c62393c1c2848b221e00c400f8e0f028e07bc62741158d0619f484b8115070a30c474987710e862b7a08ac48b091a00cc08a407381ba08c4039822a8463037439b8e4f077a0f1486e8f511eae3d4c24a8c2b0a8e3c5c0c98e1e80e718e41a380dd06d2088c39b8e4f0f9a1f3c3fc807318620f24615407384461cdc14780190bfe1a0c33e829f00e6393c1188ccb047707f402f42319d56129a115d0dd1eb1088e02f863103ee29da06ec05f03fa037439b871f0dba04b41bb8631040628e210ec59109fe4aaa06ec0dd044604c4115805f03ee08741a387370e3e1bb4320863914da2a642e084c084571cdc7278a8903de27d2111c05f01ba1cdc38f86dd025a0ddc0fb8a3e81bb0374111805f03ee1cdc38f86dd025a0ddc31e86410c7228ec5188a37044f113477540dd8446148c02f81f7043a1cdc38f86dd025a0ddc37686311c9e0d1c098863d0c8218e40fe897b05e203742e0882c8447017c0fb87371c9e088c09881fd12f1088e02f81f70e6e1c7c36e812d06ee393c51a421d84060ef4521420383ee017a0ffc639163d05be385816e83f3000c5a741e180be07840f8834e83db4b2c0fb83eb2052004a0f0c1e103da) (ReplayFast.packedGroup 6 0x4b9409e810683f3066404641df815a0c44373829f053a18fc3198d331b9e077c2f189ed13ca186434e41df8e421c940c181851ada3d0407b41dd853a0a7c69941978daa0cb20a4cde91ac5041e37486e7080902b6144829f020e0cac0568633013e077406c80e3090a065c14e814883bb041c36b8f2d2042248a08ac6e90e421b9c39286eb022905c629c8d5a820f02b431780ad0da6041c13183ab051205c40608e0525d105c60568633013e0a7c14e8dcd1a6612946e7410782e2041c0ee81e303be1b4436a856283bb0c942054171853a02b4083832502e237140ee821903fe07e210cc6e90dce16ec60a41ff8c6602b20fcc6e903f1077636b81dc83f3027c22b844d1b8d05c636b817103bb4a1c00941718dce1b5c5e98bd7045a2f44340805f1ba61a7c3d98bb6820f041c0b880ad0da21b5c36a827b294a078c2b141078da21b5c083830105fe45c2083c1070c5e02b2083c0ad0dae1bac081827b0c664e7404f810704022ec40738485053a0a7c0a44107820e065c06c8518832f1b4c36880c107ed02b60cb80ad00bd076e34c86c71ba5065e36b830105fa0f82056c6e70dd2065c14981db015a190c79681dd217d076e37386e9032e0a7432186eb0656076c046814500be2ec449441db83b60a4c0f7801483b7065c149829d06560cbc11d86e90dce190c39087250dd6360c45f81db025a02320edc0f703b605120eec331064a24e20edc92900bd07160e286850cfe34520aacd0502aa341a0e2c3cb1a19065e14f81968367030c0464197853a1ba469986c10c7e373404f84a12969052669980d19b9a126c6e440ad8e4a069c131409f815a027c93c805e815b000c59c809f015a18e461840ad813e02b4068814915be08ac5f286150fbe388a0a4c22b17b2027c05680d115a6110c341809f0c6230ca068c05f01a22c3404f40d1813e118461b867304562e3461d8c3517b2170c0e240ad8c7a30da04fcc39013e000c0688c310826018442b8821015a2d3405e8f18816f078411440ad9872027c02f80d1186230ec0ed85db134e2b4c6188413186a018442b88211e321bbc11c822f134e20d442a8a49089630b41a2834b11f20bd425e8b53036202dc0d984071a8a02b461b40d19872027c02f81490bca114c0684149800628c40fb800308a22ab45a68637186e2c9418b85690c522cfa04fc05f1872027c0a48ce1002e298404f8149186e30e40cb8ce0837343443d385d908e9065e1ac806110c21f946188003032e205c10d8b5301460ea461d83eb24b630ca0cbcb3d17ba269c2ed834315ad052604f8c31187219bc0cb824900be06e44bf86d7029209245c68ad316724c9429b83a8832f298461c809f03ba000c56982e1032d07760308857000630c430a8b38813f30e400181dd03fe027c31b8c36813f018442e875310ae1edc04f8139045e04bc0fc41ff83ba0dfc2f280d11872000c2288aac83f3005c59241dd9872000c0ee88570f922e3409c822f1fee2ce20eecb95187106f641b886f119106e6954805e836b03b4163831c835b0a346e741a984aa04e202ac05504bd068e1af8ed282e707c45d8416f81662bda0b6c5ff003100b6030802c82770fbc8d141358d0617041bf806100ba498c30c93350fae217420a88310ea61e8438e935709ae03d409d40a38c66028a062cc1723ea3042059c27b26324faca5240a39e1618bc31480a304322de44d3834c814718a40518a231466269c53a40a380c221843f280a31ee62b22051d02907d618a413d80a3169e2d448fa87d710d22d3433e859102de1c8c3c940a3a0520fac03088610fca269c2088bec80c345ac03087150de631ea04fc0410271018638a86f122d6018404f8cf680c345ac051871922d61c446298061043d028e644871922d60e4c86a8242813f1c54378871922d642041c98c8880c305b48558776808308bc0d187b9108a04bc1228255002e018415282c9059a0c4c18c809f0d4e01045fb91e30b220a9c5f44041802e08bc0d1886f1a060e2438a88570f920d9c1b686cb06920104051409f802e09541228671045e068c42286a90cfa18a404f813517d1027e04f81a3108a340c1c4871510ae1f241b6812d01664d5c96a8a5e81674b5452c40a3802e340c1c4871510ba20c41bf86a701461dac3b387a104ce18143148c1d11e2411406291e280c308bc0d187b9108a04bc00b94e3134e0dfca1c921d0cfa1aac3548313063213fc0b98fb91a060e2438a88570f920d9c1b6834901660b3402080a30ed61e8413385f300c102ce11781a30f7221140978017134e4874a1c867d0d5213fc0b986ab06260afc0598a5280c318ec0688e2505320a14030417386fe10e4219863b052e0a6429781728167005c12a94e30c8a08bc0d1886f06fe3ee468183890e2a215c3e4836706da0d2409682ad0f5e1f6c0d490450166478a0d4c6a31911068e1a08859213105fe09188888017002c3a44079801601e20bac00b0ee9031600580c482c3002c2cb41518016464a0a7c00b1c8904ee0058e3c8247002c3a2411f80161d02064c00b01910446005914a811b02346e740f389f6058205ec44d167102ee11b8e6a816b00e484f409596c22bec4d38cde812704e4643408f80062d12046c5391ac1022e306864280d7450c1b99208806f047c005c00b006e215c04a4037806e0234035840d122e))))) (q (q (q (ReplayFast.packedGroup 6 0x36e4021c6e9027900260008009051a3732004c28d050a02b400080fd299a010c37486e70c86124400490971b6a360c6d4805b00a6374c02ec6450d31002637486e70c86124413080ad04ee36d46c1925d0eca202c0378009058236a4a458dd30d1e134c2804009a4ba1d94405875d0f2e1d6c3f6803d015a36d403e803d015a36d436987250d4e374c004868f108213e46e58dc9232e01740ce85cb047d01be37486e70c8612446c1925d0eca202c3ad87e7007a02b46da82770da61c84392806f0c8a19a4045807d0d4e374c347884109f6065c6e58f9f1b8e0d9466b408b8dd21b9c37582bf002e022c18b811681171ba437386eb03be305203ecfab018e140a03bc6e7195d01be37381da808703f400086130085016e01e948c808718cc14680d1013d000602180010a12017a021c05b00021244075804300ee363c25984ad1bc2088c03781ad1b4501be01e80ad1b7e50d43ad87ed1bd610943af80f100c61b4436a82eb026601bc0a7837f1bee042490f8df50abe138c8728111244a056c6b8407780b6000424880eb0086022c07484b3020e01dc079807d015a1c9416f87ed224a054408f86e7297603b46ce8d951e7620f402982c10a82369432285b703c22bfa0a8cd7d208635fa08fcdbb1b2e36e4212821e80ef010c00080eb00b6022c07484b3020e01dc079c10511b501de03b807d8eb61244a1a807c80ef0c2c25984910fda047c03b8dab1b5a3cec41e842528fa15046d8846f1b5e078c272809d115a03cc6d9411f892236246c3947d107a362c6c8809d117501de3f6916300c61244056821100ee36ec6dc84251e76047c2a08547021235ac1d090e481d312b4000408b800212b402f804301d6000402d84b30bf2041c045849107d613fc36987250a2205440f187d30cce2d6415d82e701d21c943698667015a0b7c2fc86e70d8e370c6c98db305823eac1ea8b1282a30004288805b01d602b436986d10dce1c9436a855f16b2075446d88ad0cce0c2c10c81e101e21b1c6e1408b8bf2482a02dc001095a016c69c8d3f0da61b4437387250daa13a427784ed0cca35042af858903c2150c65a405b800212b4259804301d61244319920b1a8603f410e4001808602b437486e7013e190c2fc80011a6234fc69594ad1a6e125469c84eb0c2634b42ab91df1a4d0006021809f03fe00046c784a31b0e022c02d817080031ba437380ad0c8617e40ff86130452054404594a900b614e40008d5e82a3027c37486e70c8617e40ff86130452128c0d58d9d297644943ad8150845313ac0568dbf1b46155c8ef8d5683ff027c3748103820607fa113c4571bc503f61468d3281db02b46dd94bb1b3d03ae076863301f901f624880ad00f601f40758185015e357a111c4910bf202b469f8dbf1bd612cc01e80f11bc201ec212875b0fda449423784e51bee183c6d1821f841e3db207ec0fd02eb1ba404f81751a7e07fe6f58497038f115c6f04175813e1ba40818d39092a529a081c09f0dd2128ca5b40fd80861ba4256809f01fa34ac6c784a31b0e10c49a1817081fb03b437484ad013e184c27585f90206146422b80fd02ea06ae0568d31094636e20bac175094634b42ab8d26800335742ab800082eb36742ab8d5282a315e4a4d4103815a03b430985f91b7e368c2ab8d5701fa06aa076c1dd16b2017c39086d1008602b437486e70daa190c256849106ca157c08380ed03fe05d46c88dc11bda0bb40a881c30396071c4568d731af64b949f58277020505460568dc101e201ec3af8151085213946f88df90fd61a641138db082eb02b40e7821f1b7237746f080f105da138c2a1817483ff02b46db81ff01e216aa10fc0ad039e087c6df8deb01e20bb42718150843f073c03180ad044601ec3ad87ed107a36ec6c482ed043e38fc6f78de70fd61a646d682278c8a014a111c0ad01e203ac05785391abd03b60568d311a6e34d469f8d391a820bb403484e3107a073c29c9149022234a407680af1a4d087e0e784e702a1087669b8d391a5601bc69640eb815a03c40758d4c8433124434c80430da21b9c36a84b3095a041c2af807b0eb61fb410c86c703c237ac48d8da2843337bc6fb8de51bf210948df41ff9baa375c6ec883d1bb5077e11b8b34820f041c69b80491a5507762db805e827b124422b4043852e010a045c6e90951010e04580431b8d030617595352869022e699808b050a006406084ad013e128c6e740c1815a36d40788dd30dd21b4c36886e71d7e3724248891a811702b4142808b0da21b5c6da8d3300323724078803f092e027ca1a86330eb6373c3f6883d1ba2487c1d38dc501821fac6d491f7070635b488f808c8183373c69980ad1b6a03c436a8dcb0aba15042a38d6d25ca163c864408b8dd21b9c256808a815b077405686e908ae0a746e380ad013e0304702829d09423732060c29d1b920a74056809f093637340568b590181041e01f803d1b0d030636094dd28f20302056cb590159040e36886d7235902b608381df02fa124405686d10dae0a7431f80890c660a241498d330032360c107803d00fa1d6c89281031b8a46b40958d6d25ca0f8a081c1030da6233c700925706fe3a1c43b869905f2374a083c1df03fa07a43688419083a05f424880ad0dae1b546e281f91a660a2414991ad0032360c107803d00fa1d6c892812b1ada) (ReplayFast.packedGroup 6 0x373c374850f004f115c04f801b8946371a002c0fd00021b4436a80051a7e158c0048539008a34a2007c0010a1e017a002c0fd000a34fc0568d3100021b9c39286eb0a7234a408c8ff3227e349c1728d2b058e263c0af850f013d0026373828b0a1e1efa002c1951a65000602f802d001e009c0ca819b07a20efc0be80050036002400086e903e23aec2c88039005e059454c8f8b148d00e605694cd1aba05dc6ac908b029100be02d80050002003c013819b005a07c4373802f0d4e3aec0f581fb062e28ac29c80ad0e4a37dc14b80ec805f359c29c8df2805b003c01383d100be07c45294027801e006c021805b0012000437386eb004e36840178d67028a00b40df8d8d12763552017c05b000200240138da1001e006c02186e90dce1bac14b8d8d02660dfc0e88203023500b605694cd0dd21bac0a2806b037e0afc0388d54804f010c04f863300b60014353800f015a000400d94cd008600243738297007201ec3ad8763224a1f0c0138da71b260bac107813306fe07442068417036a00fc0bb85391bed009e05694cd00f61d743b4875b0f12009c6be802d22ea00f2016cd7d10f600b48ba8d4b01f206ec6bb810d005e365402e8052805f0c2406f8e131b4900b637486e70dd63cac44b819d1471009e05694cd00f61d8c3e1875b00c61ba437386eb05d600b401780271a92356c01d8f2b112e4cd451c403b81f2025c8928789037635d4086803b1afe0c243f580df1b1636440e48e3e80771b9c886923306fe361420b81d0804f0bac05694cd0dce04cc1bf81d1081a0c7415f82030dd21b9c375811b004d00be074807a805b01ec3ae87690eb6449407786eb028a06fc3738d49041e04cc1bf81d1082e00fa007c005015a000400d94cd0086027c02d80090dd21bac1518633001e00b43ae8769022a023489f81bf005e353c15f80a4805b0004021801b015a53343908725109601ec6a7803b015e03da007c0ad299a018c37487210dd61b540be807f0eb61d8c3e1800f081a10840f781e91b9a006435382eb1ba60c7490f80eb057e37442c4802f09b206dc7208d78801f08bc007802d0dce01640688a5c80b31ba499a80d114ad00b637486e70dd6329459785db181d003e3ad9163062e0c546e680190d4e374c02f81fb03d63aec6fd92f71b510016056800100365334021805b00121ba437386eb00b200b420683b907a2105c007806f057e00146cd82ed06421f043af884b00f600ec01e40058dd21bac17583210f821d7c3d0925d109601ec002803b007e356c6b1802f0706475c6ac406f815a533419187c10ebe1e8492e884b00f6001401d803d007e0a5c6ad403f8dd6051488f81bf1a8e04ac6a8403d8dd6352c0378d5c805b0164056800100365334021809f00b6002403b8633005a00e403d909f1f561d946d080c7247500e601d8039007a356c0578d48805b02b4a6686e90dce1bac15f807d005a344c724803e805b0bac3758b4f0dd200b44d3885710c2304c68a87c90fca085c766813326764bd203ec0ad299a36846be925d0eca202c2834077852e0162038c0390c8e212a01fc6e70dd62d3c3748d1300e200fca1a80c10eb602ec89285c5297100fe01d803f1f7d01c637486e71a261bac5a785c125ae02ec4148bd30f9e0efc50c836c80b31bac5a780ad0002006ca668043013e016c00482a3045e18cc00c82eb00b205f403f875b224a01dc8af8267005a43fc10b40598dd62d3c37487210e4a016407b803b1432427c08393530262282a02cc6e90dd601640a38145005e06fc15f80b51a9d006e03e8d29003601160cd8d328037000469e801b1a86136c050401b8086000469e8009011634dc038807d1a521bac0a280451a8234cc04f86d10dae1b9c00d8d3f0bc6062c319855903ee487c1d791ee8037000469e808b1a6e01c403e8d290dd6051469c801b037e349a050cd3300fa34a4038805b001234b417580011a7a03d402186e90f8a140c15f8807101201ac3d087c31a560c8420a840d06fe47ba022c4d9037e349c02280a0820f04c450d40fd9d76017a03ec08b1a6e14ec69f4071811634dc03e853d1a52000469e808b1a6e34ec26a805b01ea010c05780711a4d01f6a5980ad00120a8c03e81070086027c02d80011a7a18cc3538d430fd634bca598d2b058202b400482a3011634b48f7837f01fa0682083d4b31a56010c04f805b000234f431986a71a861fac697808b01ea10343d480fd8c8a4bf425d40eb815a1c845bd8420811752cc021809f0956022c0758d3f0a7202bc69440ed9bf60b7a075cd3f015a00246958d2d00b61b4437387250daa0b9469382c70d72263420a837f0a9e53ea045c009015a0a8c03ecd3f0a72066c69440438dd2124402194a70002010c69e849f1a7d010e000807d0086377c6f9407d894a128424894ad1bc1016e00080ad1b7a34c4a66805b0eb644940048d970dd21b9c39286eb00fa022c0758db5033627940768d81041e017c0fb91ef037e0dfc172826b1d02062414140ed815a0a5c6da40eb81161bac0a280ad033636d2074c75d0ed203ba068c1f100bd022e0568d5f0a7236fa03ec05b0eba1da4056807d1abe06146df407d82fa02b437486eb254601f46a6909308be36e203ec17d0dd601be0df814480b702b437486eb025236e402d807b00fe00ec0be8d5f2546117a02dc0ad0252)) (q (ReplayFast.packedGroup 6 0x32b44988b5120520da4203834b00da084a049c06110c21f942e18bf114f23dcc641408f802e043c04782d525b1023e022805e811b005c33b805300bd022e2c48004802f005c12483b900be020e0fe81a4802f017c0b2801700ff205c002401782ca008405b8017000a00be0d890291c2e101c460401782ca008405b802f0bca005c00281b100fe111c2d092c90dc6239458e80831d8e250c19a84ba8113205c051407f8362385c7d082b9118101f6377910080f715ac04f407783620ad410d83e503e609d41ff407184da12ec04f406f8c5231ca000c001072101ae0008e1a80bb0004239405b800217b202cc00104f9014e00092a8809b0004480404580023c7a021c00124a500fe0008726807b0004372403982621b2480d402f80be07c40b24017813e00bc00b844d0aee017c0b2871108ae07c40e8905a805f005c04f8bed0aee2e7495c8c9e804f000c5a44023804626a485180b11375008e01188570f924f4c5ce4023a1f2516200bc203002e092400a822f22be291a00bc24900462d22002c00500e6005c5f4401b868e0fbc9e5401780be006c00b80270c820012013cc7f000a18f4644802707de2e62013c09f000a32243188c8502863202008c01127a5006e31c8004802f2c34002cc89190e005c0029353011d0016002863718fd005e5718001000a386c02f4005990e006c228808f190a00146418017000a321c009806110b23224377802727760c6c63f801b190e001464493bb0dde005c009806110aa4284965885d0ea64e5c9b181cf09b20afc42b88350bb608cc2c189150225009e6018c070d020d640de401b990e001400d802f0072009c57c8c89007a4eea013cc87002e269c601802719b900e601c8c89000a006c6438043007e4eea021cc87002e004c03088610fca215c3db8c0715f24da484a835925bd00fe64386ef002e0014009806110ae1f24017801b10aa428441a803d062e301c1b392cb06b21b2c1f58ebd07c100f664386ef002e004c0308855214221743a98857106a2b2c45b8af9062a0c6c965939726c60d641f583f309b2058497083e30a8205ba01cc435190d00be00d8c87002e00140018b2b169a2abc013c3172776322200dc01b00062d8200dcc8706c6025421a8017190e0014673801300c221548508857106a1f241b383450036338c9708c888037321c1b1862901290016642801717d2321c00d8027134e32248b5885d0ea6218409d8005157a22dc09a8af706b200bc3eb86a923c61aac1f583f107e603d426c83e302c21504059402f8002176438583590dca09ec33e862300720fac01791ec80730d64385827b075e0f8c2aa80b2805f1bbc394928e800b00e45388673034e061c6438c89007219cc0d386ef002e35bc19e8004804f321c644916b10aa42840018017165600bc01e8b1b199217f433e8026807b322401780031196061c538402f8002005c0018b2b190e45ac43087e510ba1d4c3778aaf062e092c9c893ad20322d741f5867d1636176413d83590e161b9431191ad075e155406d401b991200bc4a08c8714e245ac430803d030e006a01ecc8722d621843f280171806388c57a4039845e00bc0018c87168a176c63f402f802e2fa46428093048a08bc643802f00723224377813f0002321c2e981a929c6114455e806110ae1f241b383590d960a543148aed15ee052c01dc63b013d00e6228800316362abc030885710ba1edc3a98435025d00be6448cc3190d00b63f08410804f50c45ae401b9766005c601813b1911005e6438c89004e005c8b588571042006c124810f045e398c6414027804e005e00b8c870492006e00d8c7e804f2efc538401b8036094402f401b94e207dc6438a7108a20daa008c3ef0f95003e226809e800b004c15a867307ca0fa400680148003000400d80c30002003c0448011000a1b4437386d5054212c4319828f1ba637242b2816d13d9006e00082a10119003e007800121ba0232008c0010542373a007c2a10001001600082a100be004404f800f1b9a001437486e70c8618346e484991b9d00460078dcd015a36d433e80010e421b9c39286eb096212dc6e48e8f1b9e16f46e380ff03f237ec2c88da9002227944a78d4f015e0a6407b8d8305be0b0408e40118002373c36886d523c61a740d98564801f000425c84ef0002040428c80058d6e37346e7800f000a3722007c001024e12c46e38009893e027a002c4990c7e027a000c0050c7e0002002c1750012027c007805f000200442db8004802302b439087250d8a049c6ef400f801e0774002400f8012027c00080ad0e421c943628d3d0932127c69c81271a6d002669f86e9038e027c2508df3009a00163748005001e027c081801b0022003c04f8009000a03f400086e909d6017c2898457005a128c01386d10dd61b542b18539032a3594951902a805b1adc07880630da21b546fb82ef09ce009c2a08563032a029c6ec81cf0e52166406440278c5e443a00dc00f013e02b43748dbf08ae06aa008cdf5001e027c00286e90946089a007c00f01f9002600080fd000a002400886e91b9e009c0e981050a1e08240c7808c802302b436b872108420414008850b01e602e2008c6e9013e115c00d8dce80131b4436a85631ba235b400280fd00021b9c0168dcf030600249c1819f092202bc6a788510eb600442568dc8805b) (q (ReplayFast.packedGroup 6 0xfa4a108d6f02b20f9402d800c804f18c400040218c7a000200ace7f20b6030c83140018002004e039805e800301f401c8021009a0afc0008029062e00541ac802700c2020c34086f926be024495040018002004a014c001002600e400a806100420134579806e800301f431b8000804f01f400a807f06d5008e0c2906c803f3e5c836818321ba39f200ac0010ce20052000c05f003e024400a800120420f8c1f383070cb6001405088c0800302440d1802f002a017400086e306a60d8401380ad00aa028404e865b006a0f943ce81f703e223046238028803f000404880150e4619ec01186e306a6009c05693a9003e479c0f892a28047024481083e307ce0c1c0f388c10a0a02842de4021800201b200ac091002a027406580d501ae03640108005008a16ba00ac03f002a008c01d86e307c60f9c18388c0807716e40134023808a014c00080e30142009c00286e3097a029c27884f507c64b24030934b07d601640438077267e010401d833f0079005601f800106d6008c00a80a7000a02b427d8074804751041f383e50dc2536a00ac08f0e7e005400281d723990056000836b011e00bc0d18095019e0414051890511ca00d470392390046023433180150415028e763879d205601c204ac0e7059e07544778026811f079419b402f811e0294056400181220002014c38d1615000602f81f7004200a401781c103e202540028023004e4fd489f88630db61b8c1f4800125fa01c204ac05f03ee008404a81f5014502561f283e3055e1b8c46080a1004d00be02f81f7004202ac05480eb014203b404a802e81db017c0fb8021015603ac05480a281d7008c013808f02a5028e02f81f71d86028422c80eb007100a61a9825700520f9c0a982af011e02b405188c081d70fac030809107ce1b8c36e86e106b202b401384bd25fa03ac845933f0616188c04340eb87ce0f940f192dc800b024400240e9847a2772039c1f700e601f206fcef3206a0b1c7f040db8e0221ba068c02502ba0ac433d40158e1a005204fc465013d0326233809e818f124c04f40c58932027a061c497013d030624d809e817f127404f40bb8942027a05cc4a3013d02de224809e816b15e404f40b3892a027a058c4a5013d02be234809e800b163400240ad8b1e0012053c4c50009029626380048147130c00240a18b3e001204ac5a10009024e2ce8004812306c4002408f8a560012046c52d00090196292800480170194005408986c20ca2009c013195d021e0098ca48107004c63c407d802629f203bc0130d8d01be0098ba480db004c5744061802632aa026c01317e901060098b12807b004c614403b8026349201cc013196500bea0980e6804f162c0024023835e001200bc1c502a900561ac803c8027004c2288022802700bc00b89dd002e327c01386ef0af649c41178015004e00142bd813100be00e40118003002e05cc03580770362004c7bb83eb13060314609403980be005c0fb8a74805f008c228805f03e2023a011c05f004600bc128803b0046009c8b588570f9202fc0028023005e06a4a7180390b2201040198031054d010609c93051f7100e601c803b22d6215c3e48023005e174c0d494e30c6e009c8f691e30cfa4ecc09c822f06ce0d140208061149601345434061a3c619f409c822f27661bbc9318061143e04fc52040618ba606a4a71804d00dd01061f58b52807300ec011802f008200e403e800480730104030856d007645ac42b802f0dde008c0138139045e00e403681f1130d01b609c822f027e2e02020c061007600bc3778023008204e450f806d148101060138023005e04e40208a2280c3008c31b806114f501f60498087205101860118435004600ec8b588570f9206a4013836d025a1a8c002402f807645ac42b87c90046009c0178139045e09148af800514860d9c1a2861e805f00bc01d916b10aa428442b8835004618dc1ac8061048a0954002861f00fa4bb453c83ad14ed01f68b5885d0ea628f431488a91136224c12588ae80c304e4011403b804604e4011803b0c6e01f45d3806110c21f940028359005e091430f8a5f145a388c554407d80fa008a01dc023027208bc0138023007645b431b813919622e9c0208aea8077008c2bb803a80fb114c013402f8772020a011c08f00be07dc00b8c9f011e017c0f88027002e00bc5ce8347004614e403e402f804e023c02f802f0262018443087e5000607dc0f882831ee60012017c06110ae1f24013883500be023c001801706d20d140029231298a2d4c04481b1005e10242039239054a023464b938d1931023e00b8a74804f0e3c0018b51000a017c0478003004e2d3c048859124c6000c0478629169502460018b4f01262d3404881e10af607dc292899b253e004a049c1a902ce091409c4091a1f2215485086ef0c8a07b2047c003002e2d22013c0170c6e009a046c017193d01b6117813e802f01b40b280170826017c03586730136023a036c06d011a005c339809b0126005c339806110aa428442b882107760ad41f5860b000a01dc048409380da023400b8673013629fc047c077000901b6001800500c2215c410808f0126179c299853d00be005c2f4822f002a112c2278855106a1f240b9806d0dde1d3c1a2806110c21f9442b8835036240a41f383eb080e0a9410984bd24fa10445f8406d857e) (ReplayFast.packedGroup 6 0x2c0dd8f571dea1b0c73f829f05320832003c005013a00e401a81f1002600540cf801d05320a3c00c800720a63d5c7cc8fe31e4e01e405b8a46800f001401c80b30012007c2758006802b07c4042800501c600e401a8027032605ec0129475002e005200ec01302fa001404e8039033e0a641478019003a416c7c98fdd209a083c03d8e46803b00e40114013800600d401c801321ba01d402486db000a009c01081f1004a01c486184e90115004ea3a85dd03e253f2005c0d3012a0f8a002c0390042472c0024007806a00e4003801703e20084861817d1f2a41942a281cd00260a640408199051e3f7c7a98019041e011c085800b0846117429d9056802700d4001819f1cf602e40099056802f07ac0f8808500ee023ca3a80171cf602e482b4017816602fc73c400783d607c404280390042430c01a907120c6005c0038077011e51d400a400780d200e40138f99039a152c639809f000d005e01c80350006437400a8013a8ea53f2003cf9902fa067c7ab8299051e042c9f08fe300321dfc107804702450016002817d0072009c010801f002e03fc040819303320a7c14c828f0032007481b8fe31f323d5c07a820f000e1234244854100da024404980431c8e1c8c5789053243e004a003cf99003e009c010800720c6482c34784d720a63c9c7549024803b009c01c801f006a0024062805f010a123422b90568027236c009808905be0f1c1b54017802e39fc05d80c120b647c48314017801202c40628e7923e239ea002c005010a017a002c039004e0084001848d005600a405480c31dfe272c00280d503aa074c056801704fe3c9c4428bbc800b030c0288039006a009c001805501420234065801d00e202b413f9475054624f40024029805601d405180490dba00cc01885bd007e00a2019c0751d1d00c60138039091a00ac01a805301fe115c038402b807200848e5402580ea01f40518003014a122c0188c4f06ad005e9ca8071053200d414780fb00e20a8400f828f00421a6400b8007018a415a00bc699018e002400b908e803b041407f80d3006600d49078071004e1222000c00100de1b7400e809b0052021c04e88da803b0004037806d0dba01d407080e5056e009401f80210ee5000603a8035241e00cc0248021004e0a8400e80710002472a00ec075249a0322000c0e301ca00cc015801d0a2a01d4041805901a20002064d3bf0b79004e0098206800349e400040c380264fda056c121000102ae009878e8153004c1d140a78026428a052c0130671028e1e680008143004c310409d8026111204dc01314a1025e0098e10812b004c06640939cce0002048c30d0001023e3c18000811b004ca3540878026381a042d03f0001020e78e800080fb393c00040778026433a03ac735000101ce38d800080df1c1c000406d8e0a0002033c01317cd01960098b2680c3004c5f7405d80262fb202dc01318250166009840a80ab004c104405380260802028c0130409013e00989ba809b004c599404b8026307a024c71f000101160098ace80830f5c000403f802611141cd401f80021904000863120da007c73e80b920b2008e28b8000803f004c020828f00320a647f0801f06fe008c246848b01c61114018817b0b49008e00080412586008c727804f0e4602140408639008a47a4025905920de005c332809b0f1a05a40c8401f80020104011863d010a0204022804b20de0be443b87a321b2007c071804909162b4401890590c720a7c00b9035007e1ae4779404980020114025906f05f221dc3d190d9003e038c06c820f00ce4b0c83480230c72399c8f0872320b2109c024801702fe1e9c084878c803f008c00f848d050e15040b581c302c63e5a025c4f90d4100fe04b8023010a4b0c01f8475037219b416b91c0807f004c04b808501ce020423f8221031a4704205803e808b0004961802301ae0384072848d091247c431c8e67087a416439187a70d3241bc00bc00f002d0106000906d0046418405f80b31cfa416414f9035008218e4147829908b600647f0906900960114828830f060e41bc81185cd0bfe1ef2025c01320da02fc73e802300960dfc0c993070b49012e83680bf1cfa0a7c81a8019004610543d190d9003e064c0cc8f971eaa151ca6540458856064c0cc8f9700f23d52020c00120da02fc73e863d053e3ae4779903500460a647f080df051e0064175820f0aae1ae443b86bf019241bc34c864500820c24187902320a208541f687a88083004c1bf86a1088a064c2d24023800241b4013802320c202fc0598e7d20b2012c28e829f1de618f4147829904b240d400c8fe1060641ba011c0010026009c01180411cfa012c139903f21ba0f6a020c001004e4b0c836801f017241648f88ad1024e034c071903f009e41bc22b82e303b1008e009800120da08147088735207e1c7c381848d20c202fc0598e7d00a2416200fc0410072008c00f829080470004011903f00bd008e0208e7d1e82008c7aa4041800201041bf817d0c825364025828f053e3f847798019024a40d2020c00101fe05f4020903f0c82387ca0d8f9718a23d52020c0130002211c7cb906d03023d54320801e807f239415883e0807b0004586805e80770004009903f0e0a1cd40328093177100e63208000806b18e4000402f817a2d22014c09107c500369b98673056a)))) (q (q (ReplayFast.packedGroup 4 0x38ba00ec09907de0132004c03d00121a0c0108ba280130024001868300422d3a00dc00b1335006601a802116dd002637b8347003a170400c802307de0024419814d1f1610442c887df109a14842a485630035008e011837f0d0a1a0c33e80210096011400a801e804b14d429980dd06d1008e9db801c803f35bca109289056a02ac37094f6803b1a0c00e80350042016a00ec683003e007403683ef068e1bdc0048387106617ec0a68f8b0b2210443ef884d0a42158a00fc3470d06008401a800b07de282c0048786803b008401a8cbe8037019c1f783470d06006c20787df0f920da4010800b026227c200dc0670d064edc3428311003608bc0108cc51ade2bba004c7d50059001e003800880030a84000401980e6000200bc29d0001005614b800080270a34000400b80820002004cca7196219fc6564007800e1a0c02b4007995232c43428ca2800b027490540018002028c02f400180be001404e8039006a001c000900f000a021403a80d3007200d40108ccb0012007c2de80c5016213dc82b851d1cf5002686184ef08ae3f6a000c007010a001404e80390042000405980091996007c86184ef09d641948338729209d000600280e5004e00e40038097000209fc00c808501c605e403a80490dba027426990531f323c9c17b81cb07c6) (ReplayFast.packedGroup 3 0x4c400ec3b70d9a009200dc00b13cd00660108039007a002c00980b50032006c00e800f1f9220a43e78235135d007601a800b1419006e01c80b5006a00f4005801b009e029c67d401b80121bdc00785c11f92089440f80c5026d006600589e2802700e4009800b016a266a009c01b0042017c00a8017004e00d401e8b51007201940098b1f00322db40a08009156235bc34c8457005e4212009c027007a2d4401c80290026026400e802300fe00ea014c0390179004e00a8013002e000401a806516a200e422b903d1d1640447f4831705d6018c1078e390f2a4494134803704cd008e5be8b7316ae0024057815701b6)) (q (ReplayFast.packedGroup 2 0x201200bc001194d0056013800114ed002601380610003006400a80170002008401c85f90036002400e80350016115c074903d1d163fa4842949b0d321d6c322916325d6409c34784ef09f201c200ec01b0032004c0988039006a00f400e805d00222e7200ec00f0039006e00c8039006a004c64f800f0036) (q (ReplayFast.packedGroup 1 0x400b8005140e00445e0400580022e7c0078013000a3e947fb40058026000411b8ae7045e005c00a8009000e3de40068005003d001e02f806b000e) (ReplayFast.packedGroup 0 0xe40018035004e00f400580130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32008 : (runProg 6 (evenMask 217) (s32008,get4 s32008 0) p32008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h80 h84 h93 h94 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32008 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R Z7590 u28 28),(R u1 Z4 1)⟩,⟨(R u80 Z805 80),(R Z4886 u48 48),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1582 93),(R Z5624 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2633,Z6719,Z2633,Z2633⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4005 u38 38) u102 102),(R Z7808 u108 108),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),(R Z5023 u14 14),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1803,(R (R (R Z5727 u38 38) u45 45) u102 102),Z1803,Z1803⟩,⟨Z2827,(R Z6845 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z367 71),Z4478,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R (R Z5297 u48 48) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z5851 u48 48) u127 127),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3034 57),Z7022,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z550,(R Z4748 u14 14),Z550,Z550⟩,⟨Z1355,(R (R Z5432 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2332,Z6358,Z2332,Z2332⟩,⟨Z3425,(R Z7223 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3776,(R Z7639 u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z4925 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1654 u94 94),Z5648,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2659,Z6743,Z2659,Z2659⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4079 u14 14) u38 38) u102 102),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5051 u14 14),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1831,(R (R Z5743 u38 38) u102 102),Z1831,Z1831⟩,⟨(R Z2876 u127 127),Z6875,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4531 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u20 20),Z5324,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2083,(R Z5870 u127 127),Z2083,Z2083⟩,⟨(R u126 Z3200 126),Z7054,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,Z4796,Z599,Z599⟩,⟨Z1384,(R (R Z5460 u38 38) u102 102),Z1384,Z1384⟩,⟨Z2431,Z6430,Z2431,Z2431⟩,⟨Z3501,Z7273,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R Z7714 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R Z4953 u14 14),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1704 65),Z5676,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6766,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z312 7),Z4266,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1077,Z5216,Z1077,Z1077⟩,⟨(R Z1897 u45 45),Z5809,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u116 Z2923 116),Z6898,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z487,(R Z4628 u45 45),Z487,Z487⟩,⟨Z1228,Z5361,Z1228,Z1228⟩,⟨Z2189,Z6018,Z2189,Z2189⟩,⟨Z3317,Z7111,Z3317,Z3317⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4835,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u84 Z1429 84),Z5494,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2509 57),Z6522,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,Z7336,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z88,Z3864,(R Z7749 u28 28),Z88⟩,⟨Z917,(R (R (R Z4991 u14 14) u38 38) u102 102),Z917,Z917⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5701 u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2761,(R Z6814 u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),Z4350,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1126 u94 94),(R (R Z5259 u38 38) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),(R (R Z5827 u45 45) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6959,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z517,Z4694,Z517,Z517⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5394 u45 45),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2237 u108 108),(R Z6130 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3355,(R Z7159 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4855 u38 38) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5594,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 Z2551 121),(R Z6614 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3616,(R Z7526 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R Z7594 u28 28),(R u1 Z12 1)⟩,⟨(R u80 Z809 80),Z4890,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u93 Z1591 93),(R Z5629 u45 45),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 Z2642 116),(R Z6727 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4022 u48 48),Z7824,(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5028 u14 14) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1814,(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),Z1814,Z1814⟩,⟨Z2838,Z6858,Z2838,Z2838⟩⟩,⟨⟨Z387,Z4498,Z387,Z387⟩,⟨(R u71 Z1171 71),Z5305,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,Z5855,Z2061,Z2061⟩,⟨(R u121 Z3058 121),(R Z7027 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4771,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1364 u28 28),Z5440,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6374,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3441,(R Z7234 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,Z7668,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z4933 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1668 1),(R Z5652 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6750,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z287,(R Z4104 u14 14),Z287,Z287⟩,⟨Z1046,(R (R Z5055 u14 14) u127 127),Z1046,Z1046⟩,⟨Z1845,(R (R Z5747 u38 38) u102 102),Z1845,Z1845⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6885,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4542 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,Z5343,Z1212,Z1212⟩,⟨(R u121 Z2125 121),Z5958,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,Z7060,Z3231,Z3231⟩⟩,⟨⟨(R u93 Z628 93),Z4807,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1390,Z5475,Z1390,Z1390⟩,⟨(R Z2448 u127 127),(R Z6454 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3517,(R Z7283 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R Z7727 u108 108),(R u1 Z45 1)⟩,⟨Z899,(R Z4962 u14 14),Z899,Z899⟩,⟨Z1715,(R (R Z5680 u45 45) u48 48),Z1715,Z1715⟩,⟨Z2735,Z6773,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),Z4278,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5236 u38 38) u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1919 u102 102),(R Z5813 u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2941 57),Z6906,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4649 u48 48),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u57 Z1244 57),(R (R Z5367 u38 38) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2202,Z6046,Z2202,Z2202⟩,⟨Z3323,Z7122,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),Z4840,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1433,(R Z5498 u127 127),Z1433,Z1433⟩,⟨(R u57 Z2521 57),(R Z6542 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,Z7347,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R Z7754 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),(R Z4998 u14 14),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,(R Z5706 u127 127),Z1773,Z1773⟩,⟨(R Z2769 u125 125),Z6823,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z334,Z4423,Z334,Z334⟩,⟨(R u7 Z1132 7),(R (R Z5266 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R Z5835 u45 45),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6978 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z523,Z4711,Z523,Z523⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5400 u48 48),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2241,Z6166,Z2241,Z2241⟩,⟨Z3373,Z7176,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z790 80),(R Z4869 u48 48),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5600 u38 38) u45 45) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6634,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3627,(R Z7542 u108 108),Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R Z7608 u108 108),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4895,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5639,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z6734,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4046 u127 127),(R Z7843 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5037 u14 14) u48 48),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,(R (R (R Z5735 u38 38) u48 48) u102 102),Z1818,Z1818⟩,⟨Z2854,(R Z6865 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4518 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5311 u127 127),Z1182,Z1182⟩,⟨Z2074,(R Z5859 u127 127),Z2074,Z2074⟩,⟨Z3071,Z7040,Z3071,Z3071⟩⟩,⟨⟨Z574,Z4778,Z574,Z574⟩,⟨Z1370,Z5451,Z1370,Z1370⟩,⟨Z2401,Z6390,Z2401,Z2401⟩,⟨Z3447,(R Z7244 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R Z7690 u28 28),(R u65 Z32 65)⟩,⟨Z869,(R Z4940 u14 14),Z869,Z869⟩,⟨(R u65 Z1689 65),(R (R Z5657 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6754 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4114 u14 14),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1054 93),Z5202,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u116 Z1854 116),(R (R (R Z5751 u38 38) u102 102) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2907,Z6890,Z2907,Z2907⟩⟩,⟨⟨(R u42 Z456 42),(R (R (R Z4549 u38 38) u102 102) u127 127),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u84 Z1220 84),Z5348,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u42 Z2140 42),Z5986,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7082,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),Z4826,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1421,(R (R Z5481 u45 45) u48 48),Z1421,Z1421⟩,⟨(R Z2452 u127 127),Z6482,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3524,Z7321,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R Z7736 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R Z4979 u14 14),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1735 u38 38),(R Z5691 u48 48),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6802 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4308,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R Z5246 u127 127),Z1105,Z1105⟩,⟨Z1923,(R (R Z5817 u45 45) u48 48),Z1923,Z1923⟩,⟨(R u121 Z2949 121),Z6919,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z497,(R Z4659 u48 48),Z497,Z497⟩,⟨(R u121 Z1265 121),(R (R (R Z5372 u38 38) u102 102) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2226,Z6066,Z2226,Z2226⟩,⟨Z3333,(R Z7129 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4846,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u84 Z1437 84),Z5504,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2535 121),(R Z6558 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z7376,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3884,(R (R Z7763 u28 28) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z944 84),(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1789,(R (R Z5719 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u126 Z2803 126),Z6832,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4449,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5283,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5840 u48 48),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z6995 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z538,(R Z4734 u14 14),Z538,Z538⟩,⟨Z1322,(R Z5407 u127 127),Z1322,Z1322⟩,⟨Z2250,(R Z6218 u108 108),Z2250,Z2250⟩,⟨Z3382,Z7202,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z797 80),Z4873,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1562,(R (R Z5604 u38 38) u102 102),Z1562,Z1562⟩,⟨(R u116 Z2599 116),Z6662,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3645,(R Z7568 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3754,Z7615,(R u65 Z20 65)⟩,⟨(R u1 Z828 1),Z4901,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u80 Z1640 80),Z5644,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2655,(R Z6738 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4062 u14 14),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5046 u14 14) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1823,(R (R Z5739 u38 38) u102 102),Z1823,Z1823⟩,⟨(R Z2872 u127 127),(R Z6870 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4525 u38 38) u48 48) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,Z5318,Z1198,Z1198⟩,⟨(R Z2079 u102 102),Z5864,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7045,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z583 80),Z4787,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1375,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1375,Z1375⟩,⟨(R Z2426 u48 48),(R Z6410 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3491,(R (R Z7253 u28 28) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R Z7696 u28 28),(R u1 Z36 1)⟩,⟨Z884,(R Z4947 u14 14),Z884,Z884⟩,⟨(R u65 Z1698 65),(R (R Z5661 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6759,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4231,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1064 93),(R (R Z5211 u38 38) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u116 Z1863 116),(R Z5796 u48 48),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2913,Z6894,Z2913,Z2913⟩⟩,⟨⟨Z477,Z4602,Z477,Z477⟩,⟨Z1224,(R (R Z5352 u38 38) u102 102),Z1224,Z1224⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6002,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3304 126),(R Z7097 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4831 u48 48),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u84 Z1425 84),(R (R Z5487 u45 45) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u80 Z2490 80),Z6502,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3530,(R Z7328 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R Z7743 u28 28),(R u65 Z69 65)⟩,⟨Z908,(R Z4986 u14 14),Z908,Z908⟩,⟨(R (R Z1760 u102 102) u106 106),Z5696,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2751,Z6810,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4327 u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1118,Z5253,Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R (R (R Z5822 u45 45) u48 48) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z6931,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z505,Z4679,Z505,Z505⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5388,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2233,Z6102,Z2233,Z2233⟩,⟨Z3341,(R Z7136 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4851 u38 38) u45 45) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1443,(R (R Z5587 u38 38) u102 102),Z1443,Z1443⟩,⟨(R u121 Z2544 121),(R Z6586 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3609,(R Z7508 u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z163,(R Z3974 u14 14),Z7779,Z163⟩,⟨(R u84 Z950 84),(R (R (R Z5008 u14 14) u38 38) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1794,(R (R Z5723 u38 38) u102 102),Z1794,Z1794⟩,⟨(R u126 Z2816 126),(R Z6840 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4469 u38 38) u102 102),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1148 7),(R Z5288 u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5847 u48 48),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3030 57),(R Z7012 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z544,(R Z4742 u14 14),Z544,Z544⟩,⟨Z1338,Z5412,Z1338,Z1338⟩,⟨(R u42 Z2257 42),(R Z6254 u28 28),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3388,Z7216,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z801 80),(R Z4879 u45 45),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1574 u29 29),Z5619,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2613,Z6706,Z2613,Z2613⟩,⟨Z3656,Z7577,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R Z7591 u28 28),(R u1 Z5 1)⟩,⟨(R u80 Z806 80),(R Z4887 u48 48),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1584,(R Z5626 u45 45),Z1584,Z1584⟩,⟨(R Z2634 u52 52),Z6720,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4006 u38 38) u102 102),(R Z7812 u108 108),(R u84 Z183 84)⟩,⟨(R u84 Z998 84),(R Z5024 u14 14),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1805,(R (R (R Z5728 u38 38) u45 45) u102 102),Z1805,Z1805⟩,⟨Z2830,(R Z6847 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4482 u45 45),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1165 71),Z5299,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u38 38),(R (R Z5852 u48 48) u127 127),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3046 121),(R Z7023 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z555,(R Z4749 u14 14),Z555,Z555⟩,⟨Z1358,Z5434,Z1358,Z1358⟩,⟨Z2334,(R Z6362 u28 28),Z2334,Z2334⟩,⟨Z3427,Z7226,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R Z7647 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z5649 u127 127),Z1659,Z1659⟩,⟨Z2665,(R Z6744 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4086 u14 14),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1017 84),(R Z5052 u14 14),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1833,(R (R Z5744 u38 38) u102 102),Z1833,Z1833⟩,⟨(R Z2877 u127 127),(R Z6878 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4534 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1208 u20 20),(R Z5326 u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5871 u127 127),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u126 Z3201 126),Z7055,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4798 u127 127),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1386,(R (R Z5461 u38 38) u102 102),Z1386,Z1386⟩,⟨Z2432,(R Z6434 u108 108),Z2432,Z2432⟩,⟨Z3503,(R Z7274 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,Z7715,(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R (R (R Z4955 u14 14) u38 38) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1706,Z5677,Z1706,Z1706⟩,⟨(R u116 Z2713 116),Z6767,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4270 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,Z5217,Z1079,Z1079⟩,⟨Z1908,(R Z5810 u127 127),Z1908,Z1908⟩,⟨Z2924,Z6900,Z2924,Z2924⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4646 u45 45) u127 127),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1232,(R (R Z5364 u38 38) u102 102),Z1232,Z1232⟩,⟨Z2194,Z6026,Z2194,Z2194⟩,⟨Z3318,(R Z7114 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z705,Z4836,Z705,Z705⟩,⟨Z1430,Z5495,Z1430,Z1430⟩,⟨(R u57 Z2512 57),Z6530,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7337,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R (R Z7750 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R Z4993 u14 14),Z932,Z932⟩,⟨Z1765,Z5702,Z1765,Z1765⟩,⟨Z2764,Z6817,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),Z4359,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5260 u38 38) u45 45) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5829 u45 45),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z6961 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z518,Z4698,Z518,Z518⟩,⟨Z1288,(R (R Z5396 u45 45) u127 127),Z1288,Z1288⟩,⟨(R Z2238 u108 108),Z6134,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,(R Z7163 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4856 u38 38) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5595,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2556,Z6618,Z2556,Z2556⟩,⟨Z3617,(R (R Z7527 u28 28) u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R Z7596 u28 28),(R u1 Z13 1)⟩,⟨(R u80 Z810 80),Z4891,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1604 u127 127),(R (R Z5631 u45 45) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2643 116),Z6730,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z189,Z4030,Z7826,Z189⟩,⟨(R u84 Z1004 84),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1815,(R (R (R Z5732 u38 38) u48 48) u102 102),Z1815,Z1815⟩,⟨Z2839,(R Z6859 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u1 Z389 1),Z4502,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5307,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2062,(R Z5856 u127 127),Z2062,Z2062⟩,⟨(R u121 Z3059 121),(R Z7033 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4772,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R Z1365 u28 28),Z5441,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6378,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3443,Z7237,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R Z7669 u108 108),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4935 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),(R (R Z5654 u38 38) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2697 116),Z6751,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z290,(R Z4107 u14 14),Z290,Z290⟩,⟨(R Z1047 u29 29),(R (R Z5056 u14 14) u127 127),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u116 Z1847 116),(R (R Z5748 u38 38) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6887,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4543 u38 38) u102 102),Z436,Z436⟩,⟨(R u84 Z1213 84),(R Z5344 u45 45),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2126 121),Z5974,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7062,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z629,Z4809,Z629,Z629⟩,⟨Z1391,Z5476,Z1391,Z1391⟩,⟨Z2449,Z6462,Z2449,Z2449⟩,⟨Z3519,(R Z7289 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R Z7729 u108 108),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),(R Z4963 u14 14),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u42 Z1720 42),(R Z5685 u45 45),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6774,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4284 u45 45),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5239 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1920 u102 102),Z5814,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2946 57),Z6911,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4650 u48 48),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u57 Z1245 57),(R (R Z5368 u38 38) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,Z6050,Z2207,Z2207⟩,⟨Z3325,Z7123,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z722 7),(R Z4842 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1434 84),Z5500,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2522 57),(R Z6546 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3566,(R Z7349 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R (R Z7755 u28 28) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u20 20),(R Z4999 u14 14),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1782,(R Z5707 u127 127),Z1782,Z1782⟩,⟨(R Z2770 u125 125),(R Z6825 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4426 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R (R Z5836 u45 45) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6982 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z526,(R Z4719 u127 127),Z526,Z526⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5402 u48 48) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u42 Z2244 42),Z6190,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3375,Z7177,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z791 80),Z4870,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1553,(R (R (R Z5601 u38 38) u48 48) u102 102),Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6638 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3633,Z7547,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,Z7612,(R u1 Z17 1)⟩,⟨(R u1 Z819 1),Z4896,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5640,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),Z6735,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4056 u14 14),(R Z7845 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5042 u14 14),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1819,(R (R (R Z5736 u38 38) u48 48) u102 102),Z1819,Z1819⟩,⟨Z2855,Z6866,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4519 u38 38) u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1186,(R Z5312 u127 127),Z1186,Z1186⟩,⟨Z2076,Z5860,Z2076,Z2076⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7041,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z577 80),Z4780,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1372,Z5452,Z1372,Z1372⟩,⟨Z2418,Z6398,Z2418,Z2418⟩,⟨Z3449,(R Z7249 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R Z7691 u28 28),(R u65 Z33 65)⟩,⟨Z873,(R (R (R Z4941 u14 14) u38 38) u102 102),Z873,Z873⟩,⟨(R u65 Z1692 65),(R (R Z5658 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6756,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R Z297 u102 102),Z4206,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1056,Z5206,Z1056,Z1056⟩,⟨(R u116 Z1856 116),(R (R (R Z5752 u38 38) u102 102) u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2908,(R Z6891 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u42 Z460 42),(R (R (R Z4550 u38 38) u102 102) u127 127),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u84 Z1221 84),Z5349,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z5990 u28 28),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u126 Z3301 126),Z7084,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4827 u38 38) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1422 84),(R Z5482 u45 45),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2453 u127 127),Z6490,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3525,(R Z7322 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R (R Z7737 u28 28) u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R (R (R Z4980 u14 14) u38 38) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1741,(R (R Z5692 u48 48) u127 127),Z1741,Z1741⟩,⟨Z2746,Z6806,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z322 71),Z4322,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R (R Z5247 u38 38) u102 102),Z1108,Z1108⟩,⟨Z1977,(R (R Z5819 u45 45) u48 48),Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z6920,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z499,(R Z4666 u48 48),Z499,Z499⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5383 u48 48),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2228,Z6070,Z2228,Z2228⟩,⟨Z3335,(R Z7130 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4847,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u84 Z1438 84),Z5506,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2538 121),(R Z6566 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,(R Z7384 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3886,(R (R Z7765 u28 28) u108 108),Z141⟩,⟨(R u84 Z945 84),(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,(R (R Z5720 u38 38) u102 102),Z1790,Z1790⟩,⟨(R u126 Z2807 126),Z6833,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4450,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R (R Z5285 u45 45) u48 48),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5843 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R Z6996 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z540,(R Z4738 u14 14),Z540,Z540⟩,⟨Z1328,Z5409,Z1328,Z1328⟩,⟨Z2251,Z6222,Z2251,Z2251⟩,⟨Z3384,Z7209,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z798 80),Z4874,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1563,(R (R Z5605 u38 38) u102 102),Z1563,Z1563⟩,⟨(R u116 Z2602 116),(R Z6674 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3647,Z7571,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7619 u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4902 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u80 Z1642 80),Z5645,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2656,Z6740,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4072 u14 14),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5047 u14 14),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1825,(R (R Z5740 u38 38) u102 102),Z1825,Z1825⟩,⟨(R Z2873 u127 127),Z6871,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4526 u38 38) u48 48) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,(R Z5319 u45 45),Z1202,Z1202⟩,⟨(R Z2080 u102 102),Z5866,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u116 Z3106 116),Z7047,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4788 u38 38) u102 102),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1376,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1376,Z1376⟩,⟨(R Z2427 u45 45),Z6414,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3495,(R Z7254 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7705,(R u1 Z37 1)⟩,⟨(R Z885 u20 20),(R Z4949 u14 14),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),(R (R (R Z5662 u38 38) u102 102) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6760 u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4234,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u93 Z1067 93),Z5213,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1866 u108 108),(R Z5800 u48 48),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u116 Z2916 116),Z6895,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z478,Z4614,Z478,Z478⟩,⟨(R u84 Z1225 84),Z5354,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u42 Z2151 42),Z6006,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3305 126),Z7101,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u80 Z680 80),Z4832,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1426,(R Z5488 u48 48),Z1426,Z1426⟩,⟨(R u80 Z2500 80),Z6506,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3534,Z7331,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R (R Z7744 u28 28) u108 108),(R u65 Z70 65)⟩,⟨Z909,(R Z4987 u14 14),Z909,Z909⟩,⟨(R Z1761 u102 102),(R Z5697 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2755,Z6811,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z327 71),Z4334,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1121,Z5254,Z1121,Z1121⟩,⟨(R u7 Z1987 7),(R Z5823 u45 45),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z6953,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z512,Z4683,Z512,Z512⟩,⟨(R u121 Z1276 121),(R (R Z5390 u45 45) u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,Z6114,Z2234,Z2234⟩,⟨Z3351,Z7153,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4852 u38 38) u48 48) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1484 93),Z5589,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2547 121),Z6590,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R Z7518 u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3976 u14 14),(R Z7787 u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z952 84),(R (R (R Z5009 u14 14) u38 38) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1796,(R (R (R Z5724 u38 38) u102 102) u127 127),Z1796,Z1796⟩,⟨(R Z2821 u102 102),(R Z6841 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4470 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z5289 u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z5848 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),Z7016,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z545,(R Z4745 u14 14),Z545,Z545⟩,⟨(R Z1339 u94 94),Z5415,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2258 42),Z6282,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3390,(R Z7217 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z802 80),(R (R Z4882 u45 45) u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1579 u29 29),Z5620,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2626,Z6713,Z2626,Z2626⟩,⟨Z3661,(R Z7578 u28 28),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R Z7592 u28 28),(R u1 Z6 1)⟩,⟨(R u80 Z807 80),(R (R Z4888 u48 48) u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1585,(R Z5627 u45 45),Z1585,Z1585⟩,⟨(R Z2635 u52 52),Z6725,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u84 Z184 84),Z4014,(R Z7814 u108 108),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5025 u14 14),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1808,(R (R (R Z5729 u38 38) u45 45) u102 102),Z1808,Z1808⟩,⟨Z2836,(R Z6852 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4490,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u48 48),Z5853,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3047 121),Z7024,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z561,(R (R Z4750 u14 14) u127 127),Z561,Z561⟩,⟨Z1361,Z5437,Z1361,Z1361⟩,⟨Z2336,Z6366,Z2336,Z2336⟩,⟨Z3428,Z7227,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R (R Z7648 u28 28) u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4931 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z5650,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2693 116),Z6747,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4098 u14 14),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1023,(R (R Z5053 u14 14) u127 127),Z1023,Z1023⟩,⟨Z1836,(R (R Z5745 u38 38) u102 102),Z1836,Z1836⟩,⟨Z2878,(R Z6880 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4535 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),Z5340,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2121 121),(R Z5872 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),Z7056,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z624 u14 14) u29 29) u45 45),(R (R Z4802 u38 38) u102 102),(R (R (R Z624 u14 14) u29 29) u45 45),(R (R (R Z624 u14 14) u29 29) u45 45)⟩,⟨Z1388,(R (R Z5462 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2438,Z6438,Z2438,Z2438⟩,⟨Z3505,Z7275,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3828,(R Z7719 u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R (R Z4959 u14 14) u48 48),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1712,Z5678,Z1712,Z1712⟩,⟨Z2719,Z6768,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4271 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,Z5219,Z1082,Z1082⟩,⟨Z1911,Z5811,Z1911,Z1911⟩,⟨Z2928,Z6904,Z2928,Z2928⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4647 u45 45) u127 127),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1235,(R (R (R Z5365 u38 38) u45 45) u102 102),Z1235,Z1235⟩,⟨Z2196,Z6030,Z2196,Z2196⟩,⟨Z3319,Z7117,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R Z4837 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1431 84),Z5496,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2516 57),(R Z6534 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3551,(R Z7339 u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R Z7751 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R (R Z4995 u14 14) u48 48),Z935,Z935⟩,⟨Z1768,Z5703,Z1768,Z1768⟩,⟨(R Z2766 u125 125),Z6818,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4366 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5261 u38 38) u48 48) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),(R (R Z5831 u45 45) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6965,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z519,Z4702,Z519,Z519⟩,⟨Z1296,(R Z5397 u48 48),Z1296,Z1296⟩,⟨(R Z2239 u108 108),Z6138,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3359,(R Z7169 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4857 u38 38) u102 102),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5597 u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2560,Z6626,Z2560,Z2560⟩,⟨Z3619,(R Z7530 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,Z7605,(R u1 Z14 1)⟩,⟨Z811,(R Z4893 u127 127),Z811,Z811⟩,⟨Z1606,(R (R Z5637 u48 48) u127 127),Z1606,Z1606⟩,⟨(R u116 Z2645 116),Z6731,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z194,Z4038,(R Z7827 u108 108),Z194⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z5035 u14 14) u45 45) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1816,(R (R (R Z5733 u38 38) u48 48) u102 102),Z1816,Z1816⟩,⟨Z2848,Z6863,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z5309 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2064,Z5857,Z2064,Z2064⟩,⟨(R u121 Z3060 121),Z7037,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4775,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1368,(R (R Z5443 u38 38) u102 102),Z1368,Z1368⟩,⟨(R (R Z2345 u110 110) u125 125),Z6382,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3445,Z7240,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R Z7678 u108 108),(R u65 Z30 65)⟩,⟨Z859,(R (R Z4936 u14 14) u127 127),Z859,Z859⟩,⟨(R u1 Z1677 1),(R (R (R Z5655 u38 38) u45 45) u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2698 116),Z6752,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z294,(R Z4110 u14 14),Z294,Z294⟩,⟨(R Z1049 u29 29),Z5196,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u116 Z1850 116),(R (R (R Z5749 u38 38) u102 102) u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6888,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4546 u38 38) u102 102),Z440,Z440⟩,⟨Z1217,Z5346,Z1217,Z1217⟩,⟨(R u121 Z2128 121),Z5978,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7064 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),Z4810,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1392,Z5478,Z1392,Z1392⟩,⟨(R Z2450 u127 127),Z6466,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3521,Z7307,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R Z7733 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R Z4964 u14 14),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u42 Z1726 42),(R (R Z5686 u45 45) u127 127),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6775 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4303,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5243,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1921 u102 102),(R Z5815 u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2947 57),(R Z6913 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z493,(R Z4651 u48 48),Z493,Z493⟩,⟨(R u57 Z1250 57),(R (R Z5369 u38 38) u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,Z6058,Z2212,Z2212⟩,⟨Z3326,(R Z7124 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),Z4844,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1435 84),Z5501,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2524 57),(R Z6550 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3568,(R Z7356 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),(R (R Z5001 u14 14) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,(R (R (R Z5717 u38 38) u45 45) u102 102),Z1787,Z1787⟩,⟨(R Z2771 u125 125),Z6828,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4427 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5277 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R (R Z5837 u45 45) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z6987,Z3018,Z3018⟩⟩,⟨⟨Z529,(R Z4729 u127 127),Z529,Z529⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5403,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2245 42),(R Z6194 u28 28),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3378,(R Z7184 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z794 80),Z4871,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1559,(R (R Z5602 u38 38) u102 102),Z1559,Z1559⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6642,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3642,(R Z7548 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z7613,(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z4897 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,Z5641,Z1637,Z1637⟩,⟨Z2651,Z6736,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4058 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5043 u14 14),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1820,(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),Z1820,Z1820⟩,⟨Z2863,Z6868,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4521 u38 38) u45 45) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1191,Z5315,Z1191,Z1191⟩,⟨(R Z2077 u102 102),(R Z5861 u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7042,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z578 80),Z4782,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1373,(R Z5453 u127 127),Z1373,Z1373⟩,⟨Z2420,Z6402,Z2420,Z2420⟩,⟨Z3488,(R Z7250 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z7692 u28 28),(R u65 Z34 65)⟩,⟨Z881,(R Z4943 u14 14),Z881,Z881⟩,⟨(R u65 Z1694 65),(R (R Z5659 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2704 116),Z6757,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4211 u38 38) u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u93 Z1058 93),(R Z5207 u127 127),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1857,(R Z5794 u45 45),Z1857,Z1857⟩,⟨(R u116 Z2909 116),Z6892,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z469,(R (R (R Z4551 u38 38) u102 102) u127 127),Z469,Z469⟩,⟨Z1222,Z5350,Z1222,Z1222⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5994,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 Z3302 126),Z7088,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4829,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1423,(R Z5484 u45 45),Z1423,Z1423⟩,⟨Z2488,(R Z6494 u28 28),Z2488,Z2488⟩,⟨Z3527,Z7324,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R Z7740 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R (R Z4983 u14 14) u45 45),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1754,Z5693,Z1754,Z1754⟩,⟨Z2748,Z6807,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4325 u38 38) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1109,Z5249,Z1109,Z1109⟩,⟨(R u7 Z1981 7),(R (R Z5820 u45 45) u48 48),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z6921,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z500,(R (R Z4671 u48 48) u127 127),Z500,Z500⟩,⟨(R u121 Z1270 121),Z5384,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z6082,Z2230,Z2230⟩,⟨Z3337,(R Z7132 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4848 u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1439,(R Z5507 u127 127),Z1439,Z1439⟩,⟨(R u121 Z2541 121),Z6570,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,Z7387,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z156,Z3927,Z7777,Z156⟩,⟨(R u84 Z947 84),(R (R (R Z5006 u14 14) u38 38) u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R (R Z5721 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u126 Z2809 126),(R Z6835 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4461,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),(R Z5286 u45 45),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5844 u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R (R Z6997 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z541,(R Z4739 u14 14),Z541,Z541⟩,⟨(R Z1336 u94 94),Z5410,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2252,Z6238,Z2252,Z2252⟩,⟨Z3385,(R Z7211 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z799 80),(R Z4875 u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1571,(R (R Z5606 u38 38) u102 102),Z1571,Z1571⟩,⟨Z2605,(R Z6690 u108 108),Z2605,Z2605⟩,⟨Z3649,Z7572,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7623 u108 108),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4921 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u80 Z1649 80),(R Z5646 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2657,Z6741,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4074 u14 14),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5048 u14 14),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1827,(R (R Z5741 u38 38) u102 102),Z1827,Z1827⟩,⟨Z2874,Z6873,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4527 u38 38) u48 48) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R Z5320 u48 48),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2081,(R Z5868 u127 127),Z2081,Z2081⟩,⟨(R u116 Z3115 116),Z7048,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4792 u48 48),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1377,(R (R Z5458 u38 38) u102 102),Z1377,Z1377⟩,⟨Z2428,Z6418,Z2428,Z2428⟩,⟨Z3498,(R Z7268 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,(R Z7708 u108 108),(R u1 Z38 1)⟩,⟨(R Z886 u20 20),(R Z4950 u14 14),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5673 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6763,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4239,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1072,(R Z5214 u45 45),Z1072,Z1072⟩,⟨Z1871,Z5803,Z1871,Z1871⟩,⟨Z2920,Z6896,Z2920,Z2920⟩⟩,⟨⟨Z480,(R Z4618 u127 127),Z480,Z480⟩,⟨(R u84 Z1226 84),(R Z5355 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6010,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3306 126),(R Z7103 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z683,Z4833,Z683,Z683⟩,⟨Z1427,(R Z5489 u48 48),Z1427,Z1427⟩,⟨(R (R Z2501 u108 108) u110 110),Z6514,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3545,Z7332,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R Z7745 u28 28),(R u65 Z71 65)⟩,⟨Z910,(R Z4989 u14 14),Z910,Z910⟩,⟨(R Z1762 u106 106),Z5698,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2757,Z6812,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),(R Z4342 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),Z5255,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5824 u45 45),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z6955 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z514,Z4688,Z514,Z514⟩,⟨(R u121 Z1277 121),(R Z5392 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2235,Z6118,Z2235,Z2235⟩,⟨Z3352,(R Z7154 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4853 u38 38) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1485 93),(R Z5590 u45 45),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2548 121),Z6602,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R Z7523 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3990,Z7798,(R Z165 u20 20)⟩,⟨Z958,(R (R (R Z5010 u14 14) u38 38) u102 102),Z958,Z958⟩,⟨Z1799,(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),Z1799,Z1799⟩,⟨Z2825,(R Z6843 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4471 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R (R Z5291 u45 45) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,(R (R Z5849 u48 48) u127 127),Z2024,Z2024⟩,⟨(R u57 Z3032 57),(R Z7018 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z546,(R Z4746 u14 14),Z546,Z546⟩,⟨(R Z1340 u94 94),(R Z5416 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2262,Z6350,Z2262,Z2262⟩,⟨Z3422,Z7221,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z803 80),(R Z4883 u48 48),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u93 Z1580 93),Z5622,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2629,Z6714,Z2629,Z2629⟩,⟨Z3663,(R Z7588 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R (R Z7593 u28 28) u108 108),(R u1 Z7 1)⟩,⟨(R u80 Z808 80),Z4889,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u93 Z1590 93),(R Z5628 u45 45),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2637 u52 52),Z6726,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4020 u45 45),(R Z7823 u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z1001 84),(R Z5026 u14 14),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1813,(R (R (R Z5730 u38 38) u45 45) u102 102),Z1813,Z1813⟩,⟨Z2837,Z6856,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z370 71),Z4494,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R Z5302 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2056 u38 38) u48 48),Z5854,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R u121 Z3048 121),Z7026,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4769,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1363 u28 28),Z5438,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,Z6370,Z2339,Z2339⟩,⟨Z3437,Z7233,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R Z7663 u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4932 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),(R Z5651 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2694 116),Z6748,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4102 u14 14),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R Z1044 u29 29),(R Z5054 u14 14),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1843 u52 52),(R (R (R Z5746 u38 38) u102 102) u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2888,Z6884,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4539 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,(R (R Z5341 u38 38) u102 102),Z1210,Z1210⟩,⟨(R u121 Z2123 121),Z5954,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7057,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4805 u45 45),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1389,(R (R (R Z5463 u38 38) u102 102) u127 127),Z1389,Z1389⟩,⟨Z2440,Z6446,Z2440,Z2440⟩,⟨Z3506,(R Z7279 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R Z7723 u108 108),(R u1 Z43 1)⟩,⟨Z895,(R Z4960 u14 14),Z895,Z895⟩,⟨(R u42 Z1714 42),(R Z5679 u127 127),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2732,Z6771,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4272 u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,Z5235,Z1088,Z1088⟩,⟨Z1914,Z5812,Z1914,Z1914⟩,⟨(R u57 Z2939 57),Z6905,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4648 u45 45) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1239 57),(R (R (R Z5366 u38 38) u48 48) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6034,Z2198,Z2198⟩,⟨Z3321,(R Z7118 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4838 u38 38) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1432,Z5497,Z1432,Z1432⟩,⟨(R u57 Z2518 57),(R Z6538 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z7345,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R Z7753 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),(R Z4997 u14 14),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1771,(R Z5704 u127 127),Z1771,Z1771⟩,⟨(R Z2767 u125 125),Z6822,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4421,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R (R Z5263 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z5832 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6976,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z522,(R Z4706 u127 127),Z522,Z522⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5398 u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2240 u108 108),Z6150,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3372,Z7175,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z4858 u38 38) u102 102) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5599 u38 38) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6630,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3620,Z7539,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,Z7607,(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4894,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5638,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),Z6732,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4042,(R Z7829 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5036 u14 14) u48 48),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1817,(R (R (R Z5734 u38 38) u48 48) u102 102),Z1817,Z1817⟩,⟨Z2852,Z6864,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z396 1),(R Z4510 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1175 71),Z5310,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2073,Z5858,Z2073,Z2073⟩,⟨(R Z3069 u127 127),Z7039,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4777 u48 48),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1369,Z5449,Z1369,Z1369⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6386 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3446,Z7243,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R Z7684 u108 108),(R u65 Z31 65)⟩,⟨Z864,(R Z4939 u14 14),Z864,Z864⟩,⟨Z1680,(R (R (R Z5656 u38 38) u48 48) u102 102),Z1680,Z1680⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6753,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4112 u14 14),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u93 Z1051 93),(R Z5200 u45 45),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1851,(R (R Z5750 u38 38) u102 102),Z1851,Z1851⟩,⟨(R u116 Z2905 116),Z6889,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4547 u38 38) u102 102),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u84 Z1219 84),Z5347,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u42 Z2138 42),Z5982,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7067,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z632,(R Z4812 u127 127),Z632,Z632⟩,⟨Z1393,(R Z5480 u127 127),Z1393,Z1393⟩,⟨(R Z2451 u127 127),Z6470,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3522,Z7320,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3839,(R Z7734 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R (R Z4965 u14 14) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u42 Z1732 42),(R Z5689 u48 48),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6778,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4306,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,Z5244,Z1103,Z1103⟩,⟨(R Z1922 u102 102),(R Z5816 u127 127),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6916,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z496,(R Z4654 u48 48),Z496,Z496⟩,⟨(R u57 Z1251 57),(R (R Z5370 u38 38) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2213,(R Z6062 u28 28),Z2213,Z2213⟩,⟨Z3327,Z7127,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z725 7),Z4845,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1436,(R Z5502 u127 127),Z1436,Z1436⟩,⟨(R u57 Z2525 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3570,(R (R Z7358 u28 28) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R Z7762 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R (R (R Z5003 u14 14) u38 38) u102 102),Z943,Z943⟩,⟨Z1788,(R (R (R Z5718 u38 38) u48 48) u102 102),Z1788,Z1788⟩,⟨(R u126 Z2800 126),(R Z6829 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4434,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5282,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5839 u48 48),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),(R Z6988 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z535,(R Z4731 u127 127),Z535,Z535⟩,⟨Z1317,Z5405,Z1317,Z1317⟩,⟨(R u42 Z2246 42),Z6206,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3380,Z7187,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z796 80),Z4872,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1560,(R (R Z5603 u38 38) u102 102),Z1560,Z1560⟩,⟨(R u116 Z2598 116),Z6650,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3644,(R Z7557 u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,(R Z7614 u108 108),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R Z4900 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u80 Z1638 80),(R Z5642 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2652,Z6737,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4060 u14 14),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5044 u14 14),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1822,(R (R Z5738 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2864,Z6869,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4523 u38 38) u45 45) u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1197,(R (R Z5316 u38 38) u102 102),Z1197,Z1197⟩,⟨(R Z2078 u102 102),(R Z5862 u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7043 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z580,Z4786,Z580,Z580⟩,⟨Z1374,(R (R Z5455 u38 38) u102 102),Z1374,Z1374⟩,⟨(R (R Z2423 u45 45) u48 48),Z6406,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3489,(R Z7252 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3805,(R (R Z7693 u28 28) u108 108),Z35⟩,⟨Z882,(R Z4946 u14 14),Z882,Z882⟩,⟨(R u65 Z1695 65),(R (R Z5660 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6758,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4221 u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1060 93),Z5210,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u116 Z1860 116),(R (R Z5795 u45 45) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2910 116),Z6893,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z472,(R Z4594 u48 48),Z472,Z472⟩,⟨Z1223,(R Z5351 u127 127),Z1223,Z1223⟩,⟨(R u46 (R u42 Z2147 42) 46),Z5998,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u126 Z3303 126),(R Z7091 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z647,(R Z4830 u45 45),Z647,Z647⟩,⟨Z1424,(R Z5486 u45 45),Z1424,Z1424⟩,⟨(R u80 Z2489 80),Z6498,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3528,Z7326,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R Z7741 u28 28),(R u65 Z68 65)⟩,⟨Z907,(R Z4985 u14 14),Z907,Z907⟩,⟨(R (R Z1759 u102 102) u106 106),Z5694,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2749,(R Z6808 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4326 u38 38) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1112,(R Z5250 u45 45),Z1112,Z1112⟩,⟨(R u7 Z1984 7),(R (R Z5821 u45 45) u48 48),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z6926,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z503,Z4674,Z503,Z503⟩,⟨(R u121 Z1271 121),Z5387,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,(R Z6086 u108 108),Z2232,Z2232⟩,⟨Z3339,(R (R Z7133 u28 28) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4850 u38 38) u102 102),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u84 Z1440 84),(R Z5508 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2542 121),Z6574,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z7491 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3939,(R Z7778 u108 108),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),(R (R (R Z5007 u14 14) u38 38) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1793,(R (R Z5722 u38 38) u102 102),Z1793,Z1793⟩,⟨(R u126 Z2813 126),Z6838,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4463,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5287 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R (R Z5846 u48 48) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),(R Z7000 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z543,(R (R (R Z4740 u14 14) u38 38) u102 102),Z543,Z543⟩,⟨(R Z1337 u94 94),(R Z5411 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2256 42),Z6242,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3386,Z7215,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4876 u45 45) u48 48),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1572,(R (R (R Z5607 u38 38) u102 102) u127 127),Z1572,Z1572⟩,⟨Z2611,(R Z6698 u108 108),Z2611,Z2611⟩,⟨Z3651,(R Z7574 u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R Z7627 u108 108),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4922 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1652 80),Z5647,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2658,Z6742,Z2658,Z2658⟩⟩,⟨⟨Z247,(R (R (R Z4077 u14 14) u38 38) u102 102),Z247,Z247⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5050 u14 14) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1829,(R (R (R Z5742 u38 38) u102 102) u127 127),Z1829,Z1829⟩,⟨(R Z2875 u127 127),(R Z6874 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4530 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1205 u20 20),Z5321,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2082 u102 102),Z5869,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z3120 u108 108),Z7052,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z596 u108 108),Z4794,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1379,(R (R Z5459 u38 38) u102 102),Z1379,Z1379⟩,⟨Z2429,Z6422,Z2429,Z2429⟩,⟨Z3500,Z7271,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3825,Z7713,(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R (R Z4951 u14 14) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1703 65),Z5674,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6765,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4248,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,(R Z5215 u48 48),Z1076,Z1076⟩,⟨(R (R Z1893 u38 38) u45 45),Z5804,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u116 Z2921 116),(R Z6897 u108 108),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z483,(R Z4627 u45 45),Z483,Z483⟩,⟨(R u84 Z1227 84),Z5358,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6014 u108 108),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R Z3315 u127 127),Z7107,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u80 Z689 80),Z4834,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u84 Z1428 84),(R (R Z5493 u48 48) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2507,(R Z6518 u108 108),Z2507,Z2507⟩,⟨Z3546,Z7335,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z87,Z3863,(R Z7747 u28 28),Z87⟩,⟨Z915,(R (R Z4990 u14 14) u127 127),Z915,Z915⟩,⟨(R (R Z1763 u102 102) u106 106),Z5699,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2758,Z6813,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),Z4347,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u94 94),(R Z5257 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5825 u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6958,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z515,(R Z4691 u127 127),Z515,Z515⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5393 u45 45),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2236 u108 108),Z6126,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3353,Z7157,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4854 u38 38) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1487 93),Z5593,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2550 121),Z6610,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3615,(R Z7524 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4002,(R Z7799 u108 108),(R Z166 u20 20)⟩,⟨Z969,(R (R (R (R Z5011 u14 14) u38 38) u102 102) u127 127),Z969,Z969⟩,⟨Z1802,(R (R (R Z5726 u38 38) u45 45) u102 102),Z1802,Z1802⟩,⟨Z2826,(R (R Z6844 u28 28) u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4472 u38 38) u102 102),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1161 71),(R Z5296 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R Z5850 u48 48),Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z7021,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z548,(R Z4747 u14 14),Z548,Z548⟩,⟨Z1341,Z5431,Z1341,Z1341⟩,⟨(R Z2267 u48 48),Z6354,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3424,Z7222,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z804 80),(R Z4885 u48 48),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u93 Z1581 93),Z5623,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2632,Z6715,Z2632,Z2632⟩,⟨Z3665,(R Z7589 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32008 ok32008)
