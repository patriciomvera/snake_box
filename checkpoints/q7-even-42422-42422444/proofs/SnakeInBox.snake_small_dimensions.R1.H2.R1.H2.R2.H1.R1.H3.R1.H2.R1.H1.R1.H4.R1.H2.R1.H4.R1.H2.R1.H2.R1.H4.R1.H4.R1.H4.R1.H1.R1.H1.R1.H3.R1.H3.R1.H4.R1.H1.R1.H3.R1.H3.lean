import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s34883 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963864887586111532) (lf 6272640663966070390804) (lf 155653)) (node (lf 11611185315) (lf 8486367050803601473564) (lf 11611185315) (lf 11611185315)) (node (lf 1468229558448218178) (lf 109956263641146) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 16175194289) (lf 138001058463756) (lf 16175194289) (lf 16175194289))) (node (node (lf 1207006484530167821) (lf 109960491647048) (lf 6051252716781923729434) (lf 1207006484530167821)) (node (lf 103915728511147) (lf 94564442914860) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092566125297862) (lf 8412679173491640680512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1720444884026638398) (lf 1130517867491098672) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12147925125) (lf 702645109854011416) (lf 8781442903887011250214) (lf 12147925125)) (node (lf 846777897163571364) (lf 963869282075623476) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 794653) (lf 1053952272424058952) (lf 794653) (lf 794653)) (node (lf 3359035) (lf 828750301493461000) (lf 3359035) (lf 3359035))) (node (node (lf 103914386186381) (lf 963853889181499416) (lf 8781541996272953114686) (lf 103914386186381)) (node (lf 69823216705591) (lf 864791190456238134) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143297191) (lf 1080989262411497562) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 6272586616372495335436) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335435) (lf 98965106982964) (lf 891813891221798932) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1116978477548535836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1477224663142137864) (lf 117654187327546) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2023603) (lf 1130517865746268182) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 131950455947340) (lf 855785094605422618) (lf 1695879)) (node (lf 401451) (lf 8486403088396713525292) (lf 401451) (lf 401451)) (node (lf 1728595) (lf 1116998268757999680) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 1130517868967493702) (lf 3211529) (lf 3211529))) (node (node (lf 7895918115861830975622) (lf 8412490000317058220056) (lf 828759099868315690) (lf 7895918115861830975622)) (node (lf 105015642841239) (lf 864790092957876276) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338081) (lf 131948912263244) (lf 6510338081) (lf 6510338081)) (node (lf 3342661) (lf 6494019600652427411464) (lf 3342661) (lf 3342661))) (node (node (lf 14966579355) (lf 8855464059666025971736) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421857) (lf 100062001201206) (lf 106115691421857) (lf 106115691421857)) (node (lf 1117024664420122824) (lf 1117019159478976608) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 702645113813434392) (lf 6272640659568023879692) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 4630814725) (lf 1035927978913873974) (lf 828750302432985110) (lf 4630814725)) (node (lf 1515687) (lf 8486529180390187106332) (lf 1515687) (lf 1515687)) (node (lf 14027399305) (lf 1035953265466703930) (lf 14027399305) (lf 14027399305)) (node (lf 7986798679) (lf 1130500274231050272) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 126453166162010) (lf 882806692772347936) (lf 1812111379)) (node (lf 12953460909) (lf 1053936877918961708) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672278) (lf 963880277192048712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227927) (lf 7231754255613330292744) (lf 3227927) (lf 3227927))) (node (node (lf 10805780631) (lf 8486322012608304431128) (lf 999900284157935664) (lf 10805780631)) (node (lf 106115288719513) (lf 963869282746941492) (lf 106115288719513) (lf 106115288719513)) (node (lf 15772442787) (lf 128651317035084) (lf 15772442787) (lf 15772442787)) (node (lf 3244369) (lf 8191210127429340741640) (lf 3244369) (lf 3244369))) (node (node (lf 106113677910169) (lf 9150359765465805717532) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595480224) (lf 1080963973643976758) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906726117) (lf 8855491124144743727206) (lf 15906726117) (lf 15906726117)) (node (lf 1026904287253135384) (lf 1071957875780075532) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 1122313) (lf 136348770959418) (lf 828755799991205910) (lf 1122313)) (node (lf 32438613270563) (lf 810742499382820908) (lf 32438613270563) (lf 32438613270563)) (node (lf 5167996997) (lf 900825484630753344) (lf 5167996997) (lf 5167996997)) (node (lf 2040055) (lf 1130514568285077542) (lf 2040055) (lf 2040055))) (node (node (lf 83417800140907063963435012) (lf 9329164384) (lf 7010555471708161441828) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 9150666019036560490540) (lf 12282388643) (lf 12282388643)) (node (lf 16711868617) (lf 1053952271081750600) (lf 16711868617) (lf 16711868617)) (node (lf 3309861) (lf 6051207670890045292552) (lf 3309861) (lf 3309861))) (node (node (lf 711654513434574986) (lf 8486367048604578218008) (lf 909834889216999492) (lf 711654513434574986)) (node (lf 1414164371814563866) (lf 1035926878798266420) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 56631493189671) (lf 8486529212276024311894) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539301) (lf 6051198665889813790732) (lf 3539301) (lf 3539301))) (node (node (lf 12013838499) (lf 819740902544556060) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 9150639002936354357302) (lf 15235375299) (lf 15235375299)) (node (lf 8523735143) (lf 1130494775062216712) (lf 8523735143) (lf 8523735143)) (node (lf 963856091224653852) (lf 6493947549655459119124) (lf 963856091224653852) (lf 963856091224653852))))) (node (node (node (node (lf 548883) (lf 1026915282100977708) (lf 7674593213570546450452) (lf 548883)) (node (lf 125905692565667) (lf 900805692481929244) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 1080973869248479290) (lf 127008023044291) (lf 127008023044291)) (node (lf 17248952529) (lf 1130491477332590612) (lf 17248952529) (lf 17248952529))) (node (node (lf 6346382602072256233604) (lf 1035937874518523976) (lf 7010483408616565243930) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 1116987273641410604) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 963875881829974080) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303889133760) (lf 138001998348358) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 47832447000599) (lf 8412417942723020161048) (lf 909828290939273254) (lf 47832447000599)) (node (lf 846777897163456660) (lf 1035926877187293236) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332690034775) (lf 117653784674380) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522875) (lf 8191075019440519381000) (lf 3522875) (lf 3522875))) (node (node (lf 103914386137229) (lf 83569326899224) (lf 8781587036667273412678) (lf 103914386137229)) (node (lf 105565935550622) (lf 8855301946572114755638) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892581) (lf 1117019159478976602) (lf 1892581) (lf 1892581)) (node (lf 3473785) (lf 7231817308207136849932) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597603) (lf 1116991672695062580) (lf 7674728321559367811092) (lf 1597603)) (node (lf 1324114369164140578) (lf 8634040082585348653084) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 110514274869385) (lf 117656200593466) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 1130494776270176282) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 9060728908) (lf 8191264180520473935898) (lf 10805715085)) (node (lf 352295) (lf 94564443062316) (lf 352295) (lf 352295)) (node (lf 1761491) (lf 8855464081656258527296) (lf 1761491) (lf 1761491)) (node (lf 3326217) (lf 1130534361910591562) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 9150359763266782461976) (lf 891813892698193962) (lf 1253401)) (node (lf 135802505322647) (lf 8486403092794760036404) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859683) (lf 126450683084876) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 7674638242969750470664) (lf 3260743) (lf 3260743))) (node (node (lf 8191210140627843104918) (lf 1080947481909264408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 1080963973643862070) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630363545429098538) (lf 128651317035104) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 810731505138958360) (lf 828755799320117260) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 13221568645) (lf 100064618856502) (lf 6272631657866327261206) (lf 13221568645)) (node (lf 1450149) (lf 8855491083462813499420) (lf 1450149) (lf 1450149)) (node (lf 58829979607107) (lf 125352782102586) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130775) (lf 1130534359092019232) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 131950724382810) (lf 1071957877122252832) (lf 10134659219)) (node (lf 16174817457) (lf 1080958476085887020) (lf 16174817457) (lf 16174817457)) (node (lf 14430134471) (lf 1035937872303718472) (lf 14430134471) (lf 14430134471)) (node (lf 3490073) (lf 5682263782215928414216) (lf 3490073) (lf 3490073))) (node (node (lf 101715094446217) (lf 864774695634288664) (lf 7305793455477668479024) (lf 101715094446217)) (node (lf 12953526453) (lf 98962489688116) (lf 12953526453) (lf 12953526453)) (node (lf 195719848542276) (lf 117654187360342) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178845) (lf 7674728314962298044424) (lf 3178845) (lf 3178845))) (node (node (lf 7084274890716363292816) (lf 810733701276532764) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4765294659) (lf 1035927976699232310) (lf 4765294659) (lf 4765294659)) (node (lf 15906676909) (lf 1080990362862747750) (lf 15906676909) (lf 15906676909)) (node (lf 1116976279532273688) (lf 8191291194421656813580) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 145140366901257) (lf 963875882433953856) (lf 7305703369191469744150) (lf 145140366901257)) (node (lf 94569476931722) (lf 819749695282135084) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388872717) (lf 900825487046672448) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056427) (lf 1130500274902138922) (lf 2056427) (lf 2056427))) (node (node (lf 10268876947) (lf 1053968765702455398) (lf 1071957877390688292) (lf 10268876947)) (node (lf 29140480991253) (lf 7379517383576880857140) (lf 29140480991253) (lf 29140480991253)) (node (lf 1646745) (lf 1026930672914923592) (lf 1646745) (lf 1646745)) (node (lf 3391789) (lf 828744803935240200) (lf 3391789) (lf 3391789))) (node (node (lf 1286173) (lf 900803493458673688) (lf 936857586492899398) (lf 1286173)) (node (lf 12953559197) (lf 963870381587251254) (lf 12953559197) (lf 12953559197)) (node (lf 13208400242012121219110) (lf 1035945570495938646) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391851) (lf 828743704692031500) (lf 3391851) (lf 3391851))) (node (node (lf 15235080355) (lf 85767947239452) (lf 15235080355) (lf 15235080355)) (node (lf 11953832472922519257092) (lf 1116992771602710582) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1080995317913796814) (lf 1130507969201946632) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 85770967449628) (lf 7674539170375017906196) (lf 85770967449628) (lf 85770967449628))))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 8191120062033862934548) (lf 1204357)) (node (lf 15369347237) (lf 9150485866255372320796) (lf 15369347237) (lf 15369347237)) (node (lf 8486466157489772093574) (lf 6040420410) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 974899) (lf 1130507970007253012) (lf 974899) (lf 974899))) (node (node (lf 774704907278172292) (lf 1117002667811340360) (lf 6272631660065350516762) (lf 774704907278172292)) (node (lf 103915460010125) (lf 864785692898099244) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271053890756684) (lf 1053947873035239488) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 3227907) (lf 138004682702958) (lf 3227907) (lf 3227907))) (node (node (lf 1252047979033067543) (lf 6641602569237720039448) (lf 7305766428382346068006) (lf 1252047979033067543)) (node (lf 11437512784544503578646) (lf 7379562419573154644020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1576329145255452758) (lf 1053959967663112268) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3440961) (lf 828752500516749320) (lf 3440961) (lf 3440961))) (node (node (lf 846763051944411276) (lf 83571340165144) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819284126) (lf 7896107283534492270646) (lf 12819284126) (lf 12819284126)) (node (lf 2040039) (lf 131949851967578) (lf 2040039) (lf 2040039)) (node (lf 3219847) (lf 6272613637970259607564) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 900819990092513334) (lf 8191291198819703324692) (lf 1409359877)) (node (lf 11879637157) (lf 1053928081825939484) (lf 11879637157) (lf 11879637157)) (node (lf 13490512009) (lf 128649974726714) (lf 13490512009) (lf 13490512009)) (node (lf 2023543) (lf 1130507970409906202) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 117657073090646) (lf 6272640670563140157472) (lf 11879456905)) (node (lf 909351) (lf 1116987273641558060) (lf 909351) (lf 909351)) (node (lf 14430134419) (lf 8855473088855513284672) (lf 14430134419) (lf 14430134419)) (node (lf 3260685) (lf 5460866824533992112136) (lf 3260685) (lf 3260685))) (node (node (lf 18143619751945) (lf 810731500911099928) (lf 1071957877793341482) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 98962086920244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 8456503372) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 891813890416492552) (lf 3457353) (lf 3457353))) (node (node (lf 53330676293661) (lf 7084324429206577840156) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557105825) (lf 8412679167994082541622) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407411962027) (lf 9150621013826612281444) (lf 131407411962027) (lf 131407411962027)) (node (lf 83572212318232) (lf 7010555458514021908492) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 11074183301) (lf 117656804573242) (lf 6494001593950499291158) (lf 11074183301)) (node (lf 12416589961) (lf 1080949680932519964) (lf 12416589961) (lf 12416589961)) (node (lf 129206509461699) (lf 126452293746746) (lf 129206509461699) (lf 129206509461699)) (node (lf 16577650871) (lf 138001058660388) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403111059) (lf 9329164378) (lf 7674737335355692335136) (lf 10403111059)) (node (lf 1466419) (lf 9150611975841031946284) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 109959619117128) (lf 14967038103) (lf 14967038103)) (node (lf 3277083) (lf 828743704423596040) (lf 3277083) (lf 3277083))) (node (node (lf 12416458905) (lf 1026904284635545624) (lf 7674755358550294872112) (lf 12416458905)) (node (lf 16711622837) (lf 1080962874132348980) (lf 16711622837) (lf 16711622837)) (node (lf 195719848296484) (lf 1080981565830021206) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408225) (lf 8191246156226359771144) (lf 3408225) (lf 3408225))) (node (node (lf 864779649745617040) (lf 7379517370382741323804) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13356277955) (lf 100064014630966) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574827) (lf 1117021358905032810) (lf 69826572574827) (lf 69826572574827)) (node (lf 819740903148535836) (lf 6272568606372032331796) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1269899) (lf 1053947875249963072) (lf 891813891356016662) (lf 1269899)) (node (lf 1417261) (lf 8633895976193365557292) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1026926274868248640) (lf 14966989007) (lf 14966989007)) (node (lf 2105581) (lf 1130514568553513002) (lf 2105581) (lf 2105581))) (node (node (lf 99516339658901) (lf 1117021359509012586) (lf 828755801064947750) (lf 99516339658901)) (node (lf 169328347742228) (lf 819754094670823476) (lf 169328347742228) (lf 169328347742228)) (node (lf 6376087627) (lf 1117002666804510792) (lf 6376087627) (lf 6376087627)) (node (lf 3375413) (lf 8191029983444245594120) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 900803496814116888) (lf 999913478834339920) (lf 15944730714125)) (node (lf 864795044384964764) (lf 1035927976698921014) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16577847527) (lf 1117010363788755030) (lf 16577847527) (lf 16577847527)) (node (lf 3375473) (lf 6051207673089068548108) (lf 3375473) (lf 3375473))) (node (node (lf 1351717) (lf 1080949679992553500) (lf 1351717) (lf 1351717)) (node (lf 13490495621) (lf 105559156588602) (lf 13490495621) (lf 13490495621)) (node (lf 1974385) (lf 1130517864806744072) (lf 1974385) (lf 1974385)) (node (lf 1053928084040663068) (lf 828750302298767380) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 1204359) (lf 900818890580885556) (lf 7305703368091958116372) (lf 1204359)) (node (lf 99517413499013) (lf 85768350040092) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 128649974612026) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 1130496975025029142) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695889) (lf 9060483148) (lf 6494019610548032061466) (lf 1695889)) (node (lf 8707655931444491223180) (lf 864785694911365164) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080978823360086160) (lf 1026926274868412480) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3514795) (lf 1130517868430622782) (lf 3514795) (lf 3514795))) (node (node (lf 118209782161559) (lf 774702703892070424) (lf 7674728331454972461094) (lf 118209782161559)) (node (lf 105015777091735) (lf 864790090944610356) (lf 105015777091735) (lf 105015777091735)) (node (lf 14966964382) (lf 6443188300) (lf 14966964382) (lf 14966964382)) (node (lf 3178821) (lf 7231871349203642138632) (lf 3178821) (lf 3178821))) (node (node (lf 12819112095) (lf 1080947480969609240) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 9150485880549023481910) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876169) (lf 1080989262411497568) (lf 1876169) (lf 1876169)) (node (lf 3408255) (lf 7305631306099873546252) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483134469) (lf 100064886997046) (lf 6051252714582900473878) (lf 2483134469)) (node (lf 12416589991) (lf 1053928081825988636) (lf 12416589991) (lf 12416589991)) (node (lf 13490495625) (lf 128649974775866) (lf 13490495625) (lf 13490495625)) (node (lf 8121147447) (lf 1130525562596212762) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 117657073336406) (lf 7674593220167616217120) (lf 14027202705)) (node (lf 7583703085) (lf 8412679162496524402732) (lf 7583703085) (lf 7583703085)) (node (lf 14094467220) (lf 1053947874377547840) (lf 14094467220) (lf 14094467220)) (node (lf 3227925) (lf 6051162634893771505672) (lf 3227925) (lf 3227925))) (node (node (lf 1261025489527685128) (lf 7084369463003828371480) (lf 855785096081817648) (lf 1261025489527685128)) (node (lf 106115288719541) (lf 1053941275965358132) (lf 106115288719541) (lf 106115288719541)) (node (lf 15772475619) (lf 1053968763756265548) (lf 15772475619) (lf 15772475619)) (node (lf 3244363) (lf 1071957875511640072) (lf 3244363) (lf 3244363))) (node (node (lf 1297089473536073756) (lf 774704904257503260) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 141300197630113) (lf 963870384271835190) (lf 141300197630113) (lf 141300197630113)) (node (lf 9224444023324234301610) (lf 1053967665586847844) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 83571944144920) (lf 891813890684928012) (lf 83571944144920) (lf 83571944144920)))) (node (node (node (lf 1122439) (lf 126452897726522) (lf 7305658333195195957270) (lf 1122439)) (node (lf 828759099600830600) (lf 7896017206044386557996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1053955576127045770) (lf 1117024657037197370) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 25233924214) (lf 1130500274633703462) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161240211) (lf 131950455947360) (lf 6272640672762163413028) (lf 14161240211)) (node (lf 3959873587) (lf 9150620983040286703660) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 8855401035659521736776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244321) (lf 8191020976244990836744) (lf 3244321) (lf 3244321))) (node (node (lf 1270046982634954770) (lf 864774696439644184) (lf 936853188446388286) (lf 1270046982634954770)) (node (lf 34638576115755) (lf 98964503003188) (lf 34638576115755) (lf 34638576115755)) (node (lf 15906676901) (lf 1035945568885276758) (lf 15906676901) (lf 15906676901)) (node (lf 3391845) (lf 8781587002582412951560) (lf 3391845) (lf 3391845))) (node (node (lf 2885984291) (lf 819740900531290140) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 8855473083357955145782) (lf 13624729795) (lf 13624729795)) (node (lf 8523751535) (lf 1130485978969063432) (lf 8523751535) (lf 8523751535)) (node (lf 900805696441352220) (lf 7674521155976508391444) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 42334217805837) (lf 109960223096904) (lf 7305793441184017317910) (lf 42334217805837)) (node (lf 26941055082509) (lf 864785690750566444) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1116998268757835840) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 138001058758704) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12147957909) (lf 1117024658312331376) (lf 7010555472807673069606) (lf 12147957909)) (node (lf 103915996995733) (lf 819754096684089396) (lf 103915996995733) (lf 103915996995733)) (node (lf 794715) (lf 8855473093253559795784) (lf 794715) (lf 794715)) (node (lf 3522869) (lf 6051252706886319079432) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397525) (lf 1026904284635693080) (lf 7674728344649111994430) (lf 88521223397525)) (node (lf 69823350956091) (lf 7379562420672666271798) (lf 69823350956091) (lf 69823350956091)) (node (lf 16577781927) (lf 131948912312410) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 7674521151578461880332) (lf 3482023) (lf 3482023))) (node (node (lf 55528894341157) (lf 864776895462899740) (lf 55528894341157) (lf 55528894341157)) (node (lf 47833655337027) (lf 1053947873035026490) (lf 47833655337027) (lf 47833655337027)) (node (lf 202317723467824) (lf 1130493675819008012) (lf 202317723467824) (lf 202317723467824)) (node (lf 810742499986800684) (lf 7674566191972782178324) (lf 810742499986800684) (lf 810742499986800684)))))) (node (node (node (node (node (lf 286725) (lf 94567328858156) (lf 828753600833699860) (lf 286725)) (node (lf 12148056227) (lf 8633941003393546321948) (lf 12148056227) (lf 12148056227)) (node (lf 1468229559387750471) (lf 963880277192015930) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 132507191877809) (lf 1130507969470382092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9887797121271134789636) (lf 109960223260744) (lf 6272613645666841002010) (lf 9887797121271134789636)) (node (lf 97318390292621) (lf 1026915279751823404) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 8486466149786613104704) (lf 1712209) (lf 1712209)) (node (lf 17249018097) (lf 1130525564072607792) (lf 17249018097) (lf 17249018097))) (node (node (lf 6641530511650192507012) (lf 7895909108658213191704) (lf 855785095410728998) (lf 6641530511650192507012)) (node (lf 846777897163571348) (lf 98962086772788) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 630813) (lf 9150666034429723279432) (lf 630813) (lf 630813)) (node (lf 3391803) (lf 7231844327605877866504) (lf 3391803) (lf 3391803))) (node (node (lf 88521223348365) (lf 963853889584152600) (lf 8191291221909447508030) (lf 88521223348365)) (node (lf 8523341883) (lf 8412580088802280210486) (lf 8523341883) (lf 8523341883)) (node (lf 135805189808295) (lf 125352782102618) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408249) (lf 6493947545257412608012) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597579) (lf 98965375418420) (lf 936849887495585812) (lf 1597579)) (node (lf 1368103) (lf 85770363306012) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 1026938369496236090) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056419) (lf 1130534358420930582) (lf 2056419) (lf 2056419))) (node (node (lf 1695903) (lf 131950724382796) (lf 891813891624452122) (lf 1695903)) (node (lf 401447) (lf 9150485875051465343020) (lf 401447) (lf 401447)) (node (lf 6107619411) (lf 105561572769856) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 1130534361642156102) (lf 3227913) (lf 3227913))) (node (node (lf 7896026202252887867526) (lf 8486276976612030644248) (lf 7010555475006696325162) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 900818886621462580) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332689952801) (lf 136347495645260) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 828759097586614280) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 1026904286380720152) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 1026920777310109750) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925227) (lf 126452293746784) (lf 1925227) (lf 1925227)) (node (lf 702645114081869848) (lf 828753600296828940) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 9463472261) (lf 1053942377691824182) (lf 7305631311597431685142) (lf 9463472261)) (node (lf 1368201) (lf 8855464061865049227292) (lf 1368201) (lf 1368201)) (node (lf 1646729) (lf 1053967664244621370) (lf 1646729) (lf 1646729)) (node (lf 7986798647) (lf 1130507970812559392) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 128651921014874) (lf 891813892027105312) (lf 3422724115)) (node (lf 16174686381) (lf 1080958476085837868) (lf 16174686381) (lf 16174686381)) (node (lf 12618104419007622332438) (lf 109957203198024) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277079) (lf 7453115184498247565320) (lf 3277079) (lf 3277079))) (node (node (lf 10268893321) (lf 8855256894083166552088) (lf 1071957878195994672) (lf 10268893321)) (node (lf 136902151184567) (lf 8412679166894570913844) (lf 136902151184567) (lf 136902151184567)) (node (lf 8634112179769926238370) (lf 1117024657037197388) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260753) (lf 8781505937789120135176) (lf 3260753) (lf 3260753))) (node (node (lf 88521223381137) (lf 774704906270769180) (lf 88521223381137) (lf 88521223381137)) (node (lf 9445602264933327044768) (lf 1116992771199811638) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906726061) (lf 9150639029324633423974) (lf 15906726061) (lf 15906726061)) (node (lf 1035911486239457304) (lf 8191210129628363997196) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 145137145552900) (lf 9060728890) (lf 7453250300183650320406) (lf 145137145552900)) (node (lf 58827831877675) (lf 819749694074175532) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 900825485033406528) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130745) (lf 1130517866820010022) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182728842672787832836) (lf 1080989264223535204) (lf 855785095276511268) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 1116987274044571692) (lf 12282388627) (lf 12282388627)) (node (lf 14430052505) (lf 1080973869248626760) (lf 14430052505) (lf 14430052505)) (node (lf 3211559) (lf 6124994647185017716744) (lf 3211559) (lf 3211559))) (node (node (lf 86871888846986) (lf 8633941001194523066392) (lf 936856486981271620) (lf 86871888846986)) (node (lf 1414162721943142426) (lf 1080962875072053300) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029808136231) (lf 8634103164865969160278) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359079) (lf 6124985642184786214924) (lf 3359079) (lf 3359079))) (node (node (lf 15235063971) (lf 864776894657544220) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 1053942376819408950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132507192090855) (lf 1130496974085505032) (lf 132507192090855) (lf 132507192090855)) (node (lf 963856091493089308) (lf 7010456383720266088468) (lf 963856091493089308) (lf 963856091493089308))))) (node (node (node (node (lf 1161964990027153412) (lf 1035922481355735084) (lf 8191102047635353419796) (lf 1161964990027153412)) (node (lf 125906229436579) (lf 7896107269240841109532) (lf 125906229436579) (lf 125906229436579)) (node (lf 7896134315035445444742) (lf 1117002666804314170) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16174948529) (lf 1130494775867523092) (lf 16174948529) (lf 16174948529))) (node (node (lf 702640716170477700) (lf 1053952273028038728) (lf 7231844337501482516506) (lf 702640716170477700)) (node (lf 97318390243469) (lf 94566456180780) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 105559559454784) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162371) (lf 138002266783818) (lf 3162371) (lf 3162371))) (node (node (lf 47832446984211) (lf 8486204919017992585240) (lf 936849888703545382) (lf 47832446984211)) (node (lf 1499191) (lf 1053941275965210676) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 117654187327564) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 6125057697579801018376) (lf 3350935) (lf 3350935))) (node (node (lf 720662262378037388) (lf 1053925882802683928) (lf 8191291228506517274698) (lf 720662262378037388)) (node (lf 12886466742) (lf 9150449851752004452406) (lf 12886466742) (lf 12886466742)) (node (lf 16712081639) (lf 126452293746778) (lf 16712081639) (lf 16712081639)) (node (lf 3506553) (lf 7305604284502109274124) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7158066364012550996100) (lf 98965107228724) (lf 7674737328758622568468) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 8855401011470265925660) (lf 12282290339) (lf 12282290339)) (node (lf 14027399367) (lf 6443188282) (lf 14027399367) (lf 14027399367)) (node (lf 1859763) (lf 1130496975293464602) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 117656804606038) (lf 8191291202118238208026) (lf 11879456909)) (node (lf 516139) (lf 1026915279751970860) (lf 516139) (lf 516139)) (node (lf 1728707) (lf 9150611986836148224064) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 1130525566220091472) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768341) (lf 774702707247513624) (lf 909828291207708714) (lf 18143619768341)) (node (lf 135801968320663) (lf 9150485879449511854132) (lf 135801968320663) (lf 135801968320663)) (node (lf 6913040483) (lf 128649974775884) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 8781442887394336833544) (lf 3293511) (lf 3293511))) (node (node (lf 1318945) (lf 1116976278928293912) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 100064014467126) (lf 141300197744817) (lf 141300197744817)) (node (lf 1630361895557480490) (lf 1117024657037197408) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 819738704125280280) (lf 7010528436916257636364) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 10000375941) (lf 100064887291958) (lf 6493992586751244533782) (lf 10000375941)) (node (lf 12416491657) (lf 9150638988642703196188) (lf 12416491657) (lf 12416491657)) (node (lf 1486237360156401730) (lf 1053968763756265530) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 16712130743) (lf 1130494776941264932) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 136348502523994) (lf 8191210140623480274976) (lf 10403094675)) (node (lf 16174686353) (lf 1116987273641721900) (lf 16174686353) (lf 16174686353)) (node (lf 14430134423) (lf 1053952271081635912) (lf 14430134423) (lf 14430134423)) (node (lf 3162395) (lf 5903624711100845686792) (lf 3162395) (lf 3162395))) (node (node (lf 10268876937) (lf 83567984459800) (lf 7674728336952530599984) (lf 10268876937)) (node (lf 106115288703129) (lf 1026919677798596660) (lf 106115288703129) (lf 106115288703129)) (node (lf 195719848542244) (lf 1026938369496268886) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342685) (lf 8191237149027105013768) (lf 3342685) (lf 3342685))) (node (node (lf 725166411895472272) (lf 8412526031313100505116) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5033730115) (lf 1053942375477149750) (lf 5033730115) (lf 5033730115)) (node (lf 1080994218402152620) (lf 1117019159881777254) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 83571944439832) (lf 5682272796012252938260) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 13490004101) (lf 105562176700480) (lf 7674638250666331865110) (lf 13490004101)) (node (lf 128654404575370) (lf 819749696624312364) (lf 128654404575370) (lf 128654404575370)) (node (lf 5436448781) (lf 963875879145537600) (lf 5436448781) (lf 5436448781)) (node (lf 2105595) (lf 138001058709546) (lf 2105595) (lf 2105595))) (node (node (lf 99516339626131) (lf 1080990363466727526) (lf 8191210142822503530532) (lf 99516339626131)) (node (lf 169328347856932) (lf 819754093328646196) (lf 169328347856932) (lf 169328347856932)) (node (lf 2039961) (lf 1035937872303882312) (lf 2039961) (lf 2039961)) (node (lf 3440941) (lf 7231799291609604079624) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236565) (lf 900803494398197784) (lf 999907981276201030) (lf 18143888236565)) (node (lf 12685058221) (lf 100061598400566) (lf 12685058221) (lf 12685058221)) (node (lf 16040911075) (lf 9150639020528540401750) (lf 16040911075) (lf 16040911075)) (node (lf 3441003) (lf 7010429357724455305228) (lf 3441003) (lf 3441003))) (node (node (lf 12013887651) (lf 85768349892636) (lf 12013887651) (lf 12013887651)) (node (lf 13490495683) (lf 900825483422728250) (lf 13490495683) (lf 13490495683)) (node (lf 131957436268750) (lf 1130511267736879112) (lf 131957436268750) (lf 131957436268750)) (node (lf 85771235885084) (lf 6051252713483388846100) (lf 85771235885084) (lf 85771235885084))))) (node (node (node (node (lf 1335429) (lf 819754097288069172) (lf 828759098391920660) (lf 1335429)) (node (lf 12148056197) (lf 900805695837372444) (lf 12148056197) (lf 12148056197)) (node (lf 8486466157489704943750) (lf 6443073594) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811091) (lf 1130488178931875862) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 109960223506504) (lf 6493992588950267789338) (lf 1187979)) (node (lf 130303739076749) (lf 8412580083304722071596) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756680) (lf 1080969471202115648) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 3260675) (lf 1130511271360757822) (lf 3260675) (lf 3260675))) (node (node (lf 1252047979033059346) (lf 6715389545532692463640) (lf 8191210143922015158310) (lf 1252047979033059346)) (node (lf 11437512780695877238806) (lf 864790089602433076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967029966) (lf 1080981565829988428) (lf 14967029966) (lf 14967029966)) (node (lf 3473729) (lf 6494001586253917896712) (lf 3473729) (lf 3473729))) (node (node (lf 846764701413179532) (lf 1026904284635856920) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581121) (lf 900819987475267638) (lf 1581121) (lf 1581121)) (node (lf 1892553) (lf 136347898544218) (lf 1892553) (lf 1892553)) (node (lf 3416479) (lf 828750301761896460) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 100064618446902) (lf 6051225692985136201750) (lf 2483101701)) (node (lf 12416508069) (lf 85770363420700) (lf 12416508069) (lf 12416508069)) (node (lf 14027399365) (lf 131948912263226) (lf 14027399365) (lf 14027399365)) (node (lf 8523817079) (lf 1130512368456482842) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940553) (lf 1026938372113596502) (lf 828753601639006240) (lf 14026940553)) (node (lf 909375) (lf 94566456328236) (lf 909375) (lf 909375)) (node (lf 1728709) (lf 9150620994035402981440) (lf 1728709) (lf 1728709)) (node (lf 3326221) (lf 5534653800828964536328) (lf 3326221) (lf 3326221))) (node (node (lf 10330320810210796666888) (lf 810731501850624024) (lf 7453340383171314171946) (lf 10330320810210796666888)) (node (lf 9076626847213796245654) (lf 98962489573428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772459235) (lf 1053967664244621388) (lf 15772459235) (lf 15772459235)) (node (lf 3490121) (lf 909828288926007304) (lf 3490121) (lf 3490121))) (node (node (lf 53330676293657) (lf 7379472334386467536924) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 8486466144289054965814) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407411765419) (lf 1035953267077333092) (lf 131407411765419) (lf 131407411765419)) (node (lf 83571944030232) (lf 8781442889593360089100) (lf 83571944030232) (lf 83571944030232)))) (node (node (node (lf 13221666949) (lf 9328869434) (lf 828753600967917590) (lf 13221666949)) (node (lf 1515697) (lf 1116978477951549468) (lf 1515697) (lf 1515697)) (node (lf 113263322349706) (lf 1080992560946430010) (lf 113263322349706) (lf 113263322349706)) (node (lf 1117028512710705334) (lf 1130507971080994852) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12013723795) (lf 125353386082400) (lf 8191246169420499304480) (lf 12013723795)) (node (lf 3691421747) (lf 1026915281496997932) (lf 3691421747) (lf 3691421747)) (node (lf 16577650887) (lf 963880277460566088) (lf 16577650887) (lf 16577650887)) (node (lf 3326235) (lf 7231790284410349322248) (lf 3326235) (lf 3326235))) (node (node (lf 6789122479188201341064) (lf 1053925882802421784) (lf 882809992917844030) (lf 6789122479188201341064)) (node (lf 12953526425) (lf 98964502954036) (lf 12953526425) (lf 12953526425)) (node (lf 15369789637) (lf 1117010363385856086) (lf 15369789637) (lf 15369789637)) (node (lf 3440993) (lf 8781541966586139164680) (lf 3440993) (lf 3440993))) (node (node (lf 864779649611399312) (lf 819740899189112860) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 13624713411) (lf 8634103147273783115830) (lf 13624713411) (lf 13624713411)) (node (lf 7584211051) (lf 1117024657439916144) (lf 7584211051) (lf 7584211051)) (node (lf 819740903416971292) (lf 828744804740546580) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1400971) (lf 1116998269764829248) (lf 936849887629803542) (lf 1400971)) (node (lf 26941055131685) (lf 8855256905078282829868) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1035933474257207360) (lf 16040730831) (lf 16040730831)) (node (lf 2105533) (lf 1130517867088445482) (lf 2105533) (lf 2105533))) (node (node (lf 10537345173) (lf 1117021359777448042) (lf 7453250308979743342630) (lf 10537345173)) (node (lf 103916265447603) (lf 8412535051706494795828) (lf 103916265447603) (lf 103916265447603)) (node (lf 6376087579) (lf 109959619280968) (lf 6376087579) (lf 6376087579)) (node (lf 3391797) (lf 5903651732698609958920) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 963853888912982040) (lf 1071971072872398928) (lf 18143888187405)) (node (lf 1564735) (lf 1053942375476838454) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 125351037239386) (lf 16040911047) (lf 16040911047)) (node (lf 3408241) (lf 6272568601973985820684) (lf 3408241) (lf 3408241))) (node (node (lf 29140078338083) (lf 1116978477548388380) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369543813) (lf 105559559241786) (lf 15369543813) (lf 15369543813)) (node (lf 62129856716849) (lf 1130525561388253192) (lf 62129856716849) (lf 62129856716849)) (node (lf 1116978478555529244) (lf 7010483405318030360596) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 1335431) (lf 98965375254580) (lf 7674638249566820237332) (lf 1335431)) (node (lf 125906229502117) (lf 1026906483658948636) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 131948912148538) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056439) (lf 1130500273559961622) (lf 2056439) (lf 2056439))) (node (node (lf 1302667) (lf 9328918604) (lf 7010528444612839030810) (lf 1302667)) (node (lf 8707709976289488486540) (lf 900814488574951468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131955422773392) (lf 1035933474257371200) (lf 131955422773392) (lf 131955422773392)) (node (lf 3547567) (lf 1130525565012131902) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 7895981166252251250712) (lf 7674737338654227218470) (lf 118209782145171)) (node (lf 135802505339063) (lf 8412580087702768582708) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609909481630) (lf 125351037190220) (lf 122609909481630) (lf 122609909481630)) (node (lf 3195205) (lf 7305658325498614562824) (lf 3195205) (lf 3195205))) (node (node (lf 14966595743) (lf 83571340214296) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 900819989488533558) (lf 175926222913568) (lf 175926222913568)) (node (lf 2040049) (lf 1117018059967332448) (lf 2040049) (lf 2040049)) (node (lf 3441023) (lf 7674566187574735667212) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4630618117) (lf 100064618610742) (lf 6125039690877872898070) (lf 4630618117)) (node (lf 11879637129) (lf 1080949679992864796) (lf 11879637129) (lf 11879637129)) (node (lf 13490495625) (lf 131948912312378) (lf 13490495625) (lf 13490495625)) (node (lf 8523800679) (lf 1130534358689366042) (lf 8523800679) (lf 8523800679))) (node (node (lf 7674638256168252833928) (lf 9328918618) (lf 8191102054232423186464) (lf 7674638256168252833928)) (node (lf 7583834161) (lf 8634040091381441675308) (lf 7583834161) (lf 7583834161)) (node (lf 1761367) (lf 9150666030031676768320) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 6272523563778688778248) (lf 3277077) (lf 3277077))) (node (node (lf 88520954929301) (lf 7379517368183718068248) (lf 882806693846089776) (lf 88520954929301)) (node (lf 12416639157) (lf 1080962874132234292) (lf 12416639157) (lf 12416639157)) (node (lf 15504007363) (lf 1117019159478976588) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 7231979435594699227144) (lf 3342667) (lf 3342667))) (node (node (lf 1297089473536073752) (lf 8412490002516081475612) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 7121298999747529801888) (lf 100062001315894) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9224435015574619766954) (lf 9150666049822886068324) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 83572212580376) (lf 909828289194442764) (lf 83572212580376) (lf 83572212580376)))) (node (node (node (lf 1237127) (lf 128651921014842) (lf 7674593214670058078230) (lf 1237127)) (node (lf 1400875) (lf 810742496966901804) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 131949851967546) (lf 44535388921925) (lf 44535388921925)) (node (lf 25233924214) (lf 138001058676774) (lf 25233924214) (lf 25233924214))) (node (node (lf 7748434236364146507923) (lf 136348502524000) (lf 828753601907441700) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 1035922480751755308) (lf 12282405043) (lf 12282405043)) (node (lf 1761481) (lf 9150548940839411433544) (lf 1761481) (lf 1761481)) (node (lf 3277089) (lf 8781316786604770230280) (lf 3277089) (lf 3277089))) (node (node (lf 1270064574820999186) (lf 7896071238244798824472) (lf 999903583229689918) (lf 1270064574820999186)) (node (lf 34638576050203) (lf 8486529193584326639668) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369543845) (lf 1080981565830070358) (lf 15369543845) (lf 15369543845)) (node (lf 3424613) (lf 8781650052977196253192) (lf 3424613) (lf 3424613))) (node (node (lf 3422855203) (lf 8412535038512355262492) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 9150620988537844842550) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324327) (lf 1130488177992351752) (lf 69826438324327) (lf 69826438324327)) (node (lf 900805696709787676) (lf 8191029990041315360788) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1206988891270258692) (lf 109960491532360) (lf 7674728322658879438870) (lf 1206988891270258692)) (node (lf 1351106279510458404) (lf 900814488306401324) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972615) (lf 105561572606016) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563640414) (lf 1130507971886301232) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 99516339626117) (lf 136348502573176) (lf 7231916401692590342182) (lf 99516339626117)) (node (lf 99517816152213) (lf 864790088797077556) (lf 99517816152213) (lf 99517816152213)) (node (lf 745549) (lf 1035937873914544200) (lf 745549) (lf 745549)) (node (lf 3359031) (lf 6125039683181291503624) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397517) (lf 1080947480969445400) (lf 8191237178713918963774) (lf 88521223397517)) (node (lf 4362592311) (lf 864791189114060854) (lf 4362592311) (lf 4362592311)) (node (lf 15503777959) (lf 136347495694426) (lf 15503777959) (lf 15503777959)) (node (lf 3359091) (lf 5903651734897633214476) (lf 3359091) (lf 3359091))) (node (node (lf 55528357404677) (lf 7896071240443822080028) (lf 55528357404677) (lf 55528357404677)) (node (lf 56630687899719) (lf 1080969471201902650) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194349) (lf 1130494775330652172) (lf 16175194349) (lf 16175194349)) (node (lf 94567060160556) (lf 8191075026037589147668) (lf 94567060160556) (lf 94567060160556)))))) (node (node (node (node (node (lf 548869) (lf 94567060471852) (lf 7231871355800711905300) (lf 548869)) (node (lf 15369281699) (lf 8855301932278463594524) (lf 15369281699) (lf 15369281699)) (node (lf 1468229559387742274) (lf 109957605818426) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16175177937) (lf 1130534357749841932) (lf 16175177937) (lf 16175177937))) (node (node (lf 95118293082253) (lf 109960491696200) (lf 6493974574551758274586) (lf 95118293082253)) (node (lf 103915460059301) (lf 1035922479140782124) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750395977) (lf 8634040102376557953088) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018049) (lf 1130534360165761072) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 702645110793535512) (lf 882806693175001126) (lf 1237015)) (node (lf 828761849185206420) (lf 98962489425972) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1567305452923486236) (lf 1080973870188331080) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3440955) (lf 7305631303900850290696) (lf 3440955) (lf 3440955))) (node (node (lf 103914654638229) (lf 8412679151501408124952) (lf 8781587032269226901566) (lf 103914654638229)) (node (lf 8523341879) (lf 8486367065097252634678) (lf 8523341879) (lf 8523341879)) (node (lf 9076870067985174806694) (lf 1053968763756265562) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424633) (lf 828747003226963980) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335443) (lf 1026919680415924276) (lf 999900282278887444) (lf 1335443)) (node (lf 3691307043) (lf 963856088204754972) (lf 3691307043) (lf 3691307043)) (node (lf 13490512069) (lf 1053959967663112250) (lf 13490512069) (lf 13490512069)) (node (lf 2056403) (lf 1130491477735243802) (lf 2056403) (lf 2056403))) (node (node (lf 927828394321723526) (lf 136348502523980) (lf 936849887898239002) (lf 927828394321723526)) (node (lf 516145) (lf 900814491930394668) (lf 516145) (lf 516145)) (node (lf 5839151171) (lf 8486529200181396406336) (lf 5839151171) (lf 5839151171)) (node (lf 3260681) (lf 1130517869235929162) (lf 3260681) (lf 3260681))) (node (node (lf 7896026205551489900678) (lf 8633850929201975492632) (lf 7453277332776530870314) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 900818887560986676) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510223393) (lf 8456454220) (lf 6510223393) (lf 6510223393)) (node (lf 3211591) (lf 7231916385199915925512) (lf 3211591) (lf 3211591))) (node (node (lf 14966579351) (lf 1035911485635477528) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 1035927976699068470) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 1080992560946430048) (lf 61030076604459) (lf 61030076604459)) (node (lf 774702707851493400) (lf 7305658327697637818380) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 10000343173) (lf 1080963975187660854) (lf 7674566193072293806102) (lf 10000343173)) (node (lf 12416589989) (lf 1026906485403975708) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 1080989262411497530) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 1130512368859136032) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 128652189450330) (lf 936849888300892192) (lf 1812127763)) (node (lf 132504104607917) (lf 1026915279752134700) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248573974) (lf 109957605851208) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293463) (lf 7674476113383164837896) (lf 3293463) (lf 3293463))) (node (node (lf 88520954912905) (lf 9150404799263056248856) (lf 7305766433879904206896) (lf 88520954912905)) (node (lf 12416639129) (lf 8486466143189543338036) (lf 12416639129) (lf 12416639129)) (node (lf 1876069) (lf 131949851967564) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 7305793433487435923464) (lf 3342673) (lf 3342673))) (node (node (lf 106113677893785) (lf 7379508363183486566428) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602263833815416992) (lf 100064014581814) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16175177957) (lf 1053968765098475622) (lf 16175177957) (lf 16175177957)) (node (lf 1053925884748972056) (lf 8191246158425383026700) (lf 1053925884748972056) (lf 1053925884748972056)))) (node (node (node (lf 1188989885655097348) (lf 9329164346) (lf 8191120063133374562326) (lf 1188989885655097348)) (node (lf 7181131819) (lf 7084369473998944649260) (lf 7181131819) (lf 7181131819)) (node (lf 5167996941) (lf 8486403099391829803072) (lf 5167996941) (lf 5167996941)) (node (lf 2105593) (lf 1130525563401519142) (lf 2105593) (lf 2105593))) (node (node (lf 10182836931262867980292) (lf 1117018060974129252) (lf 936849888569327652) (lf 10182836931262867980292)) (node (lf 819754100241744018) (lf 819754092120686644) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16711868569) (lf 1117002666804461640) (lf 16711868569) (lf 16711868569)) (node (lf 3260711) (lf 6272568599774962565128) (lf 3260711) (lf 3260711))) (node (node (lf 85772310036618) (lf 8855301930079440338968) (lf 1071964475802632260) (lf 85772310036618)) (node (lf 12953559221) (lf 900819985864540214) (lf 12953559221) (lf 12953559221)) (node (lf 65427854647335) (lf 8855464093750886432854) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424615) (lf 6272559594774731063308) (lf 3424615) (lf 3424615))) (node (node (lf 11476983971) (lf 900805692213379100) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 131407411994831) (lf 1130500272620437512) (lf 131407411994831) (lf 131407411994831)) (node (lf 85770967400476) (lf 7231817312605183361044) (lf 85770967400476) (lf 85770967400476))))) (node (node (node (node (lf 1106053) (lf 1053936880133685292) (lf 6494019607249497178132) (lf 1106053)) (node (lf 12148121765) (lf 900805693421453340) (lf 12148121765) (lf 12148121765)) (node (lf 8486430125394151096454) (lf 109959619084346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445818464107209818288) (lf 1130496974890811412) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 774698310208405636) (lf 1053952273296474184) (lf 7305631313796454940698) (lf 774698310208405636)) (node (lf 103915728511117) (lf 864785691555921964) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513262256791060552) (lf 1026926274868363328) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 3187075) (lf 138002669437008) (lf 3187075) (lf 3187075))) (node (node (lf 1252030384833749010) (lf 8633778871607937433624) (lf 999900283486847014) (lf 1252030384833749010)) (node (lf 34638307581975) (lf 1080962874132086836) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 1026938369496236108) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375425) (lf 6272631650169745866760) (lf 3375425) (lf 3375425))) (node (node (lf 846764701413228692) (lf 1080947480969560088) (lf 8781650092559614853200) (lf 846764701413228692)) (node (lf 12886466718) (lf 864791192469504054) (lf 12886466718) (lf 12886466718)) (node (lf 16175128777) (lf 1080992560946430042) (lf 16175128777) (lf 16175128777)) (node (lf 3539321) (lf 7674539165976971395084) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1089541) (lf 100064886734902) (lf 8191246162823429537812) (lf 1089541)) (node (lf 15503646887) (lf 85768350154780) (lf 15503646887) (lf 15503646887)) (node (lf 14027399367) (lf 125351037190202) (lf 14027399367) (lf 14027399367)) (node (lf 1728691) (lf 1130500273828397082) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 117657073041494) (lf 6125057710773940551712) (lf 14026940557)) (node (lf 909355) (lf 1035922479140929580) (lf 909355) (lf 909355)) (node (lf 1728659) (lf 1026926276613275712) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 1130534362313244752) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 810731499703140376) (lf 936849888971980842) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 900818889976905780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 131948912312396) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 855785093397463048) (lf 3342663) (lf 3342663))) (node (node (lf 35736342732825) (lf 6715389547731715719196) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744801) (lf 963870381855916086) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407546245347) (lf 131949851967584) (lf 131407546245347) (lf 131407546245347)) (node (lf 819738704393715736) (lf 7453250294686092181516) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 11074117765) (lf 109960223064122) (lf 828752501456273430) (lf 11074117765)) (node (lf 1515685) (lf 1053928083168247836) (lf 1515685) (lf 1515685)) (node (lf 1486246156249423938) (lf 1080990361923141690) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 16577781975) (lf 1130496975964553252) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 136348770959450) (lf 7305793446681575456800) (lf 12013707411)) (node (lf 132504104607889) (lf 94566456492076) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967038151) (lf 1080973869248512072) (lf 14967038151) (lf 14967038151)) (node (lf 3195163) (lf 6124985639985762959368) (lf 3195163) (lf 3195163))) (node (node (lf 12416393365) (lf 83568923983896) (lf 7453376415266868084784) (lf 12416393365)) (node (lf 136902151184565) (lf 1035926877187555380) (lf 136902151184565) (lf 136902151184565)) (node (lf 1603336999258325028) (lf 1035945568885227606) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162463) (lf 8781532959386884407304) (lf 3162463) (lf 3162463))) (node (node (lf 864779649745649816) (lf 819740897981153308) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 5570601027) (lf 1080963973644025910) (lf 5570601027) (lf 5570601027)) (node (lf 1957999) (lf 9150666053121420951658) (lf 1957999) (lf 1957999)) (node (lf 83572212875288) (lf 5903633724897170210836) (lf 83572212875288) (lf 83572212875288)))) (node (node (node (lf 7379382255801213173892) (lf 105562176749632) (lf 855785094336987158) (lf 7379382255801213173892)) (node (lf 1053936882281627786) (lf 8412535047308448284716) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027448523) (lf 105559156686912) (lf 14027448523) (lf 14027448523)) (node (lf 2056429) (lf 1130507971483648042) (lf 2056429) (lf 2056429))) (node (node (lf 10537312403) (lf 1117019160485757030) (lf 8781505953182282924068) (lf 10537312403)) (node (lf 169328347856916) (lf 7896026217641687826484) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711753881) (lf 1053952271081799752) (lf 16711753881) (lf 16711753881)) (node (lf 3457325) (lf 7305586267904576503816) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236557) (lf 900803494800850968) (lf 1071965575314260038) (lf 18143888236557)) (node (lf 12685058205) (lf 100062001053750) (lf 12685058205) (lf 12685058205)) (node (lf 15504007367) (lf 9150666042126304673878) (lf 15504007367) (lf 15504007367)) (node (lf 3457387) (lf 7305577262904345001996) (lf 3457387) (lf 3457387))) (node (node (lf 15235113123) (lf 1026906483658801180) (lf 15235113123) (lf 15235113123)) (node (lf 15369543875) (lf 105558217064506) (lf 15369543875) (lf 15369543875)) (node (lf 131957436235982) (lf 1130512367248523272) (lf 131957436235982) (lf 131957436235982)) (node (lf 1026906486007955484) (lf 6125039689778361270292) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 1597573) (lf 819754097556504628) (lf 7010555462912068419604) (lf 1597573)) (node (lf 15369412773) (lf 963856087936237596) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 125351037075514) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 1130491477466808342) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 117656804573260) (lf 6272640667264605274138) (lf 1187975)) (node (lf 6936768500368374268044) (lf 8633941012189639344172) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131955422773448) (lf 1116998268757950528) (lf 131955422773448) (lf 131955422773448)) (node (lf 3449251) (lf 1130512370872401982) (lf 3449251) (lf 3449251))) (node (node (lf 100615582834835) (lf 774702702684110872) (lf 8781505954281794551846) (lf 100615582834835)) (node (lf 101717107957911) (lf 7896071253637961613364) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609909481630) (lf 1117010363385823308) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522881) (lf 828753600028393480) (lf 3522881) (lf 3522881))) (node (node (lf 10805829787) (lf 1035911484024815640) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 8486403093894271664182) (lf 35738356162593) (lf 35738356162593)) (node (lf 1974501) (lf 1035953265466703968) (lf 1974501) (lf 1974501)) (node (lf 3359103) (lf 7010483400919983849484) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630585349) (lf 100064886882358) (lf 6272586621870053474326) (lf 4630585349)) (node (lf 11208532105) (lf 1026906483659112476) (lf 11208532105) (lf 11208532105)) (node (lf 114912455598217) (lf 8456454202) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147495) (lf 1130514567479771162) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 1117010364392734806) (lf 7231871362397781671968) (lf 11879587985)) (node (lf 1450033) (lf 963864884297777196) (lf 1450033) (lf 1450033)) (node (lf 1728661) (lf 1035933475868033088) (lf 1728661) (lf 1728661)) (node (lf 3178773) (lf 5682227753418909384712) (lf 3178773) (lf 3178773))) (node (node (lf 1261025489527685140) (lf 8412526029114077249560) (lf 8191210146121038413866) (lf 1261025489527685140)) (node (lf 9076653869361651826838) (lf 1026919677798481972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 1080989262411497548) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 936849886690279432) (lf 3162443) (lf 3162443))) (node (node (lf 1297071879269613592) (lf 774704902915325980) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 141300197695665) (lf 8634040096878999814198) (lf 141300197695665) (lf 141300197695665)) (node (lf 9224444023324234498250) (lf 8855491123045232099428) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 963853892201398296) (lf 855785093665898508) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 13221798021) (lf 9060483130) (lf 7010510428015306260502) (lf 13221798021)) (node (lf 1450121) (lf 7084360466799689891884) (lf 1450121) (lf 1450121)) (node (lf 128656686538890) (lf 1117021358502264890) (lf 128656686538890) (lf 128656686538890)) (node (lf 2039929) (lf 1130534359360454692) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 126452897726560) (lf 8191291205416773091360) (lf 14161207443)) (node (lf 3959857203) (lf 8634112148975479734316) (lf 3959857203) (lf 3959857203)) (node (lf 14430036119) (lf 963880277863219272) (lf 14430036119) (lf 14430036119)) (node (lf 3178785) (lf 7305577260705321746440) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 1080947480969297944) (lf 891817192172601406) (lf 1269787)) (node (lf 16711688377) (lf 1026919677798645812) (lf 16711688377) (lf 16711688377)) (node (lf 125909316706469) (lf 117656200626262) (lf 125909316706469) (lf 125909316706469)) (node (lf 3514795) (lf 7674755336560062316552) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 7896026204447548293148) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8855464076158700388406) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574823) (lf 1130480481410842632) (lf 69826572574823) (lf 69826572574823)) (node (lf 85770967138332) (lf 7010438369321756573716) (lf 85770967138332) (lf 85770967138332)))) (node (node (node (lf 1663115) (lf 105562176995392) (lf 999900282413105174) (lf 1663115)) (node (lf 26941055131661) (lf 9150404810258172526636) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1053947873035124800) (lf 13893198023) (lf 13893198023)) (node (lf 1941693) (lf 1130525563669954602) (lf 1941693) (lf 1941693))) (node (node (lf 99516071190661) (lf 128652189614186) (lf 8781415882289246978086) (lf 99516071190661)) (node (lf 101716973740181) (lf 8633895980591412068404) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107521051) (lf 1026930674659786824) (lf 6107521051) (lf 6107521051)) (node (lf 3424565) (lf 6125012661583527231496) (lf 3424565) (lf 3424565))) (node (node (lf 2214830101) (lf 83568924131352) (lf 1071978769453793374) (lf 2214830101)) (node (lf 35738356244535) (lf 1080963973643714614) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911015) (lf 126450683084890) (lf 16040911015) (lf 16040911015)) (node (lf 3441009) (lf 6493929530858903093260) (lf 3441009) (lf 3441009))) (node (node (lf 55528357404707) (lf 85770363158556) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026930679425286276) (lf 1026926274868150330) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 202317723713616) (lf 1130534357481406472) (lf 202317723713616) (lf 202317723713616)) (node (lf 1116978478823964700) (lf 7231844334202947633172) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1597575) (lf 963869285364187188) (lf 855785094202769428) (lf 1597575)) (node (lf 125905692565637) (lf 1035913683047907356) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 8456339514) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023651) (lf 138001058545686) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 125353654517836) (lf 8191120065332397817882) (lf 1695883)) (node (lf 8707709974640019669132) (lf 900814489514475564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080978823360086160) (lf 1053947873035288640) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3383707) (lf 1130534361105285182) (lf 3383707) (lf 3383707))) (node (node (lf 118209782210711) (lf 774702704831594520) (lf 7674755353052736733222) (lf 118209782210711)) (node (lf 101717107859607) (lf 8633941016587685855284) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609909481630) (lf 126450683035724) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227973) (lf 7674593206973476683784) (lf 3227973) (lf 3227973))) (node (node (lf 10671579287) (lf 8486529178191163850776) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421881) (lf 963870381587398710) (lf 106115691421881) (lf 106115691421881)) (node (lf 1974473) (lf 125352782102624) (lf 1974473) (lf 1974473)) (node (lf 3473791) (lf 7010501415318493364236) (lf 3473791) (lf 3473791)))) (node (node (node (lf 2483200005) (lf 100064887046198) (lf 6272613643467817746454) (lf 2483200005)) (node (lf 1450151) (lf 1116978477548699676) (lf 1450151) (lf 1450151)) (node (lf 1712329) (lf 136347495694394) (lf 1712329) (lf 1712329)) (node (lf 8523800663) (lf 1130494776672829472) (lf 8523800663) (lf 8523800663))) (node (node (lf 1204243) (lf 125353654517850) (lf 828759099197227040) (lf 1204243)) (node (lf 62126769446957) (lf 963864886713696300) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 1080969472141819968) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 6493884492663606050824) (lf 3162391) (lf 3162391))) (node (node (lf 10268893333) (lf 819738700165857304) (lf 891813893100847152) (lf 10268893333)) (node (lf 101717107974297) (lf 98964502839348) (lf 101717107974297) (lf 101717107974297)) (node (lf 15504007331) (lf 126452293746764) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 7305766411889671651336) (lf 3178833) (lf 3178833))) (node (node (lf 88521357631641) (lf 8486276978811053899804) (lf 88521357631641) (lf 88521357631641)) (node (lf 9445602264933595545776) (lf 1035927976699183158) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9224444022773874507946) (lf 1080989263351119972) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 83571944194072) (lf 936849886958714892) (lf 83571944194072) (lf 83571944194072)))) (node (node (node (lf 1368199) (lf 128652189450298) (lf 8191102048734865047574) (lf 1368199)) (node (lf 3959791659) (lf 810742497369554988) (lf 3959791659) (lf 3959791659)) (node (lf 5436448843) (lf 136347898544186) (lf 5436448843) (lf 5436448843)) (node (lf 3080313) (lf 1130507971215212582) (lf 3080313) (lf 3080313))) (node (node (lf 1220629) (lf 136348770959456) (lf 828755800930730020) (lf 1220629)) (node (lf 12148170915) (lf 8855491092258906521644) (lf 12148170915) (lf 12148170915)) (node (lf 2040023) (lf 963880279876485192) (lf 2040023) (lf 2040023)) (node (lf 3195173) (lf 5682272789415183171592) (lf 3195173) (lf 3195173))) (node (node (lf 87421711769747) (lf 864774697781821464) (lf 1071961177267748926) (lf 87421711769747)) (node (lf 1414164371814629418) (lf 1026919679543509044) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1062975421309026468) (lf 1117010363385905238) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457381) (lf 5534689831825006821388) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 8633895967397272535068) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 1035927978309894198) (lf 15235342531) (lf 15235342531)) (node (lf 7449960551) (lf 1130491476527284232) (lf 7449960551) (lf 7449960551)) (node (lf 85770967285788) (lf 6051225691885624573972) (lf 85770967285788) (lf 85770967285788)))) (node (node (node (lf 1207006483456303108) (lf 963880280480464968) (lf 7674737329858134196246) (lf 1207006483456303108)) (node (lf 1351106279510458380) (lf 94563100737580) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714439) (lf 963875879414054976) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563640382) (lf 1130512369932877872) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10537312389) (lf 136348771008632) (lf 7305703377987562766374) (lf 10537312389)) (node (lf 103916265447573) (lf 900818886352912436) (lf 103916265447573) (lf 103916265447573)) (node (lf 745501) (lf 8855491107652069310536) (lf 745501) (lf 745501)) (node (lf 3424567) (lf 6272613635771236352008) (lf 3424567) (lf 3424567))) (node (node (lf 86322065875085) (lf 1116976278525280280) (lf 7674737351848366751806) (lf 86322065875085)) (node (lf 69823350956087) (lf 7896071254737473241142) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143526599) (lf 8456503386) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391859) (lf 6051225687487578062860) (lf 3391859) (lf 3391859))) (node (node (lf 10773132750418740527108) (lf 864776896805077020) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687883331) (lf 1116998268757737530) (lf 56630687883331) (lf 56630687883331)) (node (lf 17248952559) (lf 1130496974353940492) (lf 17248952559) (lf 17248952559)) (node (lf 94567328596012) (lf 6272631656766815633428) (lf 94567328596012) (lf 94567328596012)))))) (node (node (node (node (node (lf 286739) (lf 94567328907308) (lf 7305658332095684329492) (lf 286739)) (node (lf 99517413499043) (lf 864776898818342940) (lf 99517413499043) (lf 99517413499043)) (node (lf 118211393151171) (lf 1035937872303685690) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175177905) (lf 1130485979774369812) (lf 16175177905) (lf 16175177905))) (node (node (lf 95118293049477) (lf 1026930675263766600) (lf 828750302701420570) (lf 95118293049477)) (node (lf 95119232770189) (lf 1053936877918699564) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 8855401031261475225664) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952513) (lf 138001461477438) (lf 17248952513) (lf 17248952513))) (node (node (lf 47830433718291) (lf 702645111196188696) (lf 891813892429758502) (lf 47830433718291)) (node (lf 846776247694688404) (lf 1026919677798334516) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826911) (lf 1117002667207360584) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 7674566185375712411656) (lf 3473723) (lf 3473723))) (node (node (lf 103914654638221) (lf 963853891597418520) (lf 8191291226307494019142) (lf 103914654638221)) (node (lf 106115691372703) (lf 8633941017687197483062) (lf 106115691372703) (lf 106115691372703)) (node (lf 16175128805) (lf 1080990361923141722) (lf 16175128805) (lf 16175128805)) (node (lf 3449251) (lf 7010456379322219577356) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 1053941278180196404) (lf 7305793440084505690132) (lf 1597587)) (node (lf 56628540137507) (lf 963856088607408156) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490512069) (lf 1080981565829988410) (lf 13490512069) (lf 13490512069)) (node (lf 2056371) (lf 1130493676758532122) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 136348770959436) (lf 999900282681540634) (lf 9731940489)) (node (lf 909361) (lf 94564040409132) (lf 909361) (lf 909361)) (node (lf 5839151123) (lf 8634103152771341254720) (lf 5839151123) (lf 5839151123)) (node (lf 3293449) (lf 1130525565817438282) (lf 3293449) (lf 3293449))) (node (node (lf 7896026205551422750854) (lf 8855211858086892765208) (lf 855785095679164458) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 900818887963639860) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457250336) (lf 125351037239372) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227975) (lf 7305703361494888349704) (lf 3227975) (lf 3227975))) (node (node (lf 14966841503) (lf 9150666008041444212760) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744825) (lf 1053942375476985910) (lf 141300197744825) (lf 141300197744825)) (node (lf 1630363545429098570) (lf 1117021358502264928) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 810731504870522904) (lf 6494019602851450667020) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 11074084997) (lf 1116992772206690358) (lf 8191075027137100775446) (lf 11074084997)) (node (lf 11879620745) (lf 8855473069064303984668) (lf 11879620745) (lf 11879620745)) (node (lf 58829979623499) (lf 1117018059967332410) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130791) (lf 1130514567882424352) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 131950455947354) (lf 999900283084193824) (lf 5570256915)) (node (lf 12953460881) (lf 1053936877919010860) (lf 12953460881) (lf 12953460881)) (node (lf 14967038163) (lf 1026930672914759752) (lf 14967038163) (lf 14967038163)) (node (lf 3326231) (lf 5534689829625983565832) (lf 3326231) (lf 3326231))) (node (node (lf 10805780629) (lf 819738703521300504) (lf 8781505959779352690736) (lf 10805780629)) (node (lf 16711622839) (lf 963869284760207412) (lf 16711622839) (lf 16711622839)) (node (lf 55531981545509) (lf 136347898544204) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359063) (lf 7453367386077380771848) (lf 3359063) (lf 3359063))) (node (node (lf 106113677893777) (lf 810733699934355484) (lf 106113677893777) (lf 106113677893777)) (node (lf 1597507) (lf 1026920777310273590) (lf 1597507) (lf 1597507)) (node (lf 16175177901) (lf 9150666050922397696102) (lf 16175177901) (lf 16175177901)) (node (lf 1053925885017407512) (lf 8191264172823892541452) (lf 1053925885017407512) (lf 1053925885017407512)))) (node (node (node (lf 145140366778372) (lf 900825487650652224) (lf 828759098526138390) (lf 145140366778372)) (node (lf 129204227498147) (lf 7379517379178834346028) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436448837) (lf 9150485886046581620800) (lf 5436448837) (lf 5436448837)) (node (lf 2039993) (lf 1130534359494672422) (lf 2039993) (lf 2039993))) (node (node (lf 99516071190675) (lf 1117018061242564708) (lf 999900283352629284) (lf 99516071190675)) (node (lf 1482805) (lf 7084369478396991160372) (lf 1482805) (lf 1482805)) (node (lf 2040009) (lf 109959619231816) (lf 2040009) (lf 2040009)) (node (lf 3309863) (lf 6493929528659879837704) (lf 3309863) (lf 3309863))) (node (node (lf 86871821664394) (lf 864774699795087384) (lf 909835988728627270) (lf 86871821664394)) (node (lf 12953559213) (lf 100060658876470) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012121219142) (lf 1026938371241181270) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457383) (lf 6493920523659648335884) (lf 3457383) (lf 3457383))) (node (node (lf 12013854883) (lf 85767007715356) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 1080963974583681078) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957436268774) (lf 138001058430984) (lf 131957436268774) (lf 131957436268774)) (node (lf 85771235835932) (lf 7305604288900155785236) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 1138821) (lf 1116987274648551468) (lf 7010528441314304147476) (lf 1138821)) (node (lf 11611185285) (lf 900805693824106524) (lf 11611185285) (lf 11611185285)) (node (lf 8486466154191170060422) (lf 117653516156986) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974947) (lf 1130500273425743892) (lf 974947) (lf 974947))) (node (node (lf 774704907479523466) (lf 1080973870792310856) (lf 7674566195271317061658) (lf 774704907479523466)) (node (lf 130304007577741) (lf 864785692495446060) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513271052884082760) (lf 1035933474257322048) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 3195139) (lf 138003608961118) (lf 3195139) (lf 3195139))) (node (node (lf 1252047977019793426) (lf 702645113209454616) (lf 1071957877524906022) (lf 1252047977019793426)) (node (lf 11437512784544503578662) (lf 98964502691892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451415) (lf 1035945568885194828) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408193) (lf 6493992579054663139336) (lf 3408193) (lf 3408193))) (node (node (lf 846764701413228684) (lf 1116976278525394968) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105565935550622) (lf 900819986133090358) (lf 105565935550622) (lf 105565935550622)) (node (lf 1974503) (lf 128651317035098) (lf 1974503) (lf 1974503)) (node (lf 3187075) (lf 6125039685380314759180) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 864791193341919286) (lf 8191264177221939052564) (lf 872488965)) (node (lf 1035927981061849222) (lf 1035913683048022044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646791) (lf 126450683035706) (lf 1646791) (lf 1646791)) (node (lf 1126035161941164210) (lf 138001058578458) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805715081) (lf 117656804655190) (lf 7674584212968361459744) (lf 10805715081)) (node (lf 516135) (lf 1080958476085723180) (lf 516135) (lf 516135)) (node (lf 14430134467) (lf 8634112159970596012096) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 1130534363252768862) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768329) (lf 7379508360984463310872) (lf 999900283755282474) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 963869282075770932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 136347495694412) (lf 7181492323) (lf 7181492323)) (node (lf 3424585) (lf 882806691161735176) (lf 3424585) (lf 3424585))) (node (node (lf 53328528777241) (lf 774704901707366428) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557171377) (lf 963870382258569270) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407411962059) (lf 136347898544224) (lf 131407411962059) (lf 131407411962059)) (node (lf 83571943882776) (lf 8191120057635816423436) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 13221601413) (lf 109960491499578) (lf 7674584207470803320854) (lf 13221601413)) (node (lf 1351817) (lf 9150666010240467468316) (lf 1351817) (lf 1351817)) (node (lf 1486246157188948034) (lf 1117019159478976570) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 16577781943) (lf 1130500274499485732) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 9060728922) (lf 7674728328156437577760) (lf 14161191059)) (node (lf 1080969475564863632) (lf 8855464070661142249516) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16577716439) (lf 1117002666804346952) (lf 16577716439) (lf 16577716439)) (node (lf 3244315) (lf 6493920521460625080328) (lf 3244315) (lf 3244315))) (node (node (lf 10805780617) (lf 83569326637080) (lf 7674737344151785357360) (lf 10805780617)) (node (lf 12416622745) (lf 1053941275965472820) (lf 12416622745) (lf 12416622745)) (node (lf 1603336999258325028) (lf 1053959967663145046) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3318163) (lf 7674737322161552801800) (lf 3318163) (lf 3318163))) (node (node (lf 864779649745649808) (lf 7084369465202851627036) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5033746499) (lf 1116992771199860790) (lf 5033746499) (lf 5033746499)) (node (lf 62129856929895) (lf 1080992561886003306) (lf 62129856929895) (lf 62129856929895)) (node (lf 810733704162213916) (lf 6124994653782087483412) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1155211) (lf 1035933476472012864) (lf 882806692101259286) (lf 1155211)) (node (lf 128654337392778) (lf 8486322023603420708908) (lf 128654337392778) (lf 128654337392778)) (node (lf 14027448519) (lf 105559559340096) (lf 14027448519) (lf 14027448519)) (node (lf 2056381) (lf 1130512369530224682) (lf 2056381) (lf 2056381))) (node (node (lf 12147925139) (lf 126452897923174) (lf 6494019617145101828134) (lf 12147925139)) (node (lf 1387137825643986964) (lf 819754094268170292) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136353804779672) (lf 1080973869248675912) (lf 136353804779672) (lf 136353804779672)) (node (lf 3244337) (lf 7674521149379438624776) (lf 3244337) (lf 3244337))) (node (node (lf 2214830107) (lf 8855337958876459368472) (lf 936859785516154954) (lf 2214830107)) (node (lf 12684992669) (lf 1026920777309962294) (lf 12684992669) (lf 12684992669)) (node (lf 15504007335) (lf 1080981566769725526) (lf 15504007335) (lf 15504007335)) (node (lf 3285391) (lf 5682272791614206427148) (lf 3285391) (lf 3285391))) (node (node (lf 8338730055520019054755) (lf 1053928081825677340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369576645) (lf 963875879145439290) (lf 15369576645) (lf 15369576645)) (node (lf 131407344877774) (lf 1130514566271811592) (lf 131407344877774) (lf 131407344877774)) (node (lf 1026906486276390940) (lf 6272613642368306118676) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1138823) (lf 98965375107124) (lf 7231916391796985692180) (lf 1138823)) (node (lf 15369281669) (lf 85767947386908) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 126450682921018) (lf 44535120453701) (lf 44535120453701)) (node (lf 679987) (lf 1130494776001740822) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 9328869452) (lf 828753601236353050) (lf 1302673)) (node (lf 8707709976289488486564) (lf 9150449846254446313516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912791167120) (lf 105561572720704) (lf 114912791167120) (lf 114912791167120)) (node (lf 3482023) (lf 1130514569895690302) (lf 3482023) (lf 3482023))) (node (node (lf 118208171548823) (lf 7379472332187444281368) (lf 7305793449980110340134) (lf 118208171548823)) (node (lf 105015777091751) (lf 864790090541957172) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967029918) (lf 117656200593484) (lf 14967029918) (lf 14967029918)) (node (lf 3547567) (lf 7010510420318724866056) (lf 3547567) (lf 3547567))) (node (node (lf 10805829783) (lf 1053925882802733080) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 8855337975369133785142) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040037) (lf 1053967664244621408) (lf 2040037) (lf 2040037)) (node (lf 3383707) (lf 7231844329804901122060) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 963870384875814966) (lf 828747003898052630) (lf 1409392645)) (node (lf 1368229) (lf 1035913683048071196) (lf 1368229) (lf 1368229)) (node (lf 1646789) (lf 125351037239354) (lf 1646789) (lf 1646789)) (node (lf 8121147479) (lf 1130517866014703642) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 117656804900950) (lf 7305658338692754096160) (lf 14027071633)) (node (lf 4362477613) (lf 963864884700430380) (lf 4362477613) (lf 4362477613)) (node (lf 1613973) (lf 9150639008433912496192) (lf 1613973) (lf 1613973)) (node (lf 3195157) (lf 5903588682303826657288) (lf 3195157) (lf 3195157))) (node (node (lf 1261021641035644936) (lf 819738698957897752) (lf 8781505956480817807402) (lf 1261021641035644936)) (node (lf 9076653868811560468630) (lf 1035926877187440692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 125352782102604) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 999900281473581064) (lf 3195211) (lf 3195211))) (node (node (lf 1297089471455658008) (lf 774704903854850076) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 141300197695649) (lf 8855401025763917086774) (lf 141300197695649) (lf 141300197695649)) (node (lf 9224444023324234498218) (lf 9150639028225121796196) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 963853892469833752) (lf 882806691430170636) (lf 963853892469833752) (lf 963853892469833752)))) (node (node (node (lf 7231862348606289805445) (lf 9328918586) (lf 7231871356900223533078) (lf 7231862348606289805445)) (node (lf 1515657) (lf 7379508371979579588652) (lf 1515657) (lf 1515657)) (node (lf 128656485138570) (lf 128651317035066) (lf 128656485138570) (lf 128656485138570)) (node (lf 25233924214) (lf 1130496976098770982) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013756563) (lf 128652189450336) (lf 8781650066171335786528) (lf 12013756563)) (node (lf 3557187603) (lf 8855473077860397006892) (lf 3557187603) (lf 3557187603)) (node (lf 16577650839) (lf 8486466154184659615816) (lf 16577650839) (lf 16577650839)) (node (lf 3211553) (lf 7674512142180183867400) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 83571339903000) (lf 909831590682116158) (lf 50031738724379)) (node (lf 9150449853405433594008) (lf 1035926877187604532) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15906676933) (lf 1026938369496318038) (lf 15906676933) (lf 15906676933)) (node (lf 3375461) (lf 8191291192222633558024) (lf 3375461) (lf 3375461))) (node (node (lf 2617548835) (lf 819740900128636956) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 1026920779055136822) (lf 15235326147) (lf 15235326147)) (node (lf 7584211047) (lf 1130484879457419272) (lf 7584211047) (lf 7584211047)) (node (lf 85771235573788) (lf 7305586274501646270484) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1155085) (lf 105562445430848) (lf 1071957876451164182) (lf 1155085)) (node (lf 24741897609229) (lf 819749698637578284) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1080969471202000960) (lf 14966972619) (lf 14966972619)) (node (lf 140754267504828) (lf 1130534359763107882) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 10268876933) (lf 1117024658043895920) (lf 828759099599880230) (lf 10268876933)) (node (lf 103915996995749) (lf 8855256909476329340980) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232909840411) (lf 8634112164368642523208) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 828747002958528520) (lf 3473717) (lf 3473717))) (node (node (lf 2214830093) (lf 83569326784536) (lf 7305793463174249873470) (lf 2214830093)) (node (lf 4362592315) (lf 1116992771199549494) (lf 4362592315) (lf 4362592315)) (node (lf 16577781959) (lf 128649974775898) (lf 16577781959) (lf 16577781959)) (node (lf 3457393) (lf 828744804203675660) (lf 3457393) (lf 3457393))) (node (node (lf 55528894275619) (lf 7379562406379015110684) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 1035933474257109050) (lf 1630279) (lf 1630279)) (node (lf 202317723713584) (lf 1130484879725854732) (lf 202317723713584) (lf 202317723713584)) (node (lf 85771236130844) (lf 7305631310497920057364) (lf 85771236130844) (lf 85771236130844))))) (node (node (node (node (lf 1204363) (lf 98965375369268) (lf 882806691967041556) (lf 1204363)) (node (lf 125906229436549) (lf 1080949679992700956) (lf 125906229436549) (lf 125906229436549)) (node (lf 1477224663142154308) (lf 117653784674362) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2023635) (lf 1130507970141470742) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 128652189450316) (lf 828759098794573850) (lf 1302663)) (node (lf 8707709976289488437388) (lf 900814489917128748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131955422724240) (lf 1080969471202164800) (lf 131955422724240) (lf 131955422724240)) (node (lf 3178761) (lf 1130514570432561222) (lf 3178761) (lf 3178761))) (node (node (lf 6715326495144419672198) (lf 774702705234247704) (lf 8191291208715307974694) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 8855301945472603127860) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338129) (lf 128649974726732) (lf 6510338129) (lf 6510338129)) (node (lf 3293509) (lf 8191102041038283653128) (lf 3293509) (lf 3293509))) (node (node (lf 12819095707) (lf 8634103130781108699160) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 100061598548022) (lf 106115691421873) (lf 106115691421873)) (node (lf 2040009) (lf 1080990361923141728) (lf 2040009) (lf 2040009)) (node (lf 3539327) (lf 7674584201973245181964) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630683653) (lf 1026920779927552054) (lf 6493974572352735019030) (lf 4630683653)) (node (lf 12416508041) (lf 85770363469852) (lf 12416508041) (lf 12416508041)) (node (lf 14027399305) (lf 8456503354) (lf 14027399305) (lf 14027399305)) (node (lf 8523800631) (lf 1130496975696117792) (lf 8523800631) (lf 8523800631))) (node (node (lf 1543675923) (lf 126452897726554) (lf 855785095008075808) (lf 1543675923)) (node (lf 1369155863667154988) (lf 94564443177004) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12618104422856248672326) (lf 1116998269160849472) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211543) (lf 828739306377019400) (lf 3211543) (lf 3211543))) (node (node (lf 88520954929289) (lf 8412535036313332006936) (lf 936849889374634032) (lf 88520954929289)) (node (lf 12953526455) (lf 963869282344288308) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 1117021358502264908) (lf 15772442819) (lf 15772442819)) (node (lf 3211601) (lf 7674701293364533772296) (lf 3211601) (lf 3211601))) (node (node (lf 106113677910173) (lf 8855211860285916020764) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595545760) (lf 1053942375477100598) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175177963) (lf 1117018060370149476) (lf 16175177963) (lf 16175177963)) (node (lf 83572212629528) (lf 999900281742016524) (lf 83572212629528) (lf 83572212629528)))) (node (node (node (lf 1630343) (lf 136348502523962) (lf 6494019608349008805910) (lf 1630343)) (node (lf 7181017131) (lf 8486313016404165951532) (lf 7181017131) (lf 7181017131)) (node (lf 44535388921869) (lf 900825483691229248) (lf 44535388921869) (lf 44535388921869)) (node (lf 17249018103) (lf 1130512369261789222) (lf 17249018103) (lf 17249018103))) (node (node (lf 29139004497941) (lf 9060728928) (lf 7010528450110397169700) (lf 29139004497941)) (node (lf 12148170899) (lf 1053936879261270060) (lf 12148170899) (lf 12148170899)) (node (lf 1761433) (lf 109957605965896) (lf 1761433) (lf 1761433)) (node (lf 3260709) (lf 5903633718300100444168) (lf 3260709) (lf 3260709))) (node (node (lf 711654513434574986) (lf 8412580072309605793816) (lf 891820490707484740) (lf 711654513434574986)) (node (lf 1414164371814629402) (lf 8855473082258443518004) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 117656200675414) (lf 1892455) (lf 1892455)) (node (lf 3506533) (lf 5682263784414951669772) (lf 3506533) (lf 3506533))) (node (node (lf 11476967587) (lf 8855256896282189807644) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 8855491097756464660534) (lf 14161633475) (lf 14161633475)) (node (lf 8523735147) (lf 1130493675550572552) (lf 8523735147) (lf 8523735147)) (node (lf 85771235721244) (lf 6272586620770541846548) (lf 85771235721244) (lf 85771235721244)))) (node (node (node (lf 1207006484530044932) (lf 109960223211592) (lf 8191246163922941165590) (lf 1207006484530044932)) (node (lf 97318390292645) (lf 94564040261676) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 963875879816708160) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563509310) (lf 1130514568956166192) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12147990677) (lf 7379400274593406222360) (lf 7453277330577507614758) (lf 12147990677)) (node (lf 103915996881045) (lf 98961147248692) (lf 103915996881045) (lf 103915996881045)) (node (lf 794701) (lf 9150639012831959007304) (lf 794701) (lf 794701)) (node (lf 3522871) (lf 6493974564656153624584) (lf 3522871) (lf 3522871))) (node (node (lf 103914386186389) (lf 83571340050456) (lf 8191246185913173721150) (lf 103914386186389)) (node (lf 4228341815) (lf 864791190053584950) (lf 4228341815) (lf 4228341815)) (node (lf 127008828350631) (lf 1053967664244621402) (lf 127008828350631) (lf 127008828350631)) (node (lf 3252619) (lf 6125012663782550487052) (lf 3252619) (lf 3252619))) (node (node (lf 10773348923200854310916) (lf 8412580074508629049372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468220762355195970) (lf 105561572507706) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16175194321) (lf 1130500272888872972) (lf 16175194321) (lf 16175194321)) (node (lf 900814492802809900) (lf 828752501322055700) (lf 900814492802809900) (lf 900814492802809900)))))))
set_option maxRecDepth 524288 in
private def p34883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3812973c6270c364b8a972c6270c3619a45f1833125c7090419b52e184ba0d82125c251049638b41398e26a5bf067491952db80e24b6a96ec071005e00c47018e1125b7032c0be8164a5b30cfc1a48af4a5af175434652d5833e19bc3358dff1c0a4aac1e252d3833e48cc33786270c3619ac15a92ab07220e3419983c51c0a08dc6fc523185b20e041af4e09815248c26fbc12f025a38247028df6a44319a423985ff0bd51e563cb879524414b4635b87910d411a7616a835f0d3a1c02967ce2b0b4a38d2916c097015e48b28dcd1b91bb53a9624484471d494aee91e92bb24f64b22966c5730bdd4ae633492b8a59711cc05252c985424b1e1518e56a58b11fc28c527b856a4a1c337866b0cd24b041c983c503320e44185822d064a179c2f785f108fa11fc96182bf0dde1dfc36082a124d339d4737927b24d14b0e1508e18a5830e2c11686fea57f068c18c8390a51f029c94752bd8196493295dd2b70cd24aac05192b98bde163c2f552b380b6068c95952b7856a4a1a959c319023d37e69598df91bf94ad60978062a56709e413a8e4ca5631b64957c77f0d4537b63348def23da37b2954c0bd018a4aa2943c68d054e4a1a956c7970e014aae1c6833f07214aa69268e28a54f028c1c852a58cd24a42951c353068a0e2a950c2eb253f486c32c4df984e637e20a2c04502894a760188062a537189c30d819924a20ccc1c84e9f9cc2158c74f52998f221ab294bd1a50ead4a560268088a52717446c5529180ea1152947c06f00860222946c66918a21744625528b808601140c852898efe1c9a395c6e70e9e1caa943d26b0d1a4a161588e58811b09c4046528384c63132940c3cf097a101293fc02504dd49f605b81d0a4d71a34156926b24c248f4927527b817a03149268e2aa4f3018c000810ca4ef01d493ac46d014949ce3bf86c0a4e301bc046526f855a39aa52fc5db14bd48c60378183246149b63c786bca4d701bc91c868d055a493a934c4bd0225493e1208e6a8da31dbc36852398cd249aa346c66f0cda19a491c868d00de493c92e9269052e49ae0f2826ea4d349749328e90a4cf157c20252658746498e18b838aa4bb399c346923924ba3a1414182a91ced493e3469239050e0a2c9278e76a47f01bc0454e0582f64952346c68d01363812346d23924c219bc336868d1cee0a7415482311ccd381691c9261247e0e32366c7910d991a36702923924c2496472482710cd209fc1378e55004a00a401c924d1c7605b403d86ab0d1a1b2c931838d0146069c0d184591d5e388c75480c509ee056a931d239247e4986337866d0cd20a6c14f925f80e6077c137525d8546399a92dc78f0e4549660cc83a9071948e691c8e90a4af1b540db522d8cde19ac916525580e2058a917c6270c36016c02e8333245d493e1508e84a47348f473b924f1d0a0e8c1c583172471494e34f8062a4a306641d2838ca49f48f41508e76a49b067c914524b8192047a924c063248f1af43c7869ea48b06d407092438dae49063c886b6a3a3010c8e8523f87463a4291ec669247701cc13552398552399a8e9c07523a548de3cc87698f261da291ac66904d548ce03880d102cd48c60258088a45f027c1c84777812e0e4234bc6970eed48b605883c5071948ae10a91eaa45301c40b351a78c66469a37fc6690bde028c1c6469b8d361bfa901d2030e0107a60f381e90c5d489e90792258d3a1e5208cc1190665488e31a8656a44318cc33f51ffa3fe1c0290fc2d5243b196c176921b8f061bce3c986f28e8f1d1c34ec69d0f02196a90cc64107f612fa90bc2db0605485606e82eca42718cc32d5211a3ae00aa386c69d0e19483e31f867ea41b06cc1cc520b8d3a1c341cc520987320c44903c70d0df71e5c37d46f5838603cc0c646958dea0e6434a8710a40b1e54901c7970de1480616982eca31317541fd91889557042418849bb958a13fc55546c98a0226ea34cc6990d9147fe3cb8780a3fb1a5437e8310a3f71e5c3a351f9a3ea18ba8fbc7870de90b3616680a48bf717ec33b51f5804a009c2a144c18212130238cc3e900161c643c7868aa3e719ec2fa87538f2a1e5c3b8449f8f0a1e1c3a94495892a026424f51f18c7e0df418751ef83be0a1413451bd87b246f28f6c07508ea0f6422c51eb869247a61b28300a3cf04ec0648102a3cb026405181caa3c7017c206864d0815051602c80af028a01b28f0c72923bf1dbc36151dd881a476e2b685770c5d476604e80a10055475e0f081e30c5d475602f84750815474e23b8458a3a3016405b814f239f10fc03651cd88fe02928e5c4712393066c28a51c7815e01640a7843900d91d363c7874c83a7025404f81ce839b074c04b81cca38b11c424e51c38cd2315a8e0c3b1016a0b3a8dfc48d0e461e3c39e51bd80ea11d422951b99bde13dc6f9451780ea0f4c8dc45138a2e028c28951bb833611c428c443580b202cc21a806ca37311b422951b7843e082c01551b586de19da8d9c3690ced46c60f28268a35f19642a591ad8f061d663c98758a35718b430f819d033e0cc28d4c6330b0a17348d3c6590cfa1e048d2c7970f29468e31b865a82c303640b051a18c72196a8cfc4ab095a00aa8cec65b0c220baa8cdc2bd0bf1466616c837506b9465e0f2822ea32b12148c75193857a09ea8c8c487091634ba8c7c3fb083d) (ReplayFast.packedGroup 6 0xaac73753119d3a0aac73b4e1f8222067c96f8e171c3e4bd41558e18a617148c2495307814649e6334925f8aea17ba088c19f25be4c1c15781108d8b1a9c36292788223497c96f819f0c4e186c1118337032a068404d92dd1c863a6c09780630d3e1a8c352878f0efe1dbc35e86d9261a04340888bc5017a1434985530f978a0de45b5530d8db61b0c04d812f021a044405e850926170594984c169036d497e92f819f25be4c1e1578e1ea4bf06540cf809b0cd20c3496e8e43025e018c35087910d5a0a8c1548e7b1cda2bd497e826f04e2380c012807b02d20592727c6691c9e497c73453058632216a978c1df25e14c0e02d81a509a2048238ec77f0e394c060ef829aa5ff1c2c39652fd80de19a4141826aa5f718042f552f9818202fc71492df1c2d4bd60399238a5e7482c1cd52f18cd201cc13f826ca5df4ac40da52ed80f60194972d2af0d5d4b8e062810ca5af067c1c652c186f20e5a70ad2df0c4e186c0a992bd0661381e3cc87038f261c0a6fbc1b5021a49cc36c41638cde01c40b192290196064c03b92df1bee381c0988e14a57f1d1494ac70b0d6549ee03780ab05164a52905c7850e212b7630185ea90b70e8c1c5442d885a1262380d20b0e011e163c38784901b38c496f8e1e86b30b54176424b84960d6442d880d24f62b7473d82a11cda48e48e1c2a31cb932e612b8de895bb4b7c337866b0cda2b7465c92bf25820ef41e081951c0a37e6126829e9973203433786270c3619b419b8331247208cc19f829725ad2b76406866f0c4e186c336839325ae32e419b833124722b7265cc3930cd232e46fc91c2a5c30a9471652c18cd24b0296cc5f318a54b5e3348a8715be0de454a52c199722fe295fc669257e2a1a406c66f0cda19a4039806f0536203293dc3591c5a216c1528e3090b70d64125885b1c5a49ec1518e28a4f74aec930806f0cde19b491c927b15bb08cc14b485b8c4e186c334807125be23d40cf924d25560094199826f24f639e21acc24b0c4e186c334835910b64b0496f88f5033e4aac1c6833305820b241168add0bce4b5c56a52c184960d64960838b25ab0e8c71752c1a5820b0491e8e2b047a0aa471452c184960d64313861b071a068c960825306654b061c6809b258248e434682ad1c55216e1ac86270c3619a456f82c107160e340d18253047a0cca1acc3590c4e186c42d8e3125aa0b0465c825325e94b5642d8e3106b2189c30d866915be0de41c08a9514e20cfc97a52bf95be0e045384cb98cd24afc1ba838119714afe3348be306f22e1a42dc25310b51c361cb870d0e01216e96f83590c4e186c334833110b60b0456f92bf14e1216e313861b06620d64334885b170e32e495fc3811d0d216e313861b06620d643348e8706f20dd45f143598c4e186c33491c3150e0b045fc835925de4b7c129833125c90d661c6819f257d092e313861b0cd20d648e1824b10b64b5496f88f5033e4aac1c68333059208b46298c4b0bce4b5a96ac85b04960d6495fce2f24b2389433492a304a24afc96a895290b7092c1ac885b25dd37e61be8b72961708c4197485ba386189c30d866925be094c1988b7310b64b845fc485b8cd2216c42e8c31238619bc33583bf05920b1c0ca8c53014a30e42858e8f08e23a342448c1884970d648e186270c3619a412592d925be4bcc5858e7b1bf24b8c5fc4df984e22bd473492df1c3639ec979866f0cd619a419f83c116e60654978830d04663962585d2f304e22bd4334866f0cd60adc5fc833f06aa0d241e08b7318aa2c2c0ca82d31c0a37e40f892eca5ef486c17552e386fa4b8c5b952f3a5be470c33786270c3619ac33483bd06622fe4972cb7325c30df474352d99c5e38b4334835910ba09c41358e2b04e609347134b1d8be2179a125c2710cd248f458e8e2b1c5e4a8c92892bf0496254c71292d59c2604bc6ed523583460cca58ec271247a067c96992ab1cf10d6613886270c360d6491e8b1d246a4b7c47a819f25a60ccc1c6823d25aa39a413b82371c9d48d658e8e2e996f18f4286867e963b0d64138923d2556067c12e8e2a86b30d64718827116392f8616a82ea963b2bd412e8e6c95eb01c491a48f5833e0e421acc2710cd20d6457a838111ea2c741358e2a963b19a447a827125be09ac70c830d249e395a57ac35915ea1c043cb878104e219a45f08379163a4bcc038826b1cd52f861ac837325ca4b7c9794b1d8cd22c7419f83471972484c65b4b1d8cd22f8c5c3835524262f8257ac6270c3619a4970837306b20d8c16c82d525e64b7c9728379163a2bd411992d9066e2e1a57ad2df00e219bc313861b0cd619a41988b8715ea0efc18181950196059a58ec6270c3619a458e92d923d60cc457a4b1d8cde189c3348b1d170e0cec18052f384e219a491d8e2a86b30d64979824d1c5d4bd611e832ea5e7389c1398e2d25df094c717435986b20e0497752f184b60ecc7028df91bfe09dc72752ef8cd2363c27c8da8a5db0bac975c6f90e2e4b9e3c691a086b34b7c1ac83730c4e186c33492e506f24b9c0f892eb04660cdc5c392d906aa2f841758633253d4bae96f86270c3619a497552e7a5be189c30d866925ce4bae19892e9977e13e45e552e78c4e19a4973833b23d62e1a973d2df25ca19bc335866925ce2bd45c3835517c218cc950827304ee094c1e08dff032a)) (q (ReplayFast.packedGroup 6 0x394a933ce531cda0ab474e4e93825a043a360c12f021d000e001823d0d8138ee12592cf1c7539e604b809b0115399e1ba81b49cab19e427b8a329ca70aac9404e4d8cd21d043bf872708020f1c1e782ab08b239c2724d2af0e8139063348e4c8d831b0400182411cf1388e27a8c30992f4bd464b4e1f825e37da705c12f25c51b0600192f50d8249ac64bd31f16ff0a9473646c1a60e000e05186690d8217ac00181a30136325c15782a3055239b45bf8e7a992f028c33486c10bd6000c0d1809b1cba0aac1528e571cb22dfe161826a8d83000c0d181a98d820ac40d446c19cce0abc74e43778c161272001c0031c2e0ddc1588e2286ef000c04d80a30cd20ddc70c8e1704d617ac15182c31c350dde00182a91c2d044633492fa80070ddc08880030d81216e07f84b88efb1e4c3be86188d83028c04d866905460aa41588e7b1cda3a74360826a800704440018105014619a494d82a305520ac47208e3f1c9248f4360c2c30bd50dde15781118006041408880a30136189c30d86690c4a38a471e929b03360cdc72e8e6506ee160427b8e6123da116472f84d9005212f41378e5706b62da41be8c288b034c3c1ba837d18690dde0018e3d03363994082929b1cba189c30d8337022238a4051809b0cd20ddc73385eb0b02395c137826b0052116473084f70d7a0b1498a46bd96fe325c1c08bf08b0304140018e3d25364ad21bbc0031c7a041494d81a985663972001c3770352000c2c086bd0616216c72d46bd8b020ddc0d48003034e399495481111c5204bc051866925c637dc35e816d0f1e37ec36a92fd0376395c29182ad1cc62b7473345818352069c1bb8003014619a494385ef0bd63994082861b0c4a48842b9858d1cc6397c26c8523097a106c66a40038b02000c15182a91c9d000e335800306160e2c33781ab0b020f1409781110d8a1a7c351878f0efe1af436c81bb0d820a8c71646c1834e031408786c115eb0a8c74146c18a12143495189908b03000c18581a7025e0444051809f10b638bc74780c50b02394401981d70d8a1a7c351878f0efe1a2c35e86d90016043c0dd83c7097612f42918e891d1a10ac2054581a5e20aa473541a986ee04bc088858103520a8c3608e311cf603149718df70d7a05a40b6878f1c3e380c34f806524f600cc72946c1855e06a60d5810502221b040d445818356041408881a90b021b0672e86c11bf64c5c57a8e5c8d8304447148377025e026c334816d036a1b0436d835b0ede395c358826b04e200bc03d4af58556395a360c0c50d8205622c0c1ab02222bd21bbc39306ee382c2c04e1f8356041408881a9082a387c7138e989c3f106c70f84cd1d29389e0518097092d387e20a80a3013e106c20e8e951d260f442054e0b83560444185838b15eb0c3471880c5020a06a409780a3012e144c25d810f0d7a1e3c34f8af5082a133474a841b092e3a6257ac12f00d11b06367877f0d82043c373c4bb0a2516061c9837706160e2c09781ab022219bc72e837506fa396c4ab85810dcb05340c64581822238a404b809b13ea05ac0b68e0b1bf6012c0454377825e04441bb80031c524b8c35e878f0d3e160472586c58066018a2c0c0970136018c016802f1bf649ec0448e59050e4b22001c1110546000c71685811c4e4bc41548e2a8b0304bc08880a30cd2075c36282b10e9e38ec3738af480070a8c2c0812f25c61af43c7869f000637fc356c02f00c5000e09792e30d861dbc37286bd0f1e1a7c05186690552018c158800300661ab457ac2290abe17ba356ce7725e239521bbc3770cde06ac088818f0b0304bc2c092e30d7a1e3c34f86c30ede1b9409780a30cd2018c15182a90562000c0198e4f04524bf42af85ef1ced160608882a3055238b497e8e2a86ef04440b4812f0146026c3348e29018a4b8c360877f0d9e05640ad837708aa39821bbc4f71cca069c1bb8e5c8223026c313861b0cd24b7c0cf81a1032a044470f86ad0b020cdc72e8e651c7a499c9888e5715ea09bc138802502ca05a497c8395261e396498692fd0ede37ec358807aa5f304bc93381b51bee1b6c97c876f1c161ac496d807b1bf5160698c92f51c3e06540d0819f25be4c7473692f51c7e028c30d86690c4a0acc1528e771cd217bc2f586030b0239cc26c8e6f0a4612f46af838318414c760cf931d263f0aac1508e7aa63b4c6470f8155049606540d0819f25be028c30d86690c4a0aac15682651c863a742f785eb0c06160474c84d91d2a4c6e29184bd18414c6697a81a1033e4c4e9898e9a8d5b04440d0819f0d5a399474d92f526270aac73a4e4d8b0217ba356ce1f022206540cf809b0cd2393472e8e3d025e499c9888e5715ea09bc138802502ca05a498987910d5a01ec6fd9317a5fa4c561528e58a6271b5c1bd81b4a62304440cf92b585563972933c02f006237ec96d8e0a9c9b387c0ca819f24ce1c8c3c7869f1c9a00cc98892b51c854c46726803324ce1c8c3c7869f25ea387c0ca82ab256a38fa940c2b31ced39360cf931104664a047265311a5ea067c735823725030aac7294e4da5ea39ac1198e4ca4cf387c0cf830b2502499c97a82ab249d499e051809f013619a474b91ed08b23a5401483c7097a499c1175281a5ea0554125819f250216941598e6ca5034bd470f819f014619a498885ef25ea157c94085811d2a) (ReplayFast.packedGroup 6 0x3984725803300ce1a7c351878f0efe1c8c377930f057e157c58e4e0181421cb40018e7f1c9e0f3c01980670d3e1e3c391868b07fe002c25d84bd0182386c707813d024137f69638e689bef1cb46fb8e5d1bf70a8c73d4df78e5a4c725bfc72d0e6f2dfc734472d8e6e1cb497a805d056a000c7008dfb24b20e341c8839306160c9470192b50d1a0ab40018e731c7e386405c812f018a02946fb806f02da37f2701ce3d055a380a722c35b0cf230d2701ce031d5a11bc7514e3d9ce611bc7374e0388e611f47504e018e6e1cb497a86e7000637ec1c89265064a380c700868d1c8a38f428c8eae9c0737ec396800307220c9439b92f50dce380c3468e451c7a3abc23882ad1ce538f61fb861b0c4a141c26c8e3c9c8b37ec396800307220c9497a82ad1c3138f633484bd1a9e177c6aa4e0387ee186c334862508fe11cc46084d91ce6388473684bd04ca353a460c47f08e63aaa39bce3d0e5a4bd400187371182380c93c868d1c8a4be428e4e45855a39d2701c8c10e6e1cb4001838d24ca49641b98e3d25ea1b9c334926f1d3a39042f58e45261a148c45d48c18e6e1cb471e8e031181390e156868c918349944608e8e9c071cdc95183f70e5a000c1c88325071a49941b98e3d25ea1b9c30d86690c4a141c93784d91d3a39b42f5930d058a231413188028e6f38f439692811c7a1cdc39692f52626230600185188e6f1cb497a92671c7a1cb497a805d0dce000c46087371c8602d4052806f00ea380c74b845f112d23063968e3d0cd217bc2af85eb0be24bd402e86e70006230405a80a510a60e0c46848c188361b9c4608523261622ec7264e3d8e5a4bd46fd92651c7a3a24937868c9d1311f47444e3d9bf638f434682ad25471cb493292a29d5f3abc73a4e3d9bf61cb4932847f1d1e18946fd872d00060e44192861b07ee11fc26c925925ea1b9c3348e3d1cda0994917cd8f1aee14346a74e6d986a30ac2868c1e9cd712f40874e3d8c4a186c1fb84d91c7e386429184bd1a9137ee6fd8e3d05563a1a71ec72d25ea37ec73547378a461cda6fdc2390e59230672182ab1c7d1cde3348c2b1afa35dc13283831cd91cb63968003071a0e8c91786e70cd21cdc6fd88c11cc602e49838add014a39843468073118a169472b48c18e5a1b9c39b8dfb1c7a1a34001838d074648bc33488c11d123a348f680b91d16029403988c50b4a39aa71ec003071a0e8c700cadd1d1923066fd87370e5a000c1c683a3245e1b9c311861b07ee044434685850ac63a3446080b9014937ee39b872d00060e3492c86e70cd24aa46fd8e3d1cca148c6be8d7711764c342f58d790ba21a326fdc003071a0dcc33482b11d3a0b242f547378e6e1cb43468003071a0e8c1588e5a8e6f000c396838d074611cc746872d08fa000c1c683a31d121cb4001838d0746396c396847900060e341d182a9259e3a2c1e7930f00060e341d186e70e4a1e4439b844b08be39ac97e8e008e5b1cb46fd8e99264206a456ec66915b94c863968dfb1d32397437386230c3619a423784731d2a161474e85631b0a362c2e8860b1b0d37ee9908dfa9cab05b472a532183521cb423982af1cc54b3e3349320a52b1e4439b472d9bf61cb423f81a88e5b1cb46fd4e17816a072a396c72d1c2e3a5423e81a89c2f1cb40d4847d055e397a396c72d1bf704440d4472d8e5a39740d486e70cd211e474b83cf1bf64c849874dfb8e4a1e4439b844b08be0aa470192fd1cd91cb60d480a1013a000c33493230e5a12ec15582af1cca395c25e826f1c2e00940a081208e5b11e404e841b0cd20aac15792cf1cae0f3c97e826b07fe37ec138872d08be4a5498b532388f21b9c15582af259e399472b8e3d25fa148c6fd845f1a314c862af86010bcd4c660ab87a2a5f313341568e6ea5531474313861b071a0e441d184d106654a361518e5e8dcf4be400186e70a314a1619283909d3f19a422cc07508b139de91780a48dcf39dc97c847b08fe1b9c74a9287000639dc97c847b26321b9e73b92f908fe11c43738e99250e000c73b92f908e21b9c74c838d07463a32373ce7725f211fc74e82ad25f211fc73b86e71d3e4bd49358e6c9d3f4be423f86e71cee3a74393c2a725091b9e73b86e725ea4aa473646e79cee4be423f8e9d08ee11ec04e80030c46186c2c286e71d3e1c9c99092fd0562395a393c45f0e4d3a7e3348e711d3e3a5c135928d071a0b1462647278cd2306460e85db182d1b9e73b92f90006055c39386e726424bf4736838d074639aa990ce7725f211fc74e82b11bf51c9e73b92f908fe3a7423b82b11cc11b9e01783cf08be01f4357877f0e4e1b9a988c05d0149497e20e848c9cef0aac73b46e788361b9c1ff445580ea11dc22a4e7785664be492f8e7700e648e41b981a8a4bf19a423f925f26224c7615282af1cb14b3633492cca62311fc08852f9a5f213cc9888eaf855a3aba988d2f909e63abc98880751cea48e41588e64a6333a541c683a31d114c1e03a866908da02e498384589d3b1a3474e5317805e01fa97cc66925f24c4298ac47925494c4627984f51d4d4c3e1e7841b08014c3616683a3245d4c1e00e80a4a59f39c40399239259d4be603a847908a94b3e1578e60a56b19a42f58e411cfa180c75052a9a4ca39aa951d2f51cd54a0694082ab055a3a547208e9ca5034bd47368e6f1c82))) (q (q (ReplayFast.packedGroup 6 0x58a0b3c167057d097e02c91ce83ab0754128866f0cd60efc11f92df0c4e186c19b8e8b057e4b7c0aa824b02cf111c70e825f02cd09ae223816684bf0c3472d416782ce2dea11fc00304be09ac6ed823f1c5d09ae12f80030892097c121872706b61a8c135825f25ea000c36187fd0d7608cc6f346bb80063794337866d1bbe0a5c35d47fd800620348dc46c3800637946f7866b0cda37d436191bb0c1a1ff2393c25f25ea493a351c25f0476000c11c8de684d709ac46044499bd208fc743426b8cd619bc13583c104be4bd433484491cfe391c738839506b62ffc5fc86a3101a3aa42e885db17f6163c5fb468d822a036a224c25f04d619ac33783c104864bd400186691bc637943468ddc84d7097c001872704be000c224826b04be08ec97a80030cd237d46f185a506b6388a135c66904d611fc97d426b84be000c1358727847637a2135c25f000609ac224c23b1bdd09ae12f826b04761122135c25f25ea1c9c11d80031bc60d6c1354435809210d212fc25f11833a1c0018cb884bf097c98e416782ce0de45d547fd800619a46f18df106b6169496c473788f61612361c0031bc646e47228df28d7709cc53f413f827e164c03646a397e22ffc753850b17e51a361ad839517f22fc42238bec8b1b010c05392708893000c3378df5237237cc6ee8e451bc64bf40c78e551ba909ae00191b91be637c46ee85231855059e3348b7302ce2daa12fc00302c609540eac003055e37820d4c9cd06fa278a0b3c44716cd058e12a8de882231dbc35d40038222058c1358003262a49aa001c11102c609ac0018391064a0c2c1c6839325ea01d492c81d524aa059c3618169017a11e472181a883ab000c088873704d5058e088826b00060e441928317071a4bd4337866b089201c492a92bd02d2058c93583c51c0a071c93086a30d1a075496992ba83ab07541258e0f1cd237fc2c68e81006204b412f841b25d91a369618e1a82c71124038800302ce02f492a816902220e44185838d07260754125806124b2058c70a81a9055a099412f868d129a245439382c512962554752894e88930444001838d03aa092c33484491c560a84132825f1c5a496439388c10bd64c3416287fc918338dc7128e130c36189423f847d1c72136498d8e328e6f0e4418b81d51c5d1b9e96b88f507460cca135c1110006189c30d8669071a0e441c9830b0dce01c496f925502ce4a6c1998169004a02f41d1826f04d606a2373c11100060e340ea8e2905464b5471641118dce044439b86ef1cb9203623f92788e6f04443738dfa8ddf4bd437747238be6123a373c6e70e464bd4729472382224c72373d2b90222000c334809d0dce059c012826f0ddf4c7c39b46e783aa4b82361c66f192d11260ea8e3a8353386470f8e3e822308f40d481d5000619bc39381111c623a64038925502ce00640658b7f03aa203471880710006059c0658e11025a4b7423c847f08fa3a5c74d8e95079e2c72088c11108921c9c0ea861b0c4a11fc23e86e70d8638dc46092df1c42136425e8d550706307a373c47d013a0aac39146c388f2027436182ab0dcd1b0e37792f508fe028404e80031b0a4b7c0b38025017a032c6c3855f261e1ca4155876f1cea386470686c3097a3a4a6c3c6270c3608bc11c83309b0b1bbc97a81d5055638aa377c09d000619a43778167004a09bc15582af1cad1bbe0ea82af1c51112639381d5000619bc3778e311d3201c492a81670032032c5bf81d5101a38c4038800302ce032c708812d25ba092c23c847f08fa3a5c74d84491d29325e038925502ce00640658b7f992e0292377c2ab0e4e0754001866f0dde4bd47398e2b00e249540b380cb16fe4c4464bc0ab016a064a5bfc1d51c564b7c70c80710006059c0658e0d025a00c4125847908fe11f43738e750e4611262248b1d883612f457ac06515bb0ffc396d25b0d3d1c9e2398adc8d7b01c435e46ef8222027415786ee8e47075400186691c661af473746ef83aa000c3348e290d7a395a373c1d5000619a471a8e710d7b49fc0b346a388e6494473b45818b1e126215fc5810d79075639686a3250e0afc15082bf03aa4884739807324720a8c73146a3857e1cb464b8df6857f1cb415f86a3250d0afe3968e7b057e1a8e39681d524423a020eac72d03aa4a1c0ea86ef03aa06a215fc2b31d0907560ea8003057e0e443519279062e3a22351c72d0b1a1a8c15192cd1cbd1a8e23e928c8b1b39f423e92cc857f075439682bf192e075415f91c303aa0a9415fc72d1cf639f423e8e4126390756241872d0dce188c30d866b0cda19a41fb81d50c1a1634935925d0b0a0afc3518e590ac64a4c6c2458d83aa1634377d2f524cd16360ea81a8857f17cc35141d583aa106c37386690b9a0afc1b985eb0bde16342c58ce7234e339215fc1d524f237da0eac72d03aa4bd415f926b24cd0afe23c847f03aa4bd420d83f70e5a1b9c001861b0cd2189415f839106160c9426c86ef05421c8c6a78265183d1c8e74184bd1c351bbe1fb8e751ce238641e79269097a1b1c97f83fe857f1cb498f81d525ea2dfa0eac72d03aa0afa351c6691b2236342ed8d86857f06a4393925c83ab11fc39681d515ea39920eac72d03aa096c135d2c9055239620eac0031bee0e341c98479013a106c39686691bfa09bc135802503aa077c1388e010546) (ReplayFast.packedGroup 6 0x154497dd1ad0cb14be6296854ea5e317dc977c6970f114bb675291a0a5c3114c2de52dd88363a0c20152d9805e117c03e52d589ee112a87ac2a721e94b4e06281588edf1dbc35752cfa5ca01ea966d249021d4b2e06b9228a58f105424b52c38d1e1a8295dc05500554ae6057814f00d94ad629d864f0c5d4ac604c85eaa55306740688126a547133494ec47b082148e623a92389faf3f6c2668fd6a5270b6c1b68302a51b067c1c4428f851e4a060559270a4ff47dc38852278702489a93cc52b0a9549be2b492698e161d5a933c2c1078949960788302a4c30834180525d81f20d2c18152578d0a19da927c0cb02bd492e2e8867ca47b16fc33b523987b21032910c6830ced47be37c82eaa3bb18ac2ae51d58f06484a1b0c37906c1473e10d8306a38f0d2c18451c38ca213628ddc365042a0c228dcc2d306fa0c428d8c3650ced465e16d8304a2570d9418151258a6616d2757c68705920f12756c6870ced3aae07e84b89d5314dc29a802a9d4f196c752d20b07313a8e07f83069d430b541b14e9b83be09b23b5c7850ed53a6616083bc9d2f14b42d54e9580de02a40524e9387a210942054e8b815a3a26027923e9d0b4a643924e838e5a019a740d26d0d5539fe29c85b49cfb00d420c84010e5a019273dc19d01a2057a73bc601059d39d606b815e8e4f0e543934e73861a0432738c03b08d201fa70fc5c11c3d39be34f80669cdb013c9384e69832e0ea40e84e6583320742731c1a70a351bb62a086ec9cc30e8c1c64e5f8a8618ba72ec44300d939661ee83db0c5d395e1b683009cab05440e84e538182038a1d8c3b9076219da727c43f093938d60c18e349c5f10ac2084dfb9c5e44ac1298dfa9c9b1354091472b8e5608a2725c2db0601391e218806c9c8b109c2064e4380b6068c0524e41809649c21d7c3af0ced38fe017841d08d238f603292e500f938ee0d2811e9c73003491f4e37a4da495a717c2a91c5d38d609d81c89c670b049474e3186b60562717cdfb04a64422716c5ed0bd638ae29c85ba9c530f241ff4e258346016c9654e238242009c20546d7836e01f494c86d69c430ca4190862e9c3f14cc2dd472b8e56100a70dc07b01c2386635c86ae9c2b4ac40db4e1380fa384627f81b69c1f0b541ae4e0d88d201f2701c17101c537ee6fd8e0321fd3816237840a9c070aa48924e01821e477c0054dff88de125a6fec6090c0a19da6fdc2a1054643ca6fbc09707190a4614982910ced0e9e1d386769beb00a41fa4df381c6043c93686b49be30f441dd4def83320e326f6c4f902b537ae8eb82209bd34abc0334de788fa0f442064de582d2038a39dc0310e751e5e1e484008f27170c14b479183460a66064811e852b0a6433a82948f1f05a491f4787809a02a4148818701111dfe05492708ef70094069830304411de695780688edf4abc031476d8b860a6a3b3c71507310f561eb83d50c5d1d96026829324e11d8e05b8496866b0cd4090408b8096022a19ac651065d0cb6196862106691a7631c869c8ebb017c8ee413f80b604fa3adc00323711d563c387648e5f1e1c39746fd8f0e1bf239ac7870eb51ba63c986e88d231dfc34846b98efe1ae2345c78f0d151c5e3c787348e2b1c5c38a47098e2e1c2237cc7170df11cce3aa87328e9f1de43b6474b8ef21d9a398c7790e611d263bc875c8c331e5c30c470b8f2e1d8a349c70b0d251d1638587448e431c2c39046e18e9e1b8236dc76f0db51a3e3c8868e8e371e4438d46dd8f221b7230cc77b0c3114163a485048d271d2c282400b8d26002a348c69100151a3e347800a8d171a2c0054de380e647ba229c07508a50246037809088af01d422b45b78cd216da117c05d045d09be039826e84d301cc1344de180e646c2136c07304d916ee33485ba881b017c206411f80b6047a092c05b0249049e02d812680db0164036408980de0222047c06f011d048e02d81228243016c09045b98cd216e22dec6690b7916d633485b482c301c40b0415f80e2057a0b2c07102c9103e02f840e8823017c208440b80be102a0b3c44502cd377e0018dec9bbb0f648ea4ddb8092471a6ecc05d232d375e0018df29bab000c6f84d87800637ba6c2c0031bd532e60018de4992f000c6f14bff800637825bfc0031bbd2c760018ddc93c7000c6ec49cd8006375a4a6c0031bb523060018de88117060c045480d80621ff694e873b8d421ade3c886b701c51c9e97780628ddf065c02d813b24951bb629f802a8dcf04c40b592ef25391b2e3bc86ec8d87012c91f46bb86ce0a5a209c043014e48fa045c06f0152022a046c06f01190f0e0cd81ca8777017c209426b83361462128c3c30ce60eea0b3c1630c4e186c0b392df0dcd08fe385873a82cf095415f816702c60e8c1c681a724b208fc97892fd247a09c412880031bb637748dc8ddf1baa031401c816d00f6056c355824b8f1e1b2a11fc251000637841548de282cf058c982800304a237620b1c26b1d1609ac74381630dde08fc0aa86270c364b7c1358331049619ac0b1866f077a059a135c16304ae000c1358de88d47000c135c2a51bc9075605f812b0219058e0018163047208ec6f34163847e4b7c00186270c360cdc0ea816325be0554125826b0893095415f426b8766094413542bf8006379a135c2bf000637846f78dd9061a09aa0eac00303aa)) (q (ReplayFast.packedGroup 6 0x1eb412e88dc8c0f09e47d4425d8f46097430387b706d2027404d806f00e601c426e818f100214547df90a7225e0d6c13a915b075245023dbc60704ba1e8c26e87e3013a026c03888ad0a2a205a303c25d0f46181c3e687f700ea01cc6fd84f70136024c03884dd09d622c43f187d70f6d1f3626e88ac8c0f0da4342825d1faa19dc30387e70f99209624385f48fcf1a1428388250c0e47f404e802300e616442cf85ed081a4b8431484d90fcd181e3d1809b0c0e0e441de48258c921f9e45688b10a1622e23e6c6851faa19dc3e3c5970b9509763f3825d0f8e0da425d87a30d0a47f404e809b0722146c1df81c500e601c4853915b07020d6c3e6810920c91f9e3f388bb0a1a23423f3c5090a1e238212ec4bb013a026c28a87c70f4647f4049807109d6072c4128827021240dc12e87eb0a121f9a12ec07302ae200c45d81af04ba40f2413c7bb0a121efa412c071214e208c98c87ba9047042483a481782ae429a40ac5ff09391fde0108591045d1eb63d687f70fde1f7e3f384fb0fbd201e8d2867c8fef20f431c836900de01c40c880dd01fe487c41147ad8a021eb43fb84f90fcd1fde037807106d2064406e80ff09f222f440f47f18b7616f42df85ec8faf072c0d790868f531e0c37983588f470d5446e87a30f521f5c40184f9100d1f5e16087d68fdf140c27e88968faf0d9c037807305360a542e185c903e20d243eb865b0f061d643798be1104e4cbc41247d78c1e18e440a883f17c2152c3a486f68f530d543d488dc8f9f0d9c0378073058a21da3d8c06f00e206423d1c35511ba1e8c3d4c82d06a60d243d8881705a61ea43eb80df25d60bb23d4c81705a601bc038836923421e0c3798f5d05d91e8e1aa88dd23fa1e8c3d487c7907a1eb627c88388f530d241b4933107660e943d4806f00e61eb43e382410f9e09e47b9830d1f411f3e82f830d21dd1f1e0378073224609e47d547ad86920da499883b3074a1ea403987ad04823f323d6c7ad25ce1be45f084ff10351eb603a807304e2003c01082211c3e08cc1b49331074a235c44d47a984e201d4037800f00e6008413187ad06b63ec43d48f908f5b098c1388075001e01cc0108f8321261ea61108e1f10863b9441347a386920d4c13891fd00ea01bc00f800f00e6008403881030f460ecc1d287a90f8e098c3d687cf1f06424c11982211efe387c03c889e8f9f007c007810300de055c1ad87ef1ed609d480a47ad84c609c403a806f001e01cc01088150f5a210c06f8e1f1ebe088441f835b03f23e423e3c3a50766007c007810300de01cc3e388150f5a037c7b2807910691f1e00f800f020601bc03980710f8e055c7d387ef1eca09e43e747ef8f76037c40f47cf9556403c7fe830d046640023e3cf81206a426484d830d04f2425411990908f5301bc03980710fa61f3c16c87a90f8e0d8c7c090990e0a09e48fb8be08f8f09c403a800f00e600841318f830fe2424c70f82208f5301d403987f70fce0e043d48e1f0fe2098c27a91328f531f3c138806f001e01cc01082210fde07e47c890de8f47007c1a9800f0692040c1aa88dd23fa01d403987a90fa61f3c3d187c71096098c3f88e1f0fde07e4772d2eb17c1212e3e7884b117b4bac1ac484b8f46027404d809300ea003c03987e7109640f4084812d0fc63bf426d806c909704ac09890631dca13dc036906509b614523e3c07500e601c43e38e1f0fe2098c81a8fdf0256420a3e3c7cf04e2003c010807104421fbc0fc8fdd210204ac81947a9803e0d4c0078349020609c48fe807500de01cc01080711096098c45e8f5f1fc23dbc7bd812b0f8e1ea470f82210f8207e47be48bd86a60d240ab881f02ae007c00781031096098c138807500de01cc0108fd10f76387c06f8221117a07e47f5816d1ec13f8613a827702e6421412290809ebf01bc0388f5f04ea09dc7f082451fb93e1e1c091a69eff3dbc7bf830d1f0d3e9e03780731f4e05c48064fb184ee09cc7d84f9d8f061bcc5f04f8380de01c413b82731f053e467ce827521c1212e039884b1f2205b40b88fee9f23212c03780731eca05ac7c84fd5813601d41c881629fa34cdc3f848d780ea01cc41e88bb21e6235a7e6d0df20920c3486c4fcb84c616a27aec0dd03212aae5558f5d074a3f527aecfcb1eba05b47e64aab9fa20d6c7e546458c8a2aaa879c263088e44cc831830d21e5237646e84f91199424e037807300e23df4848827521254cee16082948ad715ac3174fe386d63f8a99cc6970be921de2e3829a8e0f098c1b185a90e9e1c1a425c06f00e601c47c0908302e63f7a417c87710960de4417487786ea0e0443b533782ae2312997c52d0a953f8e106829c9f2b3e547f151fd8136007c09384df023d3fce31c93369f2b4cbc7f981711f2942268fe879a9fc73f8c8445333a6660c4299bc311266b196c999c69b0f19482631c82d906ea4822998c06f00e2063a7c6c17302d63e32933c36724cd3f8e7f181731f0d4cbe0b5816d1ed54cb62858852a65707ac0f6862e8d17075c3454e4587a23912994c1d703f94c9e025932581560a0c9385323833e057a990c63b0cf94c7e05a819901494c7605a931b8336029298ac47d082109fe13f931383be09a2988c19907114c36861913d22aa06641d48388a33b1e148ce5307808e01b23cac7950f014c1629691aea5fb) (q (ReplayFast.packedGroup 6 0x406c24184150142025424e858f11aa3f6446d86350cae1e243c0873123f6107c1f284b9094212a490c88aea03744f420a8feb0836406c81151878f920ac415791a70f9544f602c8ed100b2017476682a304a63b3a899c6570c321e02891c019001a1a1c33b91b106d2040a879c4b71e5d438632e87c8a11b017402c84b71e313b9620a80a1012a3b9424b908ca1bf1974210909b8e661e2a846c0590f1e3cd4842d03504a63ca281ac05900ba0a8c78e4ee58f1e105402e8ee5206a12dc84284191fd64464129908ca12b12dc7f5909180ba433c88c8e5507664236151914aa10b028404f805f1fd614648c347f38a021fca83cc6f305e140d6772878f082a3fac80d4e55813e025472a501b80ba3f5e80482531f8b0a8c80d4f9982a23ff2772c78f082a028404a8ee5092e408a7c5c4150ff2017c25b8fe11d6d3d6e25b8f0ba0de04bc8604ee5896e017c20a878f1fd63ade8b488a18832458a3d9c4151fd51e3e02f80590aca1e3c798908121221e3c02f856500b23cc402d907100ba441c04f80dd025a00c405f88a10d3e1a8493692411ce6455475b87b302a6379477247b38aca016402f878f1e62016c838812d0f653ade02f805d220e38e6151913c9143016402f8f310062016c838812d00c51e3e2b2805f00b61e3c7ad907e8f1f22842b28f0b0142027c02f878f0a2a40b2472c0951c711e3e242856511ca3adc0a88129012a017c0068031017e3d6c8698e191f8a1e3c4064e1982e638627adc8a121293d2e7a5908d02e23e627a5c17302d63e2a785c14d1d6d3bf62ca83f49d6f228420a8fd909dd2286472841d0aca1214245841500be016c75b81291dfa228425b9079025e4332450c7f9013e025402f805d003a00347fe81d1076e0e9445083f5222e0abc8bb48a18cee17144504efd9d6e04a4472841d0aca10543fc809f012a017c02d8efd1df23ff40e883b71e9604b483c84b31e153d2e2b288e51d6e016c77e8ef9013e04a404a81d1076e3ff420a87f900be3b4c81684c71e1742142ab86769dfb04c40978fd69df3017c02d90431de704b47fb4eb789be1eca730c6330cf523962b288e49baf12ec28d48e580b2017c02e8f1b013e0abc1518f3d1cc23c9a407c25305463c922b2c48b0aca12144504565883615942fe80a1013e017402c85191e3e0ac47ad4565882e106c050809f00b2159428c8f4a90130f3c22547fb813e1fea2b2c7f90ac91fee1ce838e8ff3028404f80590a32375a2b2c41521be40d420b841b090a120c7ec8059003619dc75b836f06da09a4129824d0b1e165430685650ff219743c1875910121fec79082771d7a14940c38efe9013202c75a88088ff709e41398ebb030e149477e47f9901e20a40fc88e48acb0164787805900ba3c2c2e687f90f061e6432e88ed0aca19ec47d47f980b2006c1b782691e1a0db43798ef30ff22f843fd4ef384ea3ae40c385251df13b2637982ea9d6f14043ee4eb58a5615223d4c7a90cb93ac675a8ecb1d6205b47644eb59d6a3adc0b88ef29d6b05cc0b58eb4a06b106c02e80591e2a40d484d50df803a003486cc55707e9426e242848b1141426604f8095025207447ee50958142027c28d4e1980fa3864071503585620a8c79c86011e45409e8408f30908b211441d47b3890a1eca76ac0591e5d3b4e02f8ed3083610748134ed380be016476a84171da53f7602d805920693f663338fd90142027c26e84e70a363f74849c88309f221fa7eecfdd00b2106c79b5091896e4082842c01d001a420e1fa84b8908b122c4225081883610748af50659d0a01f2831c41b22d540f62e486769cfb0f2473e47e78fce49e2806c71b07d13f66050809f1fb2403281ad033206a3b4402d8059206f04ac774503580b640cc02c8f00a06740cc09781311fa540ce7f8812d20814056777812b1dad403e0969072a01b199c2738feb22e1400609790c69ffb027c04a8fef83a20da40e54feb8142025424b4fe1813e02540e881cb06d20284778cdfd09393b6602d80591de23c240958ed89fbf3cdc83a812d20493f7602f916a9fb3137428d4fd586fa483c7e8c3971f9b1c543cf4fb1825e04c47ec4faba5a2018a7d3c05f00b601648388f31025e430a7d0c5c9043647741804f9180ba016c16d83329f07028404a88149eff1a94394841b07fe00140324f7da40e0e627bdc19d09aa050c0904f6f891a37a66f487409ed7010c053806c9ecb47642064f6188fa10327afc0990bdd3d761e984529dcb02d41d481ce9d4b03040b8815a822703140894e4187c218ba09dc13b024138ae0d98aab9d4a19722d7c4790b5e0f8422c47c582aa0d7a3d2c05d00b61ee43d787ab0f8a1ecc87987a491c3016c090801f014923763c187590a91235e00d826d00ba203c42388f1114a232c879885e91a312a445ec6510c5d22e6296854891630cf494948ad87ce1522308c6110e92152c30786150cb2486c17746118dee1e2417786110cb121de33a818f1c820632425c2df01de0c1a421c5cf0a5e169a41fc37d073120e60278090906b01d40398e2a905b0ef4413c2b50bed205e8b28f39083245b2400cf15220a106488347358e6a1dd23fbc52d0a961f9e8f787608fc701bc039933a8f9b1f3412e47d780de01cc2e4821b05391f36037807305821ede10682948f5b0834184425d84ba215c27c885284bb) (ReplayFast.packedGroup 6 0x2540068de5247d3b3e00186d704a6017c02d8ecf025a41a402d805f00ba0a8c82c4ed384f201ea767c6d700061ff4129805f0062016c031869f24da3b4c1519069017e39cc76791449da7017c129803100ba016c82c90fd017e017c02e80630d3e49b476982a522213b4e02d805f00ba4164767cecf06160432767c09f074a0e223dcc7a109fa1ee2474c2bd073523960c38676901b025400692708ffb000c02f87fd0dae027c00c880d02d23b4c00186d70ffa3b3c406c05f00b6410c05f80dd1df220323fec7b311ca1b5c00181310062017c02d88e920fa02fc3fe48e98dae000c09880310f1e23a239dc0bf02621cea472c169000605cc02f809500ba0034472923f1f49239600181691e0605cc02f88e51f72094c02f801905460abc99191449e0705a402f8095001a48fc7a547478e8e12fa775c78f0fd13b6e94c807a9daf027c00c818102bd3b4e0af8f4a9d9f05a4472478f8a461e3a70cc17300f9380e01b8e0291af038c420c6b90d9d1b5e02c805f00ba3c6c46b8f308b0305cc36b4377806e386217ec6290971000e20a80a1012a125c001414d89de006e25484b88007000c00d805f00b205347988f2f082e3cd20a6c01b00060ddc2c08507082a017c02e805b00b2053433384ef096a136430d864d0ca20bf44208f5305623c6a420c01b00060ddc0a68667082a1604283805f00b613bc25a84d90c36193432882fd10823b3c02e80591da6105c2918f191e9a158c46a4ed380ba016478e82b11eb10bf605085ef0bda16fc2fe912305fa19da767c05f00b23b367818f07082e3c12420c00300b2006c1bb814d013e02540e883b300ba210476382a3211a3b2e20b8f1c9d8f3c9420b8f289083017c02e805910823c6a75bc2a304a63bfa4e6d3231ded235e129884185463c9a3d2c05b00b23bac20b8eee86ef01647698ed680071604283841500be017400183771082107446b9107200e446c0a687a491af028446b8095258d235e420841d06ee017c8b4825311ad23a670a806291af0a8c8a7486f84f201fa420c01b06ee017c8af805d25d5202e39887c90ff71e2432e47a58142025424e866709de017c02d8667096a13647958dfd0ca20bf617e835686ef106c20c801b082a028404a805f0f4a0ddc0a684971d6d1e96050809500ba40a480284990c160a8c80b43778836106400d841500ba016c7f5916320f644643339091025e461a00dc415096e21041bb85810142025402d80590036137c0a884970f4a3b1c7658f831dad1e9602e841b1fad006e1bb8667082a13bc0068415003a0fd42ab83770cce016425b89cd096621042c085070142025402f805b09b2125c326865100360d5c1d785950bda1e9476b8ecf1db621bc2f988ea8f4b017420d8fc52011006e2c0850700be016c20a801d001a12cc26c86510c9a18c431080a1012a12dc24b83f50aae154c2ad83770cce210400d83071ffa1fec1b2836b04d216542f684530b6e1e9446b86570f061c0c405886f08363ec47fc486f80ba016476685631db50ebe1da83ae90830ddc25b884090b305ec91f484180ba017c80382a304a64062405c80b10de2164474884121b3098c8cc50cf8baa159a84dc5d506fa4c8284ad09b083d0dde84a84150142025402e84b706ee400a866c2a320250dde15183772025425602f8059096e40d676890210836408a80dc62d0c4213627c5c0a1003a3a7c92881629f07148c25e88ae9eb7096c8cc47958f2a484a7aad0d90ced361e02c8d8719713d3e31c8f45a53e4802795c6052245361e050805d00b2007474f816782ce361a762cf5508c63b12772c5b304dd203e862841b21851fe6866841b219d160680d8ee500b63f643fc88db1e8a160446a83fb0c6a22bc32b87830eb2203c20d84191e56137c3de8f8b1eb53cae20a805b096e05343de8f2b20f604bc8484f2b8142025400c800d093a37f42ca82fd11a62084081852b1e9e1532407cee51fb2236c2c088d50c6a195c3c186f31e8a1fe480d84150142025402e8059101e40d420b8f2b1e3a12746fe82fd10420d6442a4f2b882e10542b18f830142025402c8f59093a182c1518f2a9f07105402c8f83210940d67ec88db11aa18d432b8781234a42342b1867b11bd203e772858111aa3d1480d841500ba016478a85631e723e0c79a841721e5160680d84b71dca406c7a29095082a028404a8059101e3cbc20b85811e69203e772901b1e8a425402c9035101e423281acfd920363b947a290950b1e236c46c865d0f121a5c0508095082a127420b90350bf1425625b841908361054050809500be016c2c7849d1d6e41ec0a687bd025e42527a2cf45203644f477284150142025402f805d23de05348408eb7220e12743058e38a3df481c46985951fb2236c20a80a1012a127446c865d0f121a5c96891ef11b1481e3de92191fb2236c20a80a1012a017c02e9207093a236432e87890d2e4b4420e92eba22e094c973c2a322914b4602f805d22360a8c2fc521980be42047c58fa6a40f3f6446d858f11aa18d429586570f061d6445688989e9f07e4402c36f10093d1689e8ee500be01647a28f4f11a60f9c44c4f4f80be016420a80a1012a165424e88d91e9e47be2438898a27b12dc80d502b8f061bcc900501b9dca105402f801d001a406c89e902b1da6477644c83f5090e165446c513d9dca))))) (q (q (q (ReplayFast.packedGroup 6 0x14346a5505b835a403a827c36724ad40a61ba92eca033000c449501780062242433c00310cd403e1be92eca013028c08f50078146375a802c1551d413ff601292289fd74bcc32d4fe18c7e0df433e41bd837a02927ebc0b7031d3f16297863522653e969018e0e9f430de490991ff1c1d375e6eb826e9dff3bfc3cd4f9f8baa469a7ccc0b709393e2e97b865c9f071dcc2fa4eeb85823baa7bdc63b0baa19ea7bcd13f217a148c8a04cf98ba2176c67c4d9f8ba2176c6cf4f59a0f21e0a7aac4b10c5d3d4e2878d589e9b176c8d34f31a4161962795c3fb0acd3c9e2e8873a9e3f0b0414f4cfd8f6633f278bc5d1234d3c4e3a7879d0cf93c0e10e855c9dff1e149094ef98baa4c8277ac19501491ade16286b69de308442ae481980062062777c2c104a13bae108829e9dcf06bc4af4ee183ca09ba76fc5d11f0d381e1c092311c0e19f25afcb5f0bb62d8a76ec61705d93b5e6c391229dab18fc913477b81921dea769c63b219d1e9603787a49cd302d47344e038182380a437c03910dd3b3e0199328827f02bc09f4ecb86da499270cc0371c3104ee0cb813a9d8f068c9424eb781a23dea759c36524b939ce1be920e9c6b0d248dd4d8780b2361c02e82a317fd382e2e091248faf0dac3eb48b181e222c26f2c04d0441375e01484589a7311ec2668e92963b18b419949cda48e019246ec3a51cc91c9e09880310e4d226623c85b30bd1211623f880d834e1462405c6410c6e18f46e54805a4f2152c2968d388ffb1ecc67d85cf1a011ece2ea85d119ed0fe601783f88f4b016405391cc8f1f14f4015473b8c661ff2362c3d11c091ade343860c893f0f2c22d844a887715cc7b0425f8166097a1fcd2cf00c5089606c922883ab04bc71b8e0a83a7065c0548e34821b0dac7d0408d8a5649e42ea926e8033012421d806c801b18d429588dd0cb1000e02d80590032278c0e9810d082a0074006849f0006023476f8feb044a3d540ea408d80b601644f184150142025400e800d0836125c0ea83f92089000e00c81d3021a000c35b84150262106c018805b0142025402e801d001a125c0ea905b07ea15142ad8253209e41ac0eb86c50d424a6436e856503fe02347bc46b780b2006402d849f021a1adc0ea8eef0f1e105400e800d23b91ade02c805b13c6105405080951de1127e0e98f9900b6016400c810d082a028404a849f1dbe1adc24b8eee8d6f016400c805b03a6000c3c7824d1dc2094c77386b71d663b5c4068edd06de05ac3f446b78f1e000c0b98279100a3baa24fc05b08361ecc24f456582e63b4a24fc25320d6016c02e82a320b5075602d87a50832106c83d40198006074c00c81d50cce105427780dd0035075600c81d300060f9435b866703aa04ac3e490df03a6199c00c800303aa04ac05f8415006213bc25d92cc83ab074c333801900061adc2b2873b07ca0754405842083ab000c0188003021a074c00c86b70aca1cec33381d5093e43822b2c41503a6211400c801d001a15920eac0bf0f7a149c0ea8e6a8e770164096873a908b01647c58b1c8ffb489433d46b78032000c35b812b0f1e1ef22c0c0370b011ade086841b082a00640e980590d6e1cee1298eff00b201741518efa8d6f00740068f8b0acb3ff41fccf55044b0edc72a4019821a000c0e982250aca054402e805907f23bec3c7801904a63c4a00cc05900ba054477d8129017e006435b810f24e60a9436c8f17036e05a40b593231de91ade02c805d0142027c25d84bd0a363c7a0bac175036d0fe626f81d3044a054402c8eb7021a074c11283f90aca105400e800d0f1e22bc1fd88d50d6e121c1fa858711b11ade0e982250aca1e3c44c4565882a3fac02c908487f31ecc086822507f201642b282a31d8d159612981d287f3017402c8ecb1e3108963d9810d000600c40e98151025208941fc8063006202fc77c43f9849a02fc1fc841b0142027c7cf86c50d3e49b473586c11bae3f221fcc03100c605cc39d4225883600c405f805d2172093485781d7044a1b141fc92c2844b1b1434f926d021d075628086b683a7000c0e98059021a105402d81d51dd2106c7f5900e83ab000c0e9812d03aa016400180dd03a63f7409482bf021a105476a84171fc23cd20eac1d30006037484c805903a6000c09684151fd63cd400e800d07ea155c0e98129000603747ee8ffd00b20afc756805d00b2074c001812d1e2a03747ee8129057e016c7fe8677075a0cb4796830d1089074e02c87fd082a000c02d8ee9017e1ecc79a810d082e3cbc2b28f23044a1afc92081d5057e007400683f50aae156c1d88f11007a038c0b481d28acb016402e82a31e2908963fe8059021a1ecc79a800300b63ba405f805d1e2a39cc73585651fb2236c3ca88de83ab1ff402c87b31e6a0434001805b1dd202fc780878f139a49cc0ea810f07f2016402d8ee9017e017478a82a3044a3c8c348803d04923c424e6c05900ba3c5400c86d9036e0abc0b4816b139a3cb23fec0030062018c35087b30006043420d805b20e602fc9208031013e00646f28fbd01c6380c0b4815f21491b5e1108258821b000c02d805f1d9e41c436b812d0062494c76786d70006016c02f9071025a02fc3fe8f0306e606ac936810d06164c3402f805d0546441a792c0bf0d6f1adc35f4f0380be017488382af22a93be635092411bcb) (ReplayFast.packedGroup 6 0xb8c01550fd88e2125a828d0fd097a414237fc6ff02c5512e07f9442a85b50b49bc5449a21a0a8c8a0544797fa0e045c554458a1a354aa21c84b060e0b740154c5598aa176c6274da181fe0c22467c8df119e142445b44b18ca212c4171862e8d031a049908d890a16368208cc651023151060788308a87f18b41974b6986f20df45b4543d890e463aa1dc37906b950e61ba8956930326044c4850f130526464c889878a12261a5bbc37d06f22ddaa1bc11d238550d668284851a8950ce37e879aa85f192ca1740cf819a033c31754318132028c0e8542f85c60cba0dec1c3037950b60cd818c9f4b2f841bc8fa4a8573e74909542986f23be2a13c05b013e0e341965425810a063aa11c6351ad15086245936b1985507e1b9924aa83b1744a0dc37d234d50665c3896302123212a0bcccb09f63382591cb2509f62c8aa0ac52d1159504e6a284fb1b215046319863917cd3b260fc8ec8a81f13ec59d4b4f89f62d3aa06c0ad1cd9502e2e78ada931f263c27d897ca813025c1c7540784560ccaa02c45b1edd500e1e8840ea80314b42d344c18a1e13029ffd3970cad4ff60fc8f8b9f1618543fd53fb86fa0e5a260c4a309814fe61f2800c9e57173c79553f7a57e12427c1c7591f054fd61a683bea7e73f3433e53f1a52a1cfa804c4f92795115622a9008a7df1a1c16683c4a7db13fc5cf53eba4e2063a9f4c64d0c5e1e3e29d878e8ff71fec2a552198d0e486277fceff196d4bee97d84b8a7cf0af48cd852507354f96101821300554f8e8d793e183e247aa9efc4af0a764b429eec4af25694f6e95f848ca7b31c5c35547fb8e921fea899c63922654f5e8fd8780900f201c3b84fd186fa17447e853d589f6342a9e9c50f1a154e7e5dd837d1af9367e6cf939f1b594ef60fc93bca7a305540c653cf8e661d7a9e6c0ff06054f2e27f8aa6a793142c2868d509303142c28689809e273c4c9e3c52d0b511fde0fc87f6a78b0af48cd93c3a76e0e5a9e0d20d24fe0bb2663c4ff198d4efe1ea83f4a77b0b4c3f353bb9cb20eea9dcc5cb0ced4ede34b8712a76b12bc8db53b3836624729d8c47f0a294ebe06a8122a75b0d3c7654d2f89f634ba9d5c34b1d954ea6257862ea74f17449b253a58efe4e8e0278190a74317447f04cd78c76335a372c2bd0bed05460a886e4a73f173c6d1539d8ce20f12977d36325de488a3bfc18d0efe06429cdc2d30c720c3a9ccc4770a354e5e31986390c6a2f729cac12106594e4e29b82050ab94e460019092a6db11dc9b646f581e61bd47368190a71f14bc2e785a8a71b18e431b8aec992b325425c518b888e462a9c3d38716a614245a353878a1a142c59f5341a70e4d029c5c19903194e269388192a70f13fc27c8b30a663024c04d81d126614e1604c8514a70714dc0f7538189fe31e29bfc65b26fb18e431b8b7ca01347b4948900909b14dee245919aa6f306340c880a903a14dde27f84f9173d4dd615e8396a6e713ec6bc53718c6e18e45d7536f87c600aa921c0e3248606da9b6c3d308b1481690282eca6d712242428ce2a6d313fc684521589fe34828c5c4852315185e250861724294d9e2e29220a6731e2424393388a6314dc2988f649cc3143c7305365a5e2484a9b1c5d50be94d8623e840aa6bf09cc2fb535d8a1a1cea90ad21509714626243918895532afc27d8aa8a6b72eec27d8ba0a6b3122c8f9c63b0baa14348f9535783f218cc764535582120d5483a535387a6115a846c6330c722f8a178d08d05e13b2690991af0f0618547645351823e13629a6d34d269f13fc27c8d1ea69b35dc27d8d2aa4cb499451c5349a6924d2e2809264a69334ac2818a38a0d7142c8354d1b89fe13e468d534786fa32da9a2c501153d4d0e9a184fb09f234ba9a1cd7b09fe348a64ac0f309dd2f0e5e18c9506fa364a6aec50f0a1635729a0cb3309f62d225aacb4b09f22d5299fd33709f24cf627f8d24a67713fc5d553379a6213ec6be5329a65231bc27d8c8aa65313e427f8c6c9a4f349c27d8d72a647143c6ab531987ca12e2986c7550acd4bee1f2926ea5ef0f9c93752eb80a60fd2968c64d0c5d4b3e1f292cd81ba12e2963d2c71443288427f8a3ca58f140c2808d2ea53f0df48d0900f0f0214848d2920e94374a7c27f8501143527e64fc8c6f0a0627f24fcc4ff0a0227e294fcd270a0628d2511ca231a62140c51f4a2389fe14045114d379b3a13fc69b4b35966a2ccc28189c8966b13fc28089c693972cd428189caa50b015491bc051097146ee2ed91bb246e4c8235bc5c70d6d49be97d88b8a4cb13e451850e1a1c2115a92ec5db0c7619ea899c2d32265494e286867aa48f0fec923865aa4a31c2c3c052478f121d2c2b352278a5618d48d7522585a6190c30c521b8a5e176c795521985920ef27e8cfd11fc1481e3278332a40707e486fd0df2341297e52f8a60a3df120c2e6860ca3bb013404851cd83f2390616982ea87bf0f7c72051bb8a5e176c2d351ad800620c28c3c04d247d457e1618296a27b0ad414b5125a35a484a891c3e10a85444623684790c1943861f090e08ecf1d9c3cf50f384220a5a870c3d31de1437e16992f6a19f191c2c250bd836206b44c950af8c9a161278fc3671e3d424632e87830de60d6417682d316e53d667ac865aa11b486c32e4ee79dce27fa842c0a3071d41ee0d8890ca0d7)) (q (ReplayFast.packedGroup 6 0x19543f283451032138c41547c585b21f12271c813026e027c04a850d06fa0e3c40e84e303a21e9c1ab81b3217d0d1632888d31039041e08381370fca028404f88ab097620c428d886b0c62196c3c6871500ba0d141cb82b528920c6c1519112868b017402d8373068a0cb2418c003020e22dc2748830916f22dc318865b0f02469400181071ce613a444948b7820e1f9427488669157041c3f28e551156138c43348ab9156041c72a86310cb61e048d28003116e138c41848b79ce6138c44948ab8fca19441fe88690f2a21461bc885090ff41d48008f36820f21fc083486b89f221aa43fc79510430acc39d41078caa1f9408383fd06ae208484c87ca90430374318865b0f061bcc410882a87fb194445b41078fca025404f81d1026e028402f805d00b6016425d887f0c9e23bc43a851b10561f2c0d98003208e42ec8698f09020e0ff4096868b05e121fe25d87e5012a027c0e88655026e02841ab88750a361f2c0d990c690c745742b191548fcb04dc3f288da90430d6443147e5915604dc41087e509f2000c2c9887e8fcb140439d8d8709f222fc3f285d50bb60da446388c31dc71a1c91e4edd8b661162737c1c501e6054a3eec50109fe1f7272ac00309d221f246fc2d506bd22ae09b87bd1155225627f889491b713fc45447d18a021f4246cc5cd0e7523567ec88d38a1a20aa467c1371157233c286850b115522be001885491231f2c28687b490431ef409b80031042220e7ec886d89ce215643e850d112520863de8821067e000c44885930ca520ee1c0885e9043000c44887bd116a04dc050809f00b6167447b851b11f61fa483a84e90f920424423864f11da17b42ea91748fd323ec28688b48f7b000c26d9092826f000c441813709b622ba09bc1370fd22352309d1070a9b12f488644c380ba016c113c62b0c3a0cca09bc137107652cc46d86370006196444187830b321d64469927903e2130c11388208987027c02e805b06760b6c19691eb0719089ea5988db0cb21e0c3ac852b0a920f943c0885503b71bcc16a86170c3104de09b81090f7a000c2748882826f000c44184e90c2604dc16c8854826f1fa446a84c307fa076c2b08613044e52cc3de88db0c6e195c3c586990f061d6400188830efa128425381370006220c34592c3006a15342cc88d28d1700cc3458e6e826f04dc06e82d68fd3000c2c988828c27000c44187e90b262352261d4b311b618dc32b878123f61e243a580031106017c02d90710986094c21e859d0c2641a483e88d90be6159a3f4c83b0f7a52cc46d86370cae1e048fd87830de6076c04f809500be016c02c88df0fd20cec19f882103a221b47769043098604c476e486d907652cc46d81db11be1fa419f886d0ac6469c1bc88548fd3017c02e805b20e20cb42b1947687671e0c1f294a483b7017402d905303b652cc46d8637068a0d3c41d93351041076e02d805d0976028404f905303b6145482e42d7886e12e20edc05b00be017425d94b311b61ef4277841500b23b8c31b81db026240ec72a83a507664154152905083b7017402d87bd00be416402c8ee3013e02547e784b720ae0f2401a81db10420d2407f886d03a21fa40d6903a83b7016c02c805d1dc652cc46d8f59243a076c16b92c3a586019a99ac2d3266a0c4aa59c00309ce220aa58c2d906ea0c3aa57d3c703e2096c14b54ad856a0ef217ec5c905fa1572a55d32b04dd3bae1b38eea811b18ec0464565806e1592a54c12b28d951f62df947ca8830db4a2047a5834e1e9209dc0c902752bd620e86c1806a0192000c12f1efe106c8ef86c10012000457a54a7808a01b2a52c7590aa149861b59260a7df0dac33b42cd859a4fbc33a860ca9470b7c18154a183e21542a4fc2d501be4872a4ec50b241d526e05185eaa93316dc6f08584a92f046c1995495866208cc19b5455a89a515234ac2d506f21a52a49c61f0c42036aa48c37915f9523ea33947e847308e419b548d8c561874198548b8d9a1a8249bc379126d52260d3838ca8970fcca2554878f6203cc9985485832a48a2a22c2e3245135766ae94451af551a6a348cbea8cb06640c55423a522058a9d4c4af07c50fe61fc8f2ca24319449d4480b9016508a81bc26f053940ce10f946481d70db40c9818f01d64482768d0331e0240dc768548384e60e5aa40c3ed095612e2a3fd47f185613ec609547f89f213fc608547d8bc616daa3dc2731c1d3d563268f54a24301c401550dd833237dc0e84607a242181c86e4ffd9ffa09a2a37c07528dd298e1be837914c511c6238851aa8f30dd457c547786e6469aa3ac19d024151ce89c8fb504f2438a706c03b1c1951c60ce80d1023d51be1e9802aa8db02fc0874e9f9d3e058aa35c333065e068c09053b5917a51549da46958d2a0baa9c2c097270951961b6946482bb05740c6819701b5515ea2b8ae2a37318fc8dc546998ba0dd45f4546786f20e6245ec2db11790cd619a832c9e533ca48a58419229d203e4078f00a223444494853338c664ccc9094fa584c63e92a32d1b7289e5192a23c64f289a18ba5bbcb77288d51960758302a8c70de45b2546186ea315aa2fc03100c951761e8944ea8b70ccca2cc0d50c5d515e6e8826318b951563288f54a8a709a42dd545181d600aaa27c2dd05be00aaa25c36d07da512aa26c2e12899509e02e9426a89b) (q (ReplayFast.packedGroup 6 0x1cd42a4438393fa0e0c441845d147a166c51d8a190ce219d451b8559056a17542e28a390b8228d429585f70ee61d642a483e70df117163388675146e156416085f10b461f1a2acc355077a0dcc77c879d0fd6165c51a445d910628dc1c185c5147615642e08a391432484c3c187890ed21a5c421845d26c515664418a3713fa0e0c2ac85c51476175443a833f234e0e144ec4875946a171451d865510e917162e385c50b7e26e451a8a390bb622548ea48838b1e27f41c18559110521ce439924a912b1da49e3826313d5220e51d8591147a18cc44183491392162451a92131d921e0c3c489b90ed21a5c2e18a39143222462e8926f2802116c2fa48839476164443a8589146921d651e86330cea19c49098781234a21d44dc82c10b860ef4a0f8a3890eb28f490987830e0618cc76489c9108e27ac4ec838124621e542798a2c8ab327f40f88559146a21d451b8591147a18cc97e8a1907ce164c50748758cea19c44418a3b10ea166c51e48838a5618ec2ea927910d21d641b991af0ee628f42fb8355295921d6892927890e70dcca5641c1838221b61c3825090cf0dcc111832e90ab425432b484786ca211a3f5c5d50a561d243a586970a923b4c2fa84170df3167c507438393fa1be43c187890f021d6434b91a5070616441aa8685146e165c51a87eb0b3628ec2ea8ef924f217dc1b982b5077a0d9c43a47eb8df21e0c2cb8a350b2228dc3ac81f124f10e0e1c189ea8ee3121c50c43838ee228d451e8383234e165451d85d50b1228da3b8c9fd0df21e2434b877114761fac4dc885510bf0ae42fb4855947a18cc3b88a3b13723b244e4885506921be43c187030b9a17442ea8a39146e14e42db89eb04b637841ae83730702276416d864f065d215630a82d127c51fae4fe8771147628f431986f90f021bec8d287890f061c0c37987eb026e0d9c16088551e3e0a5c12d874f1472099c4f58383234e3be470785cd146e272429c8e7f06924984725830905a2188416f89d900960c3c015822307b216123a7c5d10e9d21560f8820d10e51dc637c87830eb216742c78a0f146e14ac4568a188df3215451d9213147a16441aa85970b3e28dc51a8a0f0a56175437c82b504aa17dc3b987750eb21d542a48ed307ca0fdc20c8417102e3cd43b0c4730bd91be642a8a3b242628f42c88a370baa165c51a852b0d0a0d5442f89b910ce1dc42fb887510da152c1b2876113d6272437c8be090eb26e40fc827904e627241b291eb06120f1416e8e0904d23ea23b8c7730ee21d648d292791df207e41b989c906ca0ef2433c867147621562cd885490cf219c51b81f10baa484c51e83550d0a165c51a927910d21d843ac83730df21dcc2fb82b5077a0d94439c9eb17c22722433c59110a9217e1b382c110be28d443381f110aa21b62c883550d0a28dc1de837310d2166c51d48699df24a5c93c486790be28d41608367053e484c51e859106aa1a1451b83bd078a18ec2958373015206640e584e5144e166c2cf8a3b141e3be42ea83fb261a1e6a42fc59710ab484c51e48518682071412848498672485a423c3391c951d3e29687490e9e52bc2a5483ba55a0d7a419c05528dd20c60ca8071016e49d2415c3b1039120a60ca815e904700c4060816b02b6522c0324821879e0ffa40cc0c102b5204e91d826903da16d23f4c3ad074219da3f2c43f016643f233dc5330b6d198e02d80591cdd138e31b921e87fb0da47714107820e0ff409b88db23461e048d2850d104232da1fec895026d041e08388131169041e09b810711aa20a2083c1370006220c1fe8107026e198c47d41078cf60ff4050809f0a36041c09b805b10261fa4423881909c61f9419f90748fcb0164096833f1e6d138e40e88fb0c7a017c02e805b205a402c27183a50fca0cda40ec05b1db220747fd812f1fb520760968131208d20660948137013e025402d81d110e63b640d98ffb025a411a409c8cf1fb119ee09b867b10261fa233dc3fd02520374083813700be017402d8fd911f620a431e8663108e217c1ac86f1234a32dc33d837306f2173419b88730c5616144768f7b24ba23dc47885bf1dad1f9602f805d0c56217c1ac86f1234a19ec2e685630b0a23b2331c82905a6042441d84ed8c7a422465b44e380b6138c411884689c720a447d805d00b60cb4199837305a2481465b43fd87fa138c09b8fd909da22ba1fec1370f9222447ec43458a0204da18dcfcd28cd041e3f2810707fa198c05084bb013e146c7ec8345026e025402e9017063613a43e481d1036642ea18dc10707fa3f6480b84e90fca041c1fe8663014212ec04f851b1fb20d1409b80950f9207440d990c706ae0c6c15790ca8cc7041c1fe8fd90cc50ff6083813707fa198c3248813800621b2331c8b509b6405a1fec107026e12ec1fe87e889c713a480b43fd826e12ec3f28107068a000c42a84ed0c9604dc28688490976027c04a805b03a222440d981090cc641021a2c13710e63f6432488750a1a21a2083c7e5068a219c08384db10d1041e3f28345020e04dc2868874868b04dc0838521026e18c432d878d0e2a0e6427f834509c620cc328885107f9138e09b81070a1a22a21a2c107026e0d1428f86310cb61e3438a83990006187c18582d306ea487406e84b9109a19543f2809f012a13a40e88357086643121a2c107026e) (ReplayFast.packedGroup 6 0x4dc310861f04b6099c01584b702ba212c0928af1200a524a809c64f0c8e2e0434489fd04b62db4889835c8e9f193c2c48bc7267e19345d786310c362e4c80991b50e9e1a1c5c091130f2a143c5dd474f8c3618c43278589178e2e4c80991b50c8e2f343a78688a027170c5e592f717411d3e327836f0b122f1c99f92130f121d3c8098bca8e9f4e9c15a874ea027193c5c9933f24261e2434b87830e06404c2e685f5090e2e82809c36f0c9a193c32386211fb22db412d84ef01e64eac0e28af1200a0632756c0ff060e07c4723c4b907ca15423f9c7f3026d25261b48eac926f24dc809837d07022522368c36907811ac60228e46800b117c27b815b0da61b4411f86b10896001403e5465833e5192a3ec36510913da6027946e9ecf179c2f684790b75160e2c18f690546094c7b345118a461442a3bc035083a019aa3ac573262937a601a841d1bd151a620d80668d4f1b84353546391ea09423cbc4170f2d0b3634382cca8b314cc2ae54558ae6391421d85e90b420f742e0855ca66b02dc2ff84732669490e1e89242a87f0504090525d88ee47227b1c47708a5160e92e8f628aff15fc2c1862ea4fb050493e5439802a01b2a0fc4171c514fce1ec843aa7c712f42015335887a1272986c3cb08994b460699458a59b016405880a4a58705a40af52bf88e6145295dc3d5257506960d28120a52f004495c5275828610d292ec2411ed115ae2b8856aa487109c21d523186de02140c946818cfa18cc340521d948a13f46c14fe789523f9a902c5c7058641a25bbcb7723d6395400694689cab3954628837517b947ae5eb8cad06ea31225bbcb7715320034825d04b17060e045fa504b86fa0de45b74a999caa0df41bc8b7094f3134c264862e94cb298c5328a7907022a62531ca6314ee0dd45455013926e50e44b34937926e251a7f8cb7728d13dd68d08bd69ee32e041c08bf2923b247427c891e84e73dc413b82731ee93dc67b8827520950dc61b8867693f7404c4fd8ff0a0270e544fd90129e173c2c79751af87b612e26f4cde9235d1b7e08886dea3ab116c8d785a50e7e4a5422651af88b6123a7a5cf4b053944f695f848e927300241ff4937926e24e2892caf114d607e45e350cf8a72433a889c37906fa2db2865c0b3294d42ee1be94629fc730a45dc8375191127565ce850313a93eb667984ff19a1335e31e8cd69f0325a427f896c93a32e3c28189d09ccf031435786ab0d6249cc12586db25c6399c0ac4eeb89524b4242ec71525811fbe07887b08fbf46848ff919880f3098c03c40eb80de01cc7f1407980ea01bc039807100f23eb47c0844702ae217200bc01700de008c00780210fde42ec07587de917701bc038895a9137172477548979176226c27c8896917713ec27f88baa177207c27d881a9e97003c0108f4a9ce70db407f87b08f47026c3d1483f907e39ca3b6c06f00e61db27a5c2c304413c3e0178e829e1b098c3864e2d9c5a16e275ed0bf025e41b275dc12d20391e8e1c887a294033d2c5004eb99d763c3475c82731d793c3613a82771e1d1e8e3d18f0ca133026c1c6509584c6181a3f8c09d00ea01cc3f84f218046003c1fa4f0d80de01cc12e836705823a64338829a9d330d9c74c47a3867e1e8a75dcebb1e1a09e479050938052009c172508b841a5102844c5c72441421e31b926e93d3421c615850113d1421e27e84f913d541f627f850313d5387e03980751c3d3c0e2e483f31e0541a61b5820d052d41761bc93f328cd41669729316a0af02bc9835055a4f215a40f8905184460962823c5850b410bae30a82ea8e5b1cb4410502d815a11b424c4383870628fa805c82108be4192800c22f04b13fee05a829e9323117c7b74981930226444cd4fe789b2136c7b04fdb85aa098c1b14fd98b8614e42db4fcf86aa3a627d4c37523320e5c12d913c9f2f14b432c87830f023e4e9378f8987ca076a7c2c32f0666068ca2d88d1024137d60098df49f074b341774f7b815e072a7b6d45500553d6647285c91cd93c2615682a9054244020dcc52303713bb605f92429dc70e0416c835c8b5317442d44ed985424f1a76bc47f0bd527f629c947c93f73b5c4fd89fc9c970cec72545e38bc639fa76bc17313f93b26181866f0c5d39be30f943e9cab32d45fb838117091c368cc83750e1920fe7e6883e941b28340b8816b1f2d28367c48173211528067b68ff702da3f9a4fecf9302d63e124fdc171210d2766019806493af009408149b789f626da4e4c0c5021d26e6062815a92b70da40c7490f88ee3d72485c3d707e91b1699582688847108c3624401879e1002481c02f00c923ee04b80a30931236e00888da91ef009c00885c107e923c616c835e91df069409248ed864a0c7412848db804e0fd246ac3f50052009c17283d491a7275c27d89d28e431c8435948cf946e242c0d98a00918f284c507850b1419230e9bc8197031922fe0689474916f02bc0e848af824a048c04b801100d922ae23a83d9077522a628688a9036606c448148a992b606bc4fd4895912a328c4b381af140d225644a8a3f035a266a44ac1b30362243a33dc5c10cf5220e14a88759ed6096235dc5c70d75210e0648122905b068c09247eb81f20c223e3c05504411cd607f92928df317547c345c58ba23e0c99745598baa49e4434875906e61dcc416445d8bea)))) (q (q (ReplayFast.packedGroup 6 0x103c205809d00be03a4a908d5526861cec26f84e91bba102c23d805f09d638149b0809d01d254842078d551b224d0c05180990bc603a4316812904de347c965909d1b2651347e388411f5d3f1e02784b89b27178c68f84df2596427427584e90c5a04a44208faf1f8e1adc6c94fc79cda32540474d1fa062404468f902e9f5f3f1c7e48d1f1f5d427684e90a92156347e2d284851a3d364e9098781234a13fc6848b9f268e31b26c8cddd26c25494205847b26c238149b5918d269e174490a4d558c5a0fdc6aa8d931afa18dca948d910916549aa94c62d0bc6363c25c83e5210e161c6c1552180be137c274840b013a03a46ee840f26c213ac1fb95251a4b548ca948cd30c5a54aca52952d2a4234942428d7caa43334ca9795310b2a5482a98c58701ed54be28684851a1154b6a949526aa5752e4a9355298c6e18cc6aa5527a6322152a92c62b0c42189c31685b50b861b142de55239aba364aa5cc48b297103de6b983e71a3103a607480f7005554866b994cb1a92421c6bb52bf8366544a929c1a7257d18f631e92529f9f0d9c7e7530d88b64c32a6ac66929a9547e19290ac8d63052c358527d832e49f2a1fc197287d422e1a7908a8d770b1435d551d805e019a40cc16b103107061a081c09017195440554c9887e53222f1c5bf0bc5516e171945aa8a716fca29551b8b8e40da923c637248d130631e84c08ef700443bd480b8c66202a298c5350a6154661e891ae99a7334c673850d19bd3a960548e8890833a944208e0290b302a442c521180a24842a8bc45b0a46127c9f8925eaa2b009c014951502461024117551586460cac72c43ab809e0f4c1fa439f873e0eac33b507b8b663a6a58ec61f1639409e81391689407187431586232841258e07e80ed0f1d06be4b181af0366280a4b1d07b12c5544ea33920ba416484a9e7d3cf232954462e391b4aa1f0dd4a84550d86d20b1c0e383c489db042427653ad83364eb2276c38105b213b2a85c36f2111542616c86449f9b18f41bc92c11f9a19fa978d2f10cb14f4606e93d0969f105ca7f4b39969e2ce2a83c5d50c761172a82c52b1159540ea5882a9233154060d691a32416519aa7fc52b0acd43ce2e48367058243ca97bc3670d0e4bdaa7ec635001a0f94911878303b61e023f3c1f90fcd450e8988fc104ea450aa7dd4fb1b8e176c6e654fb8ba217546e14dd19b96374c2e78dd09d7b3af479654f9a19241dc0978f38a9ef0cd408f4f738bda16d222ec8070be909ce2ea845c80ef01dc1398f72a9eb02d40e854f3a12639629a2d0b320a604bc78a49b3a68a26caa78c58d02a54ed616d93b4a8b31704a2c505585b21df2555c52b0f321e6c3ac875520a914863ca852115551c8601d83e90e4201f2a77c1f905d71d6437982eb0a9553b61bc92130f2a1e34290871528cd53ae1bc8cb6a9d308940c550e3a1b6438c186904ca57b4af40c954e7887a12529b7c0fd096e4dbaa2ec687238d4fd60019017234e224a411c131104523be26888eea54352d42a191f50026040a415c0b51055417e342836527e9412631a92a09e93017ca2e4f479e92117c7a3407780ee09cc824827920bd539603b82750c0d538e72c840aa16317449e350ad83460e227c7d0ad1f1e09dc85854e1980a06cc5f554df86ea0e0463454dd88da114aa6dc41929b52b7656e9468a9b73a0c41054d98126026c0e7411984560462a6bc263271d53562e1904ea9a73aa410d87c4a9a30dac10d9442a843396420748d991b216125becb6916f94daea10936b1a41533e2dd84791eb953365c084ff16f5532e6ae8daea2773c8c89f841d227553260a590caa98f0d3ca2054c5891217d21f0c3e108ad48f61ba81ad25d9471e334923c90930d948e3433d86ca211c028884881eb0b6c19e80f50609530e0d68aaaa9830dbc0c654bf8c6635f2a5ec65d026a1a643c551cf86d6473a9e1d3c30bed52ee1b5820d1c9552e62438d1896170d9416d884706722c2c1de54b7945a140c68c54b5804e00540814ab195c22b2c2448ab0a63701d423b931aa96719c433a83bca95f41cc811812d1e6952b62848d6e9a9b35342868d74a94b35e49e48d90a94313f41c1539983424e62a49c1a124514eb68f2851aa757187c3168330a667098c1fd9128a5ef0b141de50138a7214cc2d04ea3847a0ef26f9ca9f09f22a7222ec52b08b9242e2df8e0b121616d246bc5cf0be91f162e4855c8e9f173433d410b8e9e4cfc32686470c6218840858c210f8a235c06e80ff243e2d0246bc61f05ad1f161c088d724261e0c379870317c22d041b680ff060613bc3e2815091af05a40f884e316820e0416c84ef1fe6487c094803d017e37ca271c36d1d45042ea3f874f267e05a432682d90702401497b92131fe61e543c1810b0a1e1bcc38190131692138c46f8be102b600f446b52f7870226043ca50138c424eb2802c38105b204249994fd984c63b8a3a7d33f0c9e484c3c187590b122f1c3a78a6b27fa2bc4756c36d0c42187c756482787ca52823a7c64f0c9a2ebc30f874f07ca3f623a7c64f0c9a2ebc30f874f0b122f1c99f92130f121a5c3c187030eb218c49378bcb104e3f6625c80dd01fe2bc42718b6c904f186c2e191b509d20dbc326864f07e20fac2a486150aa207c48098687179a209c8028b6c904f170c7ec82970b9a209a802c36f107a) (ReplayFast.packedGroup 6 0x547c6bd41dd82e203041ad4159825205648628131049e3cd20acc19703924c4c05a912d227e0a948ac951f1aed0226005836506d6357c03d82e7204602240698305009a3ef41c58e7b214a05c401b80c102b21b3c35c80e482b339ec8529159139e0562044c00b06ca357c03d8e7b214a408c044816b02e243147de81970152073a044c00b06ca01ec6af81dd025202220eec11f0346065c8ac90c503522252044c00b06ca0dac8118d5f00f639ec85280c105ce0224182804d1f7a00dc07087870d6a092c0ee81a306b74c4c0ac915906b644b20eec1dd227e09d4989912c83bb09fc8968e311b1d0226005836506d6408c6af807b1cf6429406082e705ee0b74872803d01c21ad41258269225a38c485691588017408c6af807b1cf6429402d82e7242e0c2418191fd05be022489f927b04fe08c47de912d221600dc0b881dd00160f1c9f2400b81821a4400586cf022238c40709159025226be0d1811e81130c2410680888f0f03040b88e1a8113485c18182df00f60a948ac81a3023e04a4310862d0612408c6af8e7b214a03041738e8d009a1b147de912d006e05c413a8e1a80f701ec0448309041a0132044c07b01120dac1b28787232e26bc1c59158935f0abc8858de1055644b203dc0891abe408c7de807b21ca0c24182919706d60d9416f82dd105242940b88269225a09dc4d689af13620dd4988915880f7083403d913f04fe08c46bdd12d1aef0aa4885407ba6263ef4896902305ce022403d8171214a357c0ca92548aab15541fa407b84ea408c01b9073017e01ec35786b901c204a4a57844320ad02268119073017e0b9c862812b0112360c7de40899b220dac026830505ba022405582691aee44fa044cd9106d6357c047404d9abe01346bd80889b23408c83990c51abe0b9c1848d911f7a01346bd820d0111364609580bf1b0700dc0b980e10d721abc36c8e129af7357c05490c52046029c79a813100620b9c6c190731cf64294060816b1af5360e04b80ab227e02a48629023014e3cd401881311b06408c05f82e7242e0c0c73a90a502d649141c983951b1f0e248ac4d83815644fc6f18d77854244b2031c0310262018a6afc16920460b9c6af90c51aee3cd4018813100c61a8492080e1017e030483992df2149357e6bb816920460b9c79a80311abe41cca5780bf1af5357e9498d5f028251c26afc36d06060b7c94990231b0604a46af4d83a0460b9c0188169214a03046bdcfab01c135de1b6824f0611357e098811f032e43126aad4fb1ba134be19d9292986b18b425584ad27ca138a3b3c7671df12efe0f88be08e67538c2c240db87f6190433986750eae1d7c385873329fe47bc8c740d981b2036a251c4a3177d241e1ba920c8947128c48387a9186934962808d24996f13f465b4ce3a17630325a9d32b0529128e1b7836b166903660b280d9004e128a483c36b06de241c59a44a38ca2128c92a8e7b01460684a1b819f16a61032483c4df120e338c1b78d2589f213fc50b4d1f89fe2872671c501120f0dbc671898909fa241a671c36f01be28b465bc4fb143130d61b789e8985746641508396984b11e42294c0380de0a525e2d20b0731036e31586290236036a0d4c9cf03512786100820f0055273e4f08a070702273a4f3d07d13cd2f06a3c8b0e977f13741b792c6947713fc2818a3a97730dd447849e186f20dd44f04bada2b244e42f9915c96a719bc2bf833693d706cc0d689ea9473407485f812b20d91d1e11e8ee105291ade15782ab21e106be0d78c9d147206b44cb469d82d6519a33ec3790f29178e0cf8e748b0f412c8f544c586f2237a25fc6210c4e18b4a5544a381ae05920f3c62b07ee13a426f8ddd26c2178c16e81e703d60b842de8d1f098a4dc42c384a317762f4425f93d72425128e16884df09d237742f182dd05c218ac9b081eb0b7a103c0f38d1f098a161c9b8867d1afa33cc6d48b59187e128c32b87830de61df41ac852d01ba338c6ce467d89be13a46ee85e305ba0b84315936103d616f420781e71a3e13ac262858726e20fdc909878123f612fc5a48c2b0702487c3ca80dd1a4912fe251850f097d161e6a48d5f18422ebc5a083810d3a13cc3ca44c5881e3774205847b1c0a0fdc35b8587098a215432b8781234a19f45d68b91176a2ee45ce850b231519f699f867d0702307c6128c030a16462c607467d8cfe527433e94a50ba248ba262c6370e8e195c9b58781234a47ec9bb933d0a1a32dc262830d223d1ade20793611c0a0fdc69786370e8e195c3c18781234a2efc35b8bc50a1a3c9c2c78bc08d6f46945a98c35160630b4286934724063c9c5f88a7f0d6e30ca5a9d1a50c6e353c5a98d830a5a3e248434d4f870232da5dfd22f1b1e2efc6188381241d34be42a84f90cae1e043c18c1f1a96353c59f852d1f251d1e31b84a30a121d1a68fc4eb2685215631c86331771178e2f184df09d62152671c62d07ee161c6988dad090e549a42ac4f91a5e4f541fb8637094613ec698850f0e8d210627d8cc48bc7548426f84e90816377423d840f26c238142f18ce719be163ca928ce319c217449b5918c8bc7548402f84df09d2102c04e80e91bba103c9b084eb07ee35544208d491af652fc68f85e31c1635e407b94b910a9347e3168d771a3e161c7938d789a3f35cc98c90869083137c27584e91bba)) (q (ReplayFast.packedGroup 6 0x2e4c27f8b8e980b36a46024e4798be13fc6314e3186ea06cc7be9508999b333427f8cee8ddb1bb46754e1b999e13fc6784d93803209626c3c0b100d9230e45f88c29a5f025c7364ce9a8e2230a663c0ff1a5d1cce314862d0e65330e0cf938a986b4efc0014b49998e33a251dc2c70149000e0018a3a963b000c5a449f5800627d24f0c003242127560018c3492c7000c4f040e9800603a2475c00312c5232e001936e917b000ca6848b58006534a452c00326351e3e001878e9127000c9f4488f800649da445c0031ed1222600192ba9067000c41948878006511a43ec0031d5120c60018830859b000c16641bd800606f243cc00328dd213600190329093000c9da48378006513a40ec00328951fce00194428fc3000ca2647dd80064f923eac00326391f46001931e8f87000c74a47bd800646da052c003014900ae001802a8f5f000c8cf47ab9bba1612282c2d917720dd47f98399018a05bc0ad824b0a091e9e29c94988d971b2c3a491930a96096c29485b68f43140c27e8cc28f171934277474f8ee61b92395c67d0c5d1bb627f8cc88cfb000c376466391d24edc372456184b61d3a28ac5c30ced1386a428192898712f43484345800603eca284307a672195a122c0c9024104e69688120826f3d1c760413588324462083c52f1e550396147819281430f241f44003a72210dc09b80031c360d246c887dc813f03e427740958fb20c1a02fc0ff109101767808f370a463cd202dc41921a101660aa8bb88007130c27086630cfa1e9c00187c30c6a196c3c18703068a027c70d836d06761eac07f87af26f1000e33181370366027c3d3809503a2016c1a287bd026a000c02f80591de63c12001c1370cc606cc3de87a7020e0d1409a800300b6027c04a81d1014212f428a881c8007000c02d84e10986198c19d8d93106d000e02d83450f4e000c331809f012a017c02e8059026e07440d990b71df604b47f680e5217212dc85a803507922b7425d813581fe041a072c43d2721030e15d87b480b7017402d80c30f4e027c04a80e503a240ea061c0c309c21e9c2618003013e025402f805b01ca074482182a3207e091481c81d7026a468c8d0872a826b4bcc33140e581ca198a061c663018603960d9813681871e9c04f809500be016c06181d12085030e27086350cb61e2c34c81350272158401880dd09c2196c3c0834502d24e4400188b505ce10dc25c806709421a8430c924101860392270c4e1026e13e446544e1a72213842614345a722136c9c884e70fe64e4445a84c3067604dc3e883450cc604dc3d387e10f4204240d992090fa9212627187d98c5a12e23e5c5c9236919f6261867d0f96405c1a8884889c30d4427047cb826e136c33e84c3020e13fc1a888a48f930834271467d800619f43e5855f0b1e222402f805d10fa1f242e685d1215e14e42c9888a8f93164c3e4467d8b2619f43e4c6550006198c43e93f506f2213233ec4c30006157c2c788890f92221c32a87a723461e0c3ac805f00ba21f42e8867d111619e429c91a90c9e21e41ab85031d5a1f6233ec0030cc619f44264889911e164c475487d8b26224a3e5c59310f91f262c4859911111ee61ba948323311ed631a85cf25e1146e2e48fa889874e4426d809f0f4e02540e881370a3627543e486630f6a041c8d182e70f06130c38187ab0f7203fc1b6818d0f5f05545dc87ae8f73146c3dc87a789d24e42261c05b00ba0cb41b984c3163a361c3d388bd0f6a3bfc3e5451b8a36386e9c888b589b6041a28dc129013e02540e8939113aa198c050809f00b601647ee8fa709b603fc09b81b32082386c45a84bd0a3621fa70dc05b026e06cc820805900ba4d146c987d1065a3e441b986311d4d364e18692ec9b2303fc1b68aab897218b418144e189c2041a4ead4270b36165c4ea859f0cc601646c8863f0006223c4438d931fc21e7434b85f7056a164455588889b27017c02e85cd0baa174444490cf111536462cf901893ab167c8d6486b8a560fec2a492691da5212626e81068fdb171c9f7466390d604da1d9c1c728490d2e02993a2803b0d4c1b28eb310920d2c90b862d05be07c427584df003a4f9433181370fe6275432b87ed0765275631b8639106d1fb63c187591c8d0ece28087ec803b0d4c3c388490426364c27592c71092084c1a987871b26137c1b29217003a18dc31c89d4803b212410983530f0e364c00e81f10696364450d8657076628ea1a5c36501f20d2c90b87cc9c2708dc8234dd18d8a16ea6d4c4ff1801364e1b280f90696485c26f877f038a064c95494f09b230b7475941598b9e05642fa4d8f88be4c5a6c1cd8302e205b47fc4d838b0605ac7cd4a3f945a289c2878a3e9af753042c64b4980e23bd22d3d3870b4e2d226bbd26b02c5357e0a188ae99bb431c7df816d214d215631b88549477467c25c49f5a2423db24e7d06d072a419a4d8cedb0e490e0e27f85030705246e1fd8a0092332064a4580628f5b3aec796478786d61eb23b5ca3b143e140469646b588f23b72348d41f1d0a39c20d4c1a9139e27d22d3cb590a1e2d021add3231b390776285850919b9056622d85a681133e7432b407ba4461dac9c7404d924e24ac491891b23122462005d02305ce357c03d8e7b214a0304005836b06ca02248cb804d1f7a00dc0b8815901c21ad412581dd1bc6) (q (ReplayFast.packedGroup 6 0x384c11b85cd11b234dc566915f25fa183c383908c84cb0d2417a8e7313f209943e942f58caa0d24344838b0952193417a836d01fe12e4674844502c647b49b684d8888b0db49dc42f58cba1e0c3b48759071612a417a89db24123bac0b1934913f227a4222852d04ca265c2d552098a5214ec29e85491f224c624edc9db13da3cac6dc52038426014c18451ff89fe326202cc059205d47be99486390cae1e0c381826506da36449d291eb80b251fa132c9e9269209943ef49ad9f221f74184499784c626b42808a6a85eb0bd44cb84b8a39b0af496051c7857a0e5c9fd9460a36f0de478b51ad8c72195c3c187691dbf14b42d4d3a7054216a2439c5d10ee61e6443985f68a9714a431593e10a9520f64698a2313d23b7c9a447d38fa6140441e499787ca19743c1875911a6286c4fc88b9269649944cb923d1871468e07994c09f27526c76b93508f931f2402f884b05ba0fc47c9519f93263264a878c369a4f2f2427f8ba49a37346c693518d8ba218f24f6c9ed0a0230da8abc6fb02121914835c2af06252ea63388673052d087e5d48bcc841703fc02f84b9043e082a7a9cbdf14e6098c5ba4b5f96be2ce2145c28b25013956092882d032e0efa502c9df149226fc50290d913e12ede27c8a18945714045154b158c6e18e45db4b01979a327c2828c3a8fe703fc10383f107d608343f944c3a2b2455483691531f6a130c8ad435ba0d60d6a002d15922ae456c85080051f692bb685091571e5a456c85f901d123313dc48c4a999532395252ccb39162a2c0452c90d915d92ece31a8bb29a9b35342858f52a3170d248c44db99b722f5a8c4c0ff06da3644181918787e20fac41b516189fe2d9a566cab309fe2b328afcc3f09fe30721a2c0fb0426080c1a25139967207e486f8be116e503ee1b68e57061203ec41b434586da0d1441b830291a72fd4469511f97da3f6463a50e58bb6506a5d9c6370c722eca868c4fb09fe35d2424c849052d433e054829a8417082c3d750bb9dc64cfa0abc65502ad42e663b84fb1925416e281897b20b635126dacc770a062812567cdb517aa2b3c622907d195142de10a94c6a16b0fb416e8f90a15f196c8ff8ee2975313fc5d450ad842a1faa854c5cb23652fd6280850317412a4e5498cac978f42b48544a939526329c7ec8bf497072e0c5e38bd7127e4afc5b750ada5da3cac0d98950a1533cac61b502fa05e30da84ecbc709fe2e8a4edc9db0a062e8a843cda5193e2f34564907d187536e66568db915a6312483ec2630fbd2c6658c84ff1625069606481a4a0cf1954277504b81320b3a5abcb5709fe2cda1d3c2151c95085e10b820500550e761ce83a69a3f13f42818d1c919f19a429984b08363233c0d681b1132928de68f8a369093461c14d47bd8f7a14d442450478a12368a821c0990146073a81fd2130f1a1c543c1870306f250aca3d92c0a07747d4258502f89fe305251bd02f146d40e69958296a06713fc687502f8a0634a268fc5011a3d40662779017895213621adc35b1ae54046229802904d13fb60df83be9fbb204c2dc4fc986320cca7e3cb3d09fe2d627ddc045097128fe06f8a3e9f6f012c14f4faf8c5a0c8c26c431985b60c6409080c906053e460808f909f5741cc0978f3499c3338464c4fa7834e02927c9c3eb00550ce619c87349d570fc47554f9181de00aa776c9ff09fa323276dcbe124fe4b0267ac0ed0055338627f8c7096f30b6ca3e8b7919bf03241994b91a8b651aa07ac21301e92de63ee8846964f12bc4494b25810e0fd254ec5d1298927460958eec918f055c70d46bb83320e420abc6bb13a22a7490987830e06231c592838111e214040ab4b259db6231e4f288c71da92a7635d8a1293a31aec4e8415782ae337a35dcb791f221a1c1b491c71f5a484c3c091a5171e30141c08b49164e52745c8838124261e0c3818b252856480c70781f10d762a725c8c38124261e048d2949d0f061a1c1b491c70c6633842968b9120a92c9e90986330f0633b4296905517223e4c5934b91894203fc97d46bb84b61aea5bccce316f233d46028b9118c63b542858c609f3b334c285850f19a93e6e73989d499eb303467a8c6919e646848148783035606cc381897111e203cc0aa818d29820db4552920316593e4e3798703239a2f847718a9f03e2096c2e3836f22bd2e468d087830f1a1c0c38a8ee305424b025bccce317362d945bc8b93257e3bfc49d84df17213e4670d8c05171e3eb466685d91f0d3df60d594c09427284c2808cf29edb0b0443a8f1e9ed30d243c34f4785524e6a795c38105b218cc8d087830f021c0c37d8f279dc60aa4187485d857a217273fc659242618e45cd4ce399c62de467194df17d5338e671837521762e6a3d5c7ab1cfd09b6995826c8ebb39643ae4f058a06330277dc501164d3bd629594fc91ff23fc280896c9de7098c9e34edd825213ba00ec0f9003928262548892910706b447447a1872e383c15a825b110508663d08a0f09fe2822103c36b0972025425684ab0432081c0154edb8a063002508ca1109fa3392762c19702493b0e04c80a303913b0618f82589d77064c027828e9d670b543fb4e959d2a3aa6754845f08b63eda754d16108d23eea09bc1371d8a116c2348ec29d2b3ef48b7846322c53a1627081909cf749343684e7187ca36a630b9132971f) (ReplayFast.packedGroup 6 0x2ecc1b794870fe610dc4e986570b5614bc4e593408b57195c3c085ab13162d5a4e9c6570f061d644e983e51172343427f8d5693a7195c4e9852f13962d0427f8b2e90b73e6c42d49ff87ca003469984ff233d27ae1ba8e2a8fe70dbc3f9499793f20ba44cb8bb30cae1e0437d89eb120b27fc480c90509f624024cbc997144e13fc50a49ff8a0614044bb49ebaa1e27a24cbc5030a02342a3e2c759132d0bf62e482110f8a0bf49c9853501fa33d24eec98b14b1276e55c90d91845275632b87810df61e0c38189d30b56262c1bd950f161116ae4ce85ab16b5082e10a820a93a72d144c58d6090eb0a5c14f8dd910e90576091812501a605724e5c7830de61e0430b9224937f2edc50b495f994a505463946198a5e01ec2e787b504b615a415a8295044621d22d4c3ed07e612dc30c409586d6212c2d481010129151e86f83e50a8e36a2484c909217a3b9c64c49358b9e2d3c46b492d9ce6462a399c6211f5d0ece1b383b2803b0d9400e420b8e6639cc10549119ce64622465c19f24a922f63428fce916b12d4465484da99e16da23ec47d28a91e8620d8adc8c8300d4a6d46198fae22f230ac2b529c9174e0548f588b531f5c45a41078c82041a07dc84d01f50ba62c982e88983210c674437b9222436449642e98b1e162432a88c706f613042d482e90ba62f545d8863717460c1c2e88bd68ba709941bd8655118e13042d482e90cba1e0431c86190ba6257c2d58c808ba718543c087890d2e1e0c38190d90ba616ac4a845d39aca174c37246159242185455c46198c72195446382e90cba18644af86151901186686f81f10c72195446382e90cba1e3438a87810df61e0c38183570c3252c41ba82230f4118664a88c230c2b1e042d5c2d322ad0ba632e87830de61d643c0852d11724cbca0a898b07ca0ba430b86190c6e2e722d4c4c10caa231c1bd865d0f061bcc7a782ed0c2a16ac5ea865d0f061da42d48bd68b5719743c187a91e9e1d64a0a8b66898309941bd84c1163e2c6c2d58ae68983195446384c104ca19743c086fb15e624d45a1950f160d130632e87830eb20deca0a8265137e0dee2c48265167219743c086fb0982329c6b18bd3133e0b4c1bd8644898309942608655118e272c59c865d0f021bec1ab93fd1f160ba44ea89d3124a29c455d950f150d275632e87810df64df4a0c8b8720d63fca4e9c36f01ba19743c1870312a62ed45ef8ba70c6e2f8c2ec830692a7254c0d59029201e315a4a9c193031a3dac0aa947117723b444a949cb967219743c186f30eb23d3c1768bd30c2a22b45d3490993fe24240d98a348983164c26049c7890e466a4cbcaf3282a2baa4c5c65d0f061bcc3ac852d1ce222e22d5d1ad164113062c7898b0982262c2c48655118e271c2c385ab1e2e265a260c265139619743c091fb0981262e13285890caa231c4c58b389397424459c49c78a5a19743c187590de6505445c83e50c2e44cc5fa89d293174e3432b87830eb2272ca0a89d5138d130626080df09fa262a4eac4fd166126fe59d8b1315d6507459e401d869242b400e481d9086048c16f912a8e6739cc40e47078c3e1cca132c2650e0e24361a7836b041a1faa260ca4d121a277451484c114611c1e13287070b261ede1608f69069208341b584f102021edc3a38ee1247e02a49ce9068912719343158893106d1ede930820d04b23dac25f87b68e0f09942c494bb041a1c1a46cd34d1172346a383c8d90cba017c3c183e50eb24ca49a688b90e0d09962c48264931b18b425684ab0fba0c124a7d11f1519238e503850318f5236651188d313f2403c795929f13d6253a132c58f04c91c1e69b870717051dee6dc87078b0e2f1a132c77b003a09943bd82db0c9e0d3c38342658ef600743bd826511b22c541a78acf0cae1e0c3c687590e061c544718a05298e209e4138d9091c7140427e85031601236626f877b84ca263432782db045a0cec19989bf06ca211c3bd82db0c9e0cec116832f0666068c1b28319198e211c0f8837314464d2431991a7260a173447188d8937f1f4c4c6499799522684a618a42931b265c1a482652822195c3c18703131a13fc28089bf1b2213c41f281f125fa34d24dfc9f11492277c4df8fd914a1265e13294110cb21e0c3ac8acf132e39cc07f89d509720f9445c89db17bd265ea0886590f061c0c50289971712250c5ba8be7148b0de4a6149db9b9e3cac6294997a0b636d24c6cac91b4a2f346d68fd9187523164c684f9133120f6739805f230e138a278c36d1b41099613284f1003a1f4a278c26505b6193c19d822d065e0ccc0d18373107a1f4c1b2884706321dec74d91a71e2e1e542e688d900ea23142788dfa91b30cf419d822d0c9e2de43c788938812161241eccc714451f4e16d864f06761c1e116832f0666068c1c645ab934632b4a618a44888b0b6c327833b045a0ccc08d93dd0fb909962c98655118e0994383801d0fa6111442a86570f1a1c543c091a50b562dcc5e58b8729d62ed23e9c01d10aa195c3c48697069e1f4c07c91ee8fa72f4453b937b17191c1e132859320cd16ae2d58c9d190a353c5fc45ab9e564a7c8e38a80888b484c3c187691e2e17449d38ed90b0d0bd67a4889284cb137c2c9865509521934132883d06da39cc07f8d91068a0c0c18483e50a76102416881f1274a0554a3884d90a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1316262869d06b1016602c839a8a8f06ac474405980b24d3214ec07300de0a72250c5c700e601bc7a5829a843702643614151a8020ab474b405980b24ca410d84a102a2086c99482650d15054631c86590f061c0c07d836d23d60542250d3290436016407c8547094224344f6907d0d922b12250c6390cb21e0c296926f07ca12e44f484a120a9151e31c93290436151c30c80592116086a2a3d26f0a8e4c12282c50309f613fc516421ba6824ca410d805902521f1431c86590f061e3438a87030dbe140428184fd0a0a304a36fc5450dbe279a3e2c21b26520164094854502d21b7ca3f47b5981e13fc61046dfa1be18e432c87830de6480401e82d30f021bec381907d06ea2ee43ef8311018a07640ff86df01c5086e10d8d1a8ef73bec4e24619a05e41f44dd421b93164d0204ac7d7043602548e7948107e620da2a3c1f107ca017a260cf051415112627d893086f70e2c7434313904e13c207dcd911ce60fb407d41b181fa03b443e40df8b1208442e4859910e9016606f92e901be234c06f805910b60f94105865d0f061d64189405986f606c406f8059299a136c32e878d0e2a1e2434b844915f22bc4a768ae4889311242608a6b16da40fc5e844c1898224ec9bd8912898306cc71588e914c511267a98b751f422f9a1cdd37726b50dee2ca837a8363016425180df036219743c486970caa0d5c1bd82110b9216242cc8875056a087c3da85f9172a2f242428ba486f7016406f909d095219743c186f30eb222e41f284b909b603740ab94150f8a2e841ac91608363163c32a85950cba1e0c3ac84a3098207c49978b82835f4e9c1528f1681bf037c2a381b1035e40a422441b18a8e037c31c86570f061c0c3ac81b106f609941cd437b8362151c06f86390cae1e3438a87830e061bcc59c837b1c8116ae1e487a08363151c06f86390cae1e0c38185ab04ca082c07f81b1177240a40aa8f7c8b570164251854701be18e432b87830de619541ab8b392402037426d86390cae1e0c38189528a8f037c64e84ff18e911264f7850118710e6e105839b133e365c4f58c428737216c07f836d07ca4e9475a81551772312a1bdc37b0f7230e427f8c1886f72b1c4928907150d06c642d83e51886003462540df81be0994224868b0b55037e224837b0b5606c43bd85890c72195c3c687150f0246943c1865506ae179c06f941d039a2254474940b219106c61bd84490b5606c402c40df8de621c42a3850301bd06c631c86570f121d2c25186550422162426085c90f1a1c541ab876b09b621d430c82b503620e6a06fd201143e037c4bd45ab93f211261bd820b0b561dec22486390cae1e0c38188d7283a2b3486c915e91af421c94f84ff1a8921c65af8fe116c516ae1bd820b0b551fce24588d68b571dec22486390cae1e0c381837b00b2136c2c486390b5613fc64f8d9f060e318a224c65506ae0164251837b0b9208442cc858910ea11243bd868923691dee2ca837a8b57253c63d44c186ae1674253437b86f6099426085ab0d17288c8728a368b5713048d087830eb216ac42d83e511721dea2d5c5ab143618e432b87830eb2216c1f288d88b5718e432b87890d2e1d2c3c1875900b2099445c83e510b6136c2d581570ed624d451b45ab898218e432b87830eb222e41f2885b0f1a1c54381820d06d6171c7d489e88a8f29448728a46898318e467086570f061d6445c83e510b627e21bdc4c100b2151c31c86570f1a1c543c1870306f616ac49090d912a116ae2d58c370b0e48322d5d07d06ea4834562437b8c72195c3c1870313160dec2d58a5d21b22c122d5ce2b253e2f022a3c6390cae1e0c3818a930c72195c3c1875911720f9425487030de612e406e920114aa2bec1318ee31641130626085ab0a8e1a2c4bc84ff13251a2e02c84c10b56151c32a83570d16163c3f981b309fe40a460a47f39b3250746ce468b8caa168425184a703e2437c5aa45478c72195c3c186f30eb222e42a38157282a24c459981b320522bfa2d5c4db00b1130602c84db098218e432b858f02ae16ac589898b18e116ae3c486970f061d64a0a8ca9104a174465644c18c72195c3c187590982257c63244c1894618e432b87890e961e0c3ac865506ae1304638932f03e218642538c768983128c31c86570f121d2c3c187590caa0d5c26081f10c724c148ff44c18c32129c0ab95051951129e16185c710e905666ec825880b301642cc906680b301640ac92e885d34fe442d415982b20164469415982b201641748bb30cae1e0c3ac885b07ca0c4e45c909c82b3016484e805905d2349c1748bb30cae1e0c3ac88b90a5a01643b481591dea45845d084610bba50020acc05920ce0ba45d986570f121a5c3c1876915d616740ac8af680b3419c2cc899705d22ecc32b87830eb2016418984a70982216a253c0590626129c67044c187ca22e467044a793162c62189c059132e419c1748bb30cae1e0437d87830de6329c6578c8506262a544ff885b22710c4e2958c8510e2506420a86fb0caa0dbc3f984c106ae2ce416992250886412418984a7094a1a2c7744059932e419c1748bb30cae1e0c3818759269a16ac4e9805913aa10dc29787810df61e0c38189cb06f6543c4edcb0509f22c0a02cc0ff06da216c1f288b900b24e924e9c9db117227741f2885a8b574d344cb906705d2) (ReplayFast.packedGroup 6 0xd941848045028a09541288391012e052c036408f81ca0ce4047428b80ea01bc74a887a81cb03940478349026f083427840e5811e0d941a480e52799045e257862f0a7e172a072c28b011e0d240728137038a03c40a98251022e0e4209bc2df0c420974047834901ca0d9407f8d91026e4e94a388527a926405a222c48b0a4d0a2e14584448b4b1eb4836428b811e0d241b280ff1b220c0c90182df05163a12222c34909e2023e1a482bf011d0f863349422869b15ec12c408f81ca13740474133865e08c4128408f811e0d941d381330b4252ec1b283a7108e07c416d80e5088a13043ed826511f223cc47e88e723221712047c08f09ba0392047c34d0492039425483e10d3248e41a682c1058e023c3e682b5026612541a48365072647a431081370b4211f436294590b4a33343fe85f70eea1e149ff89b722e516963af89dd1aaa169487491311f8209dc558475fa7fe1e2434b876b0bf2122ca5094b88d330d241a683e102660394254801d0f9a0d9412485a1061247a449081010c4218aca2c88370c8311549d443e18f9a0d24072836507c2152e20489971dd60b7c16e89ac87c30d341248365069204cc24a8309096e1624483434d82660d24072801d07c238d42a5834d0b41152e8f292a704a10d361b2830904261f341018f69046e0d9418182df0c56188418484a9003a224c00d8833069a52cc6e885ea869b20dc16f89af06990f86099834907c20b7417d8259045e04cc1f0834902021f3441b80e5092a162420488c7096e205a1f0c0ef02021f34072922b14121682099c59b059204ca19ec64d0f1e161209bd2031e9104ce00e83650d0e0d241de83c5033206ac2f880e5097647940e587c30ec6024c2548935108e51f419e82db0ca223448eb80dd096e03bc4cb887d0cfa0f842a183dd0fda17bc91d8519078e08dc8e18105026604dc2a58641109e440487f90ef23aa43ea320d119223a190488d454b8a960a8c34c91491bd2453234cc2b10f4200bc7d9454b854645448a58641229d04de09a813708361074973413785463ca2099c1371436152c3af87490d321e24099897f242625f249ac3650d0e0d2449a4881902e0862427c2a121e91bbe37794a3023d115e4b589710a1625b222ac455004e115a2d4c84f0b52106420e917c909f45e479d841b22ed1d963348539109d160e5008eb1083228342c1876502da3f92427cf55164e00aa3dbcf5d1ee51d967fa84191fed130633485391dd50d3631088930812211480b40fba0ae213a072c4c10f6e1a141a6836501fe364427880fb0606236c31391b101ca071c3b28e8481cb1a141b2834d01fe0c0c31391b11b22480c0728880936f340c667848919e113061a484c092df25bc4b4848912d926666228dbd13422f548028d648b533cf420b8f3e898300741b284c1103a0b1c057888109dd13061b284c128ba16a24bdd20300ea0f4c4c545a98b521eda2bac57504b116a64db83650b5212dc184497792f626642438976936f1edc260866906ca16442d4884723d20c2431582dd0202539c4e594d524ae0a3c13488a1102e37cc0ee8513138922866ee89b68b530d9434282490b52228444045a9803a16a24dac9b51e29279e096907093bb3a5469f4951845a2542483c817118d130600e84ef0b36007427784c126911ff63fe8906931720dc4c5497b890a122c4bd49d5918a52e424593d293a7170c78f49cb8b2240024e2cfbf1377439c13b912e936f4c542de46a78d4e3b3a4dad1070836442a446cf670b6d16e62db85b900ea19f2440c365069a1a141e2484f828a0c223edc88d10f6213c3ff87db00f22202498c9312189267e86d8fa304ee43c24bcd15b20ea0c34886494f85520ac41579136826b04d44a7495f8aee538a4a8c36505b6193c197838705b6193c7e4494f929e3c720eecf9d19a60774679494f9e32105c78d4135826a107420d9116826b04d488d493b806200bc2c147fd8ffa257a49ac3c511431aec1de481da60e01b40808308902f409c49d88a11e6916968b9916f0b4a44b23dbc01d09dd13063db85910bce00742d488170ffa13041a6881d20ee24d482f91e5275a253a49ac935254e253e8ba8411097a45b240bccef1a0a25bc5cb8cd909da30223dbc7b70b22179c00e834d0b5216443428365129e417c1de91e508220d341b28816929f1644953841106ca0d34342839103320f1440bc24904aa0c2425b88170ba2288a462c94f12a11ede3db8a2b1ab51ede00e87b70b221a141a6836512f2417c1de91e5016a10440e5923b032e231442382db0c9652524bcc01d0f6e16441a685a92476007440e92a7082223164bc88c4932f18ac29d853d13173e44181497993160424830907107f625e24c5cb7517b24ccc5394979a5062b5a4afccf91a09254e2428d4292a3356c6d6850f2949253e9e494ad294924ee84084171e5d24d60d38390926310748604925a0c645c224dc0b7093524862ad90b523d116a632582db108e1a141a6836516160e1c11b8fc8821b16a4086490d896a18ba483ccfd1a01235e43e87e111a1221e67d8dc915b6271c69e4871a4a21962413d0d11a3a13e469447f389f6140c5198a25243628ba3ebcd1f14391f1628286df937e1b2628084fd1a31041e3f981071a151a76607850918251a2e3458503136d1a2e4da84fd154d186695a878f110d)) (q (ReplayFast.packedGroup 6 0x33a426c847f0342152a377c09100ea0d14364c3d31b21197e32f8fe28d8b4a941ef465f96fa0e045b48bee8c9320dc3f6415988260562323cc471b7632ac6df94291b61140e8c889b68123024428184eb258d140e04880f90fd608540f884df10aa2aac1f292fd143513f648a892b1e56244a26bc6290fe21eba261d2c70f2a259c44a92ed128d04361c5810c8933170c13640918122167404884e70d890d363fe915c869351cc261430d8932205a184c1970ddd0c062f3805904373fc46aa915c81230074048809321322074086d1fd013a026c0e68519021a3af443f882f10ae4cb4432410d8f7e13e43dd409181221e1c93082dd1f22189c106862d0c42140c37c801d07160b7c08684b706021374091887d061a144c10d8981126e460c8bd841d1e81086e3c3810d096e0c0426e9261003a0b7c091887d102e0c242c8821b08210c3637c8494861307341c58ebd0352205c1ec8e950d910c0627788c70b4210241a4421f8b364b1a08bc4dd258d024608b80910b3600741364117822e093c10f426d80b24b1a08bc21f0406084c4c58027042a00740e681170eca087c10a809104da186c17d85a10cbe4ee217dc6470f1509b625b821f05f6007410a82030426045c43e898b0f5e0e2c0e6826d0b42137416588c11d7a396440b88fb08e226047a0917b083245fa165c1a909fa14049cf89f884db265c3e641179316009c1c58123023e137432484d701461a2417d83e1022e19da10fc3010122212c1848101003a0164165881d012e047c10f8597258d087e7b586270c5a188413680971cea007495880b101660b741a6838b256208bc2d084dd270a19041c581cd0352299454c821f00ee33748a1899f0cf2173c1868be2869b0d3443d4641975a23148ad434d8486224a165c309096e0c0431680910c420b7442589ad0c5600741c58059059616242cb84950bce13bc6aa834d0c82338c4db91588c830e2c0e694f9126e25dc8c2434d89aa1902165c309003a0164165834d10fb0e2c0e68ce31d7a23fa1a6c309060212dc16e887d04b208bc1a6834890fb007425b8495102e21f42d084dd2096104243ec4b7102e102443dc59109dd0b2e25b838b10860a6426e84d511f6231c2d481a909fa2f0a048c09105961be6106858f094d140e40e8f6b01620392165c0910b8619a400e93ef0cca1a22066cf6124723f72048c0cd049e19a428185bf2442024427740bb92623c02048c50309ba03341018213131614fc0138215003a0734463816528a625ec22883d9012202ec18185830c42389c2a540bb8406085426e88c70b7e009c10987af05f61be41658269017617fc2dc484f90f2514a37cc53f0cd229e425b83e3102e114424b4503819a080c109898b0f5e140c109801d049e009c09181cd0df21d9676880910d311be629f866905f618bc33084ee8a07007406682030426085428145c5812e0b3a281c98b004e07342e283030122192434c8ed1103a025c04c82690a32140a34cc937071607340b28f95120119264c58091092a009c08f94711c76025c167881d09aa0e2c0e684dd118e160c43c8aed035227ec4fc45838716160c0d485a88b8b262c29f87af0cd20bec3b2862f0c92168213bc097014609a44fe92e1045e39dc12c40cd86020c2406690b528b10336180830905ba3e4431586210c5a19a413b85bf1ba2114406683658b3613ba066c3010c5a18ac31086690b7e37448de8309019a1374463854b012e0d922a5c11f0a32405a1b2c30105ba18b431586210cd216fc6e8897b103a125c40b427786020c2406682dd1f22040400e838b06ca025c04c8269023e146404885030a96260448e89371f8644d413b90ea8a9709a40808091092a00741c581cd0a3213bc25b8591045e17b4208854b259a087c5d681cd1532299403b85c5112a17548a145c59f1e0c34469421f918a25e410f454b90fe205c0ee45038c56188480b83d9081217b42de4365803a0e2c40e8365126e140c289898122b5140e26e8309003a0e2c46385a10cd2152c25b84950b510d96184881d06020b747c88365103a0c0418482dd0c5600740e688430a2621fc27784b703ba164424a881704d222821b2c365081213742d043658612137425b88c70693125440b427f9aaa45d207dcd470a06294a00ec01d01f50976134888c81f70d2407d86f9041a023c1b2830328fa09743169187097103ee047859d01fe03ea111c7f113e904ce29f85b923b217b207dc08f09ce03bc1a4869901f6254437c8215041a080c1b281330c3a088c134837303e2092413f83ad0ed6288c50d8559104d09fe1e28671111a4b1c3b58a231e2e4d32111c1f104fe0cb4111876b1446286c046882684ff187409d8251077e0ad413f85c482671be41a4869901f60bec0998387024208dc1994133826604ec1984699811e167434c47918a7e16f23afc791254e203426c4699909e1d7c04784e70d31213e496808e908f0ee44ad48379a9a362c2848d688fdb35346d147cd857e18ba3c2cd5d2996548c2848d708df3023c2ce808f125a023c2cf86f88ebf164c04746f9908e023c362c5930d331dac963839b144627a437c88268b8b19c44468391a6921dac96393a7144503ee26d808f8692023a072c295053e170ca55408f811e0394127884681cb039400e808f048e011c1b280fb00da1ddc12840e5811e) (ReplayFast.packedGroup 6 0x46a41fb82f5083e013c28f819318762a042a38bf284ef03fc2778ce91fe203fc271862100be39cc42582771126013c74242778b9a490c80b85070e760c24093d15f09fe31ec1ba8baa821b4b1c51188d31e5627a2005c00b09d20432066c5ef0c19024691c80cd00520f5a005c00b021a03e42ca809109be0dac1b6866f0cea007417c8f211bea236c4c684eb04da163c32982cf0c560bdc4278dd1002a09dc024812702a509de8218f5c824f09dc09342f981f200741a683bb0126026c8fe81cf049e054a086c00b0b3a0432167c88906090436048810d05f2002c2ca801d0602166c1f28b7711b60db41c581cd09de0b3c51c82ff023e025c00c42cf8016166c048810d05f21654790898d09de00741b5830107ca2ddc46d8df506da19bc33a826d0986141c1678305042619f442742cf8c4218ac6e89239059e405a17fca3928e2134408f80a31eba2bb217cc00b0b360434180801d01220e2c1b6853b069a0164038806f0126026c7f887f5039e3e52086c4b7003a0244005859b09c20244005859d0b36007417f836d020203bc17c838b06d619bc2788ff1021a4a3c865825500da024c04b867d053213bc25a8a790c5e133c1a4410d803a002c2cd809109e23fc42ce82ff0b2a231c08080ef05f20c041c5836b06da19bc33a810d0cfa152a278c01d001602442ce836d0ce619d427890cb04aa18342e682cb234e288a278c01d0122002c2cd82ff0b2a1674463810101de0be4180838b06d60db43378675021a19f4278854b8a9616e42da8de12472096430585a88a9717fc2d48a79262913c608080ef003a02441b6810d0cfa0c04005859b05fe16542ce88c727fe1e243a5939706d619d454c85870a5613c42dc85b51bc248e412c860b102d13c62e6860120a215a2253c04900d90c062c7800b860210dc00543018016139c00e838b094e0c0425384f10a770eec25c82030426135a278c091094e002c17c866f0cea136c08080ef096a194c31781338a8204ca270c36d04d9129e2c9800a87771f64182434d931a12e210dc21b07020df45f6421b96ce0de45bd400b803a02441b6836b0016085410d82ff0406084c17b834d0cde0eec1fa83d50cc216821ddd1dd092a12e400184ab095a12a40b2809d29b21f6c1dd824f0b050d3600e805906da1644963421b81220dac00582150426080c17f867504360b7416fc4d709710b761fa853f04b9086e10a821304060bfc33a88350a72000c46d88791bc616ea005c01d01220dac1b6800b0b220b7410d83050c5a0b7c2f38495071612e426e84eb1072500c0e6812302ca144c34c8ed104aa19041a2c1a919c6197c48d8a988437002c2c882dd0bce00741c58345069a0d1410d801d0016164416e85e7092a0e2c25b84e10052103c25344e1812212dc1a281010436007407782f90016164416e85e7092a0e2c337866101e2129e2d482550a2619021a2c091003a0db416542dd81220dac00585910cea0d14182862b05ba09721a2c09105f2007433a836d06d6002c2cb859104360b2c1c58219020203e424a8345005215046fa840f0b52090c03681ef013206f42298812868b03bc080831384ba04ce33e813300e616e210dc4dd00170074048836d04da086c18282df05ba18ac310862d003a02441b5866f0cea374400583030b42377433a87a7097213bc43c80490aea47042e2812702a50c0e2c4825c8017024433a836b04360c1431582dd04ba024433a8589003a0db41b5849504360c1431682dd05be18ac310866f1ba2231c181838b0972137c43c81cd00920b3c75e897700150b3e26f82ce860712e426f8879039a24dc0248ed1059f047c0518f5c84370074048836d04da086c04f41e58132223416781e504b1086e04882f90982168425b945881e339648ec93ba800b41b485080c500090246048801d068a024410d84a7003a03c42ce853b00b213842ca859b118e163c1c58d9107a60f440b180ff09e237f418193a5049e0b440aa854b062636fc6d885db1b6d0c4e2d6831310761d5a2d6cc5518b9152e8c0918508363d0a29dc015004e00a42df82690b71129e2c7859d041a422c25344e1803a166c7f880590b7e14fc36485b487c750c48e4421b81220f8c00e85ad00b203c41c584e10b3e164c10d44e1803a0e2c27081630b5a03c4048853b0df2165c07f86650f0e4ee229dc5910a76152c11b84f08b6312ec3d045ad805203c429f84e10b6a1e442e182688a97005401380230b0a0cf43108ecb09dd1386364809081e3024400e80f1068b0d143f7933081e3024407883e387a2364209bc21528b103c6078859b0122244409b4309987e328c1ba8bd0826f024409b80f10b2206f42cb80910612480c46d8e6d01fe13843bf43099b2202420dec0990bd904ce2f385b10b5a04ca078c01d0dde03c41c581630bf503c604883091d9618ac31686ef01e2164c21b85e707c61fc41a240f181220c24a20824f003a1a24078908b216e0e2c37781630b42364479084df0dea19dc95485cb02a617940de43d78a7e514a184c01d01224cc41a28137012224442a58765002a009c0148091003a13bc07f8d911f360c0c18483d7109e1dfc31084d91ebe068473681d1032517ee2fe85fa86130c2408f8d2f03251d96048854b1222024437cc20b0b41152e0488911003a009c04882fb09de03fc6c88f9b274a))) (q (q (ReplayFast.packedGroup 6 0xd4404880591fe2017c1a78127012a36bc105825b240a515a04ac127003a002c1a8809100b23fc402f80951b4e30f45e78d9b0c7e06a4565920504b6177c78941a984c60adc3864095803a002c1a8809100b20252093c01d00160d44048805927023282048c01d024e017c048920504b6002c1a8801d035208346d78c3d179e328431f91990e0a1c2437e879f29620ac47f0420d8352017c048920504b600741068241187e1f7c5e84241803a017c048920504b606a410691a724261e3438a81fc841b328c5f98b810c6642ba0d4c00b06a206a404a420b98ba26ac5f481b30e0246620d4c09100be481412d800b003a0d3c994852126764bb43ef81b312ad024600e8091024f049c18491131ee1049e09384ff04350246005835101224d0a04ac4ff09f2348a048c0910b3a017a048c00b06a200740d493970cb61e0c3ac809500be16fc1a788c70122082c106824104da34c4a828da284db00740058351272e196c3c1875906da0d3c3ca850701fe3ab46749018848313fc715897f29da252a106c65b0f061d6400e820d09fe541464d420d803a0ba4639420ba72e196c3c687151a6e469c67081fd854e0e5a0d4c58f00bd03ee27f8c6a81d74e7c645409580160d4400e805f069e163c9639397012a19643c1878d13f227a446988270d161c0c38a87b9244d0256484858717064bb4776405b9d9a1fe420e805a80bf002c1a78351003a017c10a809500b203ac6e689a719762f946e9863f18b216246aa8fe120ba1e643cf81ad0e061c545278fd906da146c57040eb80be166402f820b003a002c1a8809500b203ec00e838b00160d4404a80591fe206a42f38d5501d6094c15d914681d701645c58c670c7e03aa0d4c58900bd05be67f8ccf088e339204ac05f003a002c1a8834f0b1202540b78dc7134e32ec5f28dd318b218ec0d481ad03f906a6a33905d0e1e17343818f5b0cf505be04a801d00be16249cb86590f061e34381871502de316c65e8be706ea30aa0b7c01d0016017c2c493970cb21e0c38180950716166409b85330b8209dc129834f02de0bfc8d385cd0cf6096c10582ff178a0c048cc89432986277a0b7c6590f021bec6588b8917f63e1c1c082d9061e158c1539144812b00741c5805f0b32162409b800b0482094c1f28351069e06a47f880951a0e31746e589ab197e2fa416c864305962b8c136825b06ba1c1438186fd0e5e1c3c1888399025e10842438d46812b0074005835103523fc41c5805f0b32162409b824104a60d3c106820b096e02540b782cb857a0e5c87c87130d2e0ac4372416f95b227042ea816e841b3fc46338cb30baa3be43ce8697104a31e20d4c05f04160b2c106801d0016017c2c493970cb21e3438a8137069e12dc04a81a88597083400e800b00be162409b834f04164e5c32c878d0e2a1e048d287890d2e12dc04a82cb057a1b9496093fb0baa2dc2165ca6509fa3be4a6189bc841b007402f820b13f107f61058a4e81d711742438c7880bf0b2c00e80eb00b2002c1a88d5507163fc42f3834f00be07f410690ed04e21054173824104ae44547a180330d4e019a0fec05903f90bce0be86c284c30a842fb416f84c225140b78a7484c30df484d87670f3a06b434b86e5125105be0d6866281d70b2c02f801d00160d441a7816f03fa08341b585c301d61f2496341fd882a0b9c0fe89a719762f9462c8dab09b638c46b641fd9fe207f462e8dcb1b7e2b8c65f8be90a560af49e286430e1a0e5c130870f0eb21c0c82a92791d6a23c41e681fb08ce031c38c41fd9fe20bd417982f705f218ec2ea8ef90a5621a43cc879b0f3a11743ac87550d2e3ad42b485670dca010423381d7014207f4370871e85f32f6c56c82d9057a4b047ea870f0e060d7c2798d8885ef313c54485d51df21d4c37242f38c8e311c1798ad085eb32cc6558b8b152e2ff42ea8ef910d20b643cc879d0e061a5c9af835c85e721743cf416f8cd2002c1a8801d02de170c34493ee82df0b2c9cb805f003a002c1a782f305ee05bc4d48dbd18b632f45f3800d247a0f9442d8a5082df007400582cb272e0d3c02f82f305ee0be417f82f5244600345e287830f1a0f94381871510b60e5c15083011dc60d840b789de860325540d689f085f32e245fd8965200a136c64342f780160d3c00e86590f061e243c0878d0eb21a5c8d2871505f20bdc295854907ca216c47181a98602299449b888303510c061cb8399057a24ac0d689c285ef161c17b42f9803a4d8c77c8587001a119c10d42f589b62662179d39715320bd417982f885eb4e5c79882f485e70c0432c878d0e2a0bca180cbf712c22e1480284db19050bfe1bc837d16e90be66268f2b17b10bde656937515a50bd665a8adb1b922a649ba42f3872e0af45378f2b15090b2e2c9805e84ef48e46f385b484db170c834410d9406228203bc077025a3ae202fc00b06a21684005825700160d3c1a8801d00be0bcc1b684ef098209b202fc00b048209341a8801d0d120d3c425810d04ee03fc02f8e731f36138c31386210c5613bc8da85c305963d240438e8485973e4c2c24277821a002c1a8801d07160b2c4608689093219da086c00b049a090400e8351069e04347cd84ef118e09dc42580ff00be39cc271862705a2188431593430cba1e3438a87890e621e0c38193a502aa0f941af915f0f2a) (ReplayFast.packedGroup 6 0x9b607c85330cd251641f68e1f07e61f84468859507de09b2077c0ef0cfd09b6511820d841a1dac2ea8826841b202c32b87890d2e1cec46281dd0bea0c1c4ea420b8f061e2438187310416237c6148c0d18a230748ca8c3e84172cb45b08b47167a46545ac4177837e21b206fc36f0582037c0e29463234503e607c839a822f2bac27f8af081f303e408b805921e6096c31c86590f061c0c85d947e822f1f1407c85c90cd246d432a85950d1251643e280f90a660dbc2e484b7109a096c31c8669236a19643c187030b2a1624160817728fe0b641b18155031a0edc08b40f98f8a03e402c8369001618e49a082d30cb23d143c1934d28fe0374379870304063f6c0aa93a50b12185c7e288268407402455440f98406516429985c10c721f142ca86590f1a1c54105902b0b1205dc06e87b701f2097404c80a3270639b47fe818b03564ca4a47933e84071f14101836928b214cc2e086690b1205dc3db80f904ba026405193831ffa39b48d986f512b6211c00c83b704b1082e31c86590f0246943c486970f061c0c00585990b1209b4105820d1642298459e89c7165909b65b1820d161909261609286846b30cc27d8c1a842b32d463d8c69287a3222109cbed17d62fbca1e8bf6841b3e1c2b08ee284172c3c584909b15f5080e2e08669129106b6058829e8353172414f4137891604da0bbc5c10a663764446413799e6121c69841179bb6096208ad0590d5904068aa915908363cb207cc25d03d62232078cc6d1cc231aa077cd4d0baa231206dc6690e5503660428fd6813f099c426409587aa005a02fc0210046150a00ec5390f55005e8eb8e5e8017017c00e87d30352005c663800a812308d40bb806c80f3024c036401780f2005c08b40798352002c048864b00f20b6c07780f928d608dc0d4800b0122192c03c80f905b603bca35822b0202166c725866f0b3e03c412184b7092a2202048c017268501e604881a900160b6c00e9217232e19bc1018215042601e43258237065e426410640798352002c0489197242e025400b94bb00f2085410982030cde0b6c001820d07ca18c42ce8a1b043207c410587570e1606b4124813701b61fcc69d4095803a005c0d4800b232e085404889f91aaa179c2d084e90f0a144c0e6898f012a435a048c091002e167c96340918122166c04f811481230454080801d0352002c07c80ef01b219f4a5d80910cd20b6c13b820309ae09b431742778cd2002c16d94bb1c9619d41328b9104db192c2d042658456097208ac1a9001652ec0489217232e19d410182130a76045416e424189161dc2111c6290a7e420a03cc8f30fea218440888a700f22332105c54f25f214ac6e141e59f6240520d6cd1509f6354a0cfcdf507aa150a09bcdc31ad6036c75a4017802e52ec02f40f58d3a3042073c97712dd005e00b8589002e017c1d38675042a0b6c19d9197003a06b42ae93930c3a14d409b80f501ce00ac84c813d066104de00b821500be0cec09b83a70cea06b49c9855d0b3216548cb82db1cae14d408080ef033d06b600b821500be0cec25b9196833f3e4429891d901261f6c036830c826f005c02f8091842a0cec8cb80f9042a0cec8cb83a7026e166429980530b2a387c33a801d07da3e443db809900da0792019c03328d1005e048858f002d05de6fb832e802f005c02f81a902ee137c39a801d09b6288c50d934913f20864319926f07ce27a44828a45137d05de00e81a900be005c39a8a23269205dc2ed8826802f005c02f81a9035a082c0cf865509de1674048420b8426080c33482db003a19441118333065e14fc08d90990fb906b611b8016833f005c1098203012203e427482df022b0fd446d887907ad005e08a805f0352465c16d8e570cd20074173819f020203bc468867d0126026c0e48016833f017c0d4919701de040400e811501b219f416d8e57012216fc0d680290456067c2da845301460e3419a41ad80be06a48cb80ef0202007404882db1cae16fc13485b9033f17340bbc80b0caa195c3c091a513d24cfc4fc83790d0104560d4805f01f2465a06cc09b21321fc4090948c811b21a4433808c8123017c16d81a90122193c11682650cd214e43178f8501f2485c4c68675106902460d4805f02ee080c00e8213012207c439a81ad143502460f8873505b619a408a80d901de024446888970cf902464fc880b0cae1e048d287890d2e1e0c3ac809104164872048c55124f21dac34580910fad036608a866903e21cd490b867505be0f9418980d91016195c3c187890f021d6434b91a50aa248741058eec81b30364258411589ae1cd416d80f9242e19d418981150d1a49540cf948d04b9082e120820b188a290c52289a084832904620899d2a0235820bbc05f03521cd400e81770caa1dac4fc868b057a0e420bbc05f1c9619bc33a81a9232e03bc080873505b6007409988d11436202c32b878d0e2a1e2434b876b13f21a2c37285cd0b721b2c12d817727ce32da0bbc1fb0f1a1c543c486970f061ba415e919b11d24f9c13e817708d601f434986b2841b26340018ec923ea0b3a06cc4db01b1082ea1485d50dca2a0a0d6c1ad0cae4c143c1878d0eb21c5493c8dc51b82312c56a91cd195d06b630787fa83530cec02f412785b20dd47f9409188ce466a02fc05f0b2a024204ac1b3035a28f2048c01d0016)) (q (ReplayFast.packedGroup 6 0x21c61a43998d0a0cfc1b4950d0c960c442cd85c3092a09a428983990a37205c0ee85028a2b144c76889811e6e431c85386e72049141640b8df30ffa07744dd8fc086d70cfc1b587c48a074504150912e846308c414d44fd918a121c4ea43fd9b06423c6c18f8d1fd10efe1fe83be89e70d9c1d484e089e3172429b82090ab91386867884889af166426f85c904223db411590f3042209b413744c592c60a521e6c6510799130e342820a8983179c94340ef8a2603ba026c04d122d06c62a981b0896353a425c44998c961374188836308bb08843e3923688a7192c26e8311044237940a94447832e0e9a1a0c64f068110862808dec883f46ac11243fd9c2e0ef21f7c387023a0cb21ebc4cb1c410f361719496877704740cd93ab23850e9e09c91f502410e6e289849511b612dc0908ed101ce260486a90ab20621b9c7ab439991b639b425b8e84872319a41c8823d117e5114199436b8d0a0dac1b48ea306d9032e1b482c1058e0ea41c88225249a032c7559388869703f41a584b887230b0416383a910ee0e7a1c1d48d04c90db6a17939486d70da41c38fec86c7192c1b0c6290c5a2e421afc3e7279e54121a6c2e301920d321a8c8070dc90d3e2818dab12a6340a1a6c22d240d0d2602882208683481c064946a82330b8408c433b80e601bc14d43358cd21452198c08702a5084e109855086333b5c709431383060852035c0731805015e043820f00d60fc407e805686230094170822b28d50c3e14b8ee104b10c36379870303dd0c26972951c822f002c08b430786d201c4423876c86031a1ca8842ff8cd20ff2105c2c106d20d4c10541ef86b24f4446f4117a67e0bfc08b84ff09f22e7c0f78c1085ff045c27f8aeb15fe0bfc76a41efa4261e0437d87830e060c3a08bd2130f021bec3c18703060e045c5d0830f1825045e08b81ef060e0c2418092130f021bec3c18703061a2f2c61c830f87023d1c707430da4261e2434b86330a8a0c340ab85d910490c363d182e9061e07c4107820125fa0f94186430f85d2170c3d182c106d2274c14b808704ce10dc186c7af0cd2195425c84db01da19f4172862f0216194a184d3731a590c1e57892130f021bec3c187030c662c141c082d91e4d0c0690987890d2e1e0c3b4863311210bfe28584ff166107be9a093fd0405045e174836928ba1a1c16481170b8e5444888830702c5045e174836928ba045c0f786391f8e0c049fe8f97151507be17f8af8822f16742a282e906d251740ab81ef022e163c7c392130f061c0c319830926ae3e5c77a8ad486132ce47ec8a5e822f484c3c186f3022e0c245f041efa4261e0c3ac89db26ae07bca0a8a7c8613151408b912509fe4d5c5344307a50e4a9c2c785ee860b14ac9234301a7fa2b7a17fd3fd14ed0be66fa87c685ef1e0c3c686f30e061c5426242f5845a150a174c00b0596141451192130f061e3459a89f913d21bcc381871506f213142908a1885bf3e841bc82ad234d0b762e68824859f0a8c8f842cb87260e0c36f426d8cd209b2120c4df048108d60d18234856b13e465b423b8cd20e34051838b045a17bc935823b24c60afa145c6691ba109f607688b484ef002c6f5424189d6325211ac3191059085611b874684270f9400141ef86d2517454340f98b12027a078c8170515030e2bd8732813f166404f80c328fe05549948379267d030e32a80f90cd209b427780c301e651641f98e1f01f20fb43f0809f0caa165434486690f9614cc2e0826507ca09b400587b704ba03c404c80a303de06ac7fe82b481e3202c32c878d0e2a1e048d287890d2e1cc410a80f104263fac11a88e904ee29ea10ac215110e504c4748abd156650f455240f1aa2642e413e82410baa03c213ec4fb18c231f4a1e8c8e84ef2a14109827d0be6209413b42b59cda062a109c21317f509f613e85f925de084c15e8a8484fb309c626918f181109b670f9459119e0702061c09f04da16543b589f92692030c51b4215842a32f213bcaaf285229f2120caad182e2cdc81f8c72841b0da41a0820b838a0f120d8c629036212e204fc599013d07061f983ed11ad03bea0193530901027e07782c1013e162432e87830ed24cfc9a6882728fe176c2978fcb0405054e00880fd1d09041e1db83a502c61f2a077c589013e03e4083836901de172414b829f1dc20cfc12c8f6b038203cc0e286bd031903be083865501f2054c338866b112e03bc2ae86290a6a12e464a80fd01da235a077c0ef0cd60fcc1f687e10aa6234427740ef86d203cc0e281930b1a03ba0a9c153013e041c1b483bd06e605569a6933f1e9a209a083c09f020e002c2ca865d0f121a5c59a876b2692086451189e90ba218cc2fa80e7293e0902083c09f0b2a0e4c26f880b0cae1e243c0874b0d2e46943b593490432288c1c185d1020e343c31e8d28819b47943b180cc82a70cfc07c40ef867e09644768152813f162407c85330cd251641f68e1f07e61f8446883ef0b8216543db809f0132028c15a82c1111a39b40778ffd108e46ca077c80b0cae1e2434b876b0bf2083409b8a12813f03e419f85950a6619a4a2c83ed1c3e0fcc3f088d107de0f942e0800b0caa202c32b8781234a09b41b48277013e135c01580ed09de1a34428815506e6082c077868084ef17042ca853328b21edc44680a301323ff413286f51b25) (q (ReplayFast.packedGroup 6 0x2c59c42058796118c96a93d900f9056600989d68233177422640ef823203bc19f84d6823303bc2ca85990b1208442cb833f092a0562077c5990b8214cc70f800b0cd204640658651119e08141368217095e03bc14542059c3e002c33481190196081413641198b2e0cfc08c85950b1209742e09393040a0bc43b081598a260562178c5131c16145c0acc09f02b109762ca85890b8214cc12e41198b8214cc19f859502320c0a077ce1f0b32002c33480cb0b1248e413682171066114411b800b0cd2387c065833f0b2a162407783ef14760cb419f8597001619a470f80cb0b2a09b40f884950a660414710824f102e09440d584b901ba386ca5e82f1125d107e01587e1280d03be2e08533067e19a4014912104ba0c7c07741598f0a0d3c8b840df8b1243cc44d82c10422037c0ac43ad86e622f21cdc2d306fa4f0218dc31b29d50e6610880f8872307e45f086f70e9249e21c3d4ef0e9d0e0e66084ff19a90dae0f880f886cb2ba40fc8a6680f3003c03c43639a0e319c1bc8c0a86c3341c5958c671db6302a1add4911621087610d8b3c84130874104802a86a724ec032433399b633c46838c67181614347e642398c3a18ac11c948c85af04bc57a42cb91d612e2163c11700b109fe7998f3709ee3bda132c1df0016088210ac35324cd07560c493f1093d062e23491bf0f2d062622d925e83031c5c24f417fa4da496c25e89391cd504eea1885ec826f50c43b1410da8623e6207acff91e0e04b482240898822103c04c943880ef3bdc852841b214501767dc8ebf08363ef2026d4b502061f8466f400589de164400284ef06c6032c02684ef0626025c6fb836c809b032c00284ef01ea166c026805d096e04dc332836f066a1254086405d8c9601741b788c3065a0ccc661944526f101762cd849900ed0136065800509de03d42cd81cd00ba12dc2898495009a205c0ee808910fe17b40518244826f192c188859b069201de12c85c500ed0176065800509de017407ac411014601de1c6836c80bb166c03b400586ca001411580cb045a13bc121823d046e017407a80ed01fa00ac1b784950c96013409b84b70cca0cd4229881722763964a8a831f054a3af209bc22b01fa1ebc1b7808b01c9043640b845281eb0dbc46184950a260134a578fdf03ba231427e813680bb090c24a822d01ea52d4207805c81eb073403b840f2a2a3b440264077839a1254289804d00ee077479b9025017704c486340778a2607344079035112a01dc2d38981115228fa03bc9251e6d001611685a10c96090c11580cb000a18b43d794210f8a03f402684950a2618a411684b3102e114c0ee82651fbe19d4461405da5d62202026c513092a039c4c09170800b08b42d0864b01961f14086813b0b9605a424a822b04d208dc11e82430a26114c02680fd005612dc40b913b042a19944558e592a2a02ec33b831f031205fc00283952651013622985130b42192c09d85e70b9605a424a830b0972500c9a98665206a19dc03b880f009a39b40c080971bee2bb41cd80f500ba0e544e78f2303aa427a026c18b009a22fc76840778a26179c2e58169092a37bc223948511ca0134002807726522b341bc947e821b08ac134822d021a125411e82430a2609fc25b851a84ff08ac134822d0972236c13f82c71cda222c02781bd044616f2163c22d03163a1445f92d70cea0e0a13fd4311bde50fc2f68f5d291a16f2026c49501ce013489f86151f79085628985e72862060c7cc84110a0904ee17191f880bb01743938f788197000c2cc80cb000503be1088f6c8197165c2774089a21a0ac48ba400381de110c0778593000603bc044833f00ae0b5c09d838701961f1209dc33f058e0b0419688bf02760b2c1b480fd27d5022611e800381de167c19f800304b207c428994490f0a19242d3880b244e0d6c0448c4880af187c1b0400386d60c9c18f822b06e603bc2cf833f0b3a000c3e280fd01da1ebc06d805682ab4ff47e3405782aa09fa001c36b01de0cfc0018ec7070e015c1b4818d083e0b5a02bc33f0726495428a400386d60c9c18f822b01de167c19f83ad0006015c045821484ff179c289878504fd015e6f0859d00ae46cc07e80ed0f5e036c2e540578a260e42001c36b075a0c9c18f822b070e0dcc077859f067e0e648d9845d00ae170c3d780030c5e0fac2a1445d9bc2167c19f859d0a264d0c2818649118a3e7c99f4399a3ca4eb43e18399042b08dc4e98214873337841c8c2e90f0a140a1b5c0ef067e09441c88e6f06d60cb21c8c33f072205dc3e2439181de0e6419f8391275652cc128823705ae3c7c0c191e50f850e6619f825107224eac115845d05ae38246f0820328e60aac3034391867e09440cb812101aa0dae09d82d6865711fc39b42ef85d24b1a14ac02500220882149cf15055e3cb207ac32b074d03be277833f0c960c442cd85910d0a0dac1b98387052a0d8c3e28369236654340528313072209bc1d3833305c60e64160825903e20a4c24a82d10bce144c0778e8501ba114c40b88ab0a42169c74a82ef01ea1bc49568f0906b9148688682a9225d114e28985e70ffa07748ba43998b36172a1c8c369070e0cfc32585c308a60e4412c431380da00647dd429586d60cfc32583110b361644342831f048608dc11e94210f8a0da48d983c5073209bc85482950626) (ReplayFast.packedGroup 6 0xc2421c80b121ee06947d180ad2216033c88384af0806436c43786b30e8a1c8c05c910e88070c240198e5b270a10e402484cf098e0f542aa862e861306947d18f15061202b488584af08065472214c4bb283d100e01786a10d524a643a2807d0a021232184c033034a3e8c056910b08be4424234890f220909d622f890f2211077e04b8e190a8e01f20d2c0ad221600cc0679107014e3c5405490b3000202ac87b8099054a398c8814001897613440009052823342cc0d28f14819f00cc04c8e5b099a10bc4af929c8067026472d8033019e441c217811928ea104438391da823310bc26984c90eb9033e04b8099015a442c886852321661f0c7d180cf2212077c0679109012e0264056910b0a4642cc3e18fa3016a43dc08c827104f209d486d90f120f614c208cc097013202b4885852321661f0c7d180af1e2a12bc1849316819f02b48858523216602d487b809701321f0c7d180af1e2a12bc1e7845f019e363c35786ab25121c5c41085090895033e056910b08be12bc138827904ea436c8788e9b0b461134214873880674434067910700663e8c08c90b3015e100c2a49108880702bc78a802f015a442c2578f6f03bf02b4885809908d2140a08cc119015a442c25784031e2a02c487b82a121e2124c3a0873f25124a5494c81df22120f3c22f882125aa12f428d909683bf02b4885851110de436c0ef8ee48a2311a435a83d32209124e25780ad22160264246849308be17c428b9108880702b488584af08061d04235848c880701840d584af015a442c04b9289255e240c09493450262400c12284bb283e062e25b9104823302b488584af221e0a9c87b80b5016242cc78a818b22120f3c22f848d0e821cfc20192950231062e88782a721ee02c478a80b5216612bc056910b012e062c98587410e7a4abc201874d120617842888129268a04c425d8514831702b488584af0132175c0c585039eba4412201c4af012e4a24957840327c6240c25d9053025204c428a4033819e441c05590f70a0614c488480a71e2a02b488584af0a9600cc882454b806a5012019c0ab21ee14bc0279109014e3c54056910b0a9600cc132c2870ab60992019cf150066436a2a5c0ad221612bc34f86a924b61d1498784930abe17c40de45178d6a22642b886c48a0702ac87b8099054e0a8488790f10b66375a067c0cf221910a6957951c819f145c056910b095e025c2a587410e7e4abc94a9299019e43dc05580b501623e8c8598f1508be3864481900302524d1426a8244819f12bc056910b1cb60a9415382a12206443c878854f1f46117c43790db03be10a488280552a3a3c5405780cf0a0642ca214c49f1c1a13dc0b488cb212d033e04c809307a210a4015840d23c615f4067454f814e3c5488780ad2216490ca3b91048a9712bc056910b091a117c22d8fa3220a02ac87b82a72486443a2a4cf15005e02b488584af1321151e08a9002895f151c20a80ad221602642a492430ae6441425792390162029c8848ea921ee3e8c0f686ab0e2e4c342d185ee8a93151c056910b0132443c2a5910d0a9e441474984bb09aa414c2a4853121ee02ac05a8fa321664d14291850502e638dca5445538566440a2a7c54b221a02b4885841d1e2a02c405380af21ee3e8c85985f308d207b429193f68a9702b488585471a72441420e8f150a9302c426b4547882a02b488589b5220e02c420b90f7220a14ee05c8531854e443a05cc0b121ee0a9488180b9108a443227ec5f1092106d60a19052817302c487b80a71f4602b488580af216613f40da86b30e8a148c24885f1017106d6056910b08be06d4884452f854243c227ec04903da117c88483d309fa14120f6c86f049e436a05cc0b903da442227ec3f50aca156c86d41ed816243dc0dac3d305421ad487840b9814e3e8c05890f7015a442c04c8e5b08be0f3c12790db10de1aac38b82a1089a43c42d185e9097e12cc2b540ad815a02cc7d18f1503da1ab40f684fd221e02cc05b90b3015a3e8c04c869f0e2e02e420a85312006148425b91050bfe15cc21d92390bd20f1c88485a308c6113205cc1b5017244220dac0ad1f4602dc85984fd221e07b429890030a5e10ac9f940b9816e42cc0568fa303da14c480186a50db6025c05c81b5022b05a40b6924f212d02e605c90f703da02cc78a80ad1f460adc23281148a631a9436d86a1253205cc7088e188a5f441c0f684fd221e02e487b80970d3e496c15282a1220643c429784bb24a644340bf9053027a0912297c3ff10420f1c35a910883db02cc78a80ad1f4600bc05b90b3017243dc04b80931cb604a49a281310932400c12280c909761354883852f00ce1a7c92d82a5054238a41ff910321e244141e383d703da014c015452f81663c5405b90b3268a025c09481312006091426a8521896e20020d2c129268a04c426881a52005146e96f90528a2f46f48844515848a400a282c4b72005140e70c900289fb02e426bc2a721ed12be78a910b136a10747229104893342cc78a934502620a64801445d867e54340524453838a01b2228c5910b3622f42f38248888f1e640d5830c87df0a7c12a8253057d08ee313861b04924a1c1c6838b0476094c91a4303a00e48a2103c0ff040d0bc6338836f010a3fec9184261a4961e7434b82611e250a2e19f926684bb362427d8d3a842f))))) (q (q (q (ReplayFast.packedGroup 6 0x4a401d9105005a414c00c8274805b013401c90b3025200b401984ef032e0494734836c806700ec21b9104805b13547d180392166065c094802d0532400c01b9471212e05c4026811f002212ec2418001220e00cc884900b082a01b44da4033807242cc0cb8129023e00940198197023e007c1d490850fa100b67d1803b220a013403380ab02d2400c01b84bb090600e485981290002006426a84cb220e26d48059109005a39a435b9102805b194401c90b31cb64cac92c802d220502ae1e680392166065c09480011cb607241d4910329ee0b8415590f104de09a42e1882a80cf00ec0c5404d8076441401c90b31bb60132028d13d00f9013601d910504b2156c02a8f15009a3e8c01c90b30252000421b84b7200604b4829819700a2117c05c83f480a300bc03386a1253201f40b481ca809b120c01c90b30252000472d841500323c544da83d1096612dc801812d20a6070c26a8050807704a4000803b082a105c20e91071e2a01b412a801521ee10ec298403b9f46013478a8469007651dc7b786a1253214047064051a3b6103a026cfa3009a0054023805121b50206a1f905280a311a401d844304aa43dc43786af0d661c743a28723221e10ec0509106809b04a402640398072414c094812b00a2400a01cc0391e2a04a404080ab2216000400c9105117e12ec75b8443049e09548838f6b21b643dc7d182790d2102ae040807100723c54000825521ee0a948818e250a61020601c8f150252000404080ab00223972056c00101560044036843f2216105400c9105212e400c0b581ab221a148c0588fa31af6104a055c4432606443480180010032441401f909702d6396c7b58fa3040a442412a90f7054a440c0d1811f02420f5c2d78530810304a4028c0391e2a0114026c0011cb900e60d5812900c204c49a29003019204648868039009a13547268121117e0d0405190971be222ac2089105221210ac27b95172215013603081ab023244340989003268a0324094910700a2425c040804d096e441440080350792002c08194b500963e8c0b682050e4211a488494dd2215013625b9105006a05a40d191030146425c88681ab009a3e8c0c7820506de1adc8089108810301840d591070262400c9a280c90252048425d84b7220a200401a8e831c5101fe102910880a301840d58119007244340989003268a03240948001033a0bcc7d192c3117e132c25d9471033a441c0648061005e01fc8848051096e0204882882108c64192028c4bb0ca201c48838e5b0156475c02887bd111209dc882880104e226c4714407f917e132ca388651033a01c40648e5b07be278403f80ab9cae057a03fc8bf0976067400084b701024414714872525323834447910a807301840d581190262400c9a280391f4601fc19082e1096e441405592df212d02ae017910d02da081488480338066440a054c2b3221d020625b9105005e018420a8801083a13546ee910b1c0a22fc88494b5212e05a4102407f80723e8c03081ab0262400c9a280c90252210c72684bb220e14840c5806987923c3c1ff403980c206ac0989003268a00e4026c1a322061adc152932721ed00e6025806f0c5618849a280c90252396c24c813906420b8416d84d52206040c13e8033855643c4016c2b31dca443a000c093012e00cc310807f216600e47d180a71e2a00b40b48001025204c424c900305b6012c026400180723e8c0538f15015643dc000910d00fe42cc056910b0a4612bc03486a50d521b6c3a281bb05764c2a016c0391f4602ac87b80a71e2a12bc04086d9255e0a8487880a90d822764032910521b600b413240a9806600e47d180a71e2a02ac87b807f21660a8487881eb0152034c04b81290262126480182db009609a40428102810300e47d180a9015643dc0538001221a01fc85980ad2216148c0198097037206dc1ca812922060c8424c40398002443403f90b3015a442c29184af034a123439f874325321b6c05a81b900fa00e401790db1e2a091c87b82b7010102d605a900300fe42cc04b8114816b02b48858001221a01fc8598523095e00dc0b980b1220a02d49ed807c816b02b4885809908be3d74884407f806601fc0f0809701321f0c7d180af1e2a02d487b80ad221612bca8e86a1054e0a8494c910f21e212fc13485b304e2363c884407f812e02643e18fa3015e3c5401780b521ee02b488584af21b6547413c86a1054e0a8494c910f21e2363c03f85112211070e06984d5287d02c623493db1c1902a6056910b0002443405490b30a46029c9a281b70db24abc058400180024e1205cc3d3221100060e18001099a441a000c001220a029c7d1803b015a442c23484bb283e1c9494c80b8838712ec0009105015a442c78a84cd220e00d42d540b19e2a12bc0344001897600cc056910b03be1334268910720a607b40588f1500023dfc85991df1392425c2f181c3038e4372058d107016210e429d90f683db09d405781ed216509d678a812d0a09077e88180930132077c85987d5019d077e88181df04ea3c520f6c12b0a09077e056910b000313340009106834b02b4235910a8173029c7d180af03be42ca019c033034a3e8c18480b9220a02b48858469016243dc2578403221e1c8c39f929903d9100e13a8845220509d605880cf854a43da05cc1a51f4602b4885803304ea) (ReplayFast.packedGroup 6 0x441c019805102e605c485990971bb63c544da83530d3e0064829817f24ba443200cc0d1287d001e01a9003005a0004034804f247e05a400c8f150062001c20a80650d42490427480e3017e030482988bf212d001e0008007221611b424b4007800239b4027923f07a60eac2a280352006006478a803102d201a40da910704e201d4016841b00ca1a8492086dd01c602f4003820903fe436a00cc0011cda10e400c83ab09d616242ca82110066027c1a7910a837705a474441b98e5a01920d2c60b0bfe02d2028d10b006a400c01b802d00a23c540d291090ede4b620d2c0511e2a06948858035200600dc0168009036a26d40dc4051834a442c01a9003005a000421c8ddb003242cc0a19053037644240e1800900a1070e01b89d080a301d4028910b0a46443423b9399212e070c24284891999070e01a9003006e00b4000807d1cce3e9c88141bb88be14942c041a5a21600d48018037005a441471f8e0d1e2a1abc94486b901c600d480180bf0182414c84b81431d6e22fc214910680a317c48858035200600dc00081a5037612ec0e1910700a244146ed8019001242cc0a1910920a6117ca548e8100f9070e01a9003006e00b426a90531e4a033a0ddc1a50be2442c01a9003006e06ec88384311bba442422f807d0d561acc38b87450922070c6ed8d392166148c88641c388623774884910b005a441424f8513221a148c28490b3029e25ca0ddc5f1221600d4801803703764414028c469082e01420ddd10b034a00d4801802d0002376c00c90b30286414c05f81bb2212117c1bb41bb834a10e402483d31df906968858035200600dc0168f15034a06e62358e3c836b10946ee41a5a21600b478a8e3f220a396c20a89b5237a442496c86af24e6033ca0185770ada162c088c3d109de12cc0f3862e819f00d4801802d09761354a36905280d300b426d83ab09be16548168068801346f40048033221500260008009034a3c52004c1b5220e00d4801803707a612ec0168f7f00ca044434f925b07fe00240dc905309a2443406790b30376380c84b40cf806a400c0b98523019d06ee25d83d3220e06d40168035200600dc032869f24b60ffc00481b920a6067403a8001028206ec23c80a48377443c2a98e6909ad06e60168f7f23be39ac7b1910c836b120c00089b5034b137c00c418b806a400c84b81711e2a00b48828e3f22160626236843d0ec5061625d90530846441c3f2854c82db00046ff90fd0c25052e01a900329521afc94c84651c3100ce23680010065018e01a80632005051e25d84bd027222fc829413da0a602fc7354139897a06d208cc035200600b40cd81a12166425c0b581b6822b2bd47248188821f002c08140cf805a385448140b9805a49b412592e325a60dfc1858389220502d626b910e815711fc05240a19e2a00b43bc407f8296529a034c0e7221500d603f8069221602d4034910b096e4414055802d0172137c0a58f15006a2bd4350871b01420fa488383cb1bba442205cc069221612dc88280ab005a0004a538f15006a2bd434f86a124da1c6c05083e9220e00241e591091bba12ec26a810f20a502ae0008417083a441c3588f1480ff01fc25b910500d2442c01684e909b6119c4b9407f896e4414034910b005a12ec03f8415085e441c1e480b508863c5401a80ab15e902d625b8467220901fe25b910500d2442c016800100fe441c3588ddd1e2a442420e803515ea116c1e580aa80ff12dc88280692216000420b83c900fe03cc09e814702961b0c82990b31e2a3e8c01a82d708d202ae80686a080ff00b40008e5b12d213bc07384691f46012c361950b24e101a60168001096e00e46ff90fd221a532440081dd09be115a01cc4e909b600ba019c43d092d00be016851313024432016c0331f4602ac78a802d221600e48598129000200bc0e583c3032e4434829807f082a10ac2199107220a12f4034407f807242cc0008129005a442c0178e27039500be0b48039216600b48858e5b016a05e40c29097096e44146fe843d00663e8c0558f15005e00b48858001238a1274886846d00fd02d601c90b3005a442c0558f15200604b4829927d06d200e485980ab1e2a400c0969053032e00cc9198190815700b48858129086a10fca64814d009b166c24a4033807242cc0198187005a442c72d804d00af37f424a404d805a10f48854033807242cc09480010396104c78a80392166065c0269052805b00cc0168039216604a400081cb039a066488180571c66033a02bc0392166000409480330396065c829802d1e2a0136096804c806700cc883802d090600e485981290002396c0b4818302f6400c84b80c101563c544da812d20a6065c0e880b1220a0f2405a910d0172440c08a83ff0976049402b84b8822b1c9436682b302b6443c27b87c308f2442205cc1970062061c2d8806f0252049411a80ca816b134428940b19cb602c43f483b1019e440a058c04f000239b414790f7051214ba055c02d0252019e2218f6a806700b4094803308623daa019c02d007242cc019804d8116400a01dc04b0306074c04791e680673c540199105007242cc094812d20a6065c26a842f117e425c20e8ddd1c460e0c884847b221a13dc673850d03a900ce0168039216604a472d808b200604b4829819709aa070c212812500ae476ca01402d8002)) (q (ReplayFast.packedGroup 6 0x1840e78035200600f49209299003242cc016816902f603847d181f301050186a4292550022114a021d053006a400c016946c807f00d4801802d00c100ce8299107000e442401a9003005a00cc01f8061104100fe01980352006002482980bf000e442488383cf003242cc0168415136a4cd4887803f221a39ac35f86c7252a4bfc22685dd080900fe00090fc80673c540049053220e006485984bb097a44340cd803308e226d2019c0192166066c01a90030062001c8849107079e00b4019910b00ca1a7c354925b0e2e1d14200844d091e173c9d8910e806700648e590b2801300d48019053017e001c8849107003242cc0168033221600fc88284631f46010c4008009221a066c03484bb08e101a671480618e52477ca36404380324744859403fa0a600cc8858433034a1252019c00722120064859800108be116c7d19105009e3a94736885902d2425c01a9003017e00648598007221200cc35f86cd02b613dc886819b0f8611fc88782a7055a43dc14190f08067120c01a9003017e441c00c90b3005a39ac886819b1bb63c544da803100ca02c405c869e803300d4801802d00020064019910b017a148c7d18061220a3a240b481b70db249cc0219107007e04f2021c0190066442c291802d017a3e8c030910500023a240b481b70db249cc0279271008606ac01a900307a20fd4a6092df20a652a425d8589280500fe0218033017a3e8c883803f136a050c7b5403f800e44241e792af251200d4801802d07fe00fc031d45f1e2901860218033017a3e8c00c910b0a46001c884802d08b6045478a8f6b00c2105c8838255049e43dc153910f28ea033c27286c70e8a13f423e4061891a1d0c36d80ac80870064019910b0a46001c884802d00c2441c0219105022a10c478a4061882a0184021910480c3001c88483cf003200cc8858523005a116c08a848d1e2a1d0401f928907fd010e20a8033017a3e8c00c910b0a4600b4000843901421b640dd81b6806700cc78a8043087e000425d803f220e381400a806d028605b4829403f8032141c01a8147097a04e404f4033887a01840198001007e200423781a5085900fe0198043097600d48828019007e441c8d78e04807f00b401a9003007e019434f8e7d02fe157c829806321ee01a4301876080d3443c2eb81a51999010e01a90030066441401f8007221200b4021905300d23c5404080a9220e20040dc40a9800211bc26a8e050822008c72191030ae602a2040c035200600cc882803f005a1054032869f24b638a4215910680d3010c829806900c7000415282a1054e440c878910f00e63892021c007221200cc88283cb006a400c01f802d017e52a470080631e2a052c7d1804321ee069404040438086091c86d81d901a1020600082a7221e11cc7274063a3be1a94031403381c6414c00c80810066105400391090002052c7d1940d092a125c16184730169020625d84bd0101038e019927501c6425c0ce8071082a00040528473221e1254153860b21ed038e78a80352006001c8848919003102062119106806700cc071909700e202040ce811924ea3c5208cc0072212006401a9003005a000401880650d3e1a9492d87170db606dc052847308de443c88383cf1042100428485dd089d020600c8035200600b482981191e2a00c4032869f24da05fc0404119886610d40c284df0705038e00c8007221200d4801802d018213dc41188191e2a1b3c21a92730286414c7358081a952441c25d8422806700d4801816902e63a2c7d14019a21a00640198081017a26d47d1825521ee0a9488187a50a610206040910c806700cc88640d1a64a43c205ec035200605cc02840818002020487e40338066144a056d309082500ce00c9107000e442401a80332005020600c9107000e442401a9003082a144c019c4bb09a220840689052803310bc266847b08160f6c01a8d390971001e01a9003003242cc0038fa302e600cc0284007803242cc01a9003005a0004019910b000e028c23b910d0102148c0db816902d648fc84b801102bd001e019910b003242cc0039105006a400c05680bd09761334268910720a6105c71480d1a3c252a205ec0bd1e2a163420980ad003200d49cc94c0817b00cc88580192166149401680332216001c8828af50d4a1b6c05681190a3902b600c90b30066442c01a9003005a443429181750103001c882802d0db21b5495780d115ea3c54040910708623772040c6d501a202040168007220a1b649578af51e2a4a248868019216600d4a0f8147027205fc04fc0ad20a502060039105082a105c6ee91068033062488580e30032441c2178ddc8033038c00c8fa30102414ca1f8197002201d400080a508f2443c15682a721e24c9487b408181c602040168007220a027c78a8af50d3e49b40008e6b114a4432040c035200602f405f80808317000402180352006441401f802d247e21640b48e53212d038e0039105005a034434f8af51e2a027e0a7809e81a312ec003910524b649b4a0f80cf220d027e00c80671f4500660038035003600d400390030032425c0b88051031601360a7843f009a13ba00cc831003101a612a90f680330064829925d221a00d480180bf000e44140168001221601a48838475163901a620b80099cd612f436392ff1c51001e01a9003005a001c7d18009036a) (q (ReplayFast.packedGroup 6 0x14e01882e305c202ac251805300aa0fc4027951b09ba12540c982e902ca0d3c1fe8a20806300c425180a5009e054c061c4dd05dd029601884a9097203f43e2403189ba029401885c701b6137c26d94310b9202ac08185eb0b420b84171802b0812030c19e4103814a137ca18826a806302943138031236a137c0e640a58c4e00c4055833f014a46d425f84f31d31029606d833f05c20b8c015803105b6128c26f80a5020647940b095190172146480d40a58582036c17081c709b6171c31384a3006206fc19f811d09ba0b8c015862b0ca212a41de8e21063e0294203901b0282168208ec62b0b92036c171862703823bc206dc4a300e6036c87984a3013a036c3e7849b09ba008c16d84a909b60fd425c80dd019f01d403782c1067e01ac74a81f1114e2274308881a806319c425180310fc20cec1dc80da806319c431380ab0946033c1d88031097e1382018c6270ce2033c3f483b109ba137c0c081ab0156136c0e3811d29025464018832d1dc208dc5d4403180da1a1c24a867105c6128c25d810506460004742815d052605d41a780e7297a1684018855f25ba4554155912882eb0abc8ac415d850e3db208ec6710c4e033c1d880ab0ca2128c254818329560a6a067c4df030219c405584a3039a033c0ba818302ba04740cc84bf04620cb20bac4df039a060433880ab094612a4a8c8175017221640aed4f502b9033e17084df039a19c405584a30952033a0c0c67105c60b8405584a309520edc06d802b09be09340e680cfa06e022c067951902e9036ea4394d88157036c00580ab01ba0b4426e817fa68619743c186f305da4d02055c0ab01d21f120b8c5b7184a16ea074c4a3066102ae06d82e305c218ac2e18669094612a4074829d0056136c00d887907a216d42dd84df02de1f148da82f11d0a0a0c0b894c102ea02ac1db873304b105d6a16943726f105c61719493286e48a20b7cf6b035a01b20b0c11d06420c541df40e981b60b84171862b01d21f142e184a3095212e40c88879050e16ea074c0db05c60b842548071005603a40d0943707a212e2074d44501b703a426d80db0cd2234425484b900aa02b2074c4db01b619a4468853f0a6603a41fa801a81d3036c33488d1095212e425185c309ba136c02780e9053d036e33488d10a7e1504005865102da036c26d84dd01d30b0c80940db894612a43b680e901b603f40b0416d81da1f120b5c39f047105862e1876d0cd252d44f08fb70205057e1618688827b04f49a0415d897e0a6a0a7c1bf0da102ae0cd80aa829714e42b991bd0b6904067f88100828f094c40b414386c6010a0a0c09d0f1e0caa09ecbe128fd04e69978b38826739cc10340cf819e05ec7614119a9de1c3c3b993e6822b0dbc19a411180160d5a071c34700161374273800481c302fc827408381063be206cc59b1999035e2cb8b4881a306cc18d40cf832a1f0a05fc66908a102f606b82e4817306641dd40b586de0cc2058c06f060d02461b780d8808f011c04840ad8a66088a054c539026501ee5a48b8f0b2e386c0548595073201ec2c492130f121a5c3c18769199a1ff439d85f50a3e51fc6758ced29ae2a7a03dcccd181a2a94680858904c601ec67d40a9815a03e40f880a90cb902b6056859501de1a241738ccd18ce02c455182bd06c20ccc0f8826c816319a43e540ad94221654077868905ce1704334839906e102a63c186f317c23012050ce8f0009027e19f8e98810714ac2ea87990f361e743ac87550d2e3ad476984170be9020632185d506fa0d4203ec6590f061e24374869700ef464c2b086e4806f00dc0d78b3880d30dbc344833480cf3ad43ab91a5070a3be2032c5d526c9018e1b3833480c325cc4ac893d268e25fa02ec1f1107901467b5814512b501362248932808733fc0b791bb1a0d00fe02e807702e240d201ec5d104c100e642193af02b900dea078b50806b18d44388568806700a400a8220805f0de48d3402d83323dea00cc427280500262748240800f128c0d440018072006478a8009000200bc8828007083a442c23781a50939001e00380352006006478a8031001200b44e680ce800f0024003840b07b600bc01a84b8800f00bc88280191e2a00240039109005a11bc23d910b221a107457a811507061a7c2848180805f00d480180191e2a00c4004802d005e4924067402f8012396ca0185770ada16440884019805e002400c90b3006a400c0008431029e3dac7d1805102d205c484b819502c20c4a017c019216600d46ed801b0099002672d8019216600bc0048197028200047f78dfd29cd00be0179107000e442401a9003005a00dc41092ff0d52018c019816900a23e8c00c90b3006e001c884802f220e208439292411bb6062a01bc033003242cc0b480511f46061c0bd8415136a4a2c95c4033803242cc0048197000205040e5402f897600648598009028200ba004d107003242cc00090530066002425d84bd221a053c1e1816900ce00648598fa3009a0142004c033001200d48019053000e44248838019216600fc41080430d7e4a5494c8809007a443427b909700c205a40bd8fa3006e01f2030c0192166065420a929702bd00f688380072212414c004803f00861afc94a8809104200cc12790db007a13d484b403d800e442401a9003017e0f3c01e868f003242cc0cd84150002) (ReplayFast.packedGroup 6 0x22b410e821b0f52307202cd1531e5a1074304915880ab044402c8ff122a63cb402a841d083245648aa80911bfd01567c08c671a0e33c45cc839b165501460a2806d014e063a021c4dd000e137c26d801b095219a425b8043022201647f8837a8087186c33483b300a2010c3af845502c5010e6c2894d0cd205a41fb84d5099a47b46ef89e30eb626e46ff86d31baa08fc24f400789ba006c02180070582005602c9342800f006c003817900aa0054021946300b20e2c0678ff11d0d033e038800701fa03b43c7864d01fe05f400d84a91dd60b940f08b52802b005403884db019e036e17e85a0819f12dc003405589be006c088800702fa0b040bc84a311ea0f04338824d1e3d010e00a800702fa128c2e183350d12010c1da8df88087128c19a80150d12001c0bc801b11ea3bba00ac2c3000e03b402185c702fa03f426f84db0036128c02a829b053e4a3400a86830b2a0444067883300e200ac1ec88c72452025c71394a7102d033e00385c702fa128c07e80ed00e2015414d804300364a3400a826f0cfa02962fe85b4802b0cd48da830302c5001e00a8007004e0294021c687058a010a061cddb00da029c0c940a5895212e400383d107da009c26d84dd0036168426f947105f6149a003c4db002a12a425c84dd09be006c16080b507ea165410884950b9251c4251800701f205bc0bd834f131e079407a401589be006ca3884db0946029400a801b00b2137426f811107163fc474380c3018b137406d87ca8187006c1c584dd09be044425484b902d2136c13883f500de01247da85a507f1005626e805909be044425484b928e200541f683d10186064ca188763032a4ae41c78101118d030e0bd8f6b1da2263a052c4dd095212e426d84a3066a1a242ca80a5002a0f4c055c5fd1215029625484b909b603a41fa4055a6020a7a021d4851cf500ee01485c30a82099c0b8403180160b9200dc4db09be00ec02a84dd014a006c0188043008f0c042d040438cd60cfc1459057057d00c601d824d09521944055803100aa00ec05284df005a025446884dd002e0f7429481f10946093c11b85a11bfa0cbc40b837316921fec021825c8037029426f803b00aa00c405586510952006c02388d1012a002c95084b8808f1944126802d808e0afa00dc0a509be023c00d866b067e0a2c04f802d057d006e26f803b00aa00c405586510952234404a92a10035029601d820f095200c405292b50ca200ec8eb84df00aa137425183f5097203740b689e123b2024c24b810f1ce6033c99840a58076093c12682be8077137c26d803a80a709bc5d4403b80a600ec02a80ab094612a4052866d09720fbc06183ab02c60e3411d858f2935030e33682c1052e0a7c97a8f6b00b7016c5ff40a580a600ec02a80310ca2128c25492b509720fd402780a505820392052c03b095212e40188053256a01541fa804f0946137432882ef032606440ca94f501c901be59284b880a7128c018803b00aa137405584a90b42171c1618297053e3dac02982bf09720cfc1d581630dfe08ea029c65109522344995854307aa12e2025c651033e234201dc05509ba00ec2e385a1045a012c02a803b095200c433692b509ba4bac02988d10b8e15ac037804504ae01e41a6833c80df1254037814704a603c4475821880df01ac47582ee8097015401d84dd0095014e254803100aa00ec33684dd23b6012e2e385a0808339640f4857f0a8500ee05584a30076004c025403b80aa00c40558651095201044688053007607a417a403b80a600ec251829d005603b4061403b80de00ec3288031066e01044688053094612a429e932b081a0a5c051816b071901be01d865100620cdc02088d1044e01bc80b405380620104468803b0ca20f7480b8053044e0cdc037c39d2911014e02080310076234426e80ab094619dc77080a51751010601d84a302de12dc055830b09762dfc6c289e30082014c01483c7206e4b6c4a68113018a1afc34781d703b22ffc97a8c9680a70afc254805300de474c0b181a7255501be15f8651095213647f391ed02c64adc18b81671971014e15f865100a613648f68163062e2ffc0b3805b854632e2029c6230ca213348e98163062e21142c2403b896e128c3e280fd02de01bc129811b0f8a03f425484d5094605bc03792b3063a041414e80dd00aa137401880ab053e00ec0298bff055e2302029c1330c3246d42d08609067e016c9a1865d0f061bcc0298f8129c20d649a0405b80b63e04a5e814304b901be08d84a3053a015426e8031015612a415f86190b420b0c187405580aa128c03784dd207a0cfc06dc5950d1101be2cc803100aa234429b85c90156128c254821100de0fcc25c804b809640da037c03100aa234429a84a30b92084414e88d70236137c0b784dd015640f403780a582d6057a037c5c904220c3a02ac5c90946188c78184db09be015415f821102dd01562c480ab00aa058c2ca8253098101562e480ab21c100c626e8031095212e406e82db05a205fa029c5a9055e04d2018c03105c60b8431586270156194425184a900a60154037802b03820f441f580a509ba0a2c160833f0ce21a1c12884bf1c420a5c18c901a814b1f1402982e105c60154037802b07a2137c25184a9014a50dca4984b7285902961719229006212dca604055894600c425b81930f89)))) (q (q (ReplayFast.packedGroup 6 0x29e04b80f8814b2d240198aa4813329ec0058c0b169230349ab8afc805b189c0168e50812f07c404b86eb0132096c15c827a813307c404b87750cf6173442f4097a3ee4672048cb2d07022bf2042c01b09dd01ce04c922d07c101be285850f175d018654793b3157d017e005934080b32d4456193fd1b01015624a907280a34cf46be404b89964eba01dc00b0075010e31f8e06807f111c82e403b8036000a01bc4eb019500c63e78036801b00ec27f803f0caa045c163804305d200541b79487005632541f2800d0b864dc4a3f86590f061e343ac87030e2a15440f8803119363ea45e440318076151401f8655022e0b1c02182e9002a0dbca43802b192a37d446d88c70cd24dc432c87830eb222b4294810b006218ba021c033022e010c5488a6b0c7219643c187810e061bec025404389fe00ee0198117007629a431c86590f021bec31c8a8d14fa010602087de807700fc2a28655118e0ba405a82e90caa00fc08b8545002a0b1c1b79487005632540288df511b6170c43c867d0b6a16ec2e6825b00764d741828c7b0086305c3ef8ba480870ba41638115022e1954021403b98d6303c3ef8b9c805712b4255803b016a00aa028c117002a4dc432c87810df61e0c3818ba118de012ea81947e807f012c08b803f09d2014427f8b8128fe25748028ca280a3045c01f84db26fe1e048d2804b18de2dec5f68d4f18f5012e08b84db007e011e07d8c7e807f136c02387b5007e13fc02384db058e19a417481170066195455b85c3236a13a4088891126823bd40218d58808f00fc019947f09fe011c025805109d2247a028c2c70cd20ba408b86550b8646d4274811112224d0477a80431329012e0848126808f0b1c33482e9022e00cc32a8a6b09d2170c8da811112224d0477a8bc90087163c344403f807e14ac91187830de6010c5b3800b15fe44cc21b86168087488c3c086fb0f0618d4021800b1dea2baa021c7032a05010615494b0807f136c01f8d0b173a303c27483751c5625ca01fc0330c6e19643c187810e061bec01f8a692a0629f201fc655022e0ba416380690c6e19643c091a509b6045c2c78c17174a34a42748e3100c100ce005815500164d5c9a040178066005c10f403385d2005e17f81290b3616542ce858f0086005c0198041007e0da490c82bf059204a41808edd029a0be4760804a807f0104094859b0086005c2ce8edd095200cc25c85950b3a163c01982bf207620a400d923b23ca0b2472280b903961f0c05b82f905d2284401f8046808304a402080170b36010c019858f0b3a165416484ef095201441b383a10972015412c8df5045d015609491e5247608dc00085ef129d014635d9218809309640f49000808304a42cd8043002e00cc15f858f0b3a1654164814d060237d417c9000806700cc35d858f0b2a0b2490c92f706d205641a4900080670afc2c7859d05921a1c01994b323660332019c2bf0b2a00cc3f485c7069200840f181e111a2032a019c08b0592096418f8327074206641b982bf0b1e16742ca86870bf637f411582bf096e12d431792a100be448c020845d09023a5440b8507199e1e54668401780860afc2c7859505921a1c0948eaf24ce09441b4801702b24a841a48259045e0c9c18f890c802f0afc0948ed1034601241928321065209641d380330996005a024c1a3023e00940088ec70dad010e2cd81290085011e52589c1212a27ca021c59d0b1e010c02480450299010e03c825f00da025c04c80af0bde0b3201bc07300ea027471640158f8a001e26d801b094612a426f80070696137401b84b90322030c00a864d00860444674942d057e136406283d100dd010e00d804301be001c2518037031a06fc26d808f002a19340c884df09520d2c25c87b1003601bc46d83ab2a32047c80b92c5067a0b046bb88d48087136c04780150c9a001c2518037032202140c684a909720d2c26f801b11ba16241d5816311a9005600384a3006e064404284db09be12a425c818d09ba010c9a98015008e23741db810702c654442d04047802a006c06f80370952136c00384a3002a137c1a584b90186137415f8046802b010c26e801b0029010e00384a3006e064426d84a9069612e426e86690b860cd40568043018a1a241d580a4808700dc26d84a3000e170c19a866909be063400d83b1076e21d426d8037000e128c0c8818d066a0edc2e184a909720d2c056801b050e16ec06f83aa806f010c07f80dd09ba006c02a838b0602014402c85c92686045c01b87a928fd00de01b8b5c80ab12dc25184db000e12a41a5804301fe03b426e801b00aa0c0402c867105820f040c187a301b6006c254864d14120b94849932b098901660218007094612a41a580ff01da006c02c80a705820242053c7a30f1d016626d8043060212dc26e801b0f46036a028c0430602001c25b84a309b612a41a580ff01da137400d85c3066a02a405880a7118e014404880da80a3136c25b800700860c042e184a3066a02c426f84a9069601441d78058814f010c07f80ed09ba12a425180070696136c00d84f100560b949ef80da8123006c25184a90c9a3bac17281e1207101662e184dd09b6125440b814b01b5015625b84a309b6137c00384a90696014407f80dd09ba006c0888055066a1a242ca88c700b23fc42c3858f15324ffc29587830eb2) (ReplayFast.packedGroup 6 0x1bcc02c8be105ce00d453f82bd0101017e1b5934280b300d49a18043003a002c58b8b3914b600f615e93a700a100d601a800b16a100d69a182e700b20dac9a1865d0f061bcc03e401d801600745a8804319264d0c32e8c3305aa018c028401d80864ca49a1803d00be4ff4028801d05be29fa00ec03d2686014402f92130f121a5c3c187030de600fc1b785c3010a01dc01a8c11185e08b432780070b26000c16e801c80ef4d0c02892130f061c0c379805f007e0dbc042878d015e2daa02fd34300a2484c3c687150f061c0c02f800b008600fc58b807706de170c0468aef1f522c0a046c03d00a201dc2e1800b00862c5c9a1803516062d341bc8539045a193c0a591a880ef010c0058b172686484c3c6871514b60af49608b02807b014403b8043191a4d0c61683790079017e0f8805f268601dc7c5865d0f061bcc5f08c2c80ef002c0219343073201dc6498b17151e025c0464077a68603e49a180770cba1e0c379800b16a207c403ecbe1186501de04681f1268601dc028863300fa4d0c1cc942b14fd023607c934280ef0e640058a5b0cba1e0c3c486e90d2e0dac03b408180862c5c5f08bf08087019468d93430066010c9e58abe8087002c9a08081268619743c18759008607c4100820f20f203741094043a8fe0b0401f80812686045c32e87830e0601941b482d5008619a43c9825b06ba0dcc03d4043a68619743c187590f020144319934d00862362040d3430016014440f8853006650ac40181f10fc501ee428803a80cb4d0c02880f903e2017ca15947e80c71e3438a87830e064b04150943a808714b47c4403f9a4a52da01ec5d9234d00de05984731029006e00580ca8007006c2c886ed1f5a00fc01b80030036002c52b859b007a33345a480e116220d6c021403f814e00dc6f985d50be2157c001801b007e08641b781150cee179c74e8e91068e006c05f8ce2807f086400d86850ce6301472385d50c7600fa021c5d526424f0c032879c806f018c04c8ccd006e006c03d87e703f20b4416a8b650c960d1c0464037806e00f45a4852b001618ec00d8081199a17549de809115fa137499088692a0e0b6402183830f3207ec0fa877d018e12943ac8eb508ce1c62040c00b003613ac7c08017277a2c4201bc01b01020362001c00b1646000c72386750cda00dc5a48671207a02ac27f8a9f014a19d433680371692006c9b38ccd0b820af403d8fd1282d02ae05286750ce219b401b8b49207a006c9b38ccd0b82332c54d82bd1fa201ea052c675003619b401b8b4926ce3334338903d0b822a9468082bd014a3c3460640a580f600de00d80d9006e0294552800318d2046467940a58006029462f80a5006e02ac6668a9b03f216fc6658fa5180102ae052803701562a6a01fc379007e50a2055c387014a175400d85911991029600d80d9014a13fc01b801b0b222a7c67585d5070d029627f800318c500de2e194171f5a029401b8cc50cea006c3369089199a13741c1918d09d61e7c7c087150366519c6024037814a151427f88850cea006c3369089199a0b9c26e838309d63e0401b8b93068e001201bc109006d02960018e46806f4e84a1991b8800700dc00185c3282d000e0478b2300361644376803d169219d40018099199a006c1aa808f0ce202945cd83650ab1029601e8b4905a61f9c6f94037806e029a04cc59b003500de01b8fac807b165c00d40378036035c0018037011e006c2c88b95165218fc16987f7007a0eb455040378a8a17c42d1801b006e0dcc45e85ca806f18ec01e4003806e006c047821909ba1724338866d0416225c00140378036023c33684dd01321ffc01b4099814a006c2c8834309ba335c2cb8b490132029c3d9808f0cea19c4055855903f22ce457e88730ed23bca055c01b0b2e2d242c8808f013233dc6038eb31651029e06c801a814b006c06b808f01322cb46808c0d1d662a9204cc01b0b8219b444b84eb01c5006e00d8b491c3619743c186f300c603e45df8c0480c7002c591401b9c36018c163800b282e2c8c00d8ccd0b1e1bb477a8c048037386c32e87830eb222e41f2852d00162c8c3c486970f021514019809900360e0c31b81db180902660528a9f153a2a6a031ce1b014e2d24031803301321a2417481151be502667d68157067e2d24666800b0cba1e0c5918f8b03ee1c0c379830b006a0ba460286ed02d20d641168001055208a475086e301821b340ad842110810216a8981ab0185018e0538e1b02ae029c70d80b9010a018c04c8e1b0cba1e048d2800b0ef626cc00d83830156279450794eb13ed02ae280947f05ee318a04cc0851425018e34380631c36029c05c89b3010b02ac70d80a70b1e02e4042800b1692026470d40ab9c36029c5a4858f0172002c055809994ae2a8477a8098815703cc005836f094200ac25c88db0cd216fc8da8e85016a0eac05540c386f207ba05cc0331691029e70d800b0172031405385951999029e32e87890d2e1e0c37480a701f207c403b80c2818b02e4185854500f6386c005839914ad030e0778b108173386c0058b8f01721e0c37980f903e2390459140b99cfe386a05bc369257a256a058cf5120fe04bc86940af86fa0b4c38a869b059e0e5a056d0331ab1005e1aa801680cb18ec2ea852b0e960a8c2b440358baa14ac01a82a300c902a631682d11f05)) (q (ReplayFast.packedGroup 6 0xa018c419000500be20d80028057107400140298916000a010c3fb000500562208036802711bc717400d88860c4a004d465029d001e9a18009000e346a004c65d0f061bcc00580f903e204f2003c0390066151400381170cba1e0c3ac86f305d20ce401e800d0012004c00a81f10aa24cbc402813907ca227c32780a9005d0056160803d00d600ec0e280530429004e004800d05d2001c32e87830eb200cc25584ad0582004c03580b50f5d004e0f88963265e227a004c007022e0ba401985450012187c01480250042004c01e803b067e107c0e292df23450026010800700660ba401e81170a8a00ec2748df5001100361748033000e170c018802b007a045c2a282c100760cfc0bb84e9038a00248d188db2451001e1748545001a00cc1b780070cba1e0c3ac86f3002a18b416882db0082010c01f88b907ca12e406e8359162646dc59e404395fe306417692cf1171010600385f10066045432a8688802b010432e8781234a1e0c3b4803306de195400a80070be21a2419a8edf008631d2020c033000e17c432a804100d23502020c65d0f061d6499781f109c62cf432e87830eb222e41f2852d183a19743c18781006600540ed86371a2d00be165862e800f00bc01982e9000e4ca401e8300800f00cc1748007005e15144518c771a8a045c01e804106e60b0403d402f80a200bc60e4051805e01446a2858f1dea34f2028c02f00162cf2017c02f28fd010e6888d2b29d63062020cd131dfe34b201fc65d0f061c0c3798c19167231d40428d40806700cc101403d86d219a43358017058200f40e2820d07820f1495388f5101a4a440c681490eb500f601e866d06d20b0414b92f5053e021c3358669007e05bc0208043077a167494d8249027e179a021c08b0cd218941d2816326a612e2020c03f0cd6095c933403f807a19b41b482c1052e4bd402d403d849e0afc01e88c105821a8a01ec3a5016e0e8c1198287259232e2016c56f0af218ba006c00d005900e627d8016805b00e40168ce0806b4a1413b402d805a00f431c80350f021bec0208c48807b00b40059341006a02bc3c6402d801600b45eb8a6d15e640fc5b7402d85d2002c1b780350f061bcc381802d15e62f5c0428b6e805b001c42a836f001619643c18781234a00f475381ab007e010c0168b5c8087483c2878016807f2d0c1868c22807b161c01cc1171a3500d69098f74805b0c34624401d89f2005e016801d09ba00fc1b4803500ba04a4021801d007200f4047800300a22eec6a4810900aa121c00b8d7880ab017400e8043011e0d5400b805480a30144289805d007a010c0478003003a121402f80610a1a0d5400b849522e1018600e85971a95017e01e804300061214028805d003a023c1f3805f0b22005c05682731aa1017e01e8043000600740288513006a14341af805f0b222ef202fc03f06d200d402e8129003a00e49aa405d803a13ac02e4059902e000a01ec01d09ba13ac01a8b9f182234644ba8d0909da014201ac01d0b22209c00e802d0b36165c005803f006a36044648b51186600f405f84c301c500f61c88ac2806b007426e802d003a165c34280430016000c0288035167e307c6a582d501061f9c1b9809f156900d6028801d0b2e010c0019359006a03dc4354035803a165c6b9402d805a017c63e801d0b36324c01a8c8f0086000c645935900a100d62c8801c805b002c9a0802d09d60072016c02d00ba016401e81b300a207e434a8061006a30ca030c03d005a046402c403d80b200b40fc8051006a35e415e8edb28fd00b6030803f000e0e4c01f806106de4cc401e801d00ca018c03b805d00a200b40d98695183d01de02e8059005a06cc028850d0636010c001801d00ee166c6194077888a0bac3a84065805a4da4016805d03660144286883f27d900b6028805d072635240168bbb01d60b4c322869b0dfa1e7c38881fd1fc100b601e8393007e01841b79331003a00b4031c1f1068e0dbc27380e30cda0afc05a816e805b00743258393007e01841b79331007a139c1a3802d01c501860288393157e018402f8ab5063629fa02fc4dd003901764ba84ff1311016601e8d1a8087139c00e403d8b2e007201ac59b003b014400e9343006a165401e4035a68600d4006402f8cba1e3438a92c1054e00ba01ac059006a010c9a1805d00662a3a02ed343007e00d4021805d14fe544c16f8a5b1162018202ed343006601660329343007b19740218c8d001630b45a582d500c500d69a1865d0f024694021803f006a001c01e8c8d1a9635cca758c2c807b00f401f8007268619743c1875900b24d0c00e803f0b1e3464a3f8d7505be5414913934100ba000a02cc65d0f02469427f8c1129d6342201ec043265100d61cc9342803b4d0c01a8399007a00740058b4a803b4d0c0288633007a19743c486970f061da400e800b16a22244598401d807a007410b403da686007432e87830ed21d6401e8d8d1b0222e4690846102a100f600e803d186200f4616934300a24e9c32e87830ed20a84858403da68601443198043007e00d41b7801d0cba1e2434b87830ed21c0c3798085191a32444488c6c806b4d0c021801d006a016402f803d151e2b0402885d1005e29fa01ed34300864ff4646803d1afd017e02f8051003a00d49a1865d0f061bcc02c8be118624e9c9a1865d0f06) (q (ReplayFast.packedGroup 6 0x1a424a80070072000c2a2800100ce002c1888513000a005c038800f003e008c03a80791eca0152003c625057e01cc0064003803200f400189850f82268c4c9850d0002002c28980a08007000c034804c8007000c000806700160c442898017000e001474780330089001e007801f0046024c04d809d00f222cc7b288e100c60192001c0ad1b2a01846d9899d01a23102000c06900820124001804b105a049409180a3004a009c0698e9f000200b41174001800604940518123004e20b47628843255200240038013007a102c035801100ee0a341408000802301ac0018123004e20b409280a31d3e102c02b8ec510864aa4008825905220a14000c08300020aa4893401380120dbc03b80118016006414a8258800f000c7628843255206340018125007a23ec0018123004e0494051803d0816034c4168e9f0096001c31788ef2552002401c80110a72116402d80168023000c0918027024a028c01e840b0022034c4168e9f0096001c31780571d8a210c9548083003247d404388f70ced00460018123024a004473c40098082000c01e8d5e8007022c024803d00820074035800300da00ec2088009002612dc0a28058802700e4020803d009201b4208803f005e01a403d80131bb6013c04340139fbe169433c8f388013012401e8080800700f4020801d0006005c2898013218e143c037804706fa01a400490be80270104024803d0026000ca64801d086a005c2898f6b002a3ddc7e9907502e600c403488fb0961005602080490026000ca6480170a2601ac01e8089025640940348243002a013c02980090109000e01c804100d6012401e8013011201a412182550002000c010801b2182129c15881bd21910086024803d20de129c15881bd20ed006e0208049007a02240958021203e0ac403f81bd0035008625b90cc8007000c71c4013809200f4020801d00d63b4425b8f0b002600e402c802b2546104498a8f371e724a9c33c8042802701a4020806b0026012401e8ed1096e007447d80090ec211c402894f90cf200d200ec03d006e00740359337011604a40d9805d097600840468069266e2f9c0148039002601f4861405d807a01a4020805c809b4cdc24a804d0071017699b805d1add022e034808a811b04a425d8021021241c4820806d082100de01b806b0092269201bc01d00d62f7401b8041015900de01b933680bb00a424a8038803b007402e408b809200f424a80e70071013e121804e810f454c001915480a30144796403b8eee00ea042c863000100ce284850f266d00260048032810700241a24081801204da03ec009021901ee004813a80ef00242e2406d801250c2003c661000d019e3258006808f0024023406380120742030c0091949017e333800680bb002465140578cca001a022cd670a16355a01fc00907c500ee0048e648073001c2758041002e00e403b8060807300ec01e8045295e010401c8ddd096e00fa01cc009008200e48628045007652bc09481cd2862472402f4045800e13740048007007243140cb8e8d02520484762801f01aa0b8c325862f039a06c40714039807a00ec79a812902623eac81184b70192016498184d51bba22fc01c403b800e139c094805700ba00ec81180451b0e44fc12182a30001017600384dd000e04a474684e700f222bc2cb80e280af015c121800080af002409488b7033205d2026c029286901262758006807b167c003403580c602ec79b40318a1e142c5134009802e002415a40198b2e001a004c0070d0a199c1b484e709d6543400c8f6b001a095403694a700120894945401ba2ca45cc001916c8033001c2cd84e7092a001c00d804109ce006433385910cc200c4047805929e6103a00dc0070cc2199c2cd80310b22006427384eb0082006c188800f003e008c04e88bb1eca3e640784031800e006427384eb0d0a189425c950d00790066003836909ce13ac342801924ae199ca8684a7057d0066003859b000e155c2c880410cc2199c3368369096e1ec425983e509ce023c27586852a1a006c2538e55003201340188049058208f475d83a9006a015c02e8993134226744c289a3005247ca02ec1f9124e248c033892a80af244c0fc893e806b001c34290e3128e24fc4a18559128100c6003804109d619b41b484b70f62006c2ab86610966139c0478035041e235200cc007008213ac1b486670d0a19b425b87b100363954273950d094e155c2c886610966023c00c8ed10062015c02e80350402535405e809480af001c330866703e201241d4823d0f5a013e15780008063001c25b8685057e46cc27380410322174c02786050929006600384e700823ba400c906f006200ac83890730b22004a00ccee91c3a001c25b84e70082164400c802f00ae52ba03bc077130e266a03bc50f0a16260a035c591000d01a62cd800680cb008428780b080c74094122887e80c3144c8b8405f82f200e601c801680bb3c44826812d1ffd00be01789e72041013e1d5804f02f6005c1fa851307a2016e01c805584fe00bc8b590a309ee459a029c0ad0a1e411a028d15300624552021cf2d008600ac01780a322a639148aa4043a17e3cb475e813105324072020c4dd000d00fe8b18f35006245a201cc03922dd00f6a5382be807741cc09590c4807345c427b90a4806f38c46284033a812421424e4003882e) (ReplayFast.packedGroup 0 0xbe01ac0208049007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34883 : (runProg 6 (evenMask 217) (s34883,get4 s34883 0) p34883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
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
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h64 h84 h93 h102 h106 h108 h109 h112 h116 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s34883 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4220,Z7095,(R u1 Z5 1)⟩,⟨(R u84 Z891 84),Z4986,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z5521 u93 93) u102 102),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u116 Z2911 116),(R Z6064 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R Z271 u5 5) u8 8),(R Z4484 u109 109),Z7293,(R (R Z271 u5 5) u8 8)⟩,⟨Z1104,(R (R Z5228 u93 93) u112 112),Z1104,Z1104⟩,⟨Z2024,Z5619,Z2024,Z2024⟩,⟨(R (R Z3235 u61 61) u64 64),Z6516,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4740 u102 102),Z7587,(R u106 Z486 106)⟩,⟨(R Z1336 u122 122),(R Z5331 u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5704 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3589,(R Z6783 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z686,(R Z4868 u109 109),Z7781,Z686⟩,⟨Z1566,(R Z5436 u112 112),Z1566,Z1566⟩,⟨Z2658,(R Z5825 u109 109),Z2658,Z2658⟩,⟨Z3858,Z6920,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4286 u112 112),(R Z7130 u28 28),(R u65 Z29 65)⟩,⟨Z915,(R Z5010 u102 102),Z915,Z915⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5552 u93 93) u112 112),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2957 121),Z6216,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4542 u102 102),(R Z7353 u28 28),(R u71 Z329 71)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5253,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2083,(R Z5636 u112 112),Z2083,Z2083⟩,⟨Z3352,Z6636,Z3352,Z3352⟩⟩,⟨⟨Z541,Z4778,(R Z7633 u28 28),Z541⟩,⟨Z1379,(R Z5351 u127 127),Z1379,Z1379⟩,⟨(R u46 Z2458 46),(R (R Z5729 u102 102) u109 109),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3641,Z6818,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z746 71),Z4891,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1635,(R (R Z5457 u102 102) u112 112),Z1635,Z1635⟩,⟨(R u116 Z2713 116),(R Z5845 u112 112),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3974,Z6959,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4350,(R Z7192 u28 28),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5042,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1863 116),(R Z5572 u93 93),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z3032 57),Z6308,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4632 u109 109),(R Z7445 u28 28),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R Z5288 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2212 u44 44),(R Z5654 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3425,Z6723,Z3425,Z3425⟩⟩,⟨⟨(R u108 Z579 108),Z4808,(R Z7694 u28 28),(R u108 Z579 108)⟩,⟨Z1426,(R Z5383 u112 112),Z1426,Z1426⟩,⟨(R u121 Z2551 121),(R (R Z5749 u102 102) u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3691,Z6853,Z3691,Z3691⟩⟩,⟨⟨Z790,Z4935,Z790,Z790⟩,⟨Z1656,(R Z5485 u109 109),Z1656,Z1656⟩,⟨(R u126 Z2803 126),Z5863,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z4028,(R Z7000 u28 28),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z141,(R Z4416 u93 93),(R Z7228 u28 28),Z141⟩,⟨Z1028,(R Z5207 u127 127),Z1028,Z1028⟩,⟨(R u46 Z1929 46),(R Z5590 u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6428,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z461,(R (R Z4672 u112 112) u127 127),Z7513,Z461⟩,⟨(R u121 Z1276 121),Z5310,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2276 108),(R Z5683 u109 109),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3495,Z6750,Z3495,Z3495⟩⟩,⟨⟨(R Z647 u109 109),Z4833,(R Z7742 u28 28),(R Z647 u109 109)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5411 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2629,Z5802,Z2629,Z2629⟩,⟨Z3783,Z6887,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z845 65),(R Z4965 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),Z5504,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u23 Z2843 23),Z5980,(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨Z4086,Z7057,Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4230,Z7102,(R u1 Z16 1)⟩,⟨Z897,(R Z4991 u102 102),Z897,Z897⟩,⟨Z1805,(R Z5529 u93 93),Z1805,Z1805⟩,⟨(R u116 Z2921 116),Z6112,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z294,Z4494,Z7298,Z294⟩,⟨Z1112,(R Z5233 u93 93),Z1112,Z1112⟩,⟨Z2044,(R Z5624 u127 127),Z2044,Z2044⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z6544 u28 28),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z503,Z4745,(R Z7591 u28 28),Z503⟩,⟨(R Z1340 u122 122),(R Z5335 u93 93),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2402,(R (R Z5717 u102 102) u109 109),Z2402,Z2402⟩,⟨Z3596,Z6790,Z3596,Z3596⟩⟩,⟨⟨Z695,(R (R Z4876 u109 109) u112 112),Z7826,Z695⟩,⟨(R (R Z1600 u87 87) u93 93),Z5440,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5830 u109 109),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3862,Z6924,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4306,Z7147,(R u65 Z33 65)⟩,⟨(R (R Z941 u3 3) u20 20),Z5025,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1848,(R (R Z5558 u93 93) u127 127),Z1848,Z1848⟩,⟨(R u121 Z2961 121),Z6244,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4550 u102 102) u127 127),Z7385,(R u71 Z362 71)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5261 u102 102) u112 112),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5640,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3359,Z6672,Z3359,Z3359⟩⟩,⟨⟨Z546,Z4782,(R Z7645 u28 28),Z546⟩,⟨Z1386,Z5358,Z1386,Z1386⟩,⟨Z2507,(R (R Z5733 u102 102) u112 112),Z2507,Z2507⟩,⟨Z3647,Z6834,Z3647,Z3647⟩⟩,⟨⟨Z754,(R Z4902 u127 127),Z754,Z754⟩,⟨Z1640,(R Z5461 u102 102),Z1640,Z1640⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5849 u112 112) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3988,(R Z6972 u28 28),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4366 u127 127),Z7203,(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5051,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1888,(R (R Z5576 u93 93) u127 127),Z1888,Z1888⟩,⟨(R u121 Z3047 121),Z6348,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4640 u109 109),(R Z7452 u28 28),(R u65 Z415 65)⟩,⟨(R u84 Z1226 84),(R Z5295 u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2217 108),(R Z5658 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3437,Z6732,Z3437,Z3437⟩⟩,⟨⟨Z586,(R Z4813 u93 93),Z7705,Z586⟩,⟨(R u84 Z1431 84),(R (R Z5390 u109 109) u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5789 u109 109) u112 112),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3742,Z6858,Z3742,Z3742⟩⟩,⟨⟨Z805,(R Z4945 u112 112),Z805,Z805⟩,⟨(R u1 Z1663 1),(R Z5489 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2816 126),(R Z5867 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4042,Z7028,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),Z4434,Z7241,(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5211 u102 102),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1937,(R Z5597 u127 127),Z1937,Z1937⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6452,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u106 Z470 106),Z4694,(R Z7530 u28 28),(R u106 Z470 106)⟩,⟨Z1296,Z5315,Z1296,Z1296⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5687 u112 112),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3528,(R Z6754 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z652,(R Z4838 u102 102),(R Z7749 u28 28),Z652⟩,⟨(R u126 Z1542 126),(R Z5422 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2635 u52 52),(R Z5810 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3803,(R Z6891 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4971 u93 93) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1734 u42 42),(R Z5508 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2874 u87 87),Z5996,(R Z2874 u87 87),(R Z2874 u87 87)⟩,⟨(R Z4094 u112 112),Z7063,(R Z4094 u112 112),(R Z4094 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,Z7115,(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z5000,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1816,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1816,Z1816⟩,⟨(R u57 Z2941 57),Z6136,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4506,Z7308,(R Z298 u102 102)⟩,⟨Z1119,(R Z5240 u112 112),Z1119,Z1119⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5628 u109 109),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z3321,(R Z6568 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z4768,Z7598,(R (R Z518 u3 3) u15 15)⟩,⟨(R Z1364 u28 28),Z5340,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5721 u102 102),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3616,(R Z6796 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4882 u109 109) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5445,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5836 u109 109) u127 127),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3868,Z6934,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,Z7164,(R u1 Z37 1)⟩,⟨(R u84 Z997 84),(R Z5032 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z1853 108),(R (R Z5562 u93 93) u109 109),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3018,Z6260,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R Z4596 u112 112),Z7411,(R u71 Z366 71)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5266 u102 102),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u121 Z2125 121),Z5644,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3376,Z6713,Z3376,Z3376⟩⟩,⟨⟨Z557,(R Z4788 u102 102),(R Z7651 u28 28),Z557⟩,⟨Z1390,(R (R Z5365 u102 102) u109 109),Z1390,Z1390⟩,⟨(R u121 Z2535 121),(R (R (R Z5737 u102 102) u112 112) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,(R Z6841 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z774,Z4924,Z774,Z774⟩,⟨Z1646,Z5475,Z1646,Z1646⟩,⟨Z2758,Z5855,Z2758,Z2758⟩,⟨(R Z3996 u93 93),Z6983,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4386 u93 93),Z7216,(R u65 Z69 65)⟩,⟨(R u84 Z1013 84),(R Z5055 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1909,(R (R Z5580 u93 93) u127 127),Z1909,Z1909⟩,⟨(R u121 Z3060 121),(R Z6364 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4648 u109 109) u127 127),Z7469,(R u65 Z424 65)⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨(R u108 Z2222 108),(R (R Z5662 u102 102) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3446,(R Z6738 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u108 Z591 108),(R Z4820 u93 93),Z7718,(R u108 Z591 108)⟩,⟨(R u84 Z1435 84),(R Z5394 u109 109),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5793 u109 109),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3759,Z6866,Z3759,Z3759⟩⟩,⟨⟨(R Z809 u112 112),Z4954,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u65 Z1689 65),(R (R Z5493 u112 112) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2827,(R Z5871 u127 127),Z2827,Z2827⟩,⟨Z4062,Z7041,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4456,(R Z7250 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5218,Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z5602 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3201 126),Z6472,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z478,Z4714,(R Z7568 u28 28),Z478⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5320 u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2297 46),(R Z5691 u112 112),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3563,Z6761,Z3563,Z3563⟩⟩,⟨⟨Z657,(R Z4848 u127 127),(R Z7760 u28 28),Z657⟩,⟨(R Z1547 u93 93),(R Z5426 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u116 Z2644 116),(R Z5816 u127 127),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3826,Z6903,Z3826,Z3826⟩⟩,⟨⟨Z864,(R Z4976 u93 93),Z864,Z864⟩,⟨(R u106 Z1753 106),(R (R Z5513 u93 93) u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2878,Z6012,Z2878,Z2878⟩,⟨Z4108,(R Z7072 u28 28),Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4266,Z7121,(R u65 Z25 65)⟩,⟨Z907,(R (R Z5005 u102 102) u112 112),Z907,Z907⟩,⟨Z1822,(R (R Z5538 u93 93) u102 102),Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6188,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4526 u102 102) u112 112),Z7332,(R u71 Z322 71)⟩,⟨Z1125,(R Z5246 u127 127),Z1125,Z1125⟩,⟨(R Z2079 u102 102),(R Z5632 u112 112),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3337,Z6584,Z3337,Z3337⟩⟩,⟨⟨Z529,(R Z4773 u102 102),Z7607,Z529⟩,⟨Z1373,(R Z5345 u112 112),Z1373,Z1373⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z5725 u102 102) u109 109) u112 112),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3632,Z6810,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z739 71),(R Z4886 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5452,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5840 u112 112),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3882,Z6939,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4340 u109 109),Z7188,(R u1 Z41 1)⟩,⟨(R u84 Z1001 84),(R Z5038 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z1859 108),(R (R Z5568 u93 93) u112 112),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3022 57),Z6284,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4620 u127 127),Z7418,(R u71 Z370 71)⟩,⟨(R u23 Z1186 23),Z5279,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5649 u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3415,Z6717,Z3415,Z3415⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4800,(R Z7688 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨Z1421,(R Z5369 u102 102),Z1421,Z1421⟩,⟨(R u121 Z2544 121),(R Z5743 u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3665,(R Z6847 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z4930 u112 112),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1652,(R Z5480 u127 127),Z1652,Z1652⟩,⟨Z2769,(R Z5859 u127 127),Z2769,Z2769⟩,⟨(R Z4018 u109 109),(R Z6994 u28 28),(R Z4018 u109 109),(R Z4018 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4402 u93 93),Z7220,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),Z5199,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1923 u109 109),(R Z5584 u93 93),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6408,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4662 u112 112),Z7489,(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z5305,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z5677,Z2241,Z2241⟩,⟨Z3471,Z6745,Z3471,Z3471⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z4827 u102 102),(R Z7736 u28 28),(R (R Z620 u5 5) u15 15)⟩,⟨Z1458,(R (R Z5402 u112 112) u127 127),Z1458,Z1458⟩,⟨(R u116 Z2599 116),(R Z5797 u112 112),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3776,Z6877,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z817 1),(R Z4959 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5500,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u23 Z2834 23),Z5964,(R u23 Z2834 23),(R u23 Z2834 23)⟩,⟨Z4074,Z7048,Z4074,Z4074⟩⟩⟩,⟨⟨⟨Z267,(R Z4470 u102 102),Z7265,Z267⟩,⟨Z1088,(R Z5222 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5606 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,(R Z6496 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u106 Z482 106),Z4724,Z7579,(R u106 Z482 106)⟩,⟨Z1320,(R Z5326 u127 127),Z1320,Z1320⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5699,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3570,Z6779,Z3570,Z3570⟩⟩,⟨⟨Z679,(R Z4853 u102 102),Z7771,Z679⟩,⟨Z1557,Z5431,Z1557,Z1557⟩,⟨(R u116 Z2648 116),(R (R Z5820 u109 109) u112 112),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3830,Z6912,Z3830,Z3830⟩⟩,⟨⟨Z882,(R Z4980 u102 102),Z882,Z882⟩,⟨Z1767,(R Z5517 u93 93),Z1767,Z1767⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6048,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4190,Z7077,Z4190,Z4190⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4224 u109 109),(R Z7097 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z4987,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5523 u93 93),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z2914,Z6068,Z2914,Z2914⟩⟩,⟨⟨(R Z272 u5 5),(R Z4486 u112 112),Z7295,(R Z272 u5 5)⟩,⟨Z1105,(R Z5229 u93 93),Z1105,Z1105⟩,⟨Z2030,Z5620,Z2030,Z2030⟩,⟨(R u126 Z3301 126),Z6524,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z487,Z4742,(R Z7588 u28 28),Z487⟩,⟨(R Z1337 u122 122),(R (R Z5332 u93 93) u109 109),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5705,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3591,Z6785,Z3591,Z3591⟩⟩,⟨⟨Z689,(R Z4869 u112 112),Z7788,Z689⟩,⟨(R u23 Z1568 23),Z5437,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2659,(R (R Z5827 u109 109) u127 127),Z2659,Z2659⟩,⟨Z3859,Z6921,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4288 u112 112),(R Z7132 u28 28),(R u65 Z30 65)⟩,⟨Z917,(R (R Z5011 u102 102) u127 127),Z917,Z917⟩,⟨Z1845,(R Z5553 u93 93),Z1845,Z1845⟩,⟨(R u121 Z2958 121),Z6232,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4544 u102 102),(R Z7355 u28 28),(R u71 Z331 71)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5256,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u57 Z2095 57),(R (R Z5637 u112 112) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z6652,Z3353,Z3353⟩⟩,⟨⟨Z543,Z4779,Z7634,Z543⟩,⟨Z1381,(R Z5352 u102 102),Z1381,Z1381⟩,⟨Z2463,(R (R Z5730 u102 102) u109 109),Z2463,Z2463⟩,⟨Z3642,(R Z6829 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),(R Z4893 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,(R Z5458 u102 102),Z1637,Z1637⟩,⟨Z2719,(R (R Z5846 u112 112) u127 127),Z2719,Z2719⟩,⟨Z3976,(R Z6961 u28 28),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4356,Z7195,(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5044,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5573 u93 93),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z3033 57),Z6316,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4634 u109 109),(R Z7446 u28 28),(R u1 Z395 1)⟩,⟨(R u84 Z1221 84),(R Z5289 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2213 u44 44),(R (R Z5655 u102 102) u109 109),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3427,Z6725,Z3427,Z3427⟩⟩,⟨⟨(R u108 Z581 108),Z4810,(R Z7696 u28 28),(R u108 Z581 108)⟩,⟨Z1427,Z5384,Z1427,Z1427⟩,⟨Z2556,(R Z5750 u102 102),Z2556,Z2556⟩,⟨Z3692,Z6855,Z3692,Z3692⟩⟩,⟨⟨Z795,(R Z4936 u127 127),Z795,Z795⟩,⟨Z1657,(R Z5486 u109 109),Z1657,Z1657⟩,⟨(R u126 Z2807 126),Z5864,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4030,Z7006,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R (R Z4418 u93 93) u127 127),Z7232,(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1032,(R Z5208 u93 93),Z1032,Z1032⟩,⟨Z1931,(R Z5591 u112 112),Z1931,Z1931⟩,⟨(R u108 Z3107 108),Z6432,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z462 u42 42),Z4684,(R Z7522 u28 28),(R Z462 u42 42)⟩,⟨(R u121 Z1277 121),(R Z5312 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2277 108),(R Z5684 u109 109),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3500,Z6751,Z3500,Z3500⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4834,(R Z7743 u28 28),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5416 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2632,Z5803,Z2632,Z2632⟩,⟨Z3784,Z6888,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z847 65),(R Z4966 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R Z5505 u127 127),Z1706,Z1706⟩,⟨Z2852,Z5984,Z2852,Z2852⟩,⟨Z4088,Z7059,Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4234,Z7104,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z899,Z4993,Z899,Z899⟩,⟨Z1813,(R Z5530 u93 93),Z1813,Z1813⟩,⟨(R u116 Z2923 116),Z6120,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z295 u102 102),Z4498,Z7299,(R Z295 u102 102)⟩,⟨Z1114,(R (R Z5234 u93 93) u127 127),Z1114,Z1114⟩,⟨Z2047,(R (R Z5625 u109 109) u112 112),Z2047,Z2047⟩,⟨Z3317,(R Z6548 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z509,Z4746,(R Z7592 u28 28),Z509⟩,⟨Z1341,(R Z5336 u93 93),Z1341,Z1341⟩,⟨Z2404,(R (R Z5718 u102 102) u112 112),Z2404,Z2404⟩,⟨Z3613,Z6793,Z3613,Z3613⟩⟩,⟨⟨(R Z700 u110 110),(R Z4879 u109 109),Z7834,(R Z700 u110 110)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5441,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u116 Z2697 116),(R (R Z5831 u109 109) u127 127),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3863,Z6925,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4310 u127 127),Z7153,(R u65 Z34 65)⟩,⟨(R u84 Z945 84),Z5026,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1849 108),(R (R (R Z5559 u93 93) u109 109) u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2962 121),Z6248,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4590 u109 109),Z7389,(R u71 Z363 71)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z5262 u102 102),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5641,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3372,Z6680,Z3372,Z3372⟩⟩,⟨⟨Z547,(R Z4783 u127 127),(R Z7646 u28 28),Z547⟩,⟨Z1387,Z5361,Z1387,Z1387⟩,⟨(R u57 Z2509 57),(R (R Z5734 u102 102) u112 112),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z6838,Z3649,Z3649⟩⟩,⟨⟨Z758,(R Z4903 u127 127),Z758,Z758⟩,⟨Z1641,(R (R Z5463 u102 102) u127 127),Z1641,Z1641⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5850 u112 112),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3990,Z6973,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4368 u127 127),Z7204,(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),Z5052,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5577 u93 93),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z3048 121),Z6352,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4642 u109 109),Z7458,(R u65 Z418 65)⟩,⟨(R u84 Z1227 84),(R Z5296 u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2219 108),(R Z5659 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3441,Z6733,Z3441,Z3441⟩⟩,⟨⟨(R u108 Z587 108),(R (R Z4815 u93 93) u102 102),Z7707,(R u108 Z587 108)⟩,⟨Z1432,(R Z5391 u109 109),Z1432,Z1432⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5790 u109 109),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3749,Z6860,Z3749,Z3749⟩⟩,⟨⟨(R Z806 u112 112),Z4946,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u1 Z1666 1),(R Z5490 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2821 u102 102),(R Z5868 u127 127),(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨(R Z4046 u127 127),Z7037,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4438 u109 109),Z7243,(R u84 Z183 84)⟩,⟨(R (R Z1073 u87 87) u93 93),(R Z5215 u112 112),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u46 Z1939 46),(R Z5599 u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3195 126),(R Z6456 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z472,Z4698,Z7536,Z472⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5316 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5688 u112 112),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3530,Z6756,Z3530,Z3530⟩⟩,⟨⟨Z653,(R Z4841 u109 109),(R Z7751 u28 28),Z653⟩,⟨(R u126 Z1544 126),(R (R Z5423 u93 93) u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2640 116),Z5812,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3805,Z6892,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4972 u93 93) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1740 106),(R Z5509 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2875 u87 87) u127 127),Z6000,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,⟨(R Z4096 u112 112),Z7068,(R Z4096 u112 112),(R Z4096 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4254,(R Z7118 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R Z5001 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1817,(R (R (R Z5535 u93 93) u102 102) u112 112),Z1817,Z1817⟩,⟨(R u57 Z2945 57),Z6172,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4510 u127 127),Z7309,(R u71 Z318 71)⟩,⟨Z1121,Z5241,Z1121,Z1121⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z5629 u109 109),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z3323,Z6572,Z3323,Z3323⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4769,Z7602,(R (R Z519 u3 3) u15 15)⟩,⟨(R Z1365 u28 28),(R Z5341 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),(R Z5722 u102 102),(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3617,Z6807,Z3617,Z3617⟩⟩,⟨⟨(R Z704 u110 110),(R Z4883 u112 112),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1606,(R Z5447 u112 112),Z1606,Z1606⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z5837 u109 109) u127 127),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3875,(R Z6936 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4326 u102 102),Z7174,(R u1 Z38 1)⟩,⟨(R u84 Z998 84),(R (R Z5035 u109 109) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z1855 108),(R (R Z5563 u93 93) u109 109),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z3019 57),Z6268,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4600,(R Z7413 u28 28),(R u71 Z367 71)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R Z5267 u102 102) u127 127),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5645,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3380,Z6714,Z3380,Z3380⟩⟩,⟨⟨(R Z568 u44 44),(R Z4791 u109 109),Z7654,(R Z568 u44 44)⟩,⟨Z1391,(R (R Z5366 u102 102) u112 112),Z1391,Z1391⟩,⟨(R u121 Z2538 121),(R Z5739 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3658,(R Z6842 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z777,Z4925,Z777,Z777⟩,⟨Z1649,Z5476,Z1649,Z1649⟩,⟨Z2761,(R Z5856 u127 127),Z2761,Z2761⟩,⟨(R Z4006 u102 102),Z6991,(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4392 u93 93) u109 109),(R Z7217 u28 28),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5056 u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5581 u93 93),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R Z3069 u127 127),Z6368,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4650 u112 112),Z7471,(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z5302 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2223 108),(R Z5672 u109 109),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3449,Z6740,Z3449,Z3449⟩⟩,⟨⟨Z593,(R Z4822 u93 93),(R Z7733 u28 28),Z593⟩,⟨(R u84 Z1437 84),(R (R Z5396 u109 109) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2589 116),(R Z5794 u109 109),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3760,Z6868,Z3760,Z3760⟩⟩,⟨⟨(R Z810 u112 112),(R Z4955 u102 102),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u65 Z1692 65),Z5495,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u23 Z2829 23),(R Z5872 u127 127),(R u23 Z2829 23),(R u23 Z2829 23)⟩,⟨Z4064,(R Z7043 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4462,(R Z7252 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z5219,Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z5603 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3203 126),Z6476,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u106 Z479 106),Z4716,Z7572,(R u106 Z479 106)⟩,⟨Z1315,Z5321,Z1315,Z1315⟩,⟨(R u46 Z2299 46),(R (R Z5692 u112 112) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3564,Z6764,Z3564,Z3564⟩⟩,⟨⟨Z663,(R Z4850 u102 102),(R Z7762 u28 28),Z663⟩,⟨Z1553,(R Z5427 u93 93),Z1553,Z1553⟩,⟨(R u116 Z2645 116),(R (R Z5817 u109 109) u112 112),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3827,Z6905,Z3827,Z3827⟩⟩,⟨⟨Z869,(R Z4977 u93 93),Z869,Z869⟩,⟨(R u106 Z1758 106),(R (R Z5514 u93 93) u112 112),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2888,Z6020,Z2888,Z2888⟩,⟨Z4114,Z7073,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4272 u102 102),Z7123,(R u65 Z26 65)⟩,⟨Z908,(R Z5006 u102 102),Z908,Z908⟩,⟨Z1825,(R (R Z5539 u93 93) u102 102),Z1825,Z1825⟩,⟨(R u121 Z2954 121),Z6192,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4528 u102 102) u112 112),Z7334,(R u71 Z324 71)⟩,⟨Z1126,(R Z5247 u102 102),Z1126,Z1126⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5633 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3339,Z6592,Z3339,Z3339⟩⟩,⟨⟨Z535,Z4775,Z7613,Z535⟩,⟨Z1374,Z5346,Z1374,Z1374⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R Z5726 u102 102) u109 109),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3633,Z6811,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4888 u112 112) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5453 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5841 u112 112),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3883,Z6941,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4342 u112 112),Z7189,(R u1 Z42 1)⟩,⟨(R u84 Z1002 84),(R Z5039 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1860 116),(R (R Z5569 u93 93) u112 112),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3029 57),Z6292,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z386,(R (R Z4624 u109 109) u112 112),Z7420,Z386⟩,⟨(R u23 Z1191 23),Z5281,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨Z2189,Z5650,Z2189,Z2189⟩,⟨Z3417,Z6719,Z3417,Z3417⟩⟩,⟨⟨Z573,Z4801,(R Z7689 u28 28),Z573⟩,⟨(R u84 Z1422 84),(R Z5370 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2547 121),(R Z5745 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,Z6848,Z3670,Z3670⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z4931,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨Z1653,(R (R Z5481 u109 109) u112 112),Z1653,Z1653⟩,⟨Z2770,Z5860,Z2770,Z2770⟩,⟨(R Z4020 u109 109),(R Z6995 u28 28),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4406 u93 93),Z7222,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z5200 u109 109),Z1023,Z1023⟩,⟨Z1925,(R (R Z5585 u93 93) u127 127),Z1925,Z1925⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6412 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R Z4666 u112 112),(R Z7491 u28 28),Z436⟩,⟨(R u121 Z1265 121),(R Z5306 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5678,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3472,Z6747,Z3472,Z3472⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4829,(R Z7738 u28 28),(R (R Z621 u5 5) u15 15)⟩,⟨Z1461,Z5403,Z1461,Z1461⟩,⟨(R u116 Z2602 116),(R Z5799 u112 112),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3778,Z6882,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z819 1),Z4960,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),Z5501,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2836,Z5968,Z2836,Z2836⟩,⟨Z4076,Z7050,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4472 u102 102),Z7267,(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5223 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R (R Z5607 u102 102) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6500,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z483,(R Z4730 u127 127),Z7580,Z483⟩,⟨Z1322,(R Z5327 u93 93),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5701 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3572,Z6780,Z3572,Z3572⟩⟩,⟨⟨Z680,(R Z4856 u102 102),Z7773,Z680⟩,⟨(R u23 Z1558 23),(R Z5432 u102 102),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u116 Z2649 116),(R (R Z5821 u109 109) u112 112),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3833,Z6917,Z3833,Z3833⟩⟩,⟨⟨Z883,Z4982,Z883,Z883⟩,⟨Z1773,(R Z5518 u93 93),Z1773,Z1773⟩,⟨(R u116 Z2905 116),Z6052,(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨(R Z4198 u93 93),Z7079,(R Z4198 u93 93),(R Z4198 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4226 u112 112),Z7099,(R u1 Z7 1)⟩,⟨(R u84 Z894 84),Z4988,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5525 u93 93) u112 112),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u116 Z2916 116),Z6100,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z287,(R Z4488 u112 112),Z7296,Z287⟩,⟨Z1107,(R Z5230 u93 93),Z1107,Z1107⟩,⟨Z2041,Z5621,Z2041,Z2041⟩,⟨(R u126 Z3303 126),Z6532,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z493,(R Z4743 u109 109),(R Z7589 u28 28),Z493⟩,⟨(R Z1338 u122 122),(R (R Z5333 u93 93) u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5706 u127 127),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3593,Z6786,Z3593,Z3593⟩⟩,⟨⟨Z690,Z4870,Z7790,Z690⟩,⟨(R u23 Z1571 23),Z5438,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2665,(R Z5828 u109 109),Z2665,Z2665⟩,⟨Z3860,(R Z6922 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4292,(R Z7134 u28 28),(R u65 Z31 65)⟩,⟨(R u23 Z928 23),(R Z5021 u109 109),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u108 Z1846 108),(R Z5555 u93 93),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2959 121),Z6236,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4546 u102 102),(R Z7357 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5257 u127 127),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u57 Z2097 57),Z5638,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3355,Z6656,Z3355,Z3355⟩⟩,⟨⟨Z544,Z4780,Z7637,Z544⟩,⟨Z1384,(R Z5355 u109 109),Z1384,Z1384⟩,⟨(R u46 Z2469 46),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3644,Z6831,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z749 71),(R Z4897 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,(R Z5459 u102 102),Z1638,Z1638⟩,⟨Z2735,(R Z5847 u112 112),Z2735,Z2735⟩,⟨Z3982,Z6964,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4358,Z7197,(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),(R Z5046 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,(R Z5574 u93 93),Z1871,Z1871⟩,⟨(R u57 Z3034 57),Z6324,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4636 u109 109),(R Z7448 u28 28),(R u1 Z398 1)⟩,⟨Z1223,(R Z5292 u112 112),Z1223,Z1223⟩,⟨(R Z2214 u44 44),(R (R Z5656 u102 102) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3428,Z6726,Z3428,Z3428⟩⟩,⟨⟨Z583,Z4811,Z7698,Z583⟩,⟨(R u84 Z1428 84),Z5385,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2560,(R (R Z5751 u102 102) u127 127),Z2560,Z2560⟩,⟨Z3696,Z6856,Z3696,Z3696⟩⟩,⟨⟨Z796,Z4940,Z796,Z796⟩,⟨Z1658,(R (R Z5487 u109 109) u127 127),Z1658,Z1658⟩,⟨(R u126 Z2809 126),(R Z5865 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4034,Z7019,Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R (R Z4420 u93 93) u127 127),Z7235,(R (R Z163 u3 3) u8 8)⟩,⟨(R u23 Z1038 23),Z5209,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R u46 Z1933 46),Z5593,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6440,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R Z465 u42 42),Z4686,(R Z7526 u28 28),(R Z465 u42 42)⟩,⟨(R Z1282 u93 93),(R Z5313 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2278 108),(R Z5685 u109 109),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3503,Z6752,Z3503,Z3503⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4835,(R Z7747 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨(R u126 Z1539 126),(R Z5419 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2633,Z5804,Z2633,Z2633⟩,⟨Z3787,Z6889,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z849 65),(R Z4967 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z5506,Z1712,Z1712⟩,⟨Z2863,Z5988,Z2863,Z2863⟩,⟨(R Z4090 u109 109),Z7060,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4240,Z7107,(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R Z4994 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1814,(R (R Z5531 u93 93) u127 127),Z1814,Z1814⟩,⟨Z2928,Z6124,Z2928,Z2928⟩⟩,⟨⟨(R Z296 u102 102),Z4500,Z7300,(R Z296 u102 102)⟩,⟨Z1116,(R Z5236 u102 102),Z1116,Z1116⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5626 u109 109),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3318,(R Z6552 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4747,(R Z7594 u28 28),(R (R Z514 u3 3) u15 15)⟩,⟨Z1358,(R Z5337 u93 93),Z1358,Z1358⟩,⟨Z2407,(R Z5719 u102 102),Z2407,Z2407⟩,⟨Z3614,Z6794,Z3614,Z3614⟩⟩,⟨⟨(R Z701 u110 110),(R Z4880 u109 109),Z7847,(R Z701 u110 110)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5442 u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u116 Z2698 116),(R Z5832 u109 109),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3864,Z6927,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z35,(R Z4316 u93 93),Z7155,Z35⟩,⟨(R u84 Z952 84),(R (R Z5029 u109 109) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 Z1850 116),(R (R Z5560 u93 93) u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2963 121),Z6252,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4592 u109 109),Z7398,(R u71 Z364 71)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5263 u102 102),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5642 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3373,Z6688,Z3373,Z3373⟩⟩,⟨⟨Z548,(R Z4785 u93 93),(R Z7647 u28 28),Z548⟩,⟨Z1388,(R Z5362 u127 127),Z1388,Z1388⟩,⟨(R u57 Z2512 57),(R (R Z5735 u102 102) u112 112),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z6839 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z770,Z4922,Z770,Z770⟩,⟨Z1642,(R Z5473 u109 109),Z1642,Z1642⟩,⟨Z2746,(R (R Z5851 u112 112) u127 127),Z2746,Z2746⟩,⟨Z3992,Z6976,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4374 u93 93),(R Z7205 u28 28),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5053 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5578 u93 93),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z3058 121),Z6356,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4644 u109 109),Z7461,(R u65 Z421 65)⟩,⟨Z1228,(R (R Z5297 u112 112) u127 127),Z1228,Z1228⟩,⟨(R u108 Z2220 108),(R Z5660 u102 102),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3443,Z6735,Z3443,Z3443⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4818 u93 93) u109 109),Z7712,(R u108 Z588 108)⟩,⟨Z1433,(R Z5392 u109 109),Z1433,Z1433⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5791 u109 109),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3750,Z6862,Z3750,Z3750⟩⟩,⟨⟨(R Z807 u112 112),(R Z4952 u93 93),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u1 Z1668 1),(R Z5491 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2825,Z5869,Z2825,Z2825⟩,⟨(R Z4048 u127 127),Z7038,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨Z189,(R Z4442 u112 112),(R Z7248 u28 28),Z189⟩,⟨(R Z1074 u93 93),Z5216,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2007 71),(R (R Z5600 u102 102) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3197 126),Z6460,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u106 Z473 106),Z4702,Z7538,(R u106 Z473 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5318,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2288 108),(R Z5689 u112 112),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3531,Z6757,Z3531,Z3531⟩⟩,⟨⟨Z654,(R Z4842 u112 112),(R Z7753 u28 28),Z654⟩,⟨(R u126 Z1545 126),(R (R Z5424 u93 93) u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2642 116),Z5814,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3806,Z6894,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z856 65),(R Z4973 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1746 106),(R (R Z5510 u93 93) u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6004,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z4098,Z7069,Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4256,Z7119,(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z5003 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,(R (R Z5536 u93 93) u102 102),Z1818,Z1818⟩,⟨(R u57 Z2946 57),Z6176,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4518 u102 102),Z7320,(R u71 Z319 71)⟩,⟨Z1123,Z5243,Z1123,Z1123⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5630 u109 109),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z3333,Z6576,Z3333,Z3333⟩⟩,⟨⟨Z522,(R Z4770 u93 93),Z7604,Z522⟩,⟨Z1370,Z5343,Z1370,Z1370⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z5723 u102 102),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3619,(R Z6808 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z733 71),(R Z4884 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,Z5449,Z1614,Z1614⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5838 u112 112),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3880,Z6937,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4328 u102 102),Z7176,(R u1 Z39 1)⟩,⟨(R u84 Z999 84),(R Z5036 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1857,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1857,Z1857⟩,⟨(R u57 Z3020 57),Z6272,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4614,Z7415,(R u71 Z368 71)⟩,⟨Z1182,(R Z5277 u109 109),Z1182,Z1182⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5646 u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3412,Z6715,Z3412,Z3412⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4793,Z7657,(R (R Z569 u28 28) u44 44)⟩,⟨Z1392,(R Z5367 u102 102),Z1392,Z1392⟩,⟨(R u121 Z2541 121),(R Z5740 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R Z6843 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z4926 u102 102),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨Z1650,Z5477,Z1650,Z1650⟩,⟨Z2766,Z5857,Z2766,Z2766⟩,⟨Z4014,(R Z6992 u28 28),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4394 u93 93) u112 112),Z7218,(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5195,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1921 u102 102) u109 109),(R Z5582 u93 93),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨Z3071,Z6400,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4654 u112 112),Z7480,(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z5303,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2224 108),(R Z5673 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3469,Z6741,Z3469,Z3469⟩⟩,⟨⟨Z599,(R Z4823 u93 93),(R Z7734 u28 28),Z599⟩,⟨(R u84 Z1438 84),(R Z5397 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2596,(R (R Z5795 u109 109) u127 127),Z2596,Z2596⟩,⟨Z3763,Z6869,Z3763,Z3763⟩⟩,⟨⟨Z811,Z4957,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5496,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2830,Z5956,Z2830,Z2830⟩,⟨(R Z4066 u93 93),Z7044,(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4466 u127 127),(R Z7254 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5220,Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R Z5604 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3208 126),Z6484,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z480,(R Z4720 u127 127),Z7577,Z480⟩,⟨Z1317,Z5323,Z1317,Z1317⟩,⟨(R u46 Z2304 46),(R Z5697 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3566,Z6766,Z3566,Z3566⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4851 u102 102) u109 109),(R Z7767 u28 28),(R u46 Z665 46)⟩,⟨Z1554,(R Z5428 u93 93),Z1554,Z1554⟩,⟨(R u116 Z2646 116),(R (R Z5818 u109 109) u112 112),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3828,Z6906,Z3828,Z3828⟩⟩,⟨⟨Z871,(R (R Z4978 u93 93) u127 127),Z871,Z871⟩,⟨(R Z1761 u102 102),(R Z5515 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6028,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z4116,Z7074,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4278,(R Z7128 u28 28),(R u65 Z27 65)⟩,⟨Z909,(R Z5007 u102 102),Z909,Z909⟩,⟨Z1831,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1831,Z1831⟩,⟨(R u121 Z2955 121),(R Z6196 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4532 u102 102),Z7340,(R u71 Z326 71)⟩,⟨Z1127,(R Z5250 u109 109),Z1127,Z1127⟩,⟨(R Z2081 u112 112),(R Z5634 u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3341,Z6600,Z3341,Z3341⟩⟩,⟨⟨Z538,(R Z4776 u109 109),Z7618,Z538⟩,⟨Z1375,Z5348,Z1375,Z1375⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z5727 u102 102) u109 109),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3635,Z6813,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z742 71),Z4889,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1633,(R Z5455 u102 102),Z1633,Z1633⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z5842 u112 112) u127 127),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3884,Z6950,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4344 u112 112),Z7190,(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5040 u112 112),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z5570 u93 93) u112 112),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z3030 57),Z6300,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z387,(R Z4628 u109 109),(R Z7434 u28 28),Z387⟩,⟨Z1197,(R Z5284 u127 127),Z1197,Z1197⟩,⟨Z2207,(R Z5651 u127 127),Z2207,Z2207⟩,⟨Z3422,Z6720,Z3422,Z3422⟩⟩,⟨⟨(R u108 Z576 108),(R Z4802 u102 102),(R Z7690 u28 28),(R u108 Z576 108)⟩,⟨Z1423,(R (R Z5372 u102 102) u127 127),Z1423,Z1423⟩,⟨(R u121 Z2548 121),(R (R Z5746 u102 102) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,Z6849,Z3689,Z3689⟩⟩,⟨⟨Z785,Z4932,Z785,Z785⟩,⟨Z1654,(R Z5483 u109 109),Z1654,Z1654⟩,⟨Z2771,(R Z5861 u127 127),Z2771,Z2771⟩,⟨(R Z4022 u112 112),(R Z6996 u28 28),(R Z4022 u112 112),(R Z4022 u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4408 u93 93),Z7224,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u23 Z1025 23),(R Z5201 u112 112),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u46 Z1926 46),(R (R Z5586 u93 93) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6416,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R Z4668 u112 112),(R Z7502 u28 28),Z440⟩,⟨(R u121 Z1270 121),Z5307,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5679 u127 127),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3489,Z6748,Z3489,Z3489⟩⟩,⟨⟨Z626,(R Z4831 u112 112),(R Z7740 u28 28),Z626⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5407 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2611 u122 122),(R Z5800 u112 112),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3780,Z6884,Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),Z4962,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5502 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u23 Z2838 23),Z5972,(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨(R Z4078 u102 102),Z7054,(R Z4078 u102 102),(R Z4078 u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z4478,Z7273,(R (R Z269 u5 5) u8 8)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5224 u93 93) u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5617 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6508,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4732 u127 127),Z7581,(R u106 Z484 106)⟩,⟨Z1326,(R Z5328 u93 93),Z1326,Z1326⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5702,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3575,Z6781,Z3575,Z3575⟩⟩,⟨⟨Z683,(R Z4857 u102 102),Z7777,Z683⟩,⟨Z1560,Z5434,Z1560,Z1560⟩,⟨Z2651,(R (R (R Z5822 u109 109) u112 112) u127 127),Z2651,Z2651⟩,⟨Z3835,Z6918,Z3835,Z3835⟩⟩,⟨⟨(R Z885 u20 20),(R Z4984 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1779,(R Z5519 u93 93),Z1779,Z1779⟩,⟨(R u116 Z2909 116),Z6056,(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨(R Z4200 u93 93),Z7083,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4228 u112 112),Z7100,(R u1 Z15 1)⟩,⟨Z895,(R Z4990 u127 127),Z895,Z895⟩,⟨Z1802,(R Z5527 u93 93),Z1802,Z1802⟩,⟨(R u116 Z2917 116),Z6104,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z290,Z4490,(R Z7297 u28 28),Z290⟩,⟨Z1108,(R Z5231 u93 93),Z1108,Z1108⟩,⟨Z2042,Z5622,Z2042,Z2042⟩,⟨(R u126 Z3305 126),(R Z6536 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z497,(R Z4744 u112 112),(R Z7590 u28 28),Z497⟩,⟨(R Z1339 u122 122),(R Z5334 u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2401,(R Z5707 u127 127),Z2401,Z2401⟩,⟨Z3594,Z6788,Z3594,Z3594⟩⟩,⟨⟨Z692,(R Z4875 u127 127),Z7824,Z692⟩,⟨Z1585,Z5439,Z1585,Z1585⟩,⟨(R u116 Z2693 116),(R Z5829 u109 109),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3861,Z6923,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4300,Z7145,(R u65 Z32 65)⟩,⟨Z932,(R Z5022 u112 112),Z932,Z932⟩,⟨(R u116 Z1847 116),(R Z5556 u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2960 121),Z6240,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4548 u102 102),(R Z7359 u28 28),(R u71 Z361 71)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R (R Z5260 u102 102) u109 109),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u57 Z2099 57),Z5639,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3357,Z6664,Z3357,Z3357⟩⟩,⟨⟨Z545,Z4781,(R Z7643 u28 28),Z545⟩,⟨Z1385,(R Z5356 u112 112),Z1385,Z1385⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5732 u102 102) u112 112),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3645,Z6832,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z751 71),Z4901,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1639,(R Z5460 u102 102),Z1639,Z1639⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5848 u112 112),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3986,Z6971,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4362,Z7199,(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),Z5048,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1879,(R Z5575 u93 93),Z1879,Z1879⟩,⟨(R u121 Z3046 121),Z6328,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4638 u109 109),(R Z7450 u28 28),(R u1 Z405 1)⟩,⟨(R u84 Z1225 84),(R Z5294 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2216 108),(R Z5657 u102 102),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3430,Z6731,Z3430,Z3430⟩⟩,⟨⟨(R u108 Z585 108),(R Z4812 u127 127),Z7704,(R u108 Z585 108)⟩,⟨(R u84 Z1429 84),(R Z5389 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2570,(R (R Z5752 u102 102) u127 127),Z2570,Z2570⟩,⟨Z3716,Z6857,Z3716,Z3716⟩⟩,⟨⟨Z798,(R Z4941 u102 102),Z798,Z798⟩,⟨Z1659,(R Z5488 u112 112),Z1659,Z1659⟩,⟨(R u126 Z2813 126),Z5866,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4036,Z7024,Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4422,(R Z7238 u28 28),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1056,Z5210,Z1056,Z1056⟩,⟨(R u46 Z1935 46),Z5596,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6448,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z469,Z4688,(R Z7528 u28 28),Z469⟩,⟨Z1288,Z5314,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5686 u109 109) u127 127),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3505,Z6753,Z3505,Z3505⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4837 u127 127),(R Z7748 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨(R u126 Z1541 126),(R (R Z5420 u93 93) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2634 u52 52),(R Z5806 u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3789,Z6890,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4968 u93 93) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,(R Z5507 u127 127),Z1724,Z1724⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z5992 u28 28),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨(R Z4092 u109 109),Z7061,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4246,Z7109,(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R Z4995 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1815,(R (R Z5533 u93 93) u102 102),Z1815,Z1815⟩,⟨(R u57 Z2939 57),Z6128,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4502,Z7302,(R Z297 u102 102)⟩,⟨Z1118,(R Z5239 u109 109),Z1118,Z1118⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5627 u109 109),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z3319,(R Z6560 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4750 u127 127),(R Z7596 u28 28),(R (R Z515 u3 3) u15 15)⟩,⟨(R Z1363 u28 28),(R (R Z5339 u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2413,(R Z5720 u102 102),Z2413,Z2413⟩,⟨Z3615,Z6795,Z3615,Z3615⟩⟩,⟨⟨(R Z702 u110 110),(R Z4881 u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5443 u102 102),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z5834 u109 109) u127 127),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3866,Z6933,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4320,Z7160,(R u1 Z36 1)⟩,⟨(R Z969 u87 87),(R Z5031 u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5561 u93 93) u109 109),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6256 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4594 u112 112),Z7406,(R u71 Z365 71)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5265 u102 102),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u121 Z2123 121),Z5643,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,Z6708,Z3375,Z3375⟩⟩,⟨⟨Z551,Z4787,(R Z7649 u28 28),Z551⟩,⟨Z1389,(R Z5364 u102 102),Z1389,Z1389⟩,⟨(R u57 Z2518 57),(R (R Z5736 u102 102) u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3654,(R Z6840 u28 28),Z3654,Z3654⟩⟩,⟨⟨Z771,(R Z4923 u93 93),Z771,Z771⟩,⟨Z1643,(R Z5474 u112 112),Z1643,Z1643⟩,⟨Z2757,(R (R Z5852 u112 112) u127 127),Z2757,Z2757⟩,⟨(R Z3994 u93 93),Z6979,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4376 u93 93),Z7210,(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5054,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z5579 u93 93),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z3059 121),Z6360,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4646 u109 109) u127 127),Z7463,(R u65 Z422 65)⟩,⟨(R Z1232 u87 87),Z5300,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u108 Z2221 108),(R Z5661 u102 102),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3445,Z6737,Z3445,Z3445⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4819 u93 93) u112 112),Z7713,(R u108 Z590 108)⟩,⟨(R u84 Z1434 84),(R Z5393 u109 109),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5792 u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3756,Z6864,Z3756,Z3756⟩⟩,⟨⟨(R Z808 u112 112),Z4953,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u1 Z1672 1),(R Z5492 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2826,(R Z5870 u127 127),Z2826,Z2826⟩,⟨Z4060,Z7040,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4450,(R Z7249 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1075 u87 87) u93 93),Z5217,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R u71 Z2010 71),(R (R Z5601 u102 102) u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3199 126),Z6468,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4706 u127 127),Z7567,(R u106 Z476 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5319 u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z5690 u112 112),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3547,Z6759,Z3547,Z3547⟩⟩,⟨⟨(R u46 Z656 46),Z4846,(R Z7754 u28 28),(R u46 Z656 46)⟩,⟨(R u126 Z1546 126),(R Z5425 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2643 116),(R Z5815 u127 127),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3823,Z6901,Z3823,Z3823⟩⟩,⟨⟨Z859,(R Z4975 u93 93),Z859,Z859⟩,⟨(R u106 Z1752 106),(R Z5512 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6008,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,⟨Z4100,Z7070,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4260 u93 93),Z7120,(R u65 Z24 65)⟩,⟨(R u84 Z906 84),(R (R Z5004 u102 102) u109 109),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1819,(R (R Z5537 u93 93) u102 102),Z1819,Z1819⟩,⟨(R u57 Z2947 57),Z6184,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4524 u102 102) u109 109),(R Z7322 u28 28),(R u71 Z320 71)⟩,⟨Z1124,Z5245,Z1124,Z1124⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z5631 u109 109) u127 127),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3335,Z6580,Z3335,Z3335⟩⟩,⟨⟨Z526,Z4772,Z7605,Z526⟩,⟨Z1372,(R Z5344 u109 109),Z1372,Z1372⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R Z5724 u102 102) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3620,Z6809,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z736 71),(R Z4885 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5451,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5839 u112 112),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3881,Z6938,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4334,(R Z7178 u28 28),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5037 u112 112),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5566 u93 93) u112 112),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z3021 57),Z6276,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4618 u127 127),Z7416,(R u71 Z369 71)⟩,⟨(R u23 Z1184 23),(R Z5278 u112 112),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5648,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3413,Z6716,Z3413,Z3413⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4799 u93 93),Z7659,(R (R Z570 u28 28) u44 44)⟩,⟨Z1393,(R Z5368 u102 102),Z1393,Z1393⟩,⟨(R u121 Z2542 121),(R (R Z5742 u102 102) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R Z6845 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z4929 u109 109),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨Z1651,Z5478,Z1651,Z1651⟩,⟨Z2767,Z5858,Z2767,Z2767⟩,⟨Z4016,(R Z6993 u28 28),Z4016,Z4016⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4396 u93 93) u112 112),Z7219,Z87⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5196,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1922 u102 102) u109 109),(R (R Z5583 u93 93) u127 127),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6404,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4660 u112 112),Z7487,(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),Z5304,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2225 108),Z5675,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3470,Z6743,Z3470,Z3470⟩⟩,⟨⟨Z609,(R (R Z4825 u93 93) u127 127),(R Z7735 u28 28),Z609⟩,⟨Z1443,(R Z5398 u112 112),Z1443,Z1443⟩,⟨(R u116 Z2598 116),(R Z5796 u112 112),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3775,Z6875,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z814 1),(R Z4958 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z5498 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u23 Z2832 23),Z5960,(R u23 Z2832 23),(R u23 Z2832 23)⟩,⟨(R Z4068 u93 93),Z7046,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨Z247,(R Z4468 u127 127),(R Z7256 u28 28),Z247⟩,⟨Z1082,(R Z5221 u127 127),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z5605 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6492,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u106 Z481 106),Z4722,(R Z7578 u28 28),(R u106 Z481 106)⟩,⟨Z1319,Z5324,Z1319,Z1319⟩,⟨Z2310,Z5698,Z2310,Z2310⟩,⟨Z3568,(R Z6769 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4852 u102 102) u112 112),Z7769,(R u46 Z667 46)⟩,⟨(R u23 Z1555 23),(R Z5429 u93 93),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u116 Z2647 116),(R (R Z5819 u109 109) u112 112),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3829,(R Z6907 u28 28),Z3829,Z3829⟩⟩,⟨⟨Z873,Z4979,Z873,Z873⟩,⟨Z1765,(R Z5516 u93 93),Z1765,Z1765⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6032,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4120 u127 127),Z7075,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4284 u109 109),(R Z7129 u28 28),(R u65 Z28 65)⟩,⟨Z910,(R Z5009 u102 102),Z910,Z910⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5551 u93 93) u109 109),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2956 121),Z6200,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4540 u102 102),(R Z7343 u28 28),(R u71 Z327 71)⟩,⟨Z1128,(R Z5251 u112 112),Z1128,Z1128⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5635 u112 112),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3351,Z6632,Z3351,Z3351⟩⟩,⟨⟨Z540,(R Z4777 u112 112),Z7624,Z540⟩,⟨Z1378,Z5349,Z1378,Z1378⟩,⟨(R u46 Z2456 46),(R (R Z5728 u102 102) u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3639,Z6815,Z3639,Z3639⟩⟩,⟨⟨(R u71 Z745 71),Z4890,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,(R (R Z5456 u102 102) u109 109),Z1634,Z1634⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5844 u112 112),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3886,Z6954,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4348,Z7191,(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),(R (R Z5041 u112 112) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 Z1862 108),(R (R (R Z5571 u93 93) u112 112) u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z3031 57),Z6304,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4630 u109 109),(R Z7444 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1208 u8 8) u20 20),(R (R Z5285 u109 109) u112 112),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R Z2210 u44 44),(R Z5652 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3424,(R Z6721 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z577,Z4807,(R Z7692 u28 28),Z577⟩,⟨(R u84 Z1425 84),(R Z5382 u109 109),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2550 121),(R Z5748 u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3690,Z6851,Z3690,Z3690⟩⟩,⟨⟨Z787,Z4934,Z787,Z787⟩,⟨Z1655,(R Z5484 u109 109),Z1655,Z1655⟩,⟨(R u126 Z2800 126),(R Z5862 u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R Z4024 u112 112),(R Z6998 u28 28),(R Z4024 u112 112),(R Z4024 u112 112)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4414 u93 93),Z7227,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u23 Z1027 23),Z5203,(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨Z1928,(R Z5587 u102 102),Z1928,Z1928⟩,⟨(R u108 Z3103 108),Z6424,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z452,(R (R Z4670 u112 112) u127 127),Z7503,Z452⟩,⟨(R u121 Z1271 121),(R Z5309 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5680 u109 109) u112 112),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3493,Z6749,Z3493,Z3493⟩⟩,⟨⟨(R Z646 u93 93),Z4832,(R Z7741 u28 28),(R Z646 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5409,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,(R (R Z5801 u112 112) u127 127),Z2613,Z2613⟩,⟨Z3782,Z6885,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z843 65),Z4963,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5503,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u23 Z2840 23),Z5976,(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨(R Z4080 u102 102),Z7056,(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4482 u109 109),Z7275,(R (R Z270 u5 5) u8 8)⟩,⟨Z1103,(R (R Z5227 u93 93) u109 109),Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R Z5618 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6512,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z485 106),Z4739,Z7582,(R u106 Z485 106)⟩,⟨Z1331,(R (R Z5329 u93 93) u102 102),Z1331,Z1331⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5703,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3579,Z6782,Z3579,Z3579⟩⟩,⟨⟨Z684,(R (R Z4858 u102 102) u127 127),Z7779,Z684⟩,⟨(R u23 Z1564 23),(R Z5435 u109 109),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2655,(R Z5824 u109 109),Z2655,Z2655⟩,⟨Z3854,Z6919,Z3854,Z3854⟩⟩,⟨⟨(R Z887 u20 20),Z4985,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R Z5520 u93 93) u127 127),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u116 Z2910 116),Z6060,(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z4208,(R Z7085 u28 28),Z4208,Z4208⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34883 ok34883)
