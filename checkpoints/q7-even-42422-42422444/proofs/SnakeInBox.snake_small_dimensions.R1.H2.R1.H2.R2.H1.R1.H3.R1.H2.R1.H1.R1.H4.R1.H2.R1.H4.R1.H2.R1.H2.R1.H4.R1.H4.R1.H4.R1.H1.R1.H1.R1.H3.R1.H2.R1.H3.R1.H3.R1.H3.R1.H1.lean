import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s29976 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244331) (lf 90117) (lf 90117)) (node (lf 10805829787) (lf 1026938371845161046) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844155546) (lf 126459138850916) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1794139) (lf 8191210135125922136086) (lf 1794139) (lf 1794139))) (node (node (lf 13490004101) (lf 3408225) (lf 13490004101) (lf 13490004101)) (node (lf 125906229436549) (lf 7896017206044386557996) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161633475) (lf 1103503965637296166) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 104464611000356) (lf 1876195) (lf 1876195))) (node (node (lf 11879587985) (lf 954857684640038923) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (node (lf 12101532530700077023300) (lf 936849886690279432) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1958095) (lf 13289062470) (lf 1958095) (lf 1958095))) (node (node (lf 1261025489527685140) (lf 954865384912748602) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101716973625493) (lf 119859653066816) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 7453340366678639755276) (lf 1712209) (lf 1712209)) (lf 1810621))) (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884619280) (lf 15033524320) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 35738356244511) (lf 1103496267042521096) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853205) (lf 6494019610548032061466) (lf 14832853205) (lf 14832853205))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8486322024707295297670) (lf 105564659515436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 1103490773108179006) (lf 117111747322053) (lf 117111747322053)) (node (lf 13134550210374361710628) (lf 111061815083046) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 12013756563) (lf 11543863340) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 8412580088802280210486) (lf 12819226791) (lf 12819226791)) (node (lf 120410416455883) (lf 130851011411976) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 7674737351848366751806) (lf 811091) (lf 811091))) (node (node (lf 828746454143238280) (lf 1116998269764829248) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107859607) (lf 117661166649416) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206729) (lf 8781650055176219508748) (lf 15101206729) (lf 15101206729)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 7527046284777389129752) (lf 11208532131) (lf 11208532131)) (node (lf 864796144299262110) (lf 1103472078725873686) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025162911) (lf 130852219371546) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 81605370723245044590002182) (lf 83571943604235) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101166882259080) (lf 116559775957036) (lf 101166882259080) (lf 101166882259080)) (node (lf 1630279) (lf 134704133898320) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 107763548586026) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117108257235077) (lf 1026919677798285323) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450157) (lf 123157516910646) (lf 1450157) (lf 1450157)) (node (lf 114912724082885) (lf 693631315408535564) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007269) (lf 111063962566726) (lf 2007269) (lf 2007269))) (node (node (lf 8043618172539877081226) (lf 954875280248963148) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107974297) (lf 8412697194487219961932) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430134419) (lf 108861583835156) (lf 14430134419) (lf 14430134419)) (lf 3244303))) (node (node (node (lf 73735) (lf 3391829) (lf 73735) (lf 73735)) (node (lf 10773348927598900822020) (lf 7896125281440327368728) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933595545776) (lf 1103503965234642976) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490641) (lf 122056528871456) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1140957193) (lf 1035911486239457304) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 7527136372163099492404) (lf 24741897609229) (lf 24741897609229)) (node (lf 7896134315035445444742) (lf 84671522357256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040878283) (lf 114361021104176) (lf 16040878283) (lf 16040878283))) (node (node (lf 118208171548823) (lf 981884783385329718) (lf 118208171548823) (lf 118208171548823)) (node (lf 12550856883) (lf 117660227125306) (lf 12550856883) (lf 12550856883)) (node (lf 5302214727) (lf 7305676342096147333132) (lf 5302214727) (lf 5302214727)) (node (lf 1117028512710705334) (lf 14899019870) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 990879889287708812) (lf 13690830859) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9150449853405433594008) (lf 9150621005030519259220) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1761367) (lf 90170020102166) (lf 1761367) (lf 1761367)) (lf 3244315)))) (node (node (node (node (lf 286731) (lf 3211569) (lf 286731) (lf 286731)) (node (lf 10671579287) (lf 14362001419) (lf 10671579287) (lf 10671579287)) (node (lf 12685107381) (lf 1103464381204840456) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224275482) (lf 108861718052886) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540137507) (lf 7527091331768779194412) (lf 56628540137507) (lf 56628540137507)) (node (lf 46734143692867) (lf 1103486374122078256) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007363) (lf 11006705700) (lf 15504007363) (lf 15504007363))) (node (node (lf 1204243) (lf 981879282806915083) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (node (lf 114912455614601) (lf 7231979435594699227144) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911023) (lf 13557497930) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520954929301) (lf 1026922976333217803) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857885867424645268) (lf 125357211287616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396576851988690042896) (lf 7453376395475658784780) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249018049))) (node (node (node (lf 1335435) (lf 3244351) (lf 1335435) (lf 1335435)) (node (lf 15100813471) (lf 1117018061242564708) (lf 15100813471) (lf 15100813471)) (node (lf 96111964126363120197550110) (lf 1103512759717183496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 96767358402586) (lf 15101305037) (lf 15101305037))) (node (node (lf 13758505101) (lf 3252619) (lf 13758505101) (lf 13758505101)) (node (lf 12416589991) (lf 8486403088396713525292) (lf 12416589991) (lf 12416589991)) (node (lf 117111478853765) (lf 1103490773510832196) (lf 117111478853765) (lf 117111478853765)) (node (lf 134155788124324) (lf 130853024677926) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 46732801122323) (lf 837768496066019380) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622125) (lf 109963377180726) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893198019) (lf 7305586270103599759372) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 114361960628286) (lf 2023669) (lf 2023669))) (node (node (lf 10404224882845061103626) (lf 12886040640) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015642742935) (lf 9150611991234194735176) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265082710607389065360) (lf 82473304375316) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 7527091320773662916632) (lf 11476983971) (lf 11476983971)) (node (lf 35738356162593) (lf 16442900502) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708973726) (lf 93469226123296) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1433745) (lf 774702708119928856) (lf 1433745) (lf 1433745)) (node (lf 10994520702000933650442) (lf 8412724198492798189612) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 56630687883331) (lf 134705073422430) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720846534) (lf 122057199960106) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14295670933) (lf 12080701492) (lf 14295670933) (lf 14295670933)) (node (lf 12953460881) (lf 136351656640566) (lf 12953460881) (lf 12953460881)) (node (lf 121510062301381) (lf 7010501415318493364236) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147495) (lf 13288407110) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094669) (lf 963882479772155980) (lf 10403094669) (lf 10403094669)) (node (lf 12416639129) (lf 123158993305676) (lf 12416639129) (lf 12416639129)) (node (lf 1744981) (lf 9932963860) (lf 1744981) (lf 1744981)) (lf 3178773))) (node (node (node (lf 1122439) (lf 3359063) (lf 1122439) (lf 1122439)) (node (lf 99517413499043) (lf 9150503878454858579992) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602263833815416992) (lf 1103486373316771876) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 6494019616045590200356) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 2214731785) (lf 10201686040) (lf 2214731785) (lf 2214731785)) (node (lf 3288702989) (lf 7527172400960118521908) (lf 3288702989) (lf 3288702989)) (node (lf 8486466157489704943750) (lf 7305631303900850290696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15973761226) (lf 891817192172601406) (lf 15973761226) (lf 15973761226))) (node (node (lf 118209782145171) (lf 1035927978913873974) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (node (lf 7449731143) (lf 765688909446594572) (lf 7449731143) (lf 7449731143)) (lf 25233924214)) (node (node (lf 990895282853150860) (lf 981901276059746388) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1414164371814629402) (lf 123159664394326) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12618104422856248672278) (lf 6494019608349008805910) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244321)))) (node (node (node (node (lf 548899) (lf 3391797) (lf 548899) (lf 548899)) (node (lf 14966579351) (lf 14630469639) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 1103473177297993736) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066907) (lf 114359276273686) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 352267) (lf 3457383) (lf 352267) (lf 352267)) (node (lf 10847144912192639614982) (lf 100067101294636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55531042086981) (lf 134702926594110) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 855785095410728998) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 1026915279751708683) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 9150620987438333214772) (lf 7449600047) (lf 7449600047)) (node (lf 936859236700815496) (lf 8191210127429340741640) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17248690353) (lf 14899675230) (lf 17248690353) (lf 17248690353))) (node (node (lf 101715631349911) (lf 12482723847) (lf 101715631349911) (lf 101715631349911)) (node (lf 65424633159703) (lf 8412634141893413404744) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027448525) (lf 8781541968785162420236) (lf 14027448525) (lf 14027448525)) (lf 3162371))) (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 12953329809) (lf 15301959780) (lf 12953329809) (lf 12953329809)) (node (lf 106115691405471) (lf 1103489670241091596) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810637) (lf 7453340374375221149722) (lf 1810637) (lf 1810637))) (node (node (lf 112711552835717) (lf 3449251) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879620745) (lf 7896125292435443646508) (lf 11879620745) (lf 11879620745)) (node (lf 125907840311429) (lf 134703328591940) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616103) (lf 7305703380186586021930) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10268876947) (lf 954862086109429812) (lf 10268876947) (lf 10268876947)) (node (lf 11215908654132681342992) (lf 8265060179407863906358) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1679437) (lf 6272586616372495335436) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 7453376426261984362564) (lf 2023651) (lf 2023651))) (node (node (lf 12550660251) (lf 981894678989979720) (lf 12550660251) (lf 12550660251)) (node (lf 7010591510958326464662) (lf 8412670172889455689804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107619411) (lf 87970862596116) (lf 6107619411) (lf 6107619411)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3260747) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 102264782405656) (lf 15235113123) (lf 15235113123)) (node (lf 175926222913568) (lf 1103475377529241626) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 12349341728) (lf 1843297) (lf 1843297))) (node (node (lf 1695883) (lf 837753102903230488) (lf 1695883) (lf 1695883)) (node (lf 12550774955) (lf 125355869110316) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821735768159698950) (lf 6493920521460625080328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 999900284157935664) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 84022336846697872777953286) (lf 837769595577647158) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 109963645616186) (lf 1466419) (lf 1466419)) (node (lf 990906280989769868) (lf 7305658327697637818380) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986798647) (lf 1071965570348154950) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805747853) (lf 1026932871938015243) (lf 10805747853) (lf 10805747853)) (node (lf 106115288703129) (lf 136353133035596) (lf 106115288703129) (lf 106115288703129)) (node (lf 1531270608053633044) (lf 7305604289999667413014) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3277079))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 117657945423896) (lf 11611185285) (lf 11611185285)) (node (lf 6644392003) (lf 1103503965503078436) (lf 6644392003) (lf 6644392003)) (node (lf 9445746397716005126304) (lf 93469494558756) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5436088337) (lf 819749699509993516) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 8412616116499787612212) (lf 97318390292621) (lf 97318390292621)) (node (lf 40136939708425) (lf 90169080578056) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857051963562) (lf 999903583229689918) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7896026202252887867526) (lf 12214255627) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 169328347856932) (lf 8412634137495366893632) (lf 169328347856932) (lf 169328347856932)) (node (lf 14966989007) (lf 96766418878476) (lf 14966989007) (lf 14966989007)) (lf 1153058410315284664)) (node (node (lf 4228128799) (lf 1035944471588290644) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559963) (lf 123159932829786) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609976533143) (lf 855785094336987158) (lf 122609976533143) (lf 122609976533143)) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 53328528744465) (lf 1026943869671735392) (lf 53328528744465) (lf 53328528744465)) (node (lf 1548461) (lf 1103486371437723656) (lf 1548461) (lf 1548461)) (node (lf 999920078253867162) (lf 87971265249306) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1400971) (lf 3309929) (lf 1400971) (lf 1400971)) (node (lf 15503515811) (lf 9150422824656682041388) (lf 15503515811) (lf 15503515811)) (node (lf 125907571876035) (lf 2007224) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047258181) (lf 8191210143922015158310) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161191059) (lf 1116987274648551468) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 8412553067204515938358) (lf 16040468655) (lf 16040468655)) (node (lf 1663051) (lf 111059801817096) (lf 1663051) (lf 1663051)) (node (lf 140753461969072) (lf 7305793463174249873470) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 101715094446217) (lf 900825487650652224) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957911) (lf 8043735289215570313288) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027432137) (lf 114358605185036) (lf 14027432137) (lf 14027432137)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 16644104312) (lf 1335331) (lf 1335331)) (node (lf 105015911309471) (lf 134699570495500) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913153249393488019486) (lf 111061009776666) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 101166882275492) (lf 9150503889449974857772) (lf 101166882275492) (lf 101166882275492)) (node (lf 8412634141899923931268) (lf 134703462809670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 8781442906086034505770) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10268876933) (lf 963869282075574283) (lf 10268876933) (lf 10268876933)) (node (lf 11879702701) (lf 116560447045686) (lf 11879702701) (lf 11879702701)) (node (lf 42336231399437) (lf 7305604284502109274124) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 122058944790596) (lf 1859763) (lf 1859763))) (node (node (lf 14698373275) (lf 1035937874518523976) (lf 14698373275) (lf 14698373275)) (node (lf 9076653869361651826838) (lf 8265105227498765598796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916739) (lf 96766955749396) (lf 14295916739) (lf 14295916739)) (lf 3260685))) (node (node (node (lf 13221666949) (lf 3260753) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 105563317338136) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557171361) (lf 1103472079396962336) (lf 106115557171361) (lf 106115557171361)) (node (lf 1585320401457250336) (lf 107762877497376) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1433759) (lf 954846689523597323) (lf 1433759) (lf 1433759)) (node (lf 6862972516324592599178) (lf 8412535051706494795828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127007486189767) (lf 6493929528659879837704) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738633) (lf 107763951239216) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84023517546408279781031942) (lf 918834388870463542) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 8486421110491804434490) (lf 12282405043) (lf 12282405043)) (node (lf 5436465227) (lf 747674510937079820) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 130855440597066) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832377997) (lf 1117004866834595916) (lf 14832377997) (lf 14832377997)) (node (lf 12953526425) (lf 119860995244116) (lf 12953526425) (lf 12953526425)) (node (lf 1098999269653364884) (lf 828750302432985110) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3490073))) (node (node (node (lf 9740205138888510980100) (lf 3277151) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369281669) (lf 9150620972045170425880) (lf 15369281669) (lf 15369281669)) (node (lf 15235326147) (lf 1103490771497566246) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 96768029491236) (lf 6913040483) (lf 6913040483))) (node (node (lf 11879456909) (lf 918828891043889196) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580123812) (lf 7822338320538517733428) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 57729796874309) (lf 93467615510536) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 936856486981271620) (lf 1957999) (lf 1957999))) (node (node (lf 18143619768341) (lf 918836583665713163) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740181) (lf 116561118134336) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040714443) (lf 909828289194442764) (lf 16040714443) (lf 16040714443)) (lf 2105565)) (node (node (lf 6375596059) (lf 14228185172) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 9150612004428334268512) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108007568553951382) (lf 999900282413105174) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3309863))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 1035945571099918422) (lf 10805829783) (lf 10805829783)) (node (lf 846779546229620890) (lf 136354743648356) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 52232909840411) (lf 7305793441184017317910) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 10268844169) (lf 3440993) (lf 10268844169) (lf 10268844169)) (node (lf 8412526040113556504708) (lf 8412526040109193527340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235375299) (lf 134701315325990) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 108862657576996) (lf 15369789635) (lf 15369789635))) (node (node (lf 14027071633) (lf 954857688331354156) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 8412679166894570913844) (lf 3288719403) (lf 3288719403)) (node (lf 12101532526851584983048) (lf 12349145096) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1958063) (lf 999907981276201030) (lf 1958063) (lf 1958063))) (node (node (lf 1261021641035644936) (lf 963872583899070522) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9002857885867424759972) (lf 8412724209487914467392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412365) (lf 104463000387596) (lf 53331750412365) (lf 53331750412365)) (lf 140753864720572))) (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516225552) (lf 1035953267681312868) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356211759) (lf 16442785800) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853197) (lf 7010528444612839030810) (lf 14832853197) (lf 14832853197))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879637157) (lf 7527172396562072010796) (lf 11879637157) (lf 11879637157)) (node (lf 125907840344261) (lf 16443228222) (lf 125907840344261) (lf 125907840344261)) (node (lf 134155788370116) (lf 114360350015526) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 14161240211) (lf 819754097288069172) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 8486367065097252634678) (lf 16040452263) (lf 16040452263)) (node (lf 13893214411) (lf 999873891047030792) (lf 13893214411) (lf 13893214411)) (node (lf 811059) (lf 108864402407486) (lf 811059) (lf 811059))) (node (node (lf 828750302635278472) (lf 1116998270033264704) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135802102669463) (lf 8265123239698251857992) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709085524113) (lf 1071933684510949388) (lf 123709085524113) (lf 123709085524113)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 8412490000317058220056) (lf 11476967587) (lf 11476967587)) (node (lf 864796144030826654) (lf 1103473178237517846) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245099727) (lf 90170691190816) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1187979) (lf 102263641554955) (lf 1187979) (lf 1187979)) (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 16443490398) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 108863060230186) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 117110136316053) (lf 1035926879402246196) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766673) (lf 8486529194683838267446) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724082829) (lf 8781343810401557757964) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007253) (lf 909835983359918150) (lf 2007253) (lf 2007253))) (node (node (lf 10805797013) (lf 954875276826345483) (lf 10805797013) (lf 10805797013)) (node (lf 136901614297269) (lf 119860458373196) (lf 136901614297269) (lf 136901614297269)) (node (lf 14698569923) (lf 111060607123476) (lf 14698569923) (lf 14698569923)) (lf 3260687))) (node (node (node (lf 188423) (lf 3473749) (lf 188423) (lf 188423)) (node (lf 11611185315) (lf 8265060162915189489688) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933595545760) (lf 134700912672800) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025113761) (lf 10738270240) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 2214731789) (lf 1116976279532273688) (lf 2214731789) (lf 2214731789)) (node (lf 3020251149) (lf 8412580087702768582708) (lf 3020251149) (lf 3020251149)) (node (lf 8486430125394151096454) (lf 6493974564656153624584) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040878251) (lf 122057602613296) (lf 16040878251) (lf 16040878251))) (node (node (lf 118209782161559) (lf 1026920779659116598) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388643) (lf 119859250413626) (lf 12282388643) (lf 12282388643)) (node (lf 6375989323) (lf 7453250294686092181516) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 15972810856) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853200020) (lf 13691347020) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1531963) (lf 126458065109076) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 828753600967917590) (lf 52232641470487) (lf 52232641470487)) (lf 3277083)))) (node (node (node (node (lf 548875) (lf 3244337) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 14362435670) (lf 12819095707) (lf 12819095707)) (node (lf 12685107373) (lf 1103466580228128776) (lf 12685107373) (lf 12685107373)) (node (lf 1558295504352788506) (lf 8191246163922941165590) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1138699) (lf 3391845) (lf 1138699) (lf 1138699)) (node (lf 56628540203047) (lf 7822239236948668891180) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 16443113520) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 130852890460196) (lf 15504007331) (lf 15504007331))) (node (node (lf 1543675923) (lf 981879286095626284) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (node (lf 114912455598217) (lf 7305766411889671651336) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248936145) (lf 111063023288394) (lf 17248936145) (lf 17248936145))) (node (node (lf 84122774184073) (lf 1026922978950807610) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 126456722931776) (lf 1499191) (lf 1499191)) (node (lf 12396644407632502259728) (lf 108861046964236) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2105569))) (node (node (node (lf 1597579) (lf 3277119) (lf 1597579) (lf 1597579)) (node (lf 10805780625) (lf 15301640199) (lf 10805780625) (lf 10805780625)) (node (lf 11732412989545260630046) (lf 1103466580496564236) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843421) (lf 909828290133966874) (lf 1843421) (lf 1843421))) (node (node (lf 112711552868493) (lf 3375481) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637129) (lf 9150485875051465343020) (lf 11879637129) (lf 11879637129)) (node (lf 125907571875973) (lf 1103496271069052996) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 999890383721447462) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 900818890580885556) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416605713) (lf 7822338321638029361206) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698537163) (lf 82472767504396) (lf 14698537163) (lf 14698537163)) (node (lf 2007267) (lf 122058542137406) (lf 2007267) (lf 2007267))) (node (node (lf 10404368998033136959498) (lf 918844284206678088) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 135802505322663) (lf 125357748158536) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728595) (lf 675621314945531924) (lf 1728595) (lf 1728595)) (lf 3227913))) (node (node (node (lf 10000343173) (lf 3490121) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 100065759117336) (lf 12013854883) (lf 12013854883)) (node (lf 175926223028272) (lf 1103503964563554326) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 96767761055776) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1695889) (lf 810731504870522904) (lf 1695889) (lf 1695889)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 56630687948871) (lf 134706147213416) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720846502) (lf 11409358890) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7822230218758660702340) (lf 12080021515) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581233) (lf 7379562422871689527354) (lf 1581233) (lf 1581233)) (node (lf 114912724033677) (lf 90169349013516) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147479) (lf 130855172161606) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832328853) (lf 981896874993221643) (lf 14832328853) (lf 14832328853)) (node (lf 16711622839) (lf 9150611993433217990732) (lf 16711622839) (lf 16711622839)) (node (lf 46734814781461) (lf 130851816718356) (lf 46734814781461) (lf 46734814781461)) (lf 3162391))) (node (node (node (lf 1237127) (lf 3408215) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 112160387203096) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 1103490771363348516) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942032) (lf 7010528450110397169700) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3288473609) (lf 810742494416699403) (lf 3288473609) (lf 3288473609)) (node (lf 3020201997) (lf 7822320306140008218676) (lf 3020201997) (lf 3020201997)) (node (lf 1646665) (lf 87970057289736) (lf 1646665) (lf 1646665)) (node (lf 15973761194) (lf 909831590682116158) (lf 15973761194) (lf 15973761194))) (node (node (lf 118209782210711) (lf 1116992772206690358) (lf 118209782210711) (lf 118209782210711)) (node (lf 6863008549520194945170) (lf 136351925076026) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7449862223) (lf 8781415867995595816972) (lf 7449862223) (lf 7449862223)) (lf 25233924200)) (node (node (lf 1302559) (lf 981901273039798283) (lf 1302559) (lf 1302559)) (node (lf 1414164371814563866) (lf 125358687682646) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12618104419007622332438) (lf 93468555034646) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277089)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 14630838362) (lf 14966841503) (lf 14966841503)) (node (lf 1581245) (lf 1103475376321282056) (lf 1581245) (lf 1581245)) (node (lf 122610245001371) (lf 122055857782806) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 614411) (lf 3178857) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 7379535393577343860780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 134703329247300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139264549) (lf 12349390886) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 10134659219) (lf 1026915282369413164) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (node (lf 110514207752328) (lf 855758702970912776) (lf 110514207752328) (lf 110514207752328)) (node (lf 17181819088) (lf 1507432) (lf 17181819088) (lf 17181819088))) (node (node (lf 101715094462601) (lf 12483354682) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437512784544503578662) (lf 8486421118188385828936) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085573321) (lf 111060070252556) (lf 123709085573321) (lf 123709085573321)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 1117019160485757030) (lf 15100813457) (lf 15100813457)) (node (lf 106115691372719) (lf 1103490769752735756) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 8191210137324945391642) (lf 1826911) (lf 1826911))) (node (node (lf 13758734477) (lf 3473785) (lf 13758734477) (lf 13758734477)) (node (lf 12416491657) (lf 8043699245025388494892) (lf 12416491657) (lf 12416491657)) (node (lf 125908377182341) (lf 1103496271203270726) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 7453277332776530870314) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117108257235091) (lf 954862082686615563) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369129474381430800) (lf 8486421108292781178934) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 44535388921925) (lf 6493947545257412608012) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 108864805060676) (lf 2023635) (lf 2023635))) (node (node (lf 14698143899) (lf 1008916276754251848) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651925158) (lf 8486457149184428113996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151171) (lf 720657311219318804) (lf 5839151171) (lf 5839151171)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 7379562404179991855128) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691421881) (lf 1103492969715548186) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 999900283084193824) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1302663) (lf 900803497418096664) (lf 1302663) (lf 1302663)) (node (lf 11745452195) (lf 9150620983040286703660) (lf 11745452195) (lf 11745452195)) (node (lf 118210990497987) (lf 828743704423596040) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500755045) (lf 101166881767472) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84023517438318590189256710) (lf 900819990092513334) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 7822338323837052616762) (lf 3691421747) (lf 3691421747)) (node (lf 990904631520952460) (lf 7453232280287582666764) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986667575) (lf 114362765934666) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894357) (lf 1026932874555457612) (lf 12684894357) (lf 12684894357)) (node (lf 12416622745) (lf 8412679184486756958292) (lf 12416622745) (lf 12416622745)) (node (lf 186922681532436) (lf 84672461881366) (lf 186922681532436) (lf 186922681532436)) (lf 3293463))) (node (node (node (lf 40133852209157) (lf 3391835) (lf 40133852209157) (lf 40133852209157)) (node (lf 15369347237) (lf 119856968712216) (lf 15369347237) (lf 15369347237)) (node (lf 13356277955) (lf 134701181108260) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214564843680) (lf 765702103586127908) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 5436219409) (lf 837764092583575563) (lf 5436219409) (lf 5436219409)) (node (lf 103915460059301) (lf 8486403092794760036404) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729796874311) (lf 828753600028393480) (lf 57729796874311) (lf 57729796874311)) (node (lf 827469) (lf 104465953521726) (lf 827469) (lf 827469))) (node (node (lf 7896026205551489900678) (lf 12214951990) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 169328347856916) (lf 8486421113790339317824) (lf 169328347856916) (lf 169328347856916)) (node (lf 16040730831) (lf 792710507210866700) (lf 16040730831) (lf 16040730831)) (lf 136905708437688)) (node (node (lf 6375612447) (lf 1117009264881107028) (lf 6375612447) (lf 6375612447)) (node (lf 103916399583387) (lf 125358956118106) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804116066455) (lf 882806692101259286) (lf 135804116066455) (lf 135804116066455)) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 53330676293657) (lf 1117015861950873696) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 1103489669972656136) (lf 1564735) (lf 1564735)) (node (lf 999920078253801626) (lf 6272631660065350516762) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1663115) (lf 3342697) (lf 1663115) (lf 1663115)) (node (lf 12282355879) (lf 102266124582956) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289283) (lf 134705074077790) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047258149) (lf 107763280150566) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 102266795671606) (lf 11745452199) (lf 11745452199)) (node (lf 99739700883462732043010058) (lf 114358336749576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17181573296) (lf 7674728344649111994430) (lf 17181573296) (lf 17181573296))) (node (node (lf 101715631349897) (lf 954868683179196480) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015777091751) (lf 9150539933640156676168) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912724066449) (lf 122055186694156) (lf 114912724066449) (lf 114912724066449)) (lf 3260675))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 16643981323) (lf 2617548835) (lf 2617548835)) (node (lf 7084410014100092207262) (lf 1103464382010146836) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12913148743045081579550) (lf 114359544709146) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 385035) (lf 3219847) (lf 385035) (lf 385035)) (node (lf 96768164659336) (lf 112161729380396) (lf 96768164659336) (lf 96768164659336)) (node (lf 8412670170696942895236) (lf 1103512763877933126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214755541699262988326) (lf 855785095679164458) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 12147957909) (lf 981883680853491723) (lf 12147957909) (lf 12147957909)) (node (lf 1450159) (lf 8412679167994082541622) (lf 1450159) (lf 1450159)) (node (lf 5167996941) (lf 7453178237092054122508) (lf 5167996941) (lf 5167996941)) (node (lf 1728691) (lf 13154189380) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 1035937874786959432) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653868811560468630) (lf 8486466156383682871372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916691) (lf 12349243412) (lf 14295916691) (lf 14295916691)) (lf 3293453))) (node (node (node (lf 13221798021) (lf 3293521) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 7527172385566955733016) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288670369) (lf 1103473178908606496) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 108862389141536) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695903) (lf 963853892201398296) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 8486322028001467220020) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 828744803935240200) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760200) (lf 108863462883376) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615582834835) (lf 954863185621057590) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550840499) (lf 112162668904506) (lf 12550840499) (lf 12550840499)) (node (lf 5436465223) (lf 6494019602851450667020) (lf 5436465223) (lf 5436465223)) (node (lf 16577781975) (lf 13959495760) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684796045) (lf 1117004867103031372) (lf 12684796045) (lf 12684796045)) (node (lf 16711688377) (lf 123159530176596) (lf 16711688377) (lf 16711688377)) (node (lf 1098995421161226388) (lf 87970996813846) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522841))) (node (node (node (lf 9740205143286557491204) (lf 3318163) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 99517413499013) (lf 126454038577176) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624729795) (lf 1103492970520854566) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 792723701350400036) (lf 6913024067) (lf 6913024067))) (node (node (lf 14026940557) (lf 918828887084204043) (lf 14026940557) (lf 14026940557)) (node (lf 846773498580123788) (lf 8412634130898297126964) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535120437257) (lf 96766150443016) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648378493358686254) (lf 13154844740) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 13745439023113) (lf 918836587893719098) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517816152213) (lf 8412679173491640680512) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966972615) (lf 936849886958714892) (lf 14966972615) (lf 14966972615)) (lf 2105533)) (node (node (lf 4228112407) (lf 14227767307) (lf 4228112407) (lf 4228112407)) (node (lf 102816351084699) (lf 125359358771296) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108003719927611542) (lf 101165136936982) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326247))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 12819112095) (lf 1117010364392734806) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 136354877866086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 50033349713947) (lf 107762206408726) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 13490069641) (lf 3490145) (lf 13490069641) (lf 13490069641)) (node (lf 1368103) (lf 8486313016404165951532) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1103512761730449446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 111061680865316) (lf 15369789603) (lf 15369789603))) (node (node (lf 14027202705) (lf 963864887317676076) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 9150548929844295155764) (lf 3288719399) (lf 3288719399)) (node (lf 114912455614661) (lf 999900281473581064) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911055) (lf 108864000032838) (lf 16040911055) (lf 16040911055))) (node (node (lf 1261025489527685128) (lf 963872580610506763) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9002857885867424759956) (lf 123158187999296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 7305793435686459179020) (lf 53331750395977) (lf 53331750395977)) (lf 2105593))) (node (node (node (lf 1597575) (lf 3440955) (lf 1597575) (lf 1597575)) (node (lf 10805829785) (lf 1035953267949748324) (lf 10805829785) (lf 10805829785)) (node (lf 35738356211743) (lf 1103503963624030216) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810651) (lf 7453250302382673575962) (lf 1810651) (lf 1810651))) (node (node (lf 112709673787525) (lf 3391859) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416508069) (lf 7822320301741961707564) (lf 12416508069) (lf 12416508069)) (node (lf 112713432342661) (lf 1103503967247908926) (lf 112713432342661) (lf 112713432342661)) (node (lf 134155788370084) (lf 122056931524646) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 7748434236364146507923) (lf 819754091852234763) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 9150449851752004452406) (lf 16040583343) (lf 16040583343)) (node (lf 13758980291) (lf 81373255860236) (lf 13758980291) (lf 13758980291)) (node (lf 679987) (lf 891817186803892286) (lf 679987) (lf 679987))) (node (node (lf 828750302635262088) (lf 12886007872) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015642841239) (lf 119860189937736) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027399313) (lf 6493929535256949604372) (lf 14027399313) (lf 14027399313)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 94568200896536) (lf 12013838499) (lf 12013838499)) (node (lf 860289795624386718) (lf 1103490770423824406) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245099679) (lf 828753601639006240) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1187975) (lf 117656804573195) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 8412697176895033917484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630151028807) (lf 2007144) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 111062083518506) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12147925125) (lf 1116991672695062580) (lf 12147925125) (lf 12147925125)) (node (lf 12953460909) (lf 125356540198966) (lf 12953460909) (lf 12953460909)) (node (lf 121509793849541) (lf 87970325725196) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007221) (lf 114362497499206) (lf 2007221) (lf 2007221))) (node (node (lf 10805797005) (lf 963882479503720524) (lf 10805797005) (lf 10805797005)) (node (lf 12953526455) (lf 8412724216084984234060) (lf 12953526455) (lf 12953526455)) (node (lf 14698569875) (lf 114359142055956) (lf 14698569875) (lf 14698569875)) (lf 3293455))) (node (node (node (lf 319495) (lf 3490133) (lf 319495) (lf 319495)) (node (lf 12148056227) (lf 8412634115505134338072) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933595480224) (lf 1103512761327796256) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345490593) (lf 130852622024736) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 3288473613) (lf 1116976279800709144) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 9150449850652492824628) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 828750301493461000) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040681643) (lf 11812012080) (lf 16040681643) (lf 16040681643))) (node (node (lf 100615985488019) (lf 1026920777309929483) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 123157785346106) (lf 12282388627) (lf 12282388627)) (node (lf 7449731147) (lf 93467883945996) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 1071978764487688286) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 990895282853200012) (lf 963886877550231636) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 34638576050203) (lf 136353669906516) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641372183) (lf 91269531746326) (lf 52232641372183) (lf 52232641372183)) (lf 3293467)))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 1026940568519524363) (lf 14966579355) (lf 14966579355)) (node (lf 1548475) (lf 1103469878763061256) (lf 1548475) (lf 1548475)) (node (lf 122610379350219) (lf 891795196571336726) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 106507) (lf 3457381) (lf 106507) (lf 106507)) (node (lf 10846928735012479320070) (lf 8412535047308448284716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530505183301) (lf 1103503966308384816) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859779) (lf 6494019617145101828134) (lf 1859779) (lf 1859779))) (node (node (lf 1812111379) (lf 1008900883859898412) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 8486529193584326639668) (lf 4228243495) (lf 4228243495)) (node (lf 114362699792580) (lf 7674701293364533772296) (lf 114362699792580) (lf 114362699792580)) (node (lf 17248936113) (lf 13960151120) (lf 17248936113) (lf 17248936113))) (node (node (lf 101715094462613) (lf 1116994971229945914) (lf 101715094462613) (lf 101715094462613)) (node (lf 30239992635415) (lf 136352327729216) (lf 30239992635415) (lf 30239992635415)) (node (lf 12396644407632368042000) (lf 8191246158425383026700) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2105537))) (node (node (node (lf 1335443) (lf 3309887) (lf 1335443) (lf 1335443)) (node (lf 12953329817) (lf 15301927012) (lf 12953329817) (lf 12953329817)) (node (lf 106115691405495) (lf 1103478675124649996) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 12349292570) (lf 14832804045) (lf 14832804045))) (node (node (lf 11610988677) (lf 3408249) (lf 11610988677) (lf 11610988677)) (node (lf 12416508041) (lf 109962706092076) (lf 12416508041) (lf 12416508041)) (node (lf 125908377247941) (lf 16443277380) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273482311) (lf 8781650069469870669862) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 46732801122309) (lf 918833289090400308) (lf 46732801122309) (lf 46732801122309)) (node (lf 11215908654132681342992) (lf 7896125297933001785398) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698504387) (lf 6051225687487578062860) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 12751536190) (lf 2007251) (lf 2007251))) (node (node (lf 85232590957989897410068490) (lf 954873081225707592) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 126457259802696) (lf 135802505322647) (lf 135802505322647)) (node (lf 5839167571) (lf 6493974571253223391252) (lf 5839167571) (lf 5839167571)) (lf 3260681))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 7527109335172172431384) (lf 15235080355) (lf 15235080355)) (node (lf 175926223028256) (lf 134700241584150) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926440472734) (lf 855785095008075808) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1302667) (lf 819738704125280280) (lf 1302667) (lf 1302667)) (node (lf 102815948431523) (lf 8486529189186280128556) (lf 102815948431523) (lf 102815948431523)) (node (lf 98530627489893313900199942) (lf 6272523563778688778248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 130853293113386) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1237015) (lf 12080734260) (lf 1237015) (lf 1237015)) (node (lf 1450129) (lf 7527172404258653405242) (lf 1450129) (lf 1450129)) (node (lf 121510062301325) (lf 738667311682322444) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147447) (lf 999907975907491910) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684845197) (lf 1008918473160097803) (lf 12684845197) (lf 12684845197)) (node (lf 136901614297241) (lf 125358016593996) (lf 136901614297241) (lf 136901614297241)) (node (lf 186922681647172) (lf 6272586621870053474326) (lf 186922681647172) (lf 186922681647172)) (lf 3211543))) (node (node (node (lf 1368199) (lf 3424599) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 116558433779736) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033730115) (lf 1103492970386636836) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714698912) (lf 7305676355290286866468) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5435957257) (lf 810742500255236140) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 8043681235024925491252) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453701) (lf 720650714149552136) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973564586) (lf 936853188446388286) (lf 15973564586) (lf 15973564586))) (node (node (lf 6715326495144419672198) (lf 1116992772475125814) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482805) (lf 109964048269376) (lf 1482805) (lf 1482805)) (node (lf 14027448523) (lf 7010555458514021908492) (lf 14027448523) (lf 14027448523)) (lf 140754200477940)) (node (node (lf 2214846491) (lf 1026937272333533268) (lf 2214846491) (lf 2214846491)) (node (lf 1414162721943142426) (lf 126458199326806) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 118211661586583) (lf 8191120063133374562326) (lf 118211661586583) (lf 118211661586583)) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 14630469643) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685058221) (lf 1103478674856214536) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 10067181590) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1155211) (lf 3211625) (lf 1155211) (lf 1155211)) (node (lf 11745419427) (lf 7527109346167288709164) (lf 11745419427) (lf 11745419427)) (node (lf 112713432342723) (lf 134703463465030) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778806341) (lf 999900283486847014) (lf 6778806341) (lf 6778806341))) (node (node (lf 10403094675) (lf 1035922481355735084) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 136351522422836) (lf 11879702695) (lf 11879702695)) (node (lf 114362699792520) (lf 107761266884616) (lf 114362699792520) (lf 114362699792520)) (node (lf 17181819056) (lf 15973417070) (lf 17181819056) (lf 17181819056))) (node (node (lf 88520954912905) (lf 12482723851) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512784544503578646) (lf 9150503904843137646664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14027448521) (lf 909804097522712588) (lf 14027448521) (lf 14027448521)) (lf 3195139))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 15101075617) (lf 15436144742) (lf 15101075617) (lf 15101075617)) (node (lf 106115691372703) (lf 1103496267310956556) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034775) (lf 107762474844186) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416589961) (lf 8265060173910305767468) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172896167502018) (lf 16443293766) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 96768432144426) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12147925139) (lf 954862086377865268) (lf 12147925139) (lf 12147925139)) (node (lf 1369129474381414416) (lf 112162400469046) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 44535388921869) (lf 828747003226963980) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 8781541999571487998020) (lf 2023603) (lf 2023603))) (node (node (lf 12550627475) (lf 1026930675263766600) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651925142) (lf 9150539935839179931724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430150867) (lf 7453250299084138692628) (lf 14430150867) (lf 14430150867)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 7527136356769936703512) (lf 1351717) (lf 1351717)) (node (lf 106115691389089) (lf 16442933274) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818512) (lf 104464342564896) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1433735) (lf 918817895927611416) (lf 1433735) (lf 1433735)) (node (lf 12550791339) (lf 126455380754476) (lf 12550791339) (lf 12550791339)) (node (lf 127007083520195) (lf 81372987424776) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498697) (lf 7305766433879904206896) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84023517546404981246148614) (lf 918834388602028086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 7896125300132025040954) (lf 3959857203) (lf 3959857203)) (node (lf 990906280989720716) (lf 91268860657676) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16712130791) (lf 122059347443786) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832378005) (lf 1035940073541779532) (lf 14832378005) (lf 14832378005)) (node (lf 16711622837) (lf 9150548947436481200212) (lf 16711622837) (lf 16711622837)) (node (lf 121510330671253) (lf 8191048005539336503318) (lf 121510330671253) (lf 121510330671253)) (lf 3326231))) (node (node (node (lf 9739988966106397196292) (lf 3440987) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 123155503644696) (lf 12148056197) (lf 12148056197)) (node (lf 13624713411) (lf 1103512761596231716) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214430625952) (lf 8781415881189735350308) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 9731940489) (lf 837764098019508268) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 9150485879449511854132) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453641) (lf 91268592222216) (lf 44535120453641) (lf 44535120453641)) (node (lf 827437) (lf 891820490707484740) (lf 827437) (lf 827437))) (node (node (lf 7896026205551422750854) (lf 900822189115768890) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1387137825643986964) (lf 112163071557696) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 13893198023) (lf 855785093665898508) (lf 13893198023) (lf 13893198023)) (lf 140754200461496)) (node (node (lf 2080595991) (lf 1117009265149542484) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 126458467762266) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108007568553951430) (lf 891813891356016662) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 1597573) (lf 1597573)) (node (lf 53330676293649) (lf 15033491552) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356244535) (lf 1103490769484300296) (lf 35738356244535) (lf 35738356244535)) (node (lf 990912328639266970) (lf 6493992588950267789338) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 15503646887) (lf 7527136367765052981292) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311491) (lf 16443179112) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 108862791794726) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013723795) (lf 11543085063) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 7379562420672666271798) (lf 12819226795) (lf 12819226795)) (node (lf 12175202411205714526218) (lf 122054918258696) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974931) (lf 107764890763326) (lf 974931) (lf 974931))) (node (node (lf 6789122479188201341064) (lf 954868679756480523) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015777091735) (lf 116561655005256) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101206733) (lf 9396092940) (lf 15101206733) (lf 15101206733)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 16644137080) (lf 2885984291) (lf 2885984291)) (node (lf 864796144299327662) (lf 16442884116) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025195679) (lf 122056126218266) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 101166211170440) (lf 8412670155297269645356) (lf 101166211170440) (lf 101166211170440)) (node (lf 8412670172895966150788) (lf 16443326538) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 12349423658) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14295441557) (lf 981883684142137396) (lf 14295441557) (lf 14295441557)) (node (lf 12953460911) (lf 117659958689846) (lf 12953460911) (lf 12953460911)) (node (lf 5436448837) (lf 84671790792716) (lf 5436448837) (lf 5436448837)) (node (lf 1108019663920054450) (lf 130855037943876) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073901723) (lf 1117002667811340360) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719541) (lf 117661435084876) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698602707) (lf 855765300040679444) (lf 14698602707) (lf 14698602707)) (lf 3162383))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894275589) (lf 9150485864056349065240) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197695649) (lf 1103486373048336416) (lf 141300197695649) (lf 141300197695649)) (node (lf 193520556703776) (lf 111061412429856) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1695919) (lf 1026904286984699928) (lf 1695919) (lf 1695919)) (node (lf 26941055131685) (lf 100067638165556) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023044291) (lf 82472499068936) (lf 127008023044291) (lf 127008023044291)) (node (lf 1621361843598311496) (lf 891809490222497840) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 118207768879251) (lf 954863182198259723) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170915) (lf 116560715481146) (lf 12148170915) (lf 12148170915)) (node (lf 6376005711) (lf 828755799320117260) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 130855843250256) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832279693) (lf 13690830855) (lf 14832279693) (lf 14832279693)) (node (lf 136902151184537) (lf 9150611997831264501844) (lf 136902151184537) (lf 136902151184537)) (node (lf 9003002017000365523092) (lf 720658410730946582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162395))) (node (node (node (lf 9740205143287027277830) (lf 3342687) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125906229502117) (lf 136349643374616) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 1103496269055787046) (lf 14161600707) (lf 14161600707)) (node (lf 6913024035) (lf 855785095276511268) (lf 6913024035) (lf 6913024035))) (node (node (lf 10805715081) (lf 918828891312324652) (lf 10805715081) (lf 10805715081)) (node (lf 846771849111306380) (lf 112162266251316) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729259970569) (lf 882806691161735176) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648378493358686254) (lf 107764488405060) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 18143619768329) (lf 954865384644313146) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916265447589) (lf 117660629778496) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040714439) (lf 12349177868) (lf 16040714439) (lf 16040714439)) (lf 2007261)) (node (node (lf 6375596055) (lf 981902375571374166) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221098) (lf 126458870415456) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1108007568553853078) (lf 7305766419586253045782) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162411))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 14362402902) (lf 14966595743) (lf 14966595743)) (node (lf 12953559227) (lf 1103458883646619656) (lf 12953559227) (lf 12953559227)) (node (lf 1558297154224275530) (lf 882787997316579350) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 13490135177) (lf 3514795) (lf 13490135177) (lf 13490135177)) (node (lf 30239724199971) (lf 98967589650476) (lf 30239724199971) (lf 30239724199971)) (node (lf 1613893) (lf 16443064362) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 114360215797796) (lf 1892579) (lf 1892579))) (node (node (lf 7674638256168252833928) (lf 963864887586111532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 117659824472116) (lf 4228259887) (lf 4228259887)) (node (lf 110514274869385) (lf 101164197412872) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911055) (lf 936859785516154954) (lf 16040911055) (lf 16040911055))) (node (node (lf 1261025489527668744) (lf 981886979388424203) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9002857884217955877012) (lf 9150611986836148224064) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 107761535320076) (lf 53331750395921) (lf 53331750395921)) (lf 17249018081))) (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 12953329823) (lf 1117018060974129252) (lf 12953329823) (lf 12953329823)) (node (lf 34638576148527) (lf 134699302060040) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305045) (lf 93468823470106) (lf 15101305045) (lf 15101305045))) (node (node (lf 11611021453) (lf 3506547) (lf 11611021453) (lf 11611021453)) (node (lf 11208532105) (lf 8412616112101741101100) (lf 11208532105) (lf 11208532105)) (node (lf 125908377215173) (lf 134702925938750) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099004218327990436) (lf 11140923430) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1220629) (lf 837768490630152203) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 8486403093894271664182) (lf 1450033) (lf 1450033)) (node (lf 14698520779) (lf 6272568601973985820684) (lf 14698520779) (lf 14698520779)) (node (lf 1666396739890462770) (lf 111063425695806) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269787) (lf 12885426187) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 123158724870216) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101206673) (lf 828744804740546580) (lf 15101206673) (lf 15101206673)) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 98966247473176) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 1103496267982045206) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973774) (lf 91270202834976) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1302673) (lf 774702701744422923) (lf 1302673) (lf 1302673)) (node (lf 10994466657705893576714) (lf 119858310889516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 56630687899719) (lf 16443621486) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 114360618450986) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14295408773) (lf 1116991672963498036) (lf 14295408773) (lf 14295408773)) (node (lf 11879686289) (lf 126456051843126) (lf 11879686289) (lf 11879686289)) (node (lf 112713566560397) (lf 6272631652368769122316) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 122059079008326) (lf 2023543) (lf 2023543))) (node (node (lf 12684894363) (lf 963882476215304203) (lf 12684894363) (lf 12684894363)) (node (lf 136902151184567) (lf 8486511192379956658252) (lf 136902151184567) (lf 136902151184567)) (node (lf 8043744303020015894674) (lf 122055723565076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326223))) (node (node (node (lf 581639) (lf 3539285) (lf 581639) (lf 581639)) (node (lf 15369281699) (lf 8486421091800106762264) (lf 15369281699) (lf 15369281699)) (node (lf 9445602264933327044768) (lf 1103473179177041956) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123709890896033) (lf 6272640672762163413028) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5435957261) (lf 10201653272) (lf 5435957261) (lf 5435957261)) (node (lf 3288703013) (lf 105565196386356) (lf 3288703013) (lf 3288703013)) (node (lf 8486466157489772093574) (lf 7231844327605877866504) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15235375275) (lf 130853695766576) (lf 15235375275) (lf 15235375275))) (node (node (lf 118208171532435) (lf 1026920779927552054) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (node (lf 6375989319) (lf 8191120057635816423436) (lf 6375989319) (lf 6375989319)) (lf 206716307161192)) (node (node (lf 990895282450497676) (lf 963886874261880843) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1414164371814629418) (lf 119861129461846) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12618104422856248672326) (lf 747680008495218710) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3211553)))) (node (node (node (node (lf 548883) (lf 3375413) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 1117012563684425818) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 1103472077786349576) (lf 12953559221) (lf 12953559221)) (node (lf 122610245066955) (lf 111060741341206) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 221195) (lf 3359079) (lf 221195) (lf 221195)) (node (lf 10847144907794593103878) (lf 8486322023603420708908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042054213) (lf 134701986414640) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859747) (lf 96768163708966) (lf 1859747) (lf 1859747))) (node (node (lf 5570207763) (lf 1026915282100977708) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 125356405981236) (lf 7449468967) (lf 7449468967)) (node (lf 936859236700815496) (lf 104462731952136) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040730801) (lf 114361558171728) (lf 16040730801) (lf 16040730801))) (node (node (lf 88520954929289) (lf 1116994971498381370) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638307581975) (lf 7822338331533634011208) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912858317001) (lf 891789699013197836) (lf 114912858317001) (lf 114912858317001)) (lf 17248821441))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 15100813465) (lf 15301640203) (lf 15100813465) (lf 15100813465)) (node (lf 106115691405487) (lf 134702523580428) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810645) (lf 999900282681540634) (lf 1810645) (lf 1810645))) (node (node (lf 13758472325) (lf 3424633) (lf 13758472325) (lf 13758472325)) (node (lf 12416589989) (lf 7822338316140471222316) (lf 12416589989) (lf 12416589989)) (node (lf 117111747289221) (lf 1103503967650562116) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 7010555475006696325162) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10182981044251920580612) (lf 918833285130780683) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1369121227842879504) (lf 8043699250522946633782) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8043708269824413548682) (lf 6125012663782550487052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 130854635290686) (lf 2007219) (lf 2007219))) (node (node (lf 10671579283) (lf 963880280480464968) (lf 10671579283) (lf 10671579283)) (node (lf 135801968320663) (lf 136352864600136) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107603027) (lf 828750302298767380) (lf 6107603027) (lf 6107603027)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3244363) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 8412553050711841521688) (lf 12013887651) (lf 12013887651)) (node (lf 1441187619047604256) (lf 1103512760656707606) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1004422578034032798) (lf 891813892027105312) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1433739) (lf 837753102634795032) (lf 1433739) (lf 1433739)) (node (lf 11611234467) (lf 9150611975841031946284) (lf 11611234467) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 76974940848136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 12349472816) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 47832447000599) (lf 837769590141796363) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460881) (lf 9150485882748046737466) (lf 12953460881) (lf 12953460881)) (node (lf 990906280989769924) (lf 6272640659568023879692) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986798679) (lf 8781650087062056714310) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832328845) (lf 1026932874287022156) (lf 14832328845) (lf 14832328845)) (node (lf 12953526453) (lf 126457528238156) (lf 12953526453) (lf 12953526453)) (node (lf 186922681647124) (lf 7010456384819777716246) (lf 186922681647124) (lf 186922681647124)) (lf 3227927))) (node (node (node (lf 1630343) (lf 3490135) (lf 1630343) (lf 1630343)) (node (lf 12148121765) (lf 9150548914451132366872) (lf 12148121765) (lf 12148121765)) (node (lf 5033746499) (lf 16443015204) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564941984) (lf 7453250307880231714852) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 3288604689) (lf 819749693805658123) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511147) (lf 8265042163909842763828) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729259987013) (lf 6272631650169745866760) (lf 57729259987013) (lf 57729259987013)) (node (lf 15168258218) (lf 12752191550) (lf 15168258218) (lf 15168258218))) (node (node (lf 7895918115861830975622) (lf 12214919222) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 29140480991253) (lf 7896125303430559924288) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448519) (lf 7305703363693911605260) (lf 14027448519) (lf 14027448519)) (lf 1153058410315284664)) (node (node (lf 2214846487) (lf 1026937269984591883) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559979) (lf 136353804124246) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804653068487) (lf 96767089967126) (lf 135804653068487) (lf 135804653068487)) (lf 3227941)))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 14630871130) (lf 1318945) (lf 1318945)) (node (lf 1548469) (lf 134702523547656) (lf 1548469) (lf 1548469)) (node (lf 999920078253867210) (lf 130851950936086) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1269899) (lf 3228009) (lf 1269899) (lf 1269899)) (node (lf 12282290339) (lf 8412553061706957799468) (lf 12282290339) (lf 12282290339)) (node (lf 117111478853827) (lf 134704134553680) (lf 117111478853827) (lf 117111478853827)) (node (lf 55531981545509) (lf 104464745218086) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 12013707411) (lf 1035922481624170540) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 7527109351664846848054) (lf 12819243183) (lf 12819243183)) (node (lf 114362699776136) (lf 108860778528776) (lf 114362699776136) (lf 114362699776136)) (node (lf 15973613744) (lf 122058139566174) (lf 15973613744) (lf 15973613744))) (node (node (lf 101715631349909) (lf 12483387450) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437512780695877238806) (lf 112163608428616) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709085556937) (lf 8781559983183671934988) (lf 123709085556937) (lf 123709085556937)) (lf 3227907))) (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624741008) (lf 15435874315) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015911309487) (lf 16442818572) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034767) (lf 108861986488346) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 139275) (lf 3539321) (lf 139275) (lf 139275)) (node (lf 828759099600830600) (lf 8486421102795223040044) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7822338331541218279556) (lf 1103503967784779846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798918) (lf 792726999885283370) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14295408787) (lf 963869285364187188) (lf 14295408787) (lf 14295408787)) (node (lf 11879702701) (lf 8412670160794827784246) (lf 11879702701) (lf 11879702701)) (node (lf 5167996997) (lf 7010456379322219577356) (lf 5167996997) (lf 5167996997)) (node (lf 1859795) (lf 114362363281476) (lf 1859795) (lf 1859795))) (node (node (lf 14698111123) (lf 1026930675532202056) (lf 14698111123) (lf 14698111123)) (node (lf 9076626847213796245654) (lf 116561923440716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698586323) (lf 93468420816916) (lf 14698586323) (lf 14698586323)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338083) (lf 8412580072309605793816) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197744825) (lf 1103503964831989786) (lf 141300197744825) (lf 141300197744825)) (node (lf 193520556818464) (lf 7305793446681575456800) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1695879) (lf 954846692946640920) (lf 1695879) (lf 1695879)) (node (lf 12550758563) (lf 136350985551916) (lf 12550758563) (lf 12550758563)) (node (lf 118211393167559) (lf 666607518621007880) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755017) (lf 104465416306736) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84023517546408279848181766) (lf 918834384642424843) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3959873587) (lf 8412634134196832010298) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 8191102043237306908684) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 13556842570) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684894349) (lf 1035940073810214988) (lf 12684894349) (lf 12684894349)) (node (lf 136901614280857) (lf 117661971955796) (lf 136901614280857) (lf 136901614280857)) (node (lf 1098999269653364932) (lf 6493974572352735019030) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3408153))) (node (node (node (lf 79791760533807327459983364) (lf 3539291) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369412773) (lf 125354526933016) (lf 15369412773) (lf 15369412773)) (node (lf 14161584323) (lf 1103486373450989606) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 7010555471708161441828) (lf 1859683) (lf 1859683))) (node (node (lf 10805715085) (lf 900814492534374444) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 109963242962996) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 6494019600652427411464) (lf 57729259986953) (lf 57729259986953)) (node (lf 630829) (lf 909834889216999492) (lf 630829) (lf 630829))) (node (node (lf 1253401) (lf 900822184887795723) (lf 1253401) (lf 1253401)) (node (lf 169328347742228) (lf 8412670166292385923136) (lf 169328347742228) (lf 169328347742228)) (node (lf 14966972619) (lf 882806691430170636) (lf 14966972619) (lf 14966972619)) (lf 2105589)) (node (node (lf 4228112411) (lf 14227767303) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 136354072559706) (lf 105015911276699) (lf 105015911276699)) (node (lf 999917328870719638) (lf 12349259798) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260711)))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 1138823) (lf 1138823)) (node (lf 10625612834976808763408) (lf 15033171979) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356244527) (lf 1103492968507588616) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 6272640667264605274138) (lf 15101305051) (lf 15101305051))) (node (node (lf 9887652990688889487364) (lf 3309935) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 127005875298467) (lf 8412580083304722071596) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182403) (lf 1103489673596534846) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778560549) (lf 8191246172719034187814) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 11543085067) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 7527136373262611120182) (lf 16040452267) (lf 16040452267)) (node (lf 12175256455500754599946) (lf 9127657480) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 882809987549134910) (lf 974899) (lf 974899))) (node (node (lf 720660063086346376) (lf 963875882433953856) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135802505339063) (lf 9150548940839411433544) (lf 135802505339063) (lf 135802505339063)) (node (lf 14027432081) (lf 130851279847436) (lf 14027432081) (lf 14027432081)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 7379472332187444281368) (lf 2886000675) (lf 2886000675)) (node (lf 864796144299327646) (lf 1103469879702585366) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025162959) (lf 10335617050) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (node (lf 101166882275464) (lf 9150539918246993887276) (lf 101166882275464) (lf 101166882275464)) (node (lf 8412670172896167501956) (lf 16443375696) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 127008828350631) (lf 104465013653546) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 99516071190661) (lf 1026919680147488820) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460909) (lf 119858981978166) (lf 12953460909) (lf 12953460909)) (node (lf 44535388872717) (lf 8191048000041778364428) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 999906876395864132) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 13422878792) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 8265123241897275113548) (lf 12416639157) (lf 12416639157)) (node (lf 14430134467) (lf 107762072190996) (lf 14430134467) (lf 14430134467)) (lf 3211535))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (node (lf 10773348923200854310916) (lf 109961363914776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7121298999747529801888) (lf 16442982432) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025212113) (lf 114359947362336) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 7600842271574581133446) (lf 1026904284635267083) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131661) (lf 102266661453876) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023109831) (lf 675614717875765256) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361843598295112) (lf 111062486171696) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 100615985504407) (lf 963870384875814966) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170899) (lf 8412679170193105797178) (lf 12148170899) (lf 12148170899)) (node (lf 7449747535) (lf 7010528436916257636364) (lf 7449747535) (lf 7449747535)) (node (lf 16577650871) (lf 999913473465630800) (lf 16577650871) (lf 16577650871))) (node (node (lf 846764701211852940) (lf 13691314252) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16711622809) (lf 125358553464916) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653250196) (lf 6272631657866327261206) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195163))) (node (node (node (lf 10268778629) (lf 3375457) (lf 10268778629) (lf 10268778629)) (node (lf 125905692565637) (lf 7379508371979579588652) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235342531) (lf 16443031590) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 12349374500) (lf 15504023779) (lf 15504023779))) (node (node (lf 14026940553) (lf 954857688062918700) (lf 14026940553) (lf 14026940553)) (node (lf 846773498580074636) (lf 8412670159695316156468) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 57729796874249) (lf 891813890416492552) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958119) (lf 936857586492899398) (lf 1958119) (lf 1958119))) (node (node (lf 18143619751945) (lf 954865381221548043) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916265447573) (lf 8412697187890150195264) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040845519) (lf 101164465848332) (lf 16040845519) (lf 16040845519)) (lf 2007229)) (node (node (lf 6375858207) (lf 1008923973335646294) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844221082) (lf 136354475212896) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076798001593970114710) (lf 104463671476246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p29976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x117a868c4950b32153a3eec8b90fb9433e085817902a1433601784bca17b025c10690bca1971b4c59050c980da080c1d0816ca18f080c06f50c582b604927c1c04f1f050a3e032828e8f87168411b40c18f860302861c10d0351430643d87e5035142fe082856f01bd42f608290bb8ae2037a85cc5a10e35214e41f87a68f7b030442987bca16f0cec06f451f88de147a85ac30920492106420884d91762132859c0990626037a858c06101821ef445c87a700f2001445e5045868e037a421c0df012a07923e0c0c1208a054a003c0c10f7a1f0445c88a90f4e210c00384cca15f167438d4007800e01e2856c5710c9d42ae1c787f88f8b00dc05146fd81821f1443d889f0df91e6607585610f311f1e3e380c0a15303043de88b90f4e01e2853c06102fa054a3ccc4f700c21e62813c7bd018122f6813828e914b22f44528726a1430184850442987ca10a2852c17d214703a403ec06100f9428601d8074a0a705f407483050ff140c622483328b17194c2c547f980c2414c43d87f9051a00340029030a0a701843d787d320a520ae44e882aa13f1f3c3f0509d90f6201284dc24305f542660899078908f20bc4235097905a21ec3f247bf8f7e0302819c3e5018240cc0d4509586321c4a849d01d08a14246839821e87370e6c232508f80c2038404f8077211b1eac3db42c587ca0b12845c5b10c6a1822844c63517f5421e04882c4904722f44114803913a200a3ddc80510f61eea80ec8af10693eee2d7901c8f431e8443248739f76195a410c8bd10e51e963d28820915f22c445750858f8a0302430c8bd10c13ebe1aa83728ffb1ff47d7832ca107402c1b8508186aa0dc283fc20b088941f61a58460a0f715cc06f507980d6083c1ce816ca0ef22e43fe507591521fd2839c7e90f5722a43d5506380ca418a838c063018241140ac506f900e0cca836c8bf104141ae06d8444a0d30dc4832d00b0ecd1ed683287b4a0cf1ffc832d04d065d06560258194a0c700e403a5061a01a1d9a82cc8bb0f69410603290588fe30394172832e8f3b012402581e68f271fc43fc87930f3a1e9c4229040a0bf1f04060479981821ef43e087930f321e9c4219041a08201e282ec8a91085416e406832ea0b308fc147505788de1794268505581821ef43c98807065d414e03a800302a1414604f832d209f1ed4826c8bb1011412e04d90498ada037a823d0450181410e82180c08f9f22a43e750458f9e22a43e050438f863ea40a8480d8f3a2032820c007099d1f2e45c87caa07f018c01d80e902fa408e03a80c120461e9a81ec89d0fc540ee28284b8a05b40b43f8503983ea054281bc321076d40d645c87f08fbf22ec3ef483f917220fa819c7df11761efa428c7e3113a21423fbc11302d91f463e8889d0fed40c60a88075205f1f2c816c8b90f4d40ae1a58468a0531e743fc50278ff203043ce87c48383025c0e05025847e0a320e0c11b0381408e45c87bca043025c0e0443f8af619aa21ec43f01b210f240fc743094218b42eb47a38f46207a7eccfd91041407e3a187709f93104c3188fc8a03b173c80dc8650ed21e863d088b4a0330d2c80bc78d0e3540560b183b6a02702a42aa50118e921b5c3b2500f90ca0d543d0881506e53f2e7e58820a01b0dcc805c8ad102322f44085009915a1da2800c74520011e7e457879f106a112a803c3270895214e3c988530b11401620b8782a0071d3c26385e6a0030d641c24fff842611047fec0dd0c993fee3c28ff98eb221a27fbc12706e50f1e3ac873f0f120f1c3b8476f8e7e1e143b74ff58ebe3fce39f87850ed93fc639283729fdf3e8c0194fed8e86049c2ec4feb910a1e847f4c837089920c639f85b510613f9e2d786089fcb086c2264831829217623d2c7a5106211327f1c44d072a3f864188819917e20627efc65510c222f44404fdd8b6218227edc7430b6a18bc09e85d89fb322fc4074fd78c5e1e0a7eac35306e53f4e04385149fa3053c1ca4fcf8f121cfc1ed87708fb31e843ec4fcd90be21c645f88709f9722fc45548698e7e1db2409c8bf10d10d3e4588812867b0d3c19e80de9f9308c405481e49f8f1d4c0a785e89f8b104c3c14fc3863a0b627e0c6230a4e153a7dfc7651f7b19547ddc8af1162220a351c7410d453ee62d685cc9f6f006401784b69f6b090c17982d89f1b11ec7c64fb39a3613cc68b47758f0e1dd27d8c32f0fe23ebe45c88069f5b102c2014fab80de138c3ad84e0832b01a407e819501113ea644e87d09f4f10241ad83829f4b034406b80329f470914123873c8bef1d6c2fb806f0aea138a7d0c06f0aea13827cfc7570c8d3e76037876d0eaa1d5c2744f9b8e261c6c18c8f998afe037a7cbc1190b8d3e5631485509f271e243ba47738eaa1dca7c8c6290aa93e3e39f87749f1b026c2ba852e8bfb17f439985f69f1719a433387829f13198432f87829f0f1d1413b86a89f03026c23a8f808c9315bc037850508e6138a323c64901b6191a7c2c2070cc615c43254f8380d203fc28580889f0315042b6852e84db0a0413680329eff18c47bec4190f053dee31887829ef3092416c488b917a222a2d1c1190246078a2c9c5930b46037a7bbc74b0ed13dd63a687689ee716e42dd80329ee31da47b7c71f06e13db61ab841d07cd3dae124831b05413da631a8f678b62181a280c4c70a01) (ReplayFast.packedGroup 6 0x462c1b9518f828e17728c6c6850d0600ca8c5c71f0ed146262c08654a30f173c2e68127090e07a42aa82170b0219728c2c5b70c2d460e3a08782a08b0ce4822518188161e0a8bfc74b22fb1da480ed01d089945ee119822901bd45e62ce866aa2ef05241c35175827a17628b9c41b089945c639586e8a2df0b44375516d8d021a928b5c2d107f945a61aa83eca2cf0cfc2305165881a458e3128782a2c3422c43a88af0ed1457e2b885a701bd41fe2d7860a9f930c741fc907e908b0194422905d2052417c004828e9c67024c2b2883a908718c47e4841310853756311861c8fcf087c3f3809e9b9f0f9421541f99b9e07d40fc4dcf9baa373c0fe8e329bab07ec0fb81ff1ba907e60fc81f71c01457623784f722b7133c429c85300f142ee10381032175456601e80eb09fa01e28abc6870dd1010e07285390086028a8aac62b03d119ce32185bd0c2d19b633987790cd9454e0c6816ca2a307ec1c78150a21f11cc2f8910ea29f075c3c1514d807601e2831c68f20c5452e35e86c10e79452623f847d0e7940ce048830b2065451e20b8382a28b18a42a75143a05a0a3a8a0d067096d44fe2b784e2a27b052c31781e4a27716d42eb50a184764284816828ca2730d641c1513780d6083c06f51358cc608da899d08d014144c6108816ca25f1c343c1512d8d021a8a88ec4410886103488e50c780d6431a895c531014144a63888782a24f038401b8074a24b04047c585a8a24718b43c1512187ca0c2c3ee9077223e0034164511f87ca07dc0d4511d86c2100a88dc41905f93e6621880de8fdf084c7cc425f847a0b1c3f7825ea2331a1c37751178b6a207a235c46b0999445638080dea1ab083c03590d48fcf41643f35113a0ce12ea7ccc3251f31444634086eea21f15ec2704f559eb215ac7aa43e786aa0f9a886c38b0875442e31685d8a21336243598d94a20f15bc27051058ade16a2881c7a72049440601884b88f5b1eb43f58220a1ff1dec38d50fd805a0a0a87dc13504ca00ca87cc6ef0d021a3c14150f788e613a287ac23f206a41dc14682c907160f8c21d50f39f460a0a878c079205a42d2877c7ab00f143b62be847309c543ae3a2873f07c143a63cd880ea1cf15bc27450e5846e075c7c550e3841e4386089816ca1bf166438d503f860640fa437c86f0e4d43763d58074a19f07b4864c039218542fe07d854b0169429e23984baa0b7416c3d747fd85be0c0c04888bd000a1ff2847c09105ba08f43fe506788f211dc39e503980ea40bc81c5057864a110a332c6650f05414e40c880ea0a30c0c16e823d207f419c16348018f0a3e3a3f7c7ef100140c608185a887730ee40b747b5806e03943da50278b5e122c2e64f9da0b2027a3dac7b5013d22fe0be903887731d7c1d943b187621cd41dc47fd86061ff245ec08d20a122ee03288bc8f33024c3cc479380ce1e4a45cc1ef207d17de2fb85f8858b0244162458b8aba162a458c3072061147e049851e9153158c82b48a7811a423a451c73f1f3922860f790ce913f01bc85f489d83de429a44dc1ef20a51f1604687c480f3018403c407580c201d203dc06100f501de03080768353023c0d4428d80ca0a32051c08d01450b1e04882c68357023c0d541ad811e06b2267c067099d027e046809e8a3b024c28e44cd80ce1332268c06709a10a46032829085270194149415980c605620a9c06302a50556031815482af018c0ab415180c6054228dc0930a35028604680a085930244164476d8e7e1db244bc191219121b6458886c903b22c440e479791521e5a443c8a9112d1fbe45487ee907722e4813479191721e4241cc83b1071209e41d8826902f20ec40b47db90761f6a442c887110921be443886e90cb221c432484b910e212a448c8a1112121264508848911b2284446479b917e1e6a447c8bf111d20be417889a90fb20bc43e485d905e217243dc87b113d226643d889890f3227443c47eb913a1faa3cac8bb0f291fb645d87ec8e4f229c393479b91461c9a009c79b00251e5e3cb80128f2b1e5400947918f22004a861c0e900c2430a86dc06103da03ac0bf8039218542d603290b4a07304440319038a18307b486050d98eaa21a2418c62f1061407e3ab901e9f8702647e147758e7e1dd23b9c73f0ee53ed604c8fb49f271cfc7c9452f813614ba05ac09501691a963a086a4870f1d141c342a180da0a8216cc09905b13de604c8f788bb31d0c2ec44e380de138a0b6c06b02d905ce035817282eb01ac0ba408980d202220b8c06b02e105be035816e8d531d0435446a78e821a9a2efc7430bbd176e3a185da8baf1d0c2eb45dd8e8617721c2c74507090e263a2838887071d141c147718e7e1dc2272c06f09c9139e03784e689c301bc2705099831a426286bc7551fe53e9e3a28fa69f4311ec7d04f6b80da3daa86ac32520f51ff63fe82c6a1a701ac101819102d9430e84880748fef080c03581890fed430604790c2a0c71a34019504d88923972812c0eb20c507860358203031e05b20efc1e10f02077a416c45d0f051db63ab876c86630c1c07783308fff41343ff4805811e07dc1f28111061a08fc16490c110090cc6224833089d301bc27448298c961934401c5bd0c391f8e40187e288cf21ec4164429861a01940fb842908ce40923fac7790f021182233c7f5115220a222fc4670ef6)) (q (ReplayFast.packedGroup 6 0x25c1ec83cf0826387422d84551a5a14ec6e683d9079e104c70e845b08aa34b4067809b012a022c04c8029141e159421386fd05ca349c1c78d4e8dfb37a41c78e8c884f0a8415684268acb025404c8eaf05ca357a213c6ab03ee109c37e8d631a4e356c6b48ccd00c61e640758d610d8a15946b546fd8d560b940208de919ee3adc759806301c23aec75886c51d7215962b286fc941f0f641e784131c3a116c22a8d2d088e033c04d8095013200a46998e6b141e377c6a38e6f1cd207dc21382a1055a018c0728e730d5633bc3cc8e6d0d8a39d4719906e9a670b6c04d8017013200a470d4d2d85b6026c04a8017013200a469683e51ada386c6a44d2d85b6026c00b8099005234cc6968e1ba2220a0a6e6cd311b9a3884711838f05ca387c1528e1a9adb0b8416e8d6c9a67025404b82e105ba34ca6a4cd4905be39da7e8c09b012a16742a84e678c5608d40f249a38136026437a89a2941f39ac6ef838f1ccd27d62d785ce931f026c04b862120a525b63a98fd091cb263c4b68357082602540138017012e0f641e788e5128e387422e89f503ce052c3a1878293eb18bc31289f5141e495e2d7812b24ab173c8dcc373227b205c4334e1d812a009c00b8097227a077a696c0950132025c6968e1b05be38728aec09501320bea829c5b70c39256620a89589fc71e143b849db8822276a775c0371d7715848ae47a3872a1e8c3b349db812a02644b349d38a7623c24d1d11113a5259e19f82fa92b309bc17e493d8e9a0e543b487a38f4622da49ac7452371217e43288b51ee914ee04d80990dea24d2171c2e3004e03340b689a313b614ec01380cd02da05d47ed82e3029a0344067801f0136025404c8097083610ec209822d1086077c0f281270276189442f89590de624d6888896690bf026c04c83570e9a3aec49a893d0b5e173c42f879b0cee1bba75dc74d06ae0dcc73ed053072935d604a80970c5608bc0f249db8132025c7168ebd07ca3bba3fbc74d06ae10747f1453b804e03340b689a305c605d4067853b0ef61064209841708761fda4d1c095012e06440c681de8fef026c04a801701321dc44b689a31236107475d8d7505c243e473e453b804e03340b6817505c6033c04d8095012e495411687f721a610ec0f387790c621dc44ed896d134610746ba853b1dd5495601380cd02da05d47ed8095012e077c0f28127027606343bc86310c4a1dc44ed8a0f13ea251c2d7809b01323ebc40a88650ba212448888a2885c7009c066816d02ea025404b82e3031a1fdc92a898f0ee21de43bd81e4a4ab009c066816d05c604ec494895106a6049c929c373102e494645b8f7485c7009c04a8099012e077c8699251083223d46be82e31d79494604a809703ce18c4928897a8ee31d5c3b85251813602546be853b1e1148062089200a49f1e04234524d8f121dc2925d02f02a1492602a80b485d720441758376849f093c128873ca48f10648ef52458126158c41d43d1861a07fc82f413f849e047418e820f07ea0e947e1843b02da0dac13d841107a204fc1c452438bda11f4274524181f20bc405a523f820248f610280dea477040491cc20701bd488e2be84e6a0e30c4c1768ed584860b623dfce5b1e463b6c3df820524451efe22d84551da90a4e08881f500c61efc82f90710f2a41d426482929ee320cc41a8811115e3dc291bc04d011148ce10282372466081422183170f161c5291ac5bf0bde11fc39e522b80d648aa8d2c5bd234948ce1029056a4633dac15d522fa45e26ac24789cea45f124424589b4a45b40747ba522b80de17f23ddc2df0f75381627d8e04a10f015c0a547bb813e1eec84352298d8a0a82913c7870f0548960fa81110351488e18b843aa44343743db521fa26601d290ed059014144ae07080370cc644ac2d4521b81320c7406f521981d601d28a7c1d9229d485e09090209f3b01d47ce87a88f83018c3e0509f83ea06a484f8152a42b016c01952138eae1ffe3c38868865b0c0c19687ff210d4846104811b02e9483e2bd84e6a3cf15d48f3504783de411c0ab520d86b2105c1c2520b84160fe418e843aa4130fe47e148838caa22044418861115e174c2e784ef0e3a1d92903c0f901690d3e1a78834a40b18c405981e8a40716b42e75201867e11a27c9c3db1f2547fe09d8384a3fb09bc1c151fb8c4e1e0a8fcc6270bad47de3ac876ea3eb16f430c51f38d0247c625186a2a3df175c39b86a2a3db16dc40f51eb863a110a8f4c31f1f690f763c483dd0ee1479e23d84e2a3cb02cc17f44bf84e645b225ac4b5003a12fa8f1c73f23c31e143c151df81f602d28eec0550a8e476e23a84b6a3b321a439886a4a3af18842db85d8a3ab08bc8e051d386b6100a8e8c5b70bb9473e243912ca39b06e40f351cb8ebe17fa8e4c75f0769471e3c6834b0e29471625385b50bb5470e080866b040e3e6a8e0c78b0b4219d28dfc7370d4a1a8c02d8477096d46f631391bb8b6a17628dcc40f0f0546de25686a6a36b20941a78faea3671d7c0b183b4a3630b447d651af8f161e0a8d6c6810dd146ae31185270c2d46a631291a4a34f1d7c0b185f8a34b06e430c51a38d02468625386a2a33f1a14019519d8ef61c4a8cdc62f0bad46660438516a32f1c941f6502b8f1a40aa8cac78d0f05464e440888310c222bc2e7871d0ed1464610d865ca317) (ReplayFast.packedGroup 6 0x3d1427f8f488da31b4493291daa3d313d46e2502fa05e22728edc06919a9411e3cd88aa93e301a40358883842e067a28dc651208e01bc0348d17208e47a42758da701ae031403680691a36347467a91db0b5213bc35985311a2a150468c851b1466220c93984ad13e1476e82391da8cff19fc35252738dae1b6451152718e6e1cc42fd526f80d20aea936c7451d75212e42588b4a4ab38cc3d348b9812622e290fc30d2155411e8f4904724aa49a490f526b8eb63a92934c4eb01ae03142788f3b1eb63d842d485310a82146c7ab525589ee487e06b80d300de3d1c326875b19b5411e933926123d213ac06b80d3018a01bc823925509fa487c65a8f331e8a396c2d4819724b73aac11b85492329487e07484fd09d6035c062806f00d638247998f4502fa16a4298854b1b1600dc90f4d6d8f1a35b2823c4f109ee3cec27b926724c247a427580d701a603147ad8cc50b5215248238e63032e3aac8ca8236a08f369c275926109ee035c06291e91eb616a42a58d9d01c215047ab856101261524662806d1d4e3d840358e1501a6017c0be925b098e1ad48238f631e5a1c2c3c1864d19b61d7c8ad525ba4b628ca933c6d124cb13dc6e4526390220dda28dc46f0ac2035c06986ab0c9a192c2f086010a361342368c06f1b811b3636887310d994986037925ca4bf074c3c1525d9e0213dc789525b9f7a1daa92cc4f11df136a60be8da89d671d6c75952538a4e1ba28f4d25309fe47a492a5047871e0c34823525580de3d22929d1e9249b01a40378d16a4371e347e25205816615528f4c4f509e6476e0348d1ea32721cc3b5451b9082146a8adc0d501a6114c221514390220dc2464c8c90ed5334e06980c502ee08dc6694cffa1de33fa002c011000a456a84ec40d2139334e035806919a544662098fd6a1df13d427d8ef49ecb04ac2e94f4f87be20026d7c06f00d2348435a8d169b4f369c6d74cdb81ae034c037806b0c9a336c3254de580da01ac0348cf51bca05f47234ea580de01ac2da85fa9b5f36bc1ed806d1d4a01ac7098ead1b5e035406980c51e9e08dc730817d079623341c784431e553d3e1ef8dae9d5b01a468e4daf9e22369e06b80d300de01ac326864b0eae336e2de85fa99a7369c6d78cd300d601a40bc8cda9b5f01ac6d3806919c9369e6d7817d02fe369a6d7cdaf02f63762755c0d3018a104c11b4e9f9e9e3aac74f86af1d593d3e7b28f4d0d623d3a7b2c6b30d6a3d92873c0d501a601b403583b10eb20edc92683610881433620c9204a13b18940dc81e2a0df20441b9503d864e0aea4d9c9b311a6086c4cc4fe18f0618bc7e8c631096d3aee20b8f7a9d7301b40358359076d3ace037806d0cfe1b3a758c74f10de400a757c81310fd3a3609592029cef1b9437386c89ceb0c1442247938f260a3a736cfe1089939ae1b0840b07fd39a611d830f051d399e8cd814a90af43bc42b4e2f809203d40444e238afa138a3f2c5470f7711d429747b9821a06aa308c61120410b161f282df058a06a4001800d0f750b163f2903d213a1ee41628005013d38862068f7a8f770c0c3dd415983ea04440ac4e1f8b7e386e241873c831306240b74ded823e17b40ba45218c4614843394de98436377e80e876a9b9b19ac91585929adb101c3c14d6b8b6a358e3af873c9abf144c87385169ab716e425c4d4f8e3a1c7c92a4d498c5619c21e0c3c1241934ce102921a9a5b1a0488891e90dd1349e293855299df19fc3514ccd8d4a1a8c02d91da94431a0416586ea94331d7c2fa4a0f8ef2148c2a849d380663dcc09b85d89347106405982fa921b12642558032920f006486649038136026488c48f5812a026413e82fc8f33450c03c46fd810e0b02213c4270dfa23d229dc09b01321cc437744278f3214ec213891b0136026488887898dea28a2213c4270f121dc43c4890308261cfc4838f7b11d9240e4868633120624a604d80970c4a186a486c9d308261784213878905c6034406780cd088a1934231822d0132025c7178ef107ca23a40a78dec9207285c31a8a20905b18a47e8453b905a14ec481490b8136026488880950056005c66647278e4e21942e649038f3223f437a8a1891fb026c04c91108a7714ec41648438c5e104c507453b9086085c04d80950a76221432e85810dee268c478c6310aa1210e06880cf019a007c04b884311db1bdc4d148e5810e136c28948d18dfe1c5229dc8b51eea14ea416c42711e220b4481874d08261e6448688d10b5e33bc312890a91a3026c04a80970ed222b445a8861110a24a42e785cd042e049c32e81e70c6223f429f85331af120b6478882d012a025c20981e7024e05247ba88ed119322b44088fae905b18b42b2c8d111f9109e1ed88e5084e15944ed88f107b20f3c416862f11da23241ab89030256494a416c3cf11da0f6446483570e9a20b44818cf78256262a416c3cf07b21d0c209882d1c3933be04d80970b5616bc30e890a999b154c2a885970975283e3a1919491a3026c04c88d093170dcc4c0c817116e1da24a8d1930cad24a604a809703ca077c312812713ea242a468c6f32222244a2b2c42713b623d2213c3db11ca109c2b289508f33104c04a80971ccd1bf604d80990dea44444c5456587b20f3c494835311a2025404b84131eea22b44088373024e04ac0f3862f1301109e17180950132))) (q (q (ReplayFast.packedGroup 6 0x11c627580c500de005405a841908e21d0c3a0927b138232a2238c06f09d6035c892926483db07b40378e5a87e707ec90f41ed83da1b421f8c6230aa1088606a80d307e210ea0f9c1ef01d21eb20f6c0d501a601bc035822103de07b40f88df51ba237f40f9845307e211020f9c22103de01ac03781f31c163114926851b1f1201ac037817f01d200e427580d7018a16a42988e0d09fa380c03a854b0f5234a482c925e8443493428d84eb01ae031411085a907e611c42a6889d0c6214c40bf80e9007201bc02f878322521c2c45084fd00ea1e9c3d4905924be35bc6c88d85060a15047198d88914305fc01c8d8f1dba497c8469024913b049c3be81e88a9b035c06284eb0b5201bc2a585430a9a32d40bf80e9007201bc02f878322521c2c79a830f113a13f4798925500e92276187817f01d201bc02f8f431dba38cc881447180de01b474e43f3a4de13ac06b80c5044216a4298924d0a3605fc074803900de0fcc27e84711b1d0fce93784eb01ae031411085a90a62493428d817f01d200e4037806d07e63544238d22124bd0fce93784eb01ae031411085a90a62493428d817f01d200e403780750f4e1ea43ee905924be0fcc6c2854108e10fce037889d07c60fcc8608d38913b0354036806900460b647da82ef057511c60bf80e9007201bc035805f00ea1e9c3d487cb206a416492f8d291b123584085889d11420c249339041071a49142d984711d6149be06b80c509d608842d4924d00de3d462a592749e6b3cd427e8f50a1bb01b49374221a49a146c0bf80e90072088486e87e884431944926851b02fe03a41105267812208fc3ca525f81c602828f4c75f0775476e9158a04a2b718bc8dd4661804a00543138660a1571ccc2ec4fd18e6e1772425c7651096140a79cc06f00da1d6c36749c189d6270273ac38f11351eb60be87ad00e9028e17280a29b831e2c3384a0384760a32482c7a10ed52316433881706ed22e630d860313f91fe639d87350bfd146e28d862b0ff122a63d085cc8ff31fe428d84eb01ae031431885a88ff3146c275806f004a00544828915249a3d1427d8f330baa3f4228dc6d100d622a43fc84f71c2a13ac28d88b91152280c3fc84f109ee37047598633245637247728f39118a3e2c0be8e629b8301b475347f980de01b474e806f00d6382445c806f1db6146c45c88a9140618cc03787f902fa370465a8e5b1e723e2a3fcc305115203ac28d81fd1172280c31987f921560e2c0378dc1196a3c8c79c878301aa034c3c78442918b159c02f81fd0bca23143e0c0eb060a20ec3e087a7000601d2501c4eb01ae03142d4853100da01ac02f8e7509ee49dc7728ea71c2a15042a580eb060a07f47ab8a031b3939d627580d7018a16a4298806f00da01ac02f8edb1c123a7493a80eb03fa0c142a0854b1e82362c501d245006e1ecc05048a99172146c50184eb01ae03142d4806f00da01ac034805f19f6345c66e8cf50ace07f468f84ef0d6634542a0854b1a32333c45480e51ce9280e28d806f00d2345c0358cdd0bca01b467a8c230c66476c79c922b1a3e1acc50186cd0e161e0a79cc77b03a619ba45cc0691172335445c9266920b01bc8ed91e91b8122e628d89050da201bc79c925d0ef618cc91584eb01ae0314037806d00d60abc0e9866f0b521c3c36688b909ee3a9c70a8f630bca1ad450148b980de01b403592750a823a0c72d8e091d3a3d2c7a0856b061e22e279cc06f00d21c3c68b806d00de1b34319922b00d601a466e8cf51b5e1794501494389ea3c32482c9050da124562b4865e920b24143bb9128920b13ac037878324f64a0c93b8cb48da3197c2b489428cbf01bc0348fb31a3d15a627a84f71eb5146e27586d10a3615a448a84f509e213dc32f915b1eb613ac27a84f10cbe3acc27b878b00de1e0c0e9925d00da01ac1578e891cc63a9c70a803b01d205f403a87a7206a1c3c7b186b51cd1197e4828f390cbe3cda8adc6d10a3615a448a925f03a613dc037806d00d649747318ea71c2a3b94074817d03de226c18290ab0716456c796525f89d613c48d78eb3a4f632b248ac6d10a3615a43c58eb300de13ac7a28cb509f63ccc48289149d67146c2b48eb30f16034c037806d00d6197c3318f011c123a7472d8cb501d205f40f78f490f06497c76d8305113642ac1c58f2308a6415c38a525f80de0abc741803b00de01b474e80750f4e40d43878f4b0d6239a2759c06f1e8d250e03792648ad3146c368806f00d215a468b806909d6308c68d84ed1a2a24143c58915a4be19d2482c025002a1754330c629096d15a60348d030a361b44756927f00de01a468b927900d2197c33084eb18464a146678025002a12e468f865f0cc24a1c1bf841900da01a467a806f1a2e1acc32f8661250e198c67580e3011a01ac66e81ef120a4a0438786cd1a420abc48a8943061e15a4678825711752416036806919ea01bc68b86b301c602340358cdd03de03540118305120a0b7c67c840d05b1241602f891520aa3acc482528780d2308c3c15285802a491c3c1528380d2308a940c06919f549fe2ce851aa4fb1d348328fd4a4f7009400a87430e8212ea482c4c3120948be0dc836107fd270691789c1091a27b24c0c9811f5d146e28d8a1ca4f334542778d1ea4ef13dc2788f3aa4eb3ccc27e8f48a4e722b44088fd4a4cb) (ReplayFast.packedGroup 6 0xcfc17f4f7b882246527bcc05b0aa93d469398f749e87219c40b8fd49e6b01bc03489bf145a166425185109e63080406f4edd868a20da75dc2730d4d3ace836887e9257008c4954eb184e61aa2755c2730d49231646285d2935b008c4d64e9d810e067a6e7cff10b9d0b1618382c491c309d487d48bd81ca22f21e8c06507a10c2e1858dce8ffb03943fe40a38e962382020c041014539a693b92749a4f188c6934d6b8e8635aa719c317247d3836088909e9c171e2c85c4e0382fe433a2c5c0f10b1522c607788b08a3f158428f48a7806e229a690c6251a4128ce3108a328f9b08343e64dfd882e47fa0aad1bd02a937d601f925e9ba318c49024daf8f1a4802485c6291215062610181889b230c8c9144d858426415a6b7c62523491f1607087c493ff0d6c4ff4611841a1842143c31d050d23d620a88f4878304ec1e0431b86363de26b0c053050534e667a89889a530ad438b4d218372186a68cc1b919f3186439d840299eb023c048916899e315fc622c31f01bd28ce0dc88a094371ccc43449ff88120ff24e0c3710e4a17324d0c73b076d115622a92328f270d6c20483fe800b00143c9498d8afe084c3254915866e0a0a470c5ad0bd5235631385d891731d3c3a58c048ad315a47d948a99a3e15a62b492648fa700dc3e94611824618423e8c7d102ad22862db861891131a2c019484d88e6441a41bc78d0e311f9e2228443080e100a3e9c0e11f391856091861520411f362bb86130c951efe08d90788f5b1a3429286e88da318ac20c91ae8ccf00e490c466182260e648a9465f841e110a31cc2410541146e16882f883db19e436990470ecd008e03581ed0046146c27b8e148a3701ac0348cdc898b18c40f444c38c5a177222ec72d0e5217fa22cc5af0b99114e3f9828c85271bfc366428787de3ed2110c0e30fcd071e93d87ac808f16bc454402383da24540f680470a36008c0e384f71cc6194401c81f2838f146c02386630ca207b4011817b0216071c0fe85670bca11c43ea887d0c71071e0f684f71ec1011e28d802302f607b43df81c7044218cc2f2922b008e236a110c1ed038e0884011851b02f613d43df812700d601a46d388e3033e085c32d888910720a1c48a8da709d613c475984f709ea035c062806d0b5218c43c18ea724d21c2c51986b51ec50a1e10b845913421134206898d083a0f244b54221943608846d341c7838e2872110c6330bca48ac4ff41c789d6035c06286d10b5214c40f6802309e23acc28d817b09ee13d4093806d00be1dac45a888524ee3a9c4e087ad1eae36742b0846f050e19720aac06b00de17f406b80d323ae192a023c3df1409008e28d810b03da049c275806b00d2008c0aa8ceb033e07bc0e3855b098a130c2b08d1b11c2236c0a98d1924d61f344e088d720b23454245804711aa497c2a18cce838f008c034851b024e01ac0aa819f19d6308c0368cf50f7e07b427580d7018a017c0e3838b071e343c32f8d1f09de34544e087ad1a32333c23782870a6216a48aa81df08a608820e3c8c103de01a4611810b09d6017c0e3904301e2038c68d845d199d071e036806919ea0c141878cfb1a421c3c368415583da2454011806918461efc0f684eb052605543c68459038d055627580d7018a146c0f68023052616a4298806d00d233d408587bf0cc2333c01f86670bc205543e687d320b240a405080e519f61c3c6908daf055e39a4678415580d201b467a80d501a645440aa8d0f0716110a333c06903da034c0628023052613ac06b85a90cc2333c2988581042e199c3268d1c8ccf146c01f810b03da179423889ff133e1f3482c80a101ca114432e8885106d19860348c2309d611763d69278852701a4331922b1a3a179411788da804701a461187bf03da146c09384eb01a603140bb817919d6008c68a84ed1a360a4c11b86690cce198c2ef922b1a3a17944f2848b0256271475d89368527117422c8235038f035c0628f7b0b51008e034851b02f233ac0bb8c230f7e13ac06980c5004a005401182371d5611747f040e78e661cec1dd402389d6146c3df806902f233ac61186610046117422c8782804713ac33081ed00d2146c093817702f233ac4268d1b004601a461191ae8047156c036806919ea042c06a80d300be008c0eb81c7083210346678ce105b2023401f80e703ea33e4184823f20660a4c8868d0e909b01a461189c11a32213433086631f1648ac68e85e5038e22e4670484d81ae034c062884c913b01ac6fb484da4b616a23dbc84d0a390a1e01f808d021607bc92f80e30f6e1ecc3e7879710760a1c0a847bf80d2498468147ad81ae031400a854b0b52491c3c586610f0511c60fe85e502a507b6926806f24ba07b4926851b00de11c476d84eb0f5a49ec0f6851b249a1efc03784eb01ae031400a889d24ca16a49238f8a8f7f1efc09384eb00de49946c589c102f603ac06b80c500de01b402f8e9d1e820c1481287a70f52416489588a11e8d270601280150a823e048eb84b6914307f492247bf80de01ac70447ada49a01bc93a44718f5a01bc09384eb01ae0314012801508e2499493a85a9096e12e433385d90e6e0abc352447180de49943188471064e085c894859d1d5610340bb83c900de01b40358e091b161efc74e80e107e511c60378471113b3d4493247ad80de32d22a6c4fd1951)) (q (ReplayFast.packedGroup 6 0x6cc30e53b582d6472a8d2c62b23494ece08b81190e794ec606580db046d4ebe103864ca25708ac89553ad840a11027efcfdf16114eae3188552a753189430b53a7846e077a9d2d31d23c618942974fdf96162bdc57e8b0125f23f7a9d1c06b01a611041d853038b8a186275dc74917d933e620c868105a21bac9818ebb0372189467c8401064a084c88e4ebb9d760b4420c80b304e60bf29d0c5b10c154dee05382faa6071d049bd93031d770b4434086ef0dd615e475d852e9f3310bc7cc43438832029c1a182faa73f15ec28a539d8eb61b2a9cdc4d30a294e662fd91310be94e5e01188f6a72b06e430e53938e66175a9c8c7871ff14e3e06480c708850ade12a82b6a71b11cc272538b857e48dc15c53898b4214529c3c3cf20554e160a78df69c3f16fc70f8484972b12445ca53839b3e0b9474553818eaa1ffa9bfc0cb0c9d2e562478b94a6fb18bc2ec537b8c4a35b29bcc69f08b14dde10b8872a6eb1bcc55d5373883624f29b8c0b503c94dbe2dc92e0a6db1d6c39e88898d12222298dc68b26354dae1e2907ca6d3166480c507d8f1a41f29b3c40d03724d9c6b750e984b60d4c87453678c8a47aa9b2c26504ea00ca9b1c3d9205520f63af883ca6c3049c901535f810e144a9aec275070d4a9e3a692a6a6b70d342d28716a6b3204c45545d1a27a17429abc861240543a63a990e92511131605784c4a6ab0d4c0958372a6a7069c0f150fd80ae43f29a8c48f176d4d3e317913aa69b0f543b7534b87be1dba9a4c48f08b14d1e07e81e8869f3f941a78372a68b06340c881e2a687128496a534189ae17f2829c62f0372414a99fc6350cad21b62d8863510da422a99ec71b0562144299dd14909d14ce62fc85fb0af6192a8dcc12b23713f360d38fcca66f078c0f2933580a2052a92bc35324ad4cce065864ca2c31d2c8b0533181b616a2997c11f02e14b5e96b8f68a65b16fc2698484a65716fc39e53298436195a140c14505020e1a7efc48b0b0a3f7c22c5327a6264c9602a81e69f8f16c431a8fc6a64718948f15321921a1a8a8f5c40323d60ffa948c12b25214c7e0958376a63b18c48f152db834e4b6a98dc2990d9d20f61e4901489271e4441e849289b7136c939531986a60e5298bc3d903494c5610d8450a0371d3480d84589f7b3ef43b44a5d82562972989c1e303ce03dc05a5311803600c425b530f809e0aea986c2790d514c2e2bb864ca613008c469530780d201ac0d1401f812e007c97853059eb6398c3298f60a60718c43a08d6ca6034ba41fe52ff89c21b3297ec74d0e922d1a97dc277070d4be65848635160d4bde23182af08c94bd620692e307fe4bce10281e2a5e30ffc200809925d14bbe04b809908014bb606180cd046e3872975ce551e52194c79552e986ce0da401952e7812e02540f34e439c86112473c52e5846e0792971c1e303ce03dc11b52d58c5e4b527fbc5ab0e4a3fda970c6cf0d9615f427052df8e8238827fbcff70bb94b760d3860aa5b7085c0f1487590661142436c87510da3f1a96cc5b520854b5e4368874a017402c1bb52d5827a177a969c4ad0d454b4610d92c8a59f18b405784af0aa94b361b08d6aa5971ce41fe52c990e61da2963c6210b6e175c8eb8475258b016425c52c3824e3f52960c68504ce1a9295fc5b70c42175a95ec75b0e794aee09385dca573016c02b85dca56f1cfc1b087590e791e7e3cf8766a56b110c1fe528f864e4a3a809c631202549969328764a56704ac2e752b18c5619aa957c48f0b994ab61a08e0aa557016c25d52a98c6235b2953c353114a4022952c5991ba14a8e0958d4ea5431ca439586c8a53f46e42e946b7898e1b5c35b8768911f223c45546b79166224435b529d842e45ca94dc34d0e35467e35486a50962467a803c41b200d425684a871aa5330d8494bc75d076d3d0e7a19202a52b1d5c7f9529384b6420e8418f74a50310340dc9280a52346e474646718b3a19c2947c21708a142de1a690b6a51b166438952778e9249da945c25b25130d4c1b84d198c4a103468c4e1b8902386a943c7850e254a1636682a30e2d4a0e12a867ea50318643968782a4ff15e406f509f864e0be26a7cd4f213d49ae1a0926aa4f715b42bc8718a4f317140df8618a4ef1b4c3b34ff19fe2174293ac3410e3549ce3ad86c8a4df14340278514a4d709cc17c4ebb88ea3aea934cb811ed22df2841c3532105499e7b985d6a4cb22b44108f68a4c33ebc1b9835316313e2e2088f8aa06740cc3b4525f81363dcc2eb85d908ea04dc019500ba0161daa91fc62d247d49761a08716a4b7036c22152558c5a12bc8c7524d883a48b2922c023137d48fe25685d6a467008c4de499980462662914c20b0881489e0938faea443069c8b4521f805e00740a5521981661064902d1250ed548061a98374a3ff1c9430551a58e7e489a8c3c5bf0065424e8498768a2f304ac7dd515386820bfa895c22501bd449631888ad116a21844429186a21b1e2c3894fd99fb20f9a881c6290f1645e287dc48308ea1a8a867c7370e6217d285cc4a319dd427e3b488ad1022373e4308dcea08f420c3b550438eae17d2820c439076940ce93188aca05300cc1b488a98b821cf22b4c56911513f362d7907f1f9a1732812cbf7180a2ebc5f784c70c6a3d1a7f0c0d9046d3ece8b48fd921013e762478fb89f17) (ReplayFast.packedGroup 6 0x1a0c24f86a2858b366c7648ee31c7a3cac07282c481ef189407b51758e3615a43bc80891c5e4d1a66cc17f02f233628a0c4b326193f7e0ef921103393f261d882a30d4a3bae39c8731076938d614b82529c1b080411b4da98c5e45d2023ce0d008e1a0435186a5093e12cc1338da9248a263c4e94e0d808e505a339c75f02c617ea1fdc213088103de9d4861d0ce6083406f40478e821034a2586810d461a9413c8267008e18bc24f8d6d28ca03dc4e943af925648cc011908312a503de9cb80230dee26aa023c7410d021a9413c86a31f6e333425b93f90dde11cc02380b5217e490406380f701ea1c6c3c683af28be38d42b48361218a05bc66a8a5e875f1d043408ccd0d4a09e402380b50d461bbc92080f501ee0fec1e48361057e068c1d7914087f71d04a258681199a46b438086a504f2011c05a80c7237e1a8c85f86ef24821c6c3bc93950c9603d407b93f904aa3dac15f84b708e6121c20683fb03c64d1409385fd281e40921fdc74125ed011e3a0944b0d02333437791ad063e1c0435186a504f212dc239802500564fe48df8fb704ce10347e480470f06509c9ca870b1c1a5184a2f931303620fec11b914101fa1d1c2b48e35218a297c8128fdf173a45e45d24e6190224c7a71acf6b07c20afa706c40d225607940d880df020f020c0834047a8961bbc7e484b708e600947db87790c4a38d4a2f8eeb06c243143238e0d1da21c6c063810301fe05bc0ef8cd52412011c5388a7514e618d47304e0d855e3832775cf6b07c23834768871b01fe0afa706c3e3069a0ac485981b103be081c1018df71e023c446dd8d031c5a05ec2f28e0c9c6b1894a2586ef096e11cc012802b090e44aca098e3506c243148a086471e26085406f834d01063bac1d781a29c6b1de47b58e351da2020c15f4e358c4a09541a690b30362077c0938e3525fa1da481988ad10c24fc2a09c6250ef2512c7e484b708e60954243840d07920abc76880c7271e192c97b81df07fe049c0c687350bfe38d4a07d2fd28254bde24383fb22821d1ca0e8769115a21849f89083281d3f267db840d0f1a0d2c768823125ee4d8c2168fc928be077aa32c62f25ce04f49764fe181923f82a31c201204151860f481e5022a421aa2fc059029551761b290209c6b38d49f95405a80a2e32a2dc20503bd51662c88a0ea8af3f24221820503c9515601981b525e105760ae8124a6570d8480a50c58ebe4caa75dc131218922e645c8ebaa8a704f4117866f03be18442ec5451a3ce1f342fe544f8e060c4c38c544d8e061baaa25c40d23d1512609e91d6a88f131c5f7544585ba112a72cc6ff0dd536a6a0090db1cb2090c6d448a98eb622a2a16d42d0d061a92a21c6810cfe1bfca0086eb28830c6ca14543fa7ce08daa1ec0970132100aa1dc77b03d150e675e8ecf05be35f2972c0c3019a4b92a08c09b282150de32587cd286b084c1ff4e718ef61c526a5cd4b1d6a35c41708e789a97352c16e82e51ac9352e6a582df1ce150ce74a8d62a86315c4326542f827608daa16c4170d4a1aa439c8281096d50ae20e8adca8531b349ce8fa0a60706dc9814d638b7a358a97fd39d25fd0c4e18983190dd5509e3408741284e1e0c3868ccd2359509e2069417a82e45b2a12c31305b14cc60639330a84739fc6be82e51d9d5086104816ea83f016c351541d95ae1bdc5e8541b86b60e12a0cc209023605b2a0bc681199a5002a0ac20b2041504e3b48fdf115a2044430837506a6503a469ccd511a5504623a80329b6311d493d852e9b53037416c4cd599d636c46d48cd4a797042c0a950db8d021bac37787011cb343ec2974e35a7962f42675cceb19ba05fc6ed4ceb82f205ec6754dbf9cb2345476c8dbf21b638d2a07cb3f08b22ce2240c4810a5d50361db83b3041e05ba9bfc0c726fd447e09d81a0a12f4c2c30e430b821a447c84b830aa81715ec27154099cc6347c7728e1511363a9aa03c1af03c6080c092540596d610745a454038426192c06e8440a8031a048d686ef04864f7a9e4c3591ac50ee61dc83b09cc3398479584491dc5011e9e48046a7ff336c01953fd89de345a9fdc1b30c3140963239024a7f31bfc8d653f79bee340c7678e9311363942768c71b1da21c5210ac1b1087208940af8214a7eb1d7474a873ca7e72c544628be4a7e32c0422c8b08a7df4f7c8d653ed9dae3a0416e8ebea7d70edc9f4c11f0e794f9e06480c708814f967678e7f05ba3af29f1c75f11514f86352873907054f7e377870305b14f7635287390d061a141c393db826a00ca9ecc35d06be00ca74ac3631d294e8e03680d5274542fe02a90bea7af2b2c563863515853b462b985a89d2b0d940194aefa5f22bba3e0c0650f81394e10d93d69bf33a546828ed11bf2226c72953d78b0a19729eac63517ad428618780ed21414f4e0d9822503c5284e50e8a130c6a281a775cd7d1d9e3c247498f011a0603943598eeaa7a3141c78053cf835e04c411281dea79b1d7c2e083650e79274e31789d2a3d318ac8d7498d931a192c323821123d140968128bfea7972ebc2458be4a7932db45ba848b16f140563af9014a78f2d748408b00a78b02cc47853c382760e2250cca190ebe4f0639d83b2808f2e345c58b6d16f22e040239010a77f3bbc76784491ca14ef620e8a50a77729cc31a8a70a7731d8439e53b78c4a)))) (q (q (q (ReplayFast.packedGroup 6 0x5dc034896f12920d4c1ca8d0f1316042c2269347205e01f24cfc7470ed222dc41c88ad1042204439a873300da01a449b899f12be4a2412a87e913ca26e44e2d03d089526e620d841d130610341ff81a703723f9c4fe49af8ebe281a2f1c40d07fd054e0018a1d0e8e269496888e68007054c4d780d70006034c32685e300d601a401080150296371c7098d1d02f6239a4d7c0d70006034c32685e307b23c424b1c823113925563128fc4927f424403e48c399ea46a446147e9804626bc40f89c50fd24b0c2ed47e9804626bc25387e8913b0d541f445e38006178c50347e98de628022f1c89d0bc61fa40018a1312921d1c398873300463ddc4df88ad1022218449f899306aa42047d788a504aa049c312896313f23ee424386970d4e28b249fc003142618cc39991a8913b18cc4a487e900061ccc509893f004626fc44e8ced1eee22b443088111d1a27e43108955024e258e2ee84a1094e277c3798a2c92ab3ebc8d48992927f000c503421f82fa195a03bc0e9043e41cc03b47e99f2628e2287c48702ab160428741538e521e3488c40038006054c3ab80d701a648cc88b922b13b2192c95f84a70de6289a0a9c0030eb6035c069802302a626e488b922b13aa192c95f84a70de6288a0a9c7330006054c3f48155125b18b42eb41558006054c011815501ae03142d489ab0dee23dc487c78d068a1c6a3f4c1550eae1ca43f48025002a011c25c47e9804612b431689b50dea3dec47b41558ebe035c0699117245605543258127257e129c3f48353121e273c8069276921f188439486f30dee3dec48747e992aa1bcc4b1415381ae034c915864b257e24ac88b84a7125a1bcc49f4003943a054c3f4922b0c661784223874700d601a467692c90046340c0018df699db0f6447347e9943a054c91586330e8e01ac0348021002a05dc0a5876926ee33520a9c7571471000e07481ef043e1fa43d587cf00ee000c0a9417982f605e467653ab80da01ac9cac7390e620eda9c3c3550f354d1e07580e9089d4d160358069027a068298fc6210f050e4e1ab841d07254c0e3c683450e2945ae205916aa5ef45bc16892caa5cb1dec38682fe90eb05e443a52d381664eaa8fec417278547762079386a37318949ca4281882e0a0228dc40b0a3501060728040a2f3189498151758812506a0c4c113031143d618490f490eb07bc9e542eb85d20bac43a511d8c4e19d283dce8d06aa46e2812c4192349407602580889f2f10548fe4ee3898e3c02764c6a325822432734c10320f52bbe80e876691a70c6491d45f7810e058c0d045c19b76340c0bd8df68963015402c81de808f1d04023841704ee4f8435283cf07a61ce48f48281070e0524a168631020e49149ee4107812e02549724047808e041c1d7c419016609cc8a94107a48a011c31881070b3a20b43c5871b069a1e2c335867504523e6a083c047096218c49608ec9223a041c25686830d521a8c12a87370e721cc42ee8137023e00cc03580d301aa110409083ae823f025404d8552820f041c023911d0962047c010806900d60314069814b046e008c469411f823e44b224ec097013618721d6ce691a2a4ff468f430ba3ce44fc2a7411f8d02047a162c1690bf6502c2fc411fa582011c258911d020e12749698631023e17140db85270c3907e60b483b683ef3d847a384f71a3904861da82a50775047e09086a52582011c7648107288650042a0852324360b6408f41239d2a4f8a08fc0470a824b04258911d093a4b4c31887410b82048c08f8113023a1cf49dc83a3075a0e2c7168ebd1dde36ec0fb830a82474b040238631223a127425892d30a8217048f391dd0d4a009c3a081231d2a07e47cb81e703be1dec38d82af1c663f220fcc54104aa009c243873d024a1d1c09381f9018e48dc2b493f3173a353c57b41f9824e191c2a091dd04aa121c06f8441069a07e438d82c50ef63b8c577903327e5048e1f0843d0245170601385c10bee044c0b392e301be1dec94d45f7a3ce17ec2fb875f28060f84091c2a11c5a3af47778df7100a3a4a090d2c1008e12c4764911d020e127496981150246048408d81af0d4a009c3a0944328021cf42a0852323ce51443a3921b01be0d3438d877b22ea297c8128ba5173a45e457b52d38066517c04b8095018603349d352a9812e026c0668829125149ce15a8568a4830a9c1db44df89be1c149394107808e1a049698106896312c49864107808e3b2488e92c10d021a8c35284b104aa50048ee85410a46486c08383af244b0f249d14107813650449e780df22560d34083521b86761c0c38b511d8c623cd63a0921a9d93011c31892c10e824aa434086a30962127400f8ec90a4e34849ca87330b8a4ffa771c63123ba1504a3081950ad13b2602386810d46127425884ad0e824aa431886911d923b8c00f86810d4610341f192c10e8251549748033036a100c97a82d502264ecc79a8647223a1d749fc91dd28ad4476272876107160e7c6fb8e2d1e023c4491285e50fc21f3c0ac4f35a7c647ac06d82131f5617f2764c0470e824aa434086a30962127400f92c10d223b24771c0231e693b2624e84b1081a18c4a2a92e9006604c40da840303ce078c05485471a661c048d6401f881a025c04c80cd019e447400f415da5d200cc09881b50b820572023c4bf008d366e07a80b48d07) (ReplayFast.packedGroup 6 0x149c690514585720aec04383e09f7f0834a1a4df5881a100c1bc8369029519ce2da867281c71d0c98f409f8e9618d47df403f807e038c04f86f71be944e631792669b3701246cd513180a6477a865c5b5234d3a4602c85d69cb31a1c72c4cd38a8601448ef4b25877e44e250cc59d2289117e37f91568773026418f8e6886f71dfc3be81e283c33ba43598e90801701340c581131f060a9c159800b042244c41dc845f06f6399a005c0ff009a062c044850905660a9c15881e100163c4a22fc7332781002e089845f02de07ac2758e511d263b3c7808eef1e220c3435980ef0ace002a22fc11300d628640b680cd164a3c4c22f8e92964b1d6c98d8cd30065117e22f93bf17161acc7804b23964a432c59141e18226078450c8188a587038403c52258ade139a8edc3c5053a0ae288cc62d0bbd28a639285ea928f28a448d825b128d06ae681817d1bed044608881aaa21b104c0f250a9849e0b62848c5770f7541ce23c84b899c333840be8dd2800b1acc0024cd98a0a2132668c01920e50fa61ab83e89293252466c8cd0a11720344584d318122023c698432d847a0b741965073805e12e2837c031005e0dac833504981fa40f61018236a0671e1c33a48bba5c6080c0f1484582365082267c04b029500462ba847b09d1002e42284cf0016004445d502f80c601941cb500d8da61aea7f3cf830e353f162938dd49ef70634756c11302e13a66095906e9c27058c0d14e0181d6416c03c4df98c5e177a6f8c3230c71376e116841326c5371e2ac85889b4b016c1414d1d8b424432688c409070d33b6343873c99a71a2426e86ce946709dc8b64a2d8b42145a513c5770a5d288e39d87350bf1284e0a491d6940318b42aa49fd8d464f7c2a0941693f31d744f8c6870d9527a693d87010dd1273e20789ce93bf14b430b49d5880e100423282011cd10ef61de9000939f0ef489c49c588220d143c684649373016ca0849b1881a0ffc3978e20935f42ec2b785f49333080404b8103209125f603090a892c7158423784cc84a30b6412886e8929305fc0be8da4923312fc48c48cf8d021baa461c96310651fa631088a08d4f104c1eec7431fad0e56749838f1ddd087e7d7913d2405054e343916e81af035c0a9806b00d206842e088e682a7035c03580691292054c0cf8217043e0f7c51c421f804626fc5038a1d00de01a47bb88ad116a218444286571426475c28789f882a7281c50e80d3018a01ac03488e719aa085c11b83db14723ddc45688b510c2221474689f923ae284c32b40d78006049c4a48153027a239c06b8ff31471035e50380d701a6193450e806b0e9626047bb8993116a28cc4428a131d5a087c7094153940e25240938003143a01ac0348021002a27e40a5920310ce21944308817116a22041ca81a3042e054c32b4395940e035c069864d01aa3ebc4c9840d1eee28e46d383dd079a284c22191a9056f06e402fc73b07fd000e02f80031b4e28e2001c05f0c66000c8ed8757140d000e001805f1471054e037806b1e0217946fb400380062694037806d0eaa28d40a983df1e263c043598e9282a71d6450e896f01a60314035823711ce086c0a78dda80bf000c4d281530c6628743a387310e6625243b488ad1022218402f839511060adc31a889b25121fa412a89e508b2121c34f86a714010ade02f81531292008c15b88e711060e543a38769116e20e445a8885115a208443087350e6601ac03489fd12c226c41a9898b024e067c50e806f00d2085c2268da912fa143e7dc850f0cb9220e319922a856f054c02f83950e8e28744a48769116e20e43b1800300da01a40bb821b08a20c9c1f08cd3024e0adc81943958ebe284a02fc6250e8e28744a48769115a208c0a9863300061ccc037806b0c32069c02f821b11860e5446785fd1105233e20e889c872b000c0a987330c66017c50e821b11860e2c3b180d501a626641f091a90876233c20e8394933328740a989490e8e000c02f821b11860d4c4c5812713e1230e319896f0e66239c8d49224913701bc03585fd12bd017e0a9805f1291220e8d4898280bf1d1c50e8769116a221432e87330c6618640d387330c6646a43a38769116e20e42268451060e07fc2ae80f300be22b441188c3018220ac4088883083a264a441c30703fe10ac840905122d10e56037806b1be21794774415382a6000c06b80d3072a1784441864d134a0e2c3a38769116e20e4036806b00d22664226844b042e0c9c6fc839f1d32344444d8e00933301b4035841b07920ec2441ca1d0e8e1da445a88850046054c0358069133224ac4a983531316049c4418656933f22dc41c88b5110a087432d899b81e611424ccca1d0e8e1da445a8885072a22b443081530e6626644d78da91261266650e8747072a1ccc0a98769116a22146d488ad10c201bc0348999133e256a4ccca1d0e8e0e543b488b5110a22b4430806f00d2267c50e8747072a266439981530ed236a445688112512095445b883910421cd40368069138a25f620d841d12fa10341ff81a70372422c4f44999872a054c50e80030e8e1ccc4cc8da9133526664cc8769116a22144568861135f01bc034899f9f72143c32a4395800626944d780d501a6000c0a9899f08861d1c39a839512de035c069806f00d610744c985fd26ce192a1cac769116e20e445588190046)) (q (ReplayFast.packedGroup 6 0x104c2324e739ce63adc1708e7a9ce70b9416f8e72a8771de4a1d545b8416516a1dec40f0779521e2a392489a230d6c688502d88e6138242bc03d09f6215a1d3c291007640b2125c24b074e0a82146c38f05191afe35f86c70e79521639886e8a907007404454818f6221742c5547f8d0e1b94365547d89fe03b42ae897ca8f703b44be54798d8a51de2be84e8a8eb083c0ba547390ba1f52a38c101218d11b62ac846d0a394fa608e93e8a05b40b403c521583e20c1c41d5067a0ce4852a37c21102dd1e6601d8798801b0034146479981da01e2004c6b3051d000600080090f310fbe1f784191f8551b61a6871b01fe0b02a35d46b1a2a13d479b546b89da13c468d5469894a020428b54678de62bf2a2bca411487290c37b8a64a6eb1bd49ba4a418dea1bcc52053fd86824ff2a28d277111e4032a26c4491c91510e9de86f5286950f65c58b69083a2d1aa1acb45171210745b353bd95422a4420e8a9a94b3292c9de8a58a85b18e41604e4d83563932a13cf751689403633c900ca84319149615413860e1ef22f7c40b0bdd2ae63798ab8a81f490c9fdc5f30e794eee74a91c8a58718949fd4dc78c62153a42bc0ed10ae371a29bc53714c90936018824d0d4a12f295ec05b0979457e10386188f6f1edc2c4485580aa1d043a1915e8f6f1edc42a515f88ea4eea6e3c5331b8d42c618790b0a14f23b417e4c85990a1ac43598cba990b32143578c78a12301548534fada7c213cc27f8c1c9f1311d425d49f18dfe27c2306c00f099917be7d6820b07f90bbe39f87850bde0bbc7c4860d10d13ed61a0866384aa146a177c78505de21a229dc64b132e037a1bfc0ff20390bbe2f78571248a1e1439987310a761834819859d0cc6457c7c7820d0c7a0bbc37790910a5e00bc00e924703be0dfc1ef8e6685df1e142f7860d0a764914398903322be18f42ce85711f6a1c3c17786e90a5e00c4206942496732ce45ae841d16f13f465b08b3d083a2df27dac4190f0a17bc3068f8f0e2a1d643aa8f6b0e6240cc2d3873f07be1b94a258fb527be3f4415d503386264b8a306c7570e6615c47cf864d266208347e245efa48a1e1438d8713212a1c044348f8f0e661d5c29d923b0bde18343c090331f3e1934106861d1f8a4b1c157916c8c1b1cfc3c180e30c4e3e7a2f7d2bd234a1e1439f92bd0f0621a43ab87310e6a17bc38987010e363e7c32686230c1a3efc377907122da49ca95ed2450f0a1c4c38090950e3621a429d923b0eae1cc439985ef0f0240cc7cf864d041a18747e28ccd24e52a8e37a86f3154549ce5cb86f3175517be3c287130dfe17bc38d92731f1d17be90785ef10d1475627c8f44929b333425a45458a8a1834848442791fa109a48bc5b52579109e2138a310da6253448b4a258c56475248bc0990dea396448b49b7829228924a6c099136e109c51886d3013225342cc8e59258526de72c89b6a5b30a7415f4a25882e18bc97349bb82764b9a4dbc427137626dc36b8a248f13005c014828311da1e22961c6f313ad3f2e7ba8fcb1ed9256604a809912b14aa631684ad023d446e253913a9f9f259c39c93469c3b025404c911a91db005c0148e1c8acb23b42b24e7d882e1d148f44a3d83aa1e3449a49bb884e1b6436989ba884f109c51e4e1d86820a0a505c09b012a15424d4c737268d265e06892a8884f109c068802b21ae4a54274498f8ef21dec08349738a0e175a4b3c407287925361a0940f22b9109e2138a3d07aa504a474c7350e721b22213c42706821e2620c915c884f23f4213878912351f9e01b86df258620bc3d84427884e0f7ca094427884e02540138017012e1f9c70e81df0ef61034093814b1ff2263c4b392d9135225cc4a688e91416265c1ab841d1f5e1d4c0a78e7c8fcf109c06680c3046e1e1c29d8868884f033c0668099012e0f1c7e784270e6a1f9aa0ec7850e291fee41787fa92cf0344066864b2426193a213c0950132506c213841112cd506e04c8097282f101c20051d38132025c20491d2a82714ec3b7540f8ef649d2a01d1e7227e15421b5c031005e0daa7e8c01b01110c5e31684ad1fa246da178c40b05e20c5c201820b01bd4ffe340802f05a20da48b791111f5a15e40df852e8d0b1a1413591b6a7fb105413782f8a7c3309c9f08cc0a11b0c9437547c5a11a1f129fcc0fd246d4fc64ed8426a7c71ddc38d53e189ea32e28a1c88b22861c8c350429184760a42832c74d20ca4a229e7c6a10e460dc29e5c34121bd18fe16882fa8b27164c6e682330c7d4f0e11a866e8c7f1df43bb863f01bd4f062a584b4a777151c25e53778e56513295dc7770e2926be6e692bb0e521cb44d780dea6c71cac9a3c09901361bba98fc7770e26425495d87290e5a3e6c06f857d0be9429e3a08743214d4c6e06d87770ae23e6a6e6c7290e5a081c10185f88c7f18fc6e64593a5761df43bb866f0cea19042c95317845a4c5a2fbc3c90bed4b8e3818714a5a31ddc94dc5a525350b8e397877f05c54aee394872d00d601bc2fd42e3a87a0b8a8e1c33b05360afa588c6ff0e252c163be87771609234e4698712960b168470591c3238129be582812b14dd29e653c812b1621499e9dd8a74a34f1d741dd509f883a3db422582c3213d3f5e3a184191fad0b361668faca203006c8805157a5760dd2091c1230065234e2bf88d29a43) (ReplayFast.packedGroup 6 0x2e8631a8ba09bcf1d0c8914065880e0ff2031c06300ca379aa7ac5bd0bf136de6928db705be36e24d4c9a909391bc621e92e923d514ae068852b0c3618743f787370de153ce01c80e902fe01d2906c3bf241953c639d85b90b764d948bb54ef8e6a1ce43654ab995722f2c37b8ace95731bd455c528d8af21eea71ac2cf0d1e38d28dbd23f0e6e46da461c1a7118547263478252a27b44f44fa500f8256403a58fcb210de62c7a827c163079247223f8c6ff25190106020904f0fe105062da91bb0ce6050423985d6a55f3a54019868f1ad5241636c8905255d230e461844ca9db15e4297443f8f021dec2b7843ea9d70b2c37654e99f1a12042fd5037819e3a5481b54e784c609c401950378ebe40dc9dd54e58b6a47e2a71c4eb00f1462e2268833106a2044457918aa01f403c4fa542ba8562b7aa28c74928a1538607483f29bbb10741f44db39b6605e46ee477187961dc2752c0031d4951967b582a10646233aa2ac11d28e94d663a585b10c6a1d949ac85e6967b1d3459e41418266050401951fb820647ea146c30d0519245e3a18916a01b1d2480653c381d601f289ac207226947de4db946488db14cc236479989fe1e62824c78f2785038e3c680e2879b0f348fb44dd8eb613720c7c18f2091007e015801e91731d8c45c51858c424612698c08d1a61070610481c0a7bb105c9ee54378aee50daa29c40d28a903de2de80f6a7d70d949f5498d8afe263235bc74b0d6d07b63a481eca85b18aca29525f8c5e497a00fc017003d4f263a293c8a7a718949e952818c4a4a02426cfa1109a1542622c6e90dde15f46225151a85a0afa7f7c0571fdd41d618a923a8f9f06641bf400d8f9e41d40069150a8d7015c01990870506127c89c4f9580aa11d42a384b893431ccc4d04effa8d63e547994cff99fe3bfaa6fc147026e222281dc473207553762d69124a03f530480f54db883a5242a6cc81f0e663fca249c6790cfa124a1a4c413069208c4234487390e63dda706ce0d03cd535e2d290f78a2e43dc28a54d58b6e4c2aa69c41923c5534625485da853f0a7c129549186ae25b29a9c12726a54f0e31593c2a5630f7c3ba51fb8ae63ada8b3c78b2561408e3a191fa8ce31e2c31486709f2b52447a244d188221e348b3428ba9863dac1fe4157896a12ec02a8f94801f038401b80750f4e1f2c41f808d00c207f42b384710bca408c007815705161342a10c0f70a56508406f54cf881a18940dc9312a99b103499154cb8d0253268f8804691a7234c38d54c7820208daa62c5fb02264e629a5c75726950e5e0a783969bc70b5c1294cf39c8a378c0be8cf2a9870c8415054c18b6a46ec2eb8059097200bc23c84730bea17ec108818d02da19846b554bf86ae22920c2c06300c20612a5ec33d0f1a39eaa5dd0630ddd4c8639c836506c64c82a5cc4a30d514c46369874920d1487e02c921f097513868a484e0a33f00b40189311233e12ea578caf115d72ba42488aeaa96f016488954b58702421aa59c055222552c60b8876d07c152be20e8b6c865b03bc22483e5065952b62b6852ea957079402881e2a953015c02981e690a7214c4b1518780c20c148115015852e405208cc119230d038e20880e2a94f1de41a5871a958b1bdc3798ac48fcb1bbc17e85790fc9529601882d9063e1eb28fec3d323f9528e168840b05f947ee3c591faa94345b402d912ca4ff051493f549f84e2454a986c1451a2139de22f8e591f1a39da764cec925824634486930ca083057c1b0904082a71bfc0a951158e064452a4ec41527b20e1a344c4af0985137634484dd0d91526e20a826f164949fe13d8d10a47310341fe4e73813601b4191927e9ae7026c2bb92389a9b39cc6b98d4d05ba35a2a4cc5971f2151761b0945ca92b1ccc39d83b4a92351ac27d8d168607023418182df20a941ce8d690730dd106ae0d58e50a6170d8450952fb89424462941c731234142ae31790aaa2ef105c8bb525d8e6636a27cec52d0dd1284e2068a129c0f3a9c1c78e1499df1bcc5dc4b318de62cc21baccef1616105c1ba875b17d21d1c39a8769115a218497d81270292480c5ed4cef8eba2d041a9874706ea1da4456881125060dc2509d1a919de46e21bac75d16823dd45fd8a1306ea22b43ad8be917b616b47038bfb090e12442478bc9174e16647e04e0790c217345ed4a1386ea1d6c3ae8b410e6a1ccc7038a131615381e5f48f77115a22dc408882310724a4c565841901c64a243c68255170a427c5b291a920a633be7df930a86eb1d6c5f4875d16821d1c5f885b1292222b4455881110c23e7458583530f3649746778bfb25121a4c34b845917b63e7458587330eb62fa43ae8b4117e216c43a3949111560d4c3cd925d115a20442ed8127026e04f41ba817114ea1a5c0a78e06a4bb2fc4a488f9d161622b44308811090e11645ed875524ba2feca49c4a7008d49763ae8b410dfe117c7c0928904b649745654f9d8e661d6c5f49491115a2184a4a8f9d292617627ced4910eb62fa4456886117b63ee42438cef17f63e742488ba7179216646e894978dea2b2aa4acbf1024e05244fa8bdaa92718c43178bc917b63ee4243849119de2feaa48c75b1eee2fa2a47c2130c99523600c81352625115e16886ee873f0e7c22b8442a917149c37754898936176a91ec40d07b93ade192923c9cf7))) (q (q (ReplayFast.packedGroup 6 0x1a415f414382562602035c06b070d035e31091d081ab1de438c40d38ffe1ccc46a40c5881a48ba035c73b0bb9008605a81de802b00541c78a34802b008401180150f0a21a43ab89bf02aa0f5406b4015802a008c4de815500d501be1a9929080d7034c06a80c5046e28744d2806f00da238c10d81c6802b1d24804801501aa008c408886100d6143c98489b50d461aa432c8f870e6e095449591f906ee04ac4d6406b802a121c3a480d500de01a4035930911ba14540aa84a70b02287446b8fb91f7a220c46d406b81aa269406980c500de01ac3328155143a08dc10d81431bc9199601189b5135a12b44d586592046106437b93968cb3035401180d3018a01bc03689b3046e071e72381439cb61acc731406b890e008c0358155137d01ae06a80d3018a01ac034823719d6174a00ac1c70029009620e94451ed900563799277116a2214456888b0cf21b4c3488659090e1a8437a8255002a01bc03481430a2900560118025002a12e447b865b8682067232cc0230a1e26ac37a88f71ba2035401185810b3a28744d980d71106196a287c06f00d2144a0e3c06f00d2071c2899244838f1b4c33c9277115a222c24386a10de61bd412a802300de01a40e3851500420efc45b8839115a208c01189a512a623dc20a8341213e146c4ba41c7828623dc0e3841522a5050e0a1859911f1113e0f1924703bd035601083c901a90f5e12a908281ab0354922438f80de01b414940d580420f4c06a82af1c16000a06aca2501aa36a439d91770005035606a81438682437206ac14322da03520cec41923c9050e0a1819d071e08bc01083d300050e3e2e4806f00d601a40128015033e145428981270b32121c25e838f13b21bdc48c4003800601bc03580d719b617f21c7c85f0ba506761ef80208287050c0aac06f00d24e220a1c15500d601a40cf8127028604f44ad4143828600849018865116a3ddc1ef896a82870554035806912be226c319819f1b4e049c4b5814312b6353c09d89228287050c7524155943a01bc035821702aa257c44d92710c66369c4b592c90e923ce44b441558042065c10b8a1d0bc205544b583d701ad055603780691eee22b445a8861110a4cfc4b091d70a1e256a06ac8ff0dea27b2010c155033a199450e80d5268a0e3c4f28f77116e20e445a8885134a0084037806d00d601a40d18f011bee340c74982170bca196c07683f308990e3e3329345143a0354922806f00da01ac03485fd260e543c3198217024e04ec49880030bf626844ad8fd5102a221428a85810cb1067606a8cf3268a27ca06accf301aa1e844a28021223e238a06ac02111ce03543328a1c81ab008406a8217260e239a06ac65101a6031406a82371ca10356035806d01aa0ec420d87a1134a113c1e0917f126d03564d287a101aa06741c7844f126e54444af8769116e20e409d917513061074226444f80de01ac2fe950f0c66049c4a8438f833a035432889a50042034c062806f00da01ac03488c1046e23346ec8e4f1c8a33943a68f75071e4b2445b856703fa20e43e0844e833b085c98381558042239a06ac7a100420354069806b00d23ddc2d688ad10c2173c0938155042e067446588cd22ea37dc21d8e4c82ab3ddc45688611f72121c45a8885248a01bc03481550cb91e86010806b00d21e8409381a111cd1e866a787a08ccb01ac03486648f4326946799245004213ac035806911c6068c0d0821703a2340c6be82eb114d199611781a2804333cc51c866500d601a401081ab01aa034c036806b0f420e2c2218395872a37da3d0c96f00d6085c03683b127564e8c20d92cd253222e48be89a4804305dc0358069004200540a585c08ccb01ac03481ab0e8a05dc67980d3018a08dc20b862b0f421fdc3328a048fef33cc7f187a113e6264c0938217134a01b403587f7029e25ac1d8841b1fd2219490147f7842e06049ab87d68f433ae43d0838b01a6264c0e18217134a035422187930fee053c5034eb981a603140bb82370c56105c3a286648f43034c0628177046e18ac20b87450f421996332922a8f43264c09382171fc62694036806b0f420ec475c841b0e8e45f23d0d51112be256c3d08768932701ac03485c08fef1fdc4c94fe380d601a40a485c08f431e849014e4d9dde01b41c78e9299e7439c4d280d501a60314036806b00d2110c3ba8a1d12de3f8c4738237043633cc726838f1bb13f8e7f1911f80d601a488f4fe38eea3f8c06b466b8c4e19aa249c67b0925546631391c0aa2f1ceca7d951585ae100a992c0592649544e16891b108021ce41b0821320ae45baa88c74b0e9a257aa87c06900d606825abc6e90dde0c7c8544a9796ae1bdc54b51ef894e21a43bc91eeaa1b1e148ec550b8eee1c4aa84c41905f13cc604b8f3095e32bc457f848b15f5541e97c8b0aaa0b1e3438a550388320bfa8eac4ef23a9540679d8f4909da3d6a69dc08d012634ea307c60f0aee1202a2ed45d247348e481054ff819a474c22050c588160ff259ec74b167921067b985dc8a3f210428f4123a18a048aa7ec4d511d153ee2e285c3006553e631a8f108cc71684286433188ae15e48b742c7864e198a006c38f06620c1c006880a847f08fc18482c6a9ef1a3c16786ea8c7f102c31f51238b8a04923e8c1fb071e1f441464cf1813233c2004c23b0011416e075905b22b1) (ReplayFast.packedGroup 6 0x19ec8a98bfd171629ec10d910322ee22e45f68769116a221499f94d517e9447e2da862f23763a4409b850e8cf7440c3698fa922de2da48bd88b90ed222b433d911ea2f71b4c7d49177a22e44e25b9c6f316e545be34986d31f52454e53d8be32546447a349d1030da63ea4349912317da1ab45f1934322731bcc5e7512b80223112891c3610792021c8e184270ebe058c7ed85f7265646cc820829720ea3f4c8cc84d300b212f408c80a526713e661a082d113451a4e1e49103010e470c36990dd1f52384c45c8bed16d20f045898f991eee2f8c4568da90b561a4a88fcb132936445637a8ad49c27021c1e484270ebe058c70993ad292a17ec26b89a4a2073ea436986d91759439e203842d26d543768e390dd06961e3438d8427078a0d2c3c68ce5082611a286ec3c5217b104c83e4463844e118a128c2510dd942ee0639332a16f10d42199074a1671d0c2db873ca0eb16542d280dea0cf185c3be873ca0c710dc21c80dea0a71934106861ca097153ca598550a09301b40f44e919d221762822c78b084e40de2ce9029a206234c3c75009869a391a802c7790e293fbe2d3871a9fd7016c98746418c8219144c64fe98c56248c8e04f8797f63e1c53b44e18ade13827f1cfe3254629da7f1d2a30d5a29c27d4c29d0eba27c27cdc21301bd3e662d68f77115a1a4e408835521021a4c45249e5a53a4272356cf77115a218434c8fb88cfb18bc39d89690952463a33dc8110d3642022f3c4d71fa507f65878bdf14ee050c5b34151836e448a051c68713c9004e2d687490d5a19f433d80a30bce004c0fe8fa902a13e2609b80329ee33dc42254f878436462c2268127025620d45ef88af0c5e3ddc8dd8bea9ee74faca064f3988164bda798c59d033a4f146e8805b1f1128d62df8a349e0f049c2ed48db8c62236a473c35b24fe46c40da88e69def0fa45d74b6d845e1e3a5a8c6ff238d2ca637a8aac8d2b16bc34a478f8f161674314867487d30fa442183e927e21e3c594874d16a22eac5ce8ba70ed222d437a8885155a2db48ee8af70286376c52f4b6d842e089c118865d0b02287476e478f87d24fc43c6862b046a412433a85a706961e3c3f791c687d32ca458e8b5117562db47ba924d115a085c41186f50de60fa45568b97034e37fe20c80b30c6207926bbc62b0f052d2e4db81490c5e35da3c7c78f046a39ea453c47b0bf91c2631888a68e0f1c1c38480de963b37fc5a58b1c83e700ec0f94b4b9bfe52bc5a54dff96a210745944dd99bfe343c0be8e549af71bd45544d779bb2176229fc41b1bd114e647b85d88a6b0494344803280d710542ee806b0b7616e413d8269006514ce29c853f0a6a14cc6bb453f9dee14fc6bc45399af63c1c29c8ef89d93006c16c41c7838e079a75cd4151cf53ade0a491749d4b049c7524e6d883a086c73694909d4b4334947819c9d2b0c9c0ce4e4f9c9e2bd217ec41905f939a642288ba9cb705249064e4f84b62aaa726c20b25e52106317942d1b5204f41178df90cea19bc02a854b0c22113a001c003108133c60018cf09c8f000c7984e45800653ea091c0030245050600181409c67000c9574de580063fba6ecc00329e1369e00190749ae7000ca73452b800614aa699c003206d1bc600186f0988b000c6224cf38006537a675c0032841339600191fa91a7000c4694cdb800651aa5cac003216d2d3600194ba960b000c9904aa780065272549c0031ae528e6001919e8233000c08c48898006222251ac00326d9289e00194bc943b000c88a4a078006412a502c00320cd26e600189b893e7000c75b49ed80064eea178c00305e1279600193f493bf000c8c6453b800614ea2c9c0030b252766001902893ab000c98d49d3800644e21dcc003077126fe0019300937b000c58249b5800639a24d9c0031d9126b600189d49357000ca29415d800605724d2c003225503de00180f69333000c9ee4993800650424c1c003286525d60018f9892df000c4e9496b80064f624b4c0031d292586001936492bf000c974495b80064bc24a9c00324bd2436001890c92a3000c6994945800642ca49bc003247524c60018e329257000c8224923800645ea48cc0032175238600188e08fdf000c3f748ff800642f219ec003067923e60018f9a84db000c13640df8006037a019c003006523de0018f7291cf143c8b748738c6a21ca471c6f7154d23763a2900491b7000c05990cd1ba24b4c4cc81e691af112c1618327134523363798b4c91971bd453f48c18d3e1a6482348a7883202cc96981e70a324b7234ad4bf0d2a116217ec0b305f90fc651386e8837f102ca8940a580063f140df91ab0a4e0fe4a5d86ed0fde167c05283f091370b4496584569107000c20681b920a614b497842b7881a0adc8dc415782ae3f0242fc57f10511e863128003081206e43d091a9028a545a3fbcb9b172a2ea23e0c00329f6277c01947a19a220d6c20481b91a4252a48d893128ccb10348e646598e7a143e001906287af0534a7a438f881a106454943479fd619720e3d46303d1055624d892c80db000c0a293da80d3000c059819d06720d1c31890cd03ce3cc42c885232789008e089816e802b4fa40b74003802a3e4c00a834b004601a40aa800280d300540368069079e0afa011c1c7246601b403482bb002a008c1e28953079e0f5c49541c780da)) (q (ReplayFast.packedGroup 6 0x9a4553527f8196535a420c77b081a21026adc22f0c5610640f480ad219a36a46ad8df8a4e3051c09b89dea4d706d472686f0a4bf37444c993c4a1bb27d42e9848b178123d647a90dc862b0c54150402182e6484475680c7040600828c3c17102e60474a03492987c23c4a473c4e508fa175a3d0d1d311cd02ee49487a080d3106403440b7805202ea000c0b700010936120824c9f2316747c846658c4a199244dc40b1135275606589d4a26b040c89a4d3b811e34ea1d2c3a528a942c62dc9488800f019c00347e58fca1baa80fc6b1216126b6a0d89ac86071d5c80f40e581ca0c0a675c0eb230d0bc604a82f0947316f4675400589ee001205dc01b1471000605d8000a42b03bc90a424d80360932926c417291926be08189ae93ab03444ea49bfa5de26fa7a6c4a1254917be20585ee9e7f02c4a4f4f25836a25822f7c5ef2569348e79f8f4d09e2348a689cf251a2613c478f44bd80b212f2922c92303c540a62ce882d20514906a218ef2a2271d14a5b935d222548ee0bd8e14a467033ca7f4a29829e28a44b648d591ee2352384c4870e1148be0a793728bcf163c2f35207837247aa17bc2f7240d48ae0b88ead0b762352913c1a3244e51d2758c4a71d61489e0d281130345480e25386a8a3fb0c1470051fb8416415a8f2c4a10aa9474636686cb19b24e4a4e9c9d312dd473613188f726fa04dc6b989d3892e274a4ffc6d328791e4e3c989ff238706c48d9c2d501bd467e3798b34963342049448b18a31f1064056949e837b06f48c7861b0e763efa8c7c1bd0c3946367df91ea93333efc2fe435f8562145a140c28104ee26621aec73906ba0d7c48686a28cd716843c5866aa317004c5a286d3168d45fe1a582c1057e18e41919504a2fb2dd420e8b5aa2f718f45ca517792d609d41329152a2df1cec1af939892d7105c8a38389028a25aa8a9c41700da25ac1c2513b8426083c2fe512b8192031c0658231088a289a891c6f527791fd680287f50e363394234511fa0ea1c5a881d331136943764cc86a50e720a0285ec41527fa09bc1a08f6b05fe0aec15c83d31c5d1a0e341896ea16f09dc8fe4ac999aa499c0fb4a4f8436293a0fec1fd159142be8bc81649fdb1e2c8574fe3887a50d47774cf78e9a0d4c67b488991121b2a7c3cbc523be07a275fc11328dd396e8a08683258225ba709c359228d352683a871a9a0b10649354bc580a6015c0f44bb1934a07a25b8cebf289a3ad254fd0310e3505460ad813102a12386722861683f309dc5924165a58209e40194013802607e44708e0b069a168468e842713661e2c8b68701143a0abc1518165076227cc1098d4883f3004c21388e1258226cc00c81f9094e23dc09b85da93cb44ec31089e50bf107e600984bf03f122e604383c9058107e600988e117623ea421389b3005e00640fc8d051cb622e4422811302ca2a7c7098d9b031f063c0ef4a9f8b4a477c9d348b99cb63ea445c842700264b0447089b3005e3e1c00c81f9160a2f14340916d16e250043b488ad1fc645b412a8487024e2a7a5b8c427135610e421b907516e202141588a1d0e2d3f8e0a8852f01ba1c0416c88ce9c2743dc28a80cb276251dc7094f8780da483272dc01311c2109c4d987410d024f32709c713016a50ea682c01311c2109c4d980870792056c09881a0978b1aa46af82b30d461aa46af873124812ec62138b93878a2e461a59017216e42f25b8c42721ee1454065912a957b24344ef86a2953f204443085d3278d2a0ea3b871293cb084c99c41f9884e2c1425190b923e252e42cc87311366371c28b850d05660a9c0fc801091c3004c33dc763008d0b163af82c489a34c0c4878ce509a106b62cf859101bd004e009878b084e19ec47081ac91c7238c5c848e18b4219ae33588d32a311a4e31387430f1604f411788411bf219d42069181217e07a233dc1ad0cf61a4c470499f95a21bdc5e648e18026289495688a5002618ac3c588dd1486238495186f7150523869518afa914b2af437b8bb08f7b2a7c37b8b708653049c1944693a08a004a33dc013035a4ab48229374835b06b433d86d7175519ee7d48c01035b1b647d486d3002641143798b92802719ec5fd80130d261d2433d90dd084e2e244528a7704361da445688b5102222143178e5b161e3e1c20d81ad17d64cfc5f985b7018a2d9c7f68fae835b18bc3de91bb244e2d9a086c10d0359229633d801307923f6c5f594490c8e53e45f947bda23e4b32195c3410a35004e33d801317f507f637b8bc4802707f433d801317be3f8c5f58f77161e22b4906886126c1004e33d81fd0d261d2436b90dd071605dc1e4801317562e245ef8beb010e16b41e08b0f0ed2353c45588b7024e04b440988390652191c5f9863522c2267c2f490391a090ca64f280c4802705dc33d81fd0d260e2c00983c1161d004e3a48b67145e28ac5ef8beb06aa353c2d68f77025a04a445688ab114a204c00941fd865207f433d842714ee2f7c9518b0f06c21d141df8fa722ea09d413288e10d1a048a194c1fd0d261b5c33d9123175507f633d8bfb0d261d2436b867b21ba384c53b8b67171228bc51581fd04364b24a4d876921262b4445a88b70dee0cac194888510721974226855d08421ef2709c6930dae19ec86e8bab0792021c8e18e128d2719ec7d48c008cf73ea486e86d30d26) (q (ReplayFast.packedGroup 6 0x1b2a294c3fd08860ff41058402882b105417f44858afe193a0bccdab02f2335a241d223244a1c4a23bca1d251d0e261c48d12887f479c776803125d1103e15892dc8017105c00543cf802251dc018847f081d0e5691b82b11fdd0e261c48d0909ee3c621c4c4fd09de342a1afcded229509de21f84e68357510c777400b8e8a47a400540d5a2923e9499d400b8e8a002c8e9835b1f4e45d48bb8dfd04ea04d41e7868d01aa1eb492c86e905aa14a470d81ab04ee0a2e400876084ef002c1ad91d322ee37f48ba83cf0d1a035437481d5286e229a0d5c47508f609ec94286cd09064cc481882a705460eb422181ab277e294a0eac1b90c4a170c296861c8387037492d40d590020354005835b23a645dc37f8703038628740d884030dca075431890d083ab002c1ad8f971f4e474c06a91750dfe1c0c0e18a1d0362100c37287010f2608148bb8135024e09d413b8eb70e8a02d40f2877903aa11cc23b913b23b90756381868d03aa1c3c8a88509090a16ac2e741d586be1c6a0e1c085069a454206ac00b06b637f47d3826523a645dc3a286ff0516035471086310a4a1c2c386855101524e2a06ac00b06b609ec75b8fa723a609dc8ba8dfd079e1c0437f84b501aa4e3c4f983890b52337c0d58a5e81ab002c7d3826506b60a2c6fe827b22ea0f3c13b91d307fe0e543c981c3069a2c7a005c27b001645dc083863112b1002e00580d526b60074017803104f61eb434686e924b214b40ea8f9704de0d0416594fd05420ae20eac0b505b2509406c900503a90356005827b0d1a03543748f97217a11ec47440d5803a00bc01887ad25d24964296852905b2509406480d9016a16a406a81d4890711d424186cd29fa1b248a382a705461b1a0ead021038e50bc0f2400b84f6002c0ea88050c62041c8bb847324da1c2c2a74805900a45dc4acc9590ac9041e4dd8106900b002c0ea803108fe3644207826f06820ae20eac09b08f645da005c00b0c620754936870b0aa2371c04a80af22ee00c40178479081e09bc92f870f03390e168bb83838d1a0d76a5290e083ab026c8bb8525001504ee5b28b85083a2d02005c00b04de0d049fe86ff1ed60ae2005c00b0276099497491770397109c789413b8e8a0e0c39d87350e722d5a031d1df206207a2005c063001649046fe4063801604ec85b809b22ee11d42bc8bcb26be16a481880830349002e00586e527f9002e04d91770e8a018c70d800b10021bfc3b0400b8e8a1b8404d917700c6386c1c2914704ee11d41ae875b17961c2c13d870f013645dc13b80310dca10f438182a122a2237400581cb03aa20125e5c50d17ba3bda1aec4751795018e04d917700621b9400e827b087a1d1439a916f004242249a6835d23aa477c387870b0b4a1e0c31286470e06287437f82a103d6018c072c9ff1ddd018e7b080631e9236747728ecb0ace03928eac09b22ee11d42865089813645dc23a857904f642245ee85a901fe0eb2844c43d21113cde5d68baf0da62eaa71fce3f17f93cce91d8c028daf1b5c36c8c008b9f22942e78865116a381c55c4bdd97ba540270fc3ad11c52a8e77f88e2914b229437986f5155d238e55188e297bb475479b84f31e652f2e3ab8e1e976b2ed45e58bdca5df1bfc68e52e98d1a103a18ac2c1062a0af25e5c48b091e2f2a5dac48d091e2ed296ec0831da1490639a876ea4771bd456b49ffa86a27fca024b23887a4902402d3bf072a2c8c40251dd8a1e1bfc9dc50e3a68e287492c5089963a3bba776c4e31c46479c06e82509dd33964343845f0dfe5102520c21b14812c7e9df8b1e888b3bcc77484f31dd9103e9ef86e8879f506487183fe877b42245f9427b881e0f3c13d83bd070a45d439c878d205641f4113903308893be63238ef8a2a74d1c09150e18a4a1bba84bc11f0a1d3c8604282be9e37425c30c4ef9947a3c42363c2bf0d8e144a71fcbf50c6a2fb2703d2fd0ed128f65ff8bf70c6a2fba402cea71d96385471f88051e5925ae97e8766871348dc044804b071109ee51e91dc84d325ac134827b22a5296e52d8cde9c0b240c51a47f58f1a1fd26e4d40b09c638142fc4a5b94b612ea6d9cdc92476347a6d5cdb302fe05f46d544ed9c0e13b427884fb1e41381e78d8d0909ea3c6251ac687115228d401949178d0e245a702c0db21c136be01784ba9a3738447028cdc99f733ec77084f51db5337e77c8cdf09f213ec68f4cdf9a3613f47ad49358f1a24d431586310f1a47741a582311da105e60bc8cde9a1b3cb4703940889db342c2768d0c89a313446d752cd8c5a154a965c6472595250e78089431a054b2e5d08f10a4b31bac376809b0a1d43be7318d1f02fa385277ccf3b1e6e13fc68a405980b212ea268c9db09a12e9e2a484b494b711cc2b44a3f947e1bdc52d4ba1974a2e845d34d01807200dc6924cfd9df2340427f84f919f9340668384fb1df933fe67f90ef24b23402957d2af1df54ad62bf864ca1df43bc2768cfca0d703748354eaf9d5e3f1a957cd0309e23c0277ccf0f1a0213f477c4d6b8c4a460a4efc9df12d235aa447c88f0ecd492692491df26fe19b26adc13d1ab51a5643086948d0b0c5c256868504fe000a384c9f508b2049c384492d8b6a24b2853c099012a429c17d4221806e0882952c78f03a23e4294ec255213d49ae4d5926b00654a3e5ca8718954f) (ReplayFast.packedGroup 6 0x25c04d861a91c308bc92491548b47264c47044b1802e2694258415b881a0d840da813102b6168c0924a01852e378a4dbc6810dde4a3446749998b624e1a4c8c22d08d1258639b92710bb50b162da849f058a12ce259849f13bd25263178019028e071a14fc363053d229e32694310afe1c62452c2110fd112ae2558499135521be3128f348fef0b5c4b747d39c0638ea3e2c40b05a21f923d2c7c5224d0c267e88b1d098e50f212fc30904bd068610680de82eb06940d0820302e91e8e37986f515111e4e30f8618884b0b3c3f244098a46037a1dfd4a926250ede31281b7249901ae4db814900d612a424b8aa7006509963a9826485ef014c17b43579a3e1f4c6ce427b8e9a0d5c3d1426f85863f2a132c86f1f8d05162938d2c826b165ca56400b835a1c5a000c135081200041df900106b6474c00587451c4245dc3d685250e021c2c47881c90152109209ac001077e526c09a826f001504d6005841704f60004a4d83bf078248345928145026a09941db426f84de384a327d447175d136e43585ea83f34e7c87b40c3864a0fea031c0c30111002e20b806309b6002ca4d81f90c9d1d1e5ea8be1098e2e6a363cbb50fed193e7fd8ab88b9f52b438945878952035a2c1c6eb0dda1a3429743d3929236b4671817b1bad09d66a28d71199e35546958e751b0509be13a82a31fda09ba1dbc3d306b90ece38786e884eb09d4132835904f61d143af9153076e0ecc34681692466258229bc0131e25136e000801300c63c4a260ca1d0dd5109683183fe88474dd44cf441585360fea1aec50f06ba00ca1fdd22907f618621ead2590132143c7ce803287a70334919934702de3baa1d6c7070dd50e163038f67066f16bc5e9426f882e09ec31881070709018e1df8001946639f400583d504f6018c1e9800104de0d0419b940514b250d41d68415083a06748cf44158276086c16d899513222c6c3a68423084a3dd484988b5110a06745ad865d0b0e160c82a43ada86a067405d433780160f5419b8bff066e00049fe82c304f6018c5c28b651f962d0219bc00b07aa018c19b800127fa0b0c13d83d3171a2dac53e8b4904361e947b6433780024ff4161834104de1054005827b00c60f4c0598337075a467c5a243ada45a3f2c10d8a50866f2e2405dc6f316e9000613d80632886000400583d501762ae206ac6ff0d0e136a05dc001001609ec1e980bb01aa26ec14092fd0ed222dc41c8a410899035697e8769116e20e43de844d01aa07f2140c6f30dea2ad206ac21b148502ee0008417001609ec03183d31cb2117c37f86871dd20b0c18d947f09b61b343a3837509823e343b48625115622dc40c8813107202ec4dd844d0896085c19387170a120aec1c08f8681772d1405d922d1f96293a05dca5714522dea000c00b07aa3ccc13d8063288602ec005806304f610f400083d325fa1da445b883905021b4c06a844d14f6086c5fe428181aa1bd45228de91595035637a8aa08177002c13d83d3168a29dc5c4922d04362fea000c27b07a649b44c786ab1cb2117c37f86871dd20c6c291852726b6136c27585990c8e486c69480df03d63ca46878f2d1d2e3cbc795855d01da000480f4063866e0d6c8e98281169602ec00583d500c62ae205dc35b081209ec54e8703114e14a416b86e50c9d018e00583d504f61d1420480bb075a0d6c97e8769115a218403185cf0e0614a416b86e50dc6193c29b8d110f2609d415980d5090e1b1c45286f50de6116455946c7914a116452940d5805e4cb43b080d50a2514de13d80bb0812018c1ad85cf0e0614a416b86e50c9e0eb497e8769115a218429b464f8812474c13d85990c62371c25284950c9e49aa2e7c0630e8a10248f4800b07a609ec54e935b0b9e0e0413a82af016a401438a8e0d2875173e13d80bb153a0eb497e8769115a21846888537824e28043634063801609ec20483ad01760d6c1e980630e0614a437288a71332049c68882b326ea12d4204835b0b9e238c36b8f571b6614dc79d4999a5fa1da445688611402238c86e88a4914f09ec204835b0e0614a4372800b07aa0f4c3a283ad0b9e474c710870b1b8e23c488990ed01521d844cc8a1c80c71d1420491e900162a74453838104ea0abc3c990050e2e1a34031856d0dd1229e3a2840923d209ec05d83ad00160f4c1ad85cf23a60f54688930d026a193c28786e9114e1d8470d4a9d8e8a10248f4835b23a6002c1e9827b0f5a18c43278d111e4a4bd2529cac51781280645286f30dea27d455949bb8de61bd454e4959a3ce4614a059235241d229ea1b91e70bf913562cc84a114010eb6005845f0dfe396416a83ad12b2344432784d508ea229a4acc35b0812474c15782a5200a1c5c366859920ea1354a568fbf24f22582453c6cd055a144a1d6c1531466002c1ea83ad1e650d1e10d8346875b002c20487450dfe117c3439429055240148d78e5905ae0a9468887170b020ab41ad827b01764c343278f811c0a386c23d8b3d06ea0eb45d08fbc900b06dc287464f86b610248e9800b04f60e040a2813500da143c32740bb86b610240dc918d01751e4e688827504ca0d6c20491d304f625844d581b5271e47ac05a945a8d8f2fcc7dd8bde8bdf1bcc535433786b609ec13782d10a360cdc2f7464f9bc60b5c14a85288b9f50648f5820f07fd170e34386eb0636)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c90d830b07d24d0c88b91ed07c2075c37f85c30e66207a0ebc647087a27fc71f8ef0819f050c03e80f1259e00043b180cf07c2486c18581d681e3126c2928dc6819f033c03e92cf0ec604f47ed90b104461d8407883118c8e06ac7b0430b881a007c4af87f70a51088e4818e590fee3ba2078c1bd01e106ae37a93d681e31d0c31889a90a4e16dc9db8b57100a3c6a072c1432245033e03e9343222e47b43b588ab10261bd42f7407d8d22050c06786d92436109c03e80f127621d8c00083e101ca0fa436b81bd0d0e1bfc965939d0e2e369c1a6893128e2288c5ee40e582861d8c34880cf0da6109c03e80f12762085c00083e128d206ac59e80e50ed21a1c72c86ff08be22b4929935b0f5a467438b8519104225441938eef178204ec849926883af050c59140f18d22050c06786d9084e1d8c000807d07c218c407883e9193210340de92cb0dae1a1c72c86ff09be1d6c16b87ad0e2e2e544ec81b1295503c60a187630d22033c36c86d3000201f41f0853103562cf47868e510ed203c445b883901ca1a1c72c86ff08be4d6c38b8f1524a6148c19389450abe191c2c48f1110b62164329887b0fd61bec0f582230622112a072c1d7037a10f407241d78c8e38fc78841ab8d221b4c06a92fd0ed222b44088be3231629ec9aa8b12832f10f40d540cf82861d8c000807d1251020e4088823113901f60a1807d044a08ac0e28083084e486c50e89a50f5a1c4c2918a0f015e2c9a041c14300fa089411581c50d22065c0678a1d03ae1c4c38b8f13056a2e5404180af141d033e31880970056033c06884b1023d065e112822b038a18c404394690a2e486c7898495032e4b9c4d28523164d075e3438d091dd107163bd81d711e2026c29184768107050c50e87ad0c621a4425d85551b8e0c2c0e28523079e1bc48d9840080fb18c434883570ab205dc318814301061784789807d056a064c15981991a520ab487f8e151d12078c75391fb04761f44796407d86ae1a4403e877b081a2c4421f856907d101f6041835702ee1a4467184d914b601f2041c35702ee18c43b18691243633147898f5b1cc603c42c68083056a0acc0cc8d2921fe3b9474481e325ce1bfc50e90510ec206c49e981af1d960e0c2e390a88b1b18c42c6856914b6337c057884c8ab3109c36c83e9081a344c671850f1a1613b637f86d689b3338c318811f09b21a1c77486ff1321136667181430c62371c809852523ce0f3c6898bc112be057416b9097169614a21e7c1430d2210f4a2184ed07d10d5e0bb8001028613ac04391991fa60f3c06a807d0da61bd434d8a8f21062a1203ec5311a3e3d6c076807d0f6221742c485591eae1bd42a38356879f13ac59e8769115a21842c6842709b21dec206919d0fe20f3a26cc495090e51a43188cd70d0e1bfc22f84d924a61c5c2a38b950c8e07a40f281b10416049c2e1837525d6174c59c4cd7a43643dc93f801101b62c9a2c6c5311a3e3d6c076807d0f6221742c68589260a156432385271ead2c9e50e844317820942485c631015e3de2110c90b000237449e28523044208a459342218166106431890cd04420792593c92312562c9616589a296471a445914af38506090c87c41578a4e055a258c4b109752aa659c8fd1287a123c28049c58a4a00ca0dec40d19ae1cdc0de499799c626466898d0a828700040a1461b8c4a45e430d490f8a4a1254346932c8bdf2b0c5228acb15223f1c563459b8b36404a0a1c5ef0da6109c487878d1fae4c0c4cb86ff143a4bf411389c5086226445928a7b17c6050c5b4490fa6ea17bc36c84270d22243c2f786d90da64da45a88aa9164e4a4c5794d2182aa25ba689c1b50262078a688c5230ae6371a07fc0ff0111264619f899084430454a2f41f19e2605dc0cc8e631e5a367468f81f1044103fe07f90128bdf17bc3c68631082633143c14d0b8f5a1bac16b80329a131c1c42f4ce38272131266bc5272371217e37584098dd20b5420441bd8c62149c9298d21037206f442f4ccf9a4e40825f0c113266d2f7672385e285eb290c0e382f50dde1bac2bc84809323104c1ec8990913b3ebc9a9889c97832f044d548838c5e06e44418147264a035a5eac5e306d24cda2f7c8430bdd265e89582d1068517be6ed94670bde1bcc9518bb69007121c35042f19ab21ad46c740b188160b4428d94a3158a0254058895f137e070c1784521a9462e6c058895e8157149c31189970b7a148440191ab041a2f542a880ab0a762874a754bd58e1653ac0d64bd38cf21ada5e5c2d10a512f0616b89be935b1d345da490f8f1a0d14487930321be16442cf870307d225d416889ac8d2b1d9c45686f515822a4454d8695158d2ed637a8a90814b149c22b889b0e6e029258ec367163909be1378e5897630d845cd4ba1a0ea46625cdd16b200e146a5bdc41b064e1e7a144c289207d2d2e06c831d09812c960008b5116252c7e1a591da8daf1d8c36b8f36820f105c0834b1d8d1e378a46dc41911b50a7e345829e91eb09f447a4ac58d1a43820aac5b902a92ace94191ee954f4e748e849e58b6a279229ad0b10a692a760009144951318ac9224a53a5ce2ec2527c41720911f0600090f28c37186c3e0452b819614aa178c0f905e1290e22b83310a5d29067df864c94671e3491e4a29892212345ce433d880e0cf44ba84608c37) (ReplayFast.packedGroup 6 0x1e147a78801252a008451f82af153e33520bcc7850e7e063c2068d7702f1063e12182d920e24b8a0bcc32f00023fec17a805300ae013402d801d00321e1439f82d5247a38843329331295a117c89f863906fe05b47c782af07b63b44221810328ae05e41e988e307120f3c224818f09de13f467443cf95ce0f3c5908b7f24ae2dda1e7c6d516e50dfe1ef82bf0ede1c3ca42432f8f0a1c6c157880085eb090c0008282853b46c439c845685233e84912938d0a9d087e09e8841045e45520fdc59723c900160758305000907be3e5883f0bca159c3068470831f395c27b8ce6831300646d7410b9c3614ba07fc4e709ca032ca4140c38a6e042c021838b01fe1aac3ae877301ee3a4c77c8c990866030c1bf82f506c2062490f814b210e4cd477d80351cfe35f43638531031e133c681418f8522038490e87f28313189474881fb2335030e3b98ef90c4a062471780c3108a063a0c4c7731df2326421991d70c4a1d7407b92d901860af40c48341108a177c6b0915f03bd03fe085804303de049c7fd8ef919321894219847d26163c0414e921f0e8e3bec363821f255e012c07f421f95ea2e7c10f8b4e853b0e2c74883cf07620fec9f380d90676022411b93f683f70f3c2d18fff076107be7fd8ef903de3c04312847c821714dc02181fb0682042c1538e2f2a05042e7fd83411d9e0b6c77c829d05360a5c68180eb021618948c7847d1c8a4c2c1fd8eef060e0cbc40587ab082a487c77d92af007a01e220ac2971c8a4c2c31292bf026e254c20a88590dd1042e77c91d70832189408541fb9ff60a740fd82ab054e38bc78994230b122b3a0fdcffb1df20a7414b81fb157107be8eb8dbb03de1d1a0fdc62308fa3c042c6874703de36ec1ab921f1cfe4abc7278ba883df194c53c84c714dd042e6dd8e69086a37dc08581f503d607bc0fd8e2d1ca23bbc0dc943e8087010c1e3c3c70b830f1440244358c8e3c44933950702562f649ea8bda80872e4c02144338e66171a216c779249d042e6fb8d03071617046dd86670216492a19ac02d00320a0a021c41326d610d42198413078a1e341a5902b0692037c0218d031c5e4fe47c5842c80873b3c3c68c99088e03ac21682db1fae3dfc19a84b5229e49ec4048efb1afa3c2482c8042885b1e34216825090b3168c9db92b4909b129c4b086a2905b129c8fc447da41e0044272847d0c2d207e83a875a900b2e4402347f18d0227f23f5c6e30dca4fba3e8c68124a5105639b83cf1dd610549ca45df8f02005439b85de8f6b264c2a842f58eba0bd2072d3431082512407247ad8a322d323adca1d0e251d3e20c932288c71cec1b18e9113a50946231841308d21184118843304a11bee1b083410c7e45ac8d882d1014e10e426086f18d1a06d42878d73015a528a34ac3051179194e52e8af484a3037c50e927b04a1193e2f789d284c70d8c13145db8c5e051c99285da8bef148c6e345ef828e53422efc8451e35129625280af1a4d118e209843508c5174e1b182971f46093c8e44587828e161a2e3c7370e763dca0c4c5c7108a0004734837f03124cda1e7c845114a0f3a2e3c29d01874a6494b83b11342030ca7745c3891e2be22c8c88d0d4116360aa896f095e051c2ef437f86ca044c1bf458995561b54569455f86c245aa2accaad04b62bda26fc5ad0e9e1c9a26ccfa1109a154a258ca2926a10f3e31083ce84c7098c71a4409898228742044495a356494ca458fc52176083467844778c9e3012212cf8d295a3f4a1e7c5b71e350dfe14e929686af015c14143118a46094217ad2970226503208cc1630ebe17dc09881390066046426985fa85830d8c80a427186c22802111d25f0e161eb20f8c2cf0c3506ae0988a52832f18bc09e841925aa51246d484a9092e1cdc2dd88f705ea1092091c0ad129100ae00b802b0976047a040c73b024501760568271010212a40a3805c81ef00b41b182972819039696a813d1fb612a447040cf803206dc098931280fb01f4059841905b618c40a187630d2200041a0918f214e06744d1863f04aa0b0c165843d019e16642c8859f07d21b643b588ad01ca0f840448d071da635fc77983070f69039641189a514a6079409381a724c62b7c0f8942b07d5033e03e834113464f14372871680fb01f42cf85990c62050c3b186910002033c21386d90da60fa42068d7b0d0e396437f845f0446342416b87ad0a860f840d881e503ce08141bf89ab136252a438882c0819f050c07280010ec624a403e80cf0e16331471040cf828601f400f859d044606f42cf85910b321eb427180f7019e0c440de840d0e7250dc86740f7881a18c437486ed05aa26946898ce30a1d033e067822510bd0396072814300021d8c1f0819681cb050c03e85991dd21a441f4876b116621242cf85810c6203944d4852703561c0c50e80f7276e16dc21e8aa91e5906ae29386311352494c12886ed0e6e0cec7b58dd5036e143c0578feb1a4d039603e8143087a167407283571fb6191c0d58f2a86af26b434a40f1881a4b3c0788bc08617149424a8dc684471a1c72c86ff08be033c16a85231349065e3488143032d033e2068631132d01f603e9045019d071611482330389033e3b1814300fa033c00083e1193a512c59141d7905a347438187011fd1033e5b6807d8002050c3b1869100fa4b3c07880cf0db2)) (q (ReplayFast.packedGroup 6 0x2d2145c27503be1c5c87d86e104ce1f3404d917902ca1a920efd16d03be099c3e690fb013642ba0efc6810d4a43ec04d828b0ef61e040ef82f685170a2c3868d6a82db05bc4c1816c851743ec14542f78c320bce2e2816485171a0489686eb00b6256c83841df8c2645b413a87130dc21b9404d86a308ea0bcc32282111cb2234c17b874102ca0abc0ef8fc905164eca179c57701362e52133c27501361e2c38d8713212a15e437086a30d4a1eec02d82670c3e184c8048dc084cf45ec3c982671c8909d6896916d04ea099c02d856d0c361eea16ccd0100e900162b3800484eb09d4177804684eb09d48b686810136169483a8a1d0982288400742758ada44b43dd861322da016c12a8545090e1a04307809b0e821a4406c8207042218f432293310a16468416c82f30dfe1c2c3729183248e0c7431c832f1fe63e3c39a837d080a1d8c2758d0d04ea077c209812706ea1f9c687437596722314a158ae6865f016c3b08fa313724ecc227431da30646843a08b050e7a1d6418e82a51d7a3b3c6be93bf0ff90c7612a83b106fa077c0938d0d00264fca179c0d9225a45b402d84750d021bac738895b1d563b5216cd16d0d021d0438791290dd60bcc007406780ce024c2b0905e84930c1450141a983d2079408a84ce831f1a443b18179084e004c36c86871cb2063c4f88249035201f473b41a9a16606a477b840d07ea220a0d4c5b70c9d063e34881790dfe1d8c009814308be39643178733215605240a38137027a0f8403e818f07aa4b1c12182490d9a25cc15e418f82f21bfc00990ab00fa051c22f8e591f1a063c36641799f5205e400086870286117c37f876312523f6c7d0925d0d9105e60008687268e050c37f845f1cb24bbc06a817900fa0b5c16881430ec61a1c31781a90d9223a439983750bde36a450987f700420f8432384971bf63c1478b800325f217940938f5104671bcc59641a988f63e342c387f682f3000437f845f1cb21a1c317876302f206a44f886cd154e1ccc28387171b5241c41f082bc835312a40c7c24912a505e6000876325aa24a2084c179001e166448591f305e901361de8bea801f003c17a804d00b605e4516800f05ea015c02981090cca090c0bc82d503520074026805b031e1e1494a832f08be357a0feca830a2106a604c878d0352077c90481b1144e41d4380871283531e341138231103d063e00782f500ae014c08482d5081a013402d81790132063c3bc943b05b252a20c7c10905aa003c17a805700a605e404c818f02120b540bc8099046607f40d4423384560e220d4c001042e003c17a805700a60424332801d065e117c18e82d5009a016c0bc8255013218e497e81a9057e0c9c1a68389276208cc72387690bc622b41a8873910221ba4387853321260dc45704389934a08941bfc5950eb50c760078ab883fb003c08481fd06c20b5420682f5009a016c0bc8099276208cc1ff82d9840241d428b4233801e0bd4029805702f20264119945b12621de46a441fd82120b5400782f500ae014c0bc8099031d06a600083e1044a2e820c7d43b03be06c483a8d49069a1d6a084c00f05ea0134838831b057e063c3bc800f05ea015c3bd94a9034e41c412182d9063e1c5c2c080d90f1603243c68053287608dc10b82c307920424a2181fd07d63acc32e4109a6ea2a5a007c741001e1e2ca25818e801f05e43a0869109d6090c04c912d0d0212644868109063a44c42d285950a0a142c1bf83e3081a0b5425581b520ea44dc4a89063227607aca2d821303ca4ecc8bc8779065e003c38791ac801f23443b086390ec606a436f8f491b3a347c7b08ea71c2a43bc00741a9912a224c3ef81a91c3238dc71e8dd319c207ba1bfc31d226205e404c8243225a243402d884d031e50043bc877b0f1a3e0430d83b7019e44d4a30431d82f244b41218099063a12ac83887eb0e2d0c760bc8099048644b44868499090e213412a841b063a48247e183ef06fe1c041c487790c4a1c6c19382f71262077c093806d25360abca53906310020e7c1d5844b106620441bb8b1487573dc456e8b0920362c021cfcb8d16f2353c5734389a25a243402d86810e821e0c6b683bf225e4ecc1c480c7040a4dc21c4d057143a0e7c1d58f2086ff1c4c38b87790f1a0bdc1df81e502620814a6343578de62e5a119c24324120fbc1df417982f218ac3c5818f081a460c17a801d00b6015c0298bc50cca3e4411982290f1602648d7832f143a45c20bcc179048600041ab82d920e2063c06480d901ba1c0c90d8e710ef216a4a6582f51b4a358400c8ccf29510d5e0bc804705aa0dfc000824305ea36941ab8d61003a01341c48779079d07f614081fc879f02641e780cb01b61d6c8828e1e879f1994197845f09c6387a1c4c24300020bd4026801d1b4a0b541bf840d178a0e241e786ff1c462a8a1e7c24305ea01340008717055e369467e88e2871300046d290310ade387a1bfc40d02f20264318837f035a011c0d894a905e90dfe48594cb05e90cbe37285ce82f305e439f8785031e44b4a258e21065e0ac42078fe6865f00043c28179031e1cfc16a8e21247a46fc34092b7199a117c31c912d294241cc38084b708e63edc177944b299a02641978f4f28bd0cbe3c2837f1f1e0abc94a871b065e05c499889b515910dfe3b683df134a0afc17b8fde865f) (ReplayFast.packedGroup 6 0x139c0f08445286a1b6478940e38c5e1d0c071878d068a35b41cd442d88ea115a181c4191bce0e248c18302819303240638d488753426c17f439ba8c63ae21c4d34f094e000420c90a7222e1d0c31785c7059e53dc3818363225e4dec51c436380621a3c1b1436581320a9a1b1c2cf054d0b36019895f05990a563c68fd6849b16d400081cb06c60d948ad8295049a026c4c9803308f619cc733424d83961ce41b1836522b60a541c4875f0dde0264019839b0966175424b94c10ede14dc1268bd087373f6c00081cb06ca456c14a85b51ccd0e2619086ef013200cc24d92d28643026c4e24295a2b6014414a42a78dd653b437742958832527a126c6f31805092607583051f6209220e5c1cb22b508d6976803283971d7c09b8341083216d43a1915d028e1962061c2271cf5002e155878d0e360a543c682a7049a273c2098235044e0ab423081cb06420ea41538f830d5203f46728389001641d488285fd01850a563c6824d08260e6c234424d855a093420982ab0f1a11a407e84610642081414a842d140e117a216c7170d8a1c14286801701bd0a563c682ab1fcd07660ec842c849b1c1c00d82ad054e09343c693690e11093620982ad20fa1c1c14a80290036104c15682ab0f1a40ac07e82050112037c88f8443049a48f4835470788260ab43834709a8da0222383d4c320f91b364ba83fe83eb4cbc0fa873c84eb291c13a8a508d73434c08e88a88ad315a49c68cde8d6f4af46af46058de62eda2b9c3ab1ddd099643685730c0a0992352c03d23f91a163c292748ceb06d4562850f137e47ec3754455873a11522e2c78d0b8919c670585a10eea4e0415a81f922cd0f8600083e08ccf3fc4093806904aa4f3a332c71f0ca7004c3b342c58a4e103c8d5426d95664d3c162826c837f103431785b7235206e40de81bf264d193e89e8fd48c871d3498c406592ce019231ec74b24c9048e20c81228b1b18bc2c642718d1e09c231cc3651d7501ae317806a89834d1c26044e78e8625620fac11d09cd04460fa81108b4f4aa42d342c187920b02314c0990fed0b1625382c4872b1e2c1ca461fa9ca279230dc3af1e61183e09394ce8bbf0b4439793770bbd1836430882108d507f694a81fd2971180e139950c8bbf102c5e545cfa346011a2e3c5b50c9d17163a08681051625541e945a9878a13422d3c62d0d09140e36c874b0eca22cc4488849115a222c33c84c70d6e1404350900d2142140a251c7850e7e3dfa0fec785094642e42cc81fc85e30bc46d145a3984e32e42788cb08b133abc99f4573a5ae3f1a2a2d06f258914ce8e78fb88a3b160494345179a4e16dc06b81c91f891456873814289cf0e640b84485a83e1a92143c485215a1c62133c8d322cd003e133800f0c521d043c5859d038a1e0a133c681001e47c433882ef2995003e315878b22da1d043c1800f289634b2007c00f0f161c5447e871b0b4e287434090330d46382c133894d1b620e2410588a0801f1a0447e800f050e347435185a1016a1c0494689310c3e37041a687ee850f003c34088fd0f1645b43518267129a189c8118287119e1c0438789310ce9003e340916d0dde0bb4007916c899f133c3c581bc80cb25d403244e38f061cbc1fe44cf8a4e459439691b880c7101c3a0806289573ab499784c2893f3ab499791868933190c6b7447f9c5e06a223ec21d13361972236c60308da1952238c68108ae09ac13f93ff0a5a00ca0fec71b05621a8c99e847f03f911ae2d78708889f4a8c5ef43f58c62106405983f505f90a0e3a4888f0d710076018801d05050786602940503c1110e2be85730a1907860f08ef2886b0634a5a443391624854403440fa0a6191a0c5c7d5108e11aa025c1130096062c207441594ca29a43698a66881f00040a544058ac6147201fc7a920b200fa1f5c0b31a4e06dc293925329ee1bb439b87390e561cc41658fc507d6281417f43f583ce0b0c91043d583720b441ea43c786aa1dac4649047078e22da1f7c41d077d06de0db85c51f8907c620c82ff05f202b40f8417b82f61e921f5c631278a23fc30b43d5837e34621e9d4cb21b50f3e1b0904e878f095441c8ea4877f0efc0938faf101e2044836883311ae0f9a1dfc6310166106486681e7042e230a1dec7430da10ede426804687632f2c8b583250f410eaea02807d28690e7e4818706871315c47cd40ff89d603fc9c684e5244a00bc0b88d1a86fb1d8c009814307c10dd66c8803128f10cbe074893e863b180432342f791fa0f1a179d12d05e908c6513823101bd0a2e08486a484fb051c47b42759fb23eba136c5b50eae4d3c9be849f1b9253120efc81110c20dcc39292b280c70d2c3fa8d6c802f005c03140cf8ece1d245d640b584ea43ec05a852f225a45b42bc89b70e2e0bb400740b5a1f609d404d874103be1c5c37086a30d4a1bfc02d80b504820a9ca32898300220bdc28a84b6816b09d40ef871b0f0a1c5c37086a3292609d40ef90170e2e43ec372871b0f0a1b8435186ff0d4a43fc02d89bf016a12dc04d828b04da09f43bc8eab019e059213ec3e11dde50f47898e930d664f4415f426d8d4a1c6c3bc827d249a09b205ac28b04ea077c38b86e10d4a1a8c02d90fb0af21c6c3bc90ff04ce026c3a0898305e602d217bc27503be1c6c38b86e10f0a524c35140b58c3242ec9d781e5097e))) (q (q (ReplayFast.packedGroup 6 0x42e13b808d0126364c144827b0e9e09dc39f808d0382037406d85790aea110414e81e1242e185429186e70e7a042c3ac875504ce28da0e0c1c1053b023413b80910512359c698827b0e9e106414e931d0215099e7b5829d04cd0786144827b0e9e09dc0478093011a34fc69b829d03c2269c4ca8a1513f6107483f897110ee209c69a8cf50786252a0e0c6e509460a2413d874f09023e34150810b053a287c0e0887f0a3a1952150c2890e9e09dc047808d1a7e410c14eca09143e18d450a42898e9e09dc7cf828901b6083410382111a7637fca74864685131d3c13d8277051215dc32542899f3e1cfc69d92170c221cf4325808d012615fc2bd86871b2e362451b86af1b2909ee13b827b01160b4419886f11a6109ee045863f05a234c40d8892a84ef02cc13b89e10de633e4517427788324c8c3c28fd70166023c0498995142a27844fd907f10ee1bcc4138a2f19ea23d44a5426d842614ea0e0ca1520da21c404780930122182c8cb8994821707047c6873f0eae1fe42ff810b01b6185211fd025047d099e6ab8da10d6a363211fc251000208fc315808b0f0e47042d08266847f1e1c11f88eb0dee24bc0459036847f4694958840d051209b4909840d0f0e09ec11f9381081a25dc4c2808f011a28dc13b84c71b16073471b423f847e049c069426d825608fc479800f04d90a2646386f5001e237a13dc99d11b2279c4bf8cf5104a2074a6d8ff912b909b609586f5047e2622128cf93147508fe8da8cf4837f024c04691091aa503e60dc86250826022c0478093011a02443c68d6d25021cbc6288c53185615dc36686e501f203ec41b40bb8de61bd403e8abb017601ac03e81430d221d8c20c91f70246466c6689101046a06fc77b423584663e544dc94a284670b4444d829d23f61bb20dfc07d0176050c20c91f7024618bc748806b0176050c03e869101c610648fb81232336440466889930a1e1ba437786f9058606fc5e98b7504662d647e58b328467063c05d41bf96de2d547e58b2c82471cdc2dd85b70b720d8c5218123006502ee379806b00fa2e5c0df80bb00fa1bd455d8419091e241439086d90ed622b444586a104aa22dc41c8823102201f4000832b04a106fe05d806b00fa1bd43798b8f16561b647ba88ad116e20e40df825520ca0a820dfc823155e1064595909f06562d4a05dc07d028602ea035c14300d601f405d4111a2c208d47b4406b844e01f4035823300d601f40a1826d022206fc20691f7047e2cc403e81970de62cbc524821b10e508fe03e87a280d701f411f82810512089c13d9211022206d411f814304da06fc20691f700fa1d8c0cb82d100d60f8458586f3177e298c2d8814f254e420c33b869704aa1f946f94289847e089c03e8cee84f71bcc11f814304da044420691f7044e01f437a8ab51772065c16891b114c610041a8922e847f050c1368111047e1bcc113807d177a04440d386f3028609b40df807d22c22f0a11fc40d23ee08fc16b89d30c5e051c2f784a90e764b5497a423f881a100c11f873b0bdd08fe206840306ce274a0dfc40d23ee06fa088c6f304da18bc113807d02861bd43b182890da60bdc0888b1712f62a540cb841907c2127c9c28a4c822349dc4558819115a1b4c33c874900fa1bd459a8823083a3db46ee8393297e09ec11f85b10fc60442144c26d044e01f437a8289059a0bde5dc89c9165a2ac45aa8197083a37a453042cd84da01f437a818f156e2d645998bc713ae065c7368a6a851309b4113807d0dea1a443b184271576065c144818f16b22ccc5e38e6d08290a260c78bba84db089c03e826d0de62ef403e86f515761b4c14486ad02a62eca144cf77115a2184408807d05121a6434d8fb921020a860008af8851301f45ad426d8de60004113807d0ed622b44308b35176e2bf45de835311823ee2128cb3515fa2d6c94e9288846b069c28c829c844f1bcc0a1807d16ea089c0a1807d0dea035497e8abb166a2f3c93b88ad115622d445b8819110a20e4128823516b63ed48414251904610741c98f6d08fa0a24225423588322bf45ad835b0761089e03e8bc8837f161c0ea81b90c5206564af840282930b540d640ff837e035a031c0dd0621010e3188dc70aaa02bc190400b86961e34005871b080e41f4218842f2056439c3c681031f9e28cc83a8063067a06b425a856f1f263bec78086c702862eac2778f128017104c3c683492056089c07f82f7069605dc02184d104a21e2400540ff86964fc450e950480872d448bf841320561e341a5844702ee32648a78ecf1afa1ff475e80990085002e00582b881eb48ac07f8e0881c7456c2da919b08320e243178fdb01c6176c07a8149026e07841268047052a3f5c1f08419214e143c0ca8ef7087a08d42b992c4846b11d423986e90e16250a0cac50f085a0b3207ac195011203d40f241e1a69e3f6c31791bb049a16d43ab94c508e604dc7c988310832038c2ed83890e860c0c3c3898f046a0b346f2824f05fa151433f826c81c70d048ad813701c607240a38fdb0712093420c83a905f60bfc1ee878b0f0a011c1f081e11372025c019847b05a20c842968ef72042031c998901d19fd07868ad8149039210640a38137012e0ea401982fb01c6093490583dd0f0a0e247ed804707c20b4428782cb08be1ba41b58ef705421c2c9c580c72042) (ReplayFast.packedGroup 6 0x3fdc0b241b38a62208c67a810b06da172441088111116023c049837706e24a2409387230e4a253c14e801306061a84243851702cb182c4c3411581ae208c67a836d12f21bdc47986f3097e0c0a06bc15110422044047809304a204540b281b304aa0ddc1b881270e4a035c13886f70c16272a138c08f012609c20d9c165022a09440a88821102245b43178ff705060bd40d94283881a022c06b81b903aa051c09b895f2a2a00ca0b2c11504a20544141916d02ca0bd637a86f311f50a0e243825505060594150c10b053f1d8c2e74283821620441b887232512222c37a86a1002623ba0b2c9110dee274208ac25102160db40a88811011a024408a82552512059425784ad09422bcc17a829f1f2a004c6b4416582a2204408a825506ee049c85883710e4a022c31682510bba035c2dd816505050a162918d110dd104560a8862d04a2204408a84af0d523fdc142852705072084047809305050a163168811095e3fdc410808f01264b3402880d7050706cc37a82718c16242208ac15102aa054413882830c5a022c08a82d70a710a0e045811505ae3e2208ac3530e46022c1428317054234c408a803322da0a0c14f43178116023c04980911c4a1bbc08a850e8543022c2a386a9053e0a0c7c4429f8542042a142c3530e4618b4085808b062e0a1414f854700060a0c150c07d12c90a7e04980911cde0dbc6da4285811a02446a3836f1a490a0e0858013011600b458e868f053e342c1428a370df20a0a138c1511022022c1b98127062e0a8447b8271021601f451742a182a220441b9812722150a2639d835106e6049c858868912bd094607c88b71072204404582d104a22b1429080f904aa0ddc1b8812706a245ac20d844d042e4332128c0f9088e0f5407c8151116e20e4408825104aa2e6c39d83510e720dcc3e28f0684a320440a8810b19f2038c205882106e21c940d986f3138e272c0889023139906ce04780930c1628320a8c8230116054413d81b3138609444bf80a505120ebc4f7425199ea0942144c1b302a2270c13d88b7107227ac12888211022023c049831b04aa47fc1b841b382a209ec45b88391042042c0478093011a024483f81b305120d241b58a0d00020a84168807d002602cc6b4436b84aa08fc04580a50a4e208c408888b02160db41b8830300fa1c8c969801310050d26049808f104241fc41180f9088e0d221adccf507aa25e2144c093011e208483f882301f2111c144834993960f544bc8cf5000224ba144c093011e208483f82f1141a0c6c00082888637042c07c836d05422ec403e42f19046042c0458093011a149c0528001060601f405980131b2906ce13d8823075e0004348892f19ea06ca13dc26722da09ec4118093011e208483f82550002204413c82f1125e272c67a82cd0c1e0dda178c68102161d8ca64427b84ce1a0408587632992270a133ca2f04ce28bc37a88fb04f6024c047882120fe24244118cf5099e23ca0a8c8b710721bcc1788151063645b4194c6f712210c6e049808f104241fc411881101f2095437b8909000223ac9448cf506ee23bc19488f282a3024c047882105e241fc41182f704aa054217bc0f9088e45b450683d500020c0a0a8c531104620440a8800105ee4a2467a896519f2253a17bc821104603e40458091128224941448f6d08e2249a0a8c23f02160bc4049808f104241fc411881101f2111c1b68cf525460dc41a88151141a0f54181415182161d8c045827f04d633e452882a102a22af402342f1904627bc37b8901000224cc67a8cf912fd099e37a8900837f03e422382d11e720f5413340f981f2269c085808f01220bc428a89951f6608fa07cc1bf134e042c07c8143145d03e607c82f1837e28ba07cc255134e042c07c8b1f063506fe17889a7021640648e384bf22da0bdc009912d16a23e0432490bf146e37c40df42f7934e042c3b1808b0b820bda19ec00112490c6e93b8a3685ef03e408589a716a225aa178c9a705e20bdc4378a2e85ef1bd41e284d1123d0bc607c89a70216050c4378f7512c903e64d388ad05e20bdc000882301f20c6c190c823129633d44ca431b8a2a042a07cc0f906050bde456800105ed0c464b2928912810bde41082f710860a82181cd3912810a864108823011e024c144830319ea0a82181c821104625fc67a828885ef042c28a878d011e024c506907f0d4e27ba178c4bf02161d8c2e242cd91e62084408808f012609541b886f70e4a25e430594010a4e261a150d07f130d0a26047809305110a764bc85a712fd0a26499907f127509ee00088ea84ef1bd45d542678386160a128c001126508fe000894a839b1bcc4b241b392f233e44e8410b9476094411f810b03661cfc3c28e21123e1bdc4f041c182562f6a0d9c1c103660f2c0478093011a35e41338e2a838326540d989a7087a1cfc0478093011a25c420e8e311b0207340e791e0836706cc0e0808d01223594133c1cf039a478a0d9c1c104ee099c13d810b0dca02343c290d7146e1c542b686e5063650940828031128a4e940d98781295a1664a0182f10d621abc6a8427b8dca4a1a13bc08d0dca367c133c10b0dca09da0e0c1c10dca099a13bd2870dce07843c290331d91099e0e0810b0636023c0469287283a509400d90d7146e07846978d430d6235020f0c54323bd070604780911c4d)) (q (ReplayFast.packedGroup 6 0x1afc44b82a9027e399477384491e5d043674586ab00e23aa411d828f206a1e9ca798e650206080c4a282ba8217026c66382db0226334c6f28d9f1d160b9477380d7855227c203ac5670ad63d2c78a85631eb2111c05c80bf05b613ac2828f3d007a01e43d3903500ea044c0c68cd31b3e035c74582e51dce00041548ea90e22280c1c594b081af026c1c08cdb0486091c37540758ad6158c7ac8f15088e0b6c6e58075006e367c01f8e650206064410187c280eb15ac05c84eb0ace3d2c2828f3d007a01e43d788991ec601c4745869d00ea3b9c16e86db0dbe3b343558013246101d62b58e8b017213ac2b38f4b0a0a3cf401e80790f4e40d42b18f5901363c5422380bf0aae0aa4754823b14060a3c1c586ab002217cc03a8161172901d6a0c83e110d2484c3bc877b1175006e00a856b1c2d00562b182db00ea005400d8def1c1e02863728deb05be0b7469580371bc1006e00a80750ac6006c16d8f090dca50e49f2803780a6078200dc01500ea158c2ab801b1dbe00dc7628099063e028408180fb1cba364c224803f1e4e42646e140a1a1aa431c8268f26806f32f422382df1b26025407d90d51e4e112472e81910406439200dc5670ac6054405c80bf05b6026c0858ee5006e03ec85f81e10a8644c486a8ed900361b9473c93ed09fa3ad48a6823d0f4e043406b8e8e806f042c64585670ac605442ab82db0c6635c401b86e50dc23ad46a580a11b7200fc72581a18206080c08a839f02db490c9fd80108143322c04d80b9017e044c84c818d0702336ca5a8ed704720904747810d0f6602842988f8d01f21fa2086d077206a0b2420e90b48217159c2b181510c660ba423d86e50136111c05c86e1021a150ca458d651a9606fc0858d83089235140818203046e0eb409a91e6821b1b8416d847b0dca026c22380b9017a3e340d982dd0342352c61b810d037e042c6c184491a8a080c8bc816c82170e7408541cb91460f820dfc44702ee06440c682d91a8a1e9c2248d83064a083c15290f51aa904366ce84470036006402d80571b0e34948ac87a70fba04340c883c91a8a36442248d551b060c9410790f4821b30dc30080f920f234f46c183e50219068604d82db01f6078489890d5003231bc9f681a11c8506ce04d8c871aca03ec0f090d500322dc40d0c191040604548698d6302dd065604e8d4b05be3b0495f91590f4e1f740ca8db7022610d20cac601190e1ee471380f9032200fc724417585be00dc29885411d8244cc8ac41519e823b6c0a88d8b05be1b94761415185b6078402986e51d060b74761401580ea158c2b3855d0aae384400a8f45088e490c7a980110be63c347708cbf02ea397c2248f29064a42641ce820f087637141f194f30f4e1f748608e3b07ee05420baccbf02cb04540a8c6e10e7904561cc811d21a500567868ee11e8a32fc36086bd022a051479484491cbe06441018014828b0e7410783a506bd045635e8cbf088e17b48a583990d72397c2248f2902170c9432f40758e1e15747088f5b088e1c3c2ae8f0d0c66158c7a9809b0632155ca38866d1cbe01d40098001055e0f241e58e8714fa086c585825b22da2fe203ac55d0e1e159c7a285631ea63c3405c8557055e3a1c01d809b063251c472f847b0e1a2e54451820f04120f847948e3b0dca05dc0c68ec700ea37141f287a70fba430201fc03f29e503e6a0c88450732358a06bc3a11b2102ae78b86b31e0502961ef808726961dcc0ba802d0629028e2b881a08127049c1fa4091881a06e40ea8681090a0a2c0ca408d8166105c3188a4f00da0e1c955855511b619a47f0408b8216023404588ad011f004c3b5408d92e2022c4568f750215022e00081510146042c0458255047e0c84046865306c227ec3a581cb14110236045825502a20c84a51851b047e023405680f9088e0f541b1840b05a206fc18c85290e72115c4a989fa811b03e422380b08117028c085808f011a0544052808b12ae33e40e6408b9022022c05280912512054441080d6812324cc944895c811b022c0a8810b0126029467c808d00fa27ba046c093014a0544168881101f2111c0858763011a024467c80b3022a087c1f08d5c814b028c408810b0ca63dbc4a540938146042c047c0931046204407c808f0365024e0b286528117054407c844701260f5411f808b1046029418186f3125e33d44bc40a5847e09cc0a8408b82a2022c052836b028a1f44311874104fe09ac8c18701235e391405582c48127024c047882120fe285211fc093011e208483f815122da08fc1788a14847f024c047882120fe054441180f9088e0bdc379892f06b6272a0a8c1510002092411f86f704f5092612a916d02a2099c3798328847f028c408810b11d64a241b8866511dd06ce0d98ddd19ea0cf20d9c9272512253a0b2c8231022023c048871f07da0dc449341518542028c517810b24ee063c51b4115821602ec18840d781f2111c047809301c60f5449c93a11275028e11f882306da33d406b80a311e61bd418182cd22d9028e08a80d706da054441181b304aa028c8db83028147054406b811503660b6c316882319ea042c3a188b31092022c03e838b002609344c282630e96059424384af0942126c47b8977014628dc14884c70a0251444258581068201c41248cfa82cb208c67a862d1042204404780930a2e) (q (ReplayFast.packedGroup 6 0x1ba03bc00115ee004c5ce812b2015014e7d4825500a6408c37a801300de015e0678057115901be000841914fd015e4089081071d014e7d4825502ee1a44009800100a6033c45686f514fe3984552405385b61b441a0861b096a32c46478c9d072a0a9461386a5190500de575848d0b8500d609392fa803700d45fb8057174a006c5598bf329b2014a00dc03517ee015c5d28bd900022c2401b8b3f00de29cc9a58be71e86049c00d928904aa029200dc03517ee3e4c5c0801b17e62054432853280df00d45fb8bd900022c2401b8b3f06a64a4494a8be6806f00d47fd8bf6806b00d40378bf3006e2b1c3b186f729962f0a037c0370dea2b1a01bc057174a00dc00984bf17e64ab405d4037806e12fc5f94037806e09541a0809a806f1d8c02b8ba500de2e0401b8bd90de63d345e1406f811a050a02bc06f00ae3d3c5fb405780de01dc5c0876309d6011c5f9801b00ae1bcc5ec8487178604f488c40779bb601be03b8b8100de09548b68bf30dea2b1c19f809b833a014a037c06f17ee01dc5c080011612420c59f8013011b1dac45688112102439c5b1407780ee01bc5fb800114e62c240468bf1013609548418b3f00261dac8059047115a22d40938723111622146fc8e53090e2f0c35084ad17e5026e8b68bf30db21bd43b58ac7116e1bcc41c8bc31d2a4c52046c06f00ee285c04683b717e5023603b86f5077a2b1a03bc06f17ee00045398b0925462f62037ca73252a2f9c03b8bd900022c247fd806f167d01de0468b810f0a01da046c00114e60f6c005407780ee4a545f38a731ff62cfc5f8923d1cda2d8a03bd29527024e445f38bf5098e29cc59f814f01e901d609581de80af05dc02b8b3f079a2cfc00d8bd917ee1bd4563824d17ce140c7d48bf480af13ac00d8bd90d220e2c7a78bf70dea02ec6ad8ac68037006c01bcbf7006e014e3798bc2806f01f4009803717e21bd4563876b083202cc456912511162044430871d0e4a014c58486670d3e41a2029c08b006e1bd4563841917e202cc223807d00261dac892871d29ba2f9c2d588b5110a18c429885c90d22284450b88dd07820d649e48a730d1e1a3410d9191265202346ef909301e615740ff84eb282500de2e4878b0dea2b1c9e583410c35006e00d803580022c2200dd2951ff63d3c5f38b3f00de29ca00ac015003601dc01a870f006d01463bb877f08ca43aa01bc5630ace054401b8f091dbe02e42ab82db00ae02640288d9305ca3a1412180531cba000401f8dc30226063466d405384060ee2028c31f0dc6026407d90bf188a431c1048e5d1c72014c7428e031b86063402891df0002044c65e814b1cce055449684ab248601d4883838b0d563a8427583a680a7014c179405785b6444476282df05ba364c742805300022bca01bc0b905b6015c64586e5190e423c16f8c6f006e30da02bc0570dca396202bc5670ac6054402b8703002205848f3809b20e901d619186c528f2092ca0740578dc21b942b3856302a201c42ab8633014250e405e847b0136155c03a8056817b1b840d040579d6a35c46a594391c9600fc6db81132132015ca5a8ed7006618bc12082451d1e02f410480f9247102f6714910d03ca10a43bd838b0395028637086e508f60b6c2a180371f1a4f9407c862523ea51e415d4075817a155c3199439017e367403a85410a4e361c8ac87a7014235140818d3d023608243df945d2831040e6b28e031b6e42648908d828143026c0818203022a0eb40b640759b3a352c16d8f8d0c0203e469e87e90142361c896915900ea1e9c6db87dd0f7102fe05c80bd0c660b7c76581751f1a03e40ca87e9014314144a6403580ee006c00a85630ace15ac05c85570c663d5466380a11e963b9c05f9505006902fe2b58f15017a05dc0c8818d1cca43246e540359e2a026c05f8e650206080c08a90c708aa3f847978669020a434c44b816f07160e8c75485ed0069041623d809b005a00648bc89ab295a3e0409a912d11460eac0b48fa0817f02fc08d81131c82380c6e540bf817e0e2c1d0839907463aa401a87370d96490a01ac09b0e7a196434386e7006a479c76684eb21e102fe23d809b05b650641f081711c821d5c2f68e031b96334c6f29382814315ac2b38f4b0ad6006c03b86330ac63d5400a8f1508f604142b5809b0aae1c4445191c705520cec5ca90c7041239947208e031b9606341f089f902d6004203bc56b1c2e158c707801b05b61c3c0508dee80eb52d41c090fc803700542ae8e110ac6159c2ae856b1e1a3d747a98f45197e11ec00d85ed0be601d405f8dc500ee13ac8f3914b07320454a0c87d31cbd02fe04d8cbf05b6044c6f28e870dc21cf43308379018e1b9476382e11b324cd4a43919a80ef157465f85631ea615ac7ae807702ca397a03bc039017a05fc03b40758aba3c340bb8191031a397c2ae8dc5007202f4861401b8ace15747a285631ea611ec65f856b1eba3c3405e8fa100220514a3c84eb0d821af47948ea3003605dc0c8832f1cbd006e65f884503ea38ec1c584290dca3b1a00ac55d0ad600547ae80150ac6159c2b580bf0aae0b6c00d8cc71eb23c547a5847b00ea479c7d08fab0bda042c6e5810d006e367c01f8e65022a33b2086c47b23ce3eac7d085ed0216372c04d8cc71cb2093c0868019023a28d2086c5ed1f56331c1278033021a) (ReplayFast.packedGroup 6 0x68c10483ff01d9035e0439226816b02d439480d7016a1d0439487770e86327406a845f13e22c4402982ab182e13f464980f58a8212d2076d405017650d205ac0b5019f0ad464c40b5828a1ca4397873f02960d2c05a8165180a29f40898255057a43ac0678c83184e00ec07680db02d631341dd817d1262318a076cc2706761cb45ca855713aa33240b08cb923961ad41ce8ccb194e1c3c18681ff27c203d466040cf8696052c0a2873f016a05946028a7d0226095415e90eb0676033c608803b01da05645ca8161913e15f4a8541598e521cbc06d816b0776310c498817d18b503b62f0872f0e5a31e464284f70e1e31f4076885318f615e45ca86412769033e1a5814b028a1cfc05a8165180a29f40898255057a43ac1a6833b0d661ac40ac816b073a2e544ea8161007605b465d8ca1196e1c3c18681ff019e32ca0b6c89f263d058660e857d1851056639f80b5180a1ac4359814502960d2c1a6816514fa044c12a82bd21d60e2c1a085e10e521cbc1dd816d02c230a4604870f0fde15f46108c25172a418c498820b087e303460584eb0b1651cc0ac416d99761fbc22e4161828a1cbc394834b02961cfc05a8165180a29f40898255057a43ac1dd834d02c2313c38787ef0afa311c625893109fe1e64a408c3e82c3051439787290696052c39f80b502ca301453e811304aa0af487583bb06761ddc0be81610e263194102889e82c3051439787290696052c39f80b502ca301453e811304aa0af487583bb069a1cb43f785f882271ca4397816d193243ac1578c0f18ce1acc3588c6b18ea15f45ca816b18820eec0be820518b102d60a2873f02960d2c395816102da02d4009870f07c21bac08982bc816b1d0c1a6833b0e7e0d043be87410e561dfc3bb87452a1605b4213801307c2287415e801d066a421c0848a391c9a0a9c27180b482db31cc1578c9c82c305140a5834b04aa0af40b690ea82970d2c0a5870f26c605cc19d85990e561ca4396907502c217e42fd864509a60fc20b9c14b0e1e05141a08173055e331402987410e561d0c0c68175096a1504374418d8e8213f46078c1118521a743588c0082eb014c3958c1b09ee32a48f386e882e7014c3a087430e8a0af464e8c17003a13f427b913f25563bd20a5c14b069a06340b2873f031a3014a85818f02ea05cc98f417580a61b540ba418f8e821cfc601418daa161d043959347143a05cc02986d702eb4f846138cc121da13ec658417382c2542c3a087290e5e1dfc39f87430e5a4e6c8cc85f91b9a3a7425e8d851f7e0eac651417189fe32aa0b2c3410e821cfc3a2842711da251c639414b828a1cbc41e41458552326205ac3ab1921014e0a28419016a2eac02991e30de618c45cb414580a600645948baa816b006402940ad814e02b42af836120c646c419881b50a1d014e0238bab175e014c0a18ef7028a177c03e88e280a72ebc02382771756014c0a5863102ca00ac556841902e205cc05a852707d61c2c9e24173975e023c456882110c211ac5ce40b5811e22b443088111116004c0008aed17322e8c6a780b50b96199a0b8c6311efa05b60098cc482cb000455684190293429c0a4415186722c920a4c0b308321d0c31881490b1a44a41d44149a59e098c69040f1881a0ffc1fe80f1036205220a5c04724e5014e5d583571756014c5b68a5e828b2eac1f4944b017504fe1b3951480b70374a7b82cb1442160c4d18dd105fa016c48a40b580264862012cfcb004a097c1c940ab803a1ada010c28b07a500660108785001e006494a811b217650c447c40198156008410980cd25821e14007876d03fa26cc32380b5003239149db40ab85de00860108785015504d69d890c6815747641578f8e805f02ac74940218f0a1c6c43487310d46180c38a88fd23b209e47a792c100020084017878511fa476413c92c10d0604d4010878510d21cc4819871b21ae1a8c3248f8f0e2a23f48ec82b31f264a547a78ffb2582180c00787f103ee0514768813f199a4e3c15b9266828b1e1438d802125821c5430192df0fe104d6010878510d21cc481986a30e661c5447e8f8f23b20acc94a8f4f1ff64b0438d8603001e297c09a813f0a9248fc8f1840d0fe104fe998910302e6335209ac0210f0a1c6c43487310d46180c38a88fd23b209e47a792c1000200be66d802f12de180c3c28741096e38843f840218f0a21a4398903311fa476413c8f8f1f263d3c7fd860321be2acc6a489b3026a06ec01081091be900863c288690c061cd439991d904f24a547a78ffb0042049209ac603023b10f405a940082370334068864c822b023c4b5411385da0422046c0f30aba0232086c40d1781042e39d835122ad041621584670119040ea4b8bfa817b02f4229408b811610ca07dc08b092503e60458cea800f022c00340f5811651ea067c08b28f90306045897c817f022c1e840bd81161e5205cc08b0f21029604587c68143022c060409b811620ea046c08b210901de045879680df022c82a40578afe523a029c05700a61e2c0098fa9019e22b4408882300de096c03b8aad06820cac36884191c3a186ca84872b05860b2c4f488cd1f5e45a409381a7151101de02b878b00023f5c2ac406f800201bc0bb86f315d2232c2ce822080af004c04686f500ee1d0c31591af031e015a046c07700df1d0c31591af0dea))))) (q (q (q (ReplayFast.packedGroup 6 0x1b946458c6f00f641446434015800a084400887290e5a17ea008cc23000e004405a8505002900e6192826c802b00743bb8715000e16940028cad19163124662915901d6109c3d787ef101a328c18388b10666317c2238919226a0c8c0bb83f318fd004600e93e3000a17c41088007003a1ddc2d088a6800f308c002801d0e821d0c0038011191632b425a909108e6443c2988c3700b24aac6248c3d016e31ba008c15900a5001e65a801100a50016611800500a6001c65a801189ee3312003c00500a6308c0af8007000a308c05a877d0e821d0c25a854b08e63364298802b00b24aac6378c37187a010401f8301135e317a003c01d1915001600a8011016a16642758c991846018400e87410e861d146618c8b194632d4075830703fe159c04d87a70a26331448393c3000a01e4003808b02ee31fc01c85e518be517c44b8c3a8157007495d4015998a004405a85950b4a13ac611801d0eee109c38a90d513e631246618c5f196a05f485281ef0f4d004661180b50a0a00540088cad198a00743bb8715064a16542d2842713e641d40f5820b191616643be872d0c323e3401e87290bf200743bb871522b21e9c3e58c491986317c65e8c5502fa158c45f80f907160dd463f4011994602d42828cad198a00746458c23007a02d400a8cc303fe1ddc394872d0bf2007438a85990b4213ac3be87410e861d14075830720b6030416d85630dfe02ac0088c6d0c2e1a740264015803a1ddc05a87150a0a16842d28c991846031c00a8c8d195e332465280eb060e45643d7880d066622c42238c61032240f2063c39d05c6435200ac0b5184632642d285a1003a1ddc38a80c70a0a165400a8c9f1912317465380eb22b2064410184270f5e08dc118880d088e0c041994015816a308c00e814d09d607fc065803d191603ac1838e01002a0302065c5051959031e2828cad003a322c662842722b243543d7908b194502de172817a816b00749f1404f8e821cfc3a2804f170d0276443882f10161ec419993c3088e05dc1f0407b803a03ac0708c2c809f096c57240498d66301200ec0b500f6014c024801d009e02742be902d019e306c3878134813b013c00e804900f60d04387809d183a32cc15880c7016d027600e807b009e1c3c024805309e6032c610404f8092040200ec049003a0aac1548c16803b013c03d80b50eee120c027801d00f6014c3a0873f013a32141a08c050db22b3204ec0d700921cac3748c27009202d403d8fa1183a014c3a0874309e6051407a8c20809f4a8439580b500f63e84374404980f602d40248fa10eee117c2414049998a01ec02984f71969007603d8053016a1d0439587290e861d1416d8049003a0ac495582a325c213940a5404985b602740278049184601ec05a811319b2014c0afccad02b313f46624113809201ec0298113217e052e2d181450a9a30720a2c4ef09ee306a089cc39186613dc6034049856a044c617804903c1044e39583b2809f044c02780cb856a325a027c113013a013c03d80530196308465984f71981044e04e804f05b601ec02980c71f5a032e03d909100f6337c02940c780f602d43be8d9b018e3e84848854e818f0ad464a82b500f6014c2798c9c809f01ec02980b50efa1d043a18c35018e30c425a84d90aa230cc23a84f50976013c60340c780f6014c27c8c38813b027403d8053016a1df43a08743018e331406580b709b212d4089813502e2306a09ac4fd09f23082089c7410e8601ec3be80b5013a031c66280cb016e136425a8053056a324c27c8cbe816f014c3be87410e8632cc27c84ff195202dc60e40cb996a01ec05a8fa108be4892063c07b00a6032c27b84f109ea32fc0638cb08197032c080cc2701af0ad464e40cb813a01ec029877d0e821d0c27784f3019632ac61080b7896a062405b804f0f69032e03d805309de32b4063c07b0e821cac3a184b50a820eca03dd36319320ad461180c718be01ec0638c99019602d43be877f02fa05fc06b81e3108a30ea06bc07b018e3264065817d016a31243be877f0e861d144228be08197331439f8a7d00260d2c87540c7818e032c05a877d0e521cbc3968205040e080c10083b51936186411480ec81971cac18981010eee207a063c07b0e561ddc39f82a908b60f840658313018d032e08087290e5e531c7f08135040a0eea063c0c7124501ee03d8777018f036c065837e80f726f45ca834b016a1df4394872f0e7e1cb406c807b079241040af8c9d076a004c10983fb147a326a03dc0c701b20d2c043817709d602d43be872d01ae0aa4157807b126244dc109820b0c3203b4109820b09d631846258c25199232046388c5701d2428c01d823b0f4e1ea43d790390fba1fb444c838d0722051405d843d04c20f8c860898a80f705dc05a811300f602ec65180c701b21d04397877f286a29041ff8c25190248447238c4b29c2318203dc113016a01ea0a2c69b0dbd01ee3a0872f0efe1cfc03d8fbf280a329c634869b180501ee397877f0e7e32946128c8118e2501401d823b07fe01ec90887a7189640d41464113816a1cb431992c301db1d0439f814481af031c06c834b016a1df43a0873f0e5a035c10289371c8e18640a280ec81af0d2c04380b501ae044a076c7410e5e1dfc39f8c9119363efc0764145947a02ec026411399221d04397877f0e7e) (ReplayFast.packedGroup 6 0x5c086813f1a1625d48fd40358c5a12842ee873b0b36103496a9469015e13142c781e70362391c11b82d500c900c631684a1023e16340a384a10b3618b408f840d004600c400b810d05ae04fc4ba8674805f103425092fb0b2e526409b8043039204fa011c5990c5a128488b854f0a4614947d484e90cc612846e891a30206468c01184a11ba2000488b862d023e153c291859b003a3ea47e0801b0a32004c31e8bed0e9200bc5b08035130100be54086f51605008e31684a1023e445c96a8017005e4bec2cb81fb23f2163423181d100460a5c336807b1d7e084c8d3402fa22e18b4250811f25aa145c00b8ffb0b32371ca34830b0cfa3ea460284e90a22191c51e802f0e6e425c09b84c2805f0204261813700860a5c74f86e504a60acc01740818e6623dc14b80f71d3e0acc372825280f70554250911709d21432011c4a10b36445c31684a100461cdc9a3828504fa037c14b82d3211a039a011c02302de16ec2ee4079800a1cdc0404077a0c60f3a038c67b0049019e258805280ab001436880ba804b0014012807d01761b449ba404b8c5636a410f822f25aa21046ba8d5b0e6e3e5402a90bf03c61bbc46a866d05ae1842012c04b004a2e2202cc0050da100fe00292b90f810096000805900ce2d145878ad114621d34a1390831ea222b445588b7008a20444118819107200945b3842305ce0a2401f844a80cf2d14033807102a61b5a038c06716ce09bc36b406780b2038c59e84190c5e00043b388ad00ce2bbc10b8071161e020c5b34071961e4194163879e80cf01640258001083650d48b58b0f0e760d9c1b4927d046a3c1a02cc04b00a600045c48b0f00b20184a1388ad115620645a2882110c20f8c3a683531ea2420c817804517be2b4409486f704ae2f34267801b0b5e1164244807705ce1f844279093218241fc202860880c3509c45688ab116e2044411881910722c649308045168a1d340128b6680b3106402c9435284e22b445b8811104620e458c844b04aa0c9c17c82c307ce2d9a02cd427115a2f7c43083d50036409c3068bcc8097012c6ed88430286015e5a28a7719ee2f7a028c0052329013e8418b44809724d40a1805316a22c3480888ad10c20014209878d232a1a9c8b1863115fe006c8138afa80930b448628529038601061928582807f106c0784039883200040a440218d02008200ec40d06c2418c1fe91c30bc5005e2c785f6802b123c029401180022c3a006c0f304321972002c0050155001e0088186800b001c64c8005001a0ab400a400d801a001428480b4802b31fc662872b0e521cfc65a86cf0091004603a87d6801b005464c8005007200743bf801107b20f2415682f905b606640c98177002e317c6458c4918fe0034651920b06f500e615980048023014c003801d0e821cfc3a1803f00722b3c55f848f195a00449f14039802e001464c801503321df43bf81e307b20f240038c6f009e0074645803905ba482c643403f800a326400a8199002e1df43bf81e8802b005400bcc99000a1df43bf80fd0336022400b879d04022872003cc99000a001c10b819b198a1d0c00280710e821d14009837d17be29dc5878b450256061c3ed9250800f001c6624039803a328c645844918bd001e01c80071932001400e8427002602143f7808700a100e63a084ed19890056002877d0efe1d0c3a2847e800f326400a8039007e1d0c002877d0e521dfc3a2872d000e06a461e81c9009618642fc8cc51986004c076403f800a1df43bf87430e8a11fc0cc8c3c807300543a18c99000a1df43a0872b0e521cbc3bf87450e5a00e423f819319860ab41e485f9198a03b436b90670a5a4b8201cc77d0efe049c0f180b509d60014394872d0a12142c2fa8cc5002648446248cb518be330c65685e510ea159c0c540158efa1ddc33740118e821d0c9e04007810e00160088007000a00743be877727c6382c968857100721c52008c041000e00443958729002a1b3c275801d0e7e00fc60c8c89194231dc07583051c160afc65386b3180a004c113809d0db500fe0208007000a00743be87770e5a1c6c38a85a5007e12743228a1c807f00740038e0b0eee1c5438d872f00b21dfc1ff8015000a3e144c68465007d01063978057000e02d42d08005002a1ca4a1882110776010202bc005000e02d42d0801d0eee015c38a405980c2001402c8613041a00743bb828680c3001402c8097000e1cac3bb87cd0b42513c2c9405980b2025c0038005003a1ddc38d87150b4a0c7c05140598e561bba00ac011000e13ac00280b50ae2168400a8c1d00b208343e694310c96307c2f086010a3e258a02cc007016a169400e877700c20164739871480b3018400a8c0b003a305400380b50b420014394872f0efe1ddc7df82130422081c60c8c0d08ca00fc1da82a50e2a1b9402c8c0e80c3004400a8c1d003a305400380b50b4200142b884eb0efa1cb460f8829081e158423781eb0426081c2f084cd1832303482e830701de019a02cc32d1825005600a8007016a16842d280050ae2004400e877d0e521ddc39680410bf6084429d83230e29010600385a1000a15c400e872f0efe1ddc52093af291e1194651803f8e821cfca02806b2869005600380b50b4216940028571002200743be87290e5e1ddc396829b0e2a00e429d821102420054207851310aa)) (q (ReplayFast.packedGroup 6 0x43c00d8341017207c43e48633265204ba03bc04b00022bf2033c0550d22109c00980250cd602ea02ac00d00aa000403e804b0de62dd4025806704aa004c04788ad0de6204400689e315fa42041b88b5b0e3e02b42af8b7b0c7d019e03b804b0d2212d40098f3b0096019c03bc00d009601dc302800d00960d04000808f115a218440886f3012e006c4fa8afd010a04ac840851b14a1025e025800d08320d0417f82f91c3a029c04788ad10c2004c1658a391d121a7c7dc8bbc810b22b4430937880fb16a4006404b801a01f404788ad0026012c042825524c6049c8a1848702a2236a048c4e51f42117a034c63108320bf40348031059e04c409c925e810b196c0064077868222e2036c269070201b497294f680df22b44108f67160d012e006841900fa098c000808f115a1a448538039009606dc00d860d1601012e1a0819d231e02041118d72801b00343c6804b001a050c00083c500161a446ed94568097104c318802e8067185c00d402d8e962662006d3750dea00b44908a9b0dea2a84348804b00ee1bd40818631006620840168091001a006c293845f15aa000433c8749036e149c31886f5011e22d444288ab0d222a1c9c385ab013a46ac042835d0c661ce492a84a52312025a006c91d011e22dc41c88b5110a004c04f8a451bd24c5410d86570842107c006863700dd027e1e08a8706aa3ea456a81ed0b5616bc2d8809d1582050456140918a62023c455881300261ccc398875f0eba12545618ad500364f5c43993591ed216c4801809f043a156c26487b680ef4dd402586f501221674016838300ee014c73e808f116622444558013071600cc4308811123a2a1c8408faf04ba09640938fa915aa1d2433c9387021e02848de8ac317a6131c2d986bb061e02f2050c0530d22055c56093490035024601686f5153501de0eb9374809700b43488763004a02ec51283e1087a1bd49de8eee80671a44456808f004a02ec977808f1c0d00b6035869102061bd40168a450066006c03580bb011e22dc41c88b5110a1f64009838b0dea0f8c55091911bd24c5410d80f3060e464c0c281ff0c6e0412019c06b0176004c0168691037a031414089bb0a7e515a016c02d00660302016c40d027a3f6c31792e7009602ec07f83610c8e08549ba90b101e210dc0d692cf12de18a4016868f169a438c29180a914a5012e09e869101ca012a019c0330c624dd2019c033081a020a019d3750176023c456882110c2007c20684cf00364d24029859928d20c2c086843900ee04fc019863902b61cdc115840880ef069c0da83f90f5a41fa02dd16d11fa0474010c09100410106000822d00b600941178227042e01042068419286a01dc05087bc80ef016c03b80248083016c012804100ef18c42cc8a0b0bce486c4d2404180ee08b402d8025045e089c10b80cb0e721cc4343868f0d1a4bf40209435018e02945c18ae316424b241a9893d0c660f5a063c05b004a08bc113822d286a10f4112933903223bba020c22d00b6007c9b3815d018e269416a804107f9032e065822d0ec6016c012822b044a03549a384c1134a3dac4a282cb02122a72065c05b004a089406880dd09ae009483a8fd2818f016c01280d101ba135c112907524dd01de116805b045e08ac11287370b7a16fc03b802501aa4d1c2608a1d1ed6042404386e9057610942918b9480ef085c012822717121cec03b80a5804a089c050c44d106a22bca134077883645aca1a405b80b601da046c2c1023101de04788ad10c23f6c1178bdb00ee028424c80a50036135c0468052814b01dc1178fdb17b6058c11682170932006c2d780a50c6617f2046d3490119029604788b7107222b44108609034e2e1408191731cd501de116822b00ee02861e0822f16162d9404788ad1046204404686f50de62b2c0498bc880ef007c03b408d845e2fec02dc217045e3f6c11683c1011a023c45b8839116a2214456886110462044009838b0bc219748c9855d00b62c3c5158b891a9e1144226812701e60c1c0ff80a5014221f4415863b08561164840853d04aa0b9c5e683f515a1016e11680130782023c456821723261bd445a88850cba157445b883910c220441c585e100b62a1c48e8aa108a211f4226830703fe02844158879085618ec9bc908080b7004c10b91930c66058c3af94f50456004c1e0808f115a085c8c986f30c6622d4442865d0b0221840b1822500364d24306805313c64d0450e805b134902365bc8bdb018e2f7c0099193011e22d4442865d116e20e41c5844d08a20c1c0ff8b0113ee0234233842b078e1812063cbdf01831bd456040898f1a022205bc1b90c4a0b441ea9417068614ac4ba40b588260142044c4190111024e8408faf04aa024a055c763076d00160028f7c81470014270409d800a174a04dc0050cb1025e002904a811700148a94089800a458a042c00516ad020e00291ae810300147bf407b800a453a035c0052895019600291e8808700147104035800a4602018c005225100be00287828007536400140298ea60e5a001c4a100064a9497d40238c124b6c32b4003a3da445c323802f0052128496a80030046213400b9369087a00c2017c02f09a9005e00b8a3c80630f841d58ef0805f02542c6401780d60132001c02f006212842cd862d023e103401185dd21621cdc2dd80350006) (ReplayFast.packedGroup 6 0x4c5f54087829e020e704808319b90216007805d80ba004c006402b805618d4016404d89d60132029c4fb00a5020e27b805280ff131c029407d8c02192a00dc619003501ee30e801a80f3149c00d40778372006a039c625003501c6310801a80d301a40ce406f8032173a02bc56900a5012637a8048805f3e641688d05004b0144006400b852a00942088345097e1e342238ddb00c202040178057096a002c03d81dd039e38bc6df400b868a3b6449a800b00a6111c16d8f8b1b0e0acc1528d151d3601cc34a40518de600e2012c001004a018402882d1052a022403b801a80a301bc208805113b60d143c682fb05f201c406c80db03b201ec0ee80c3226e0f641598cd500c101de00b8031201e008a038c06f082201444ed8a1d09823b74376868d011218c42ca852e80df276c1a2878d0191019e37a800d801a300a030c00d14f901760068c0480b7003423b4057801a1b1a02ac00d1571013e0069404809b003436e404b801a2b5a024c00d123501060068b8c807300345e84031801a2daa016c00d17dd00ae0068bfe804f00345a44023801a2f9200ec00d1531005e0068b1480271b54029400d804601c400987330e621d7c00b802b092a0032009c013002f00ac00b90230f1e16740e24013802e00742da85b7001b008c016800d00e2004c323804d1ec100760158017005a008c0388039002e008c038802b003a12bc000802d013a36942c6802b005a005c0118071002618bc0068099004e02544898a0b24b21c3c6a6401d802e00ac496802b009200740258dc6803b01240208017005618bc00e80310aa6012e28c80170046466c2db801b0b5600b40068071011e22b4410804d0c0d00c6015801703b6446200ec02b002e18bc08f8023233601c400e80af11ee0a5c01882bb05720f24717401d802e008c8cd862f0056047c399873b014616dc2dd802d00e2004c029800d0aa615b42cf8647009a00746918f170f9e071a024c01725aa00ac01180530b3a3e4450c8e2f1f423bfa022c5b70035010612a8017004601c404788ad1022016c1bb81271bf100ae00b802b01c60102015c0170c5e00ac04184190083108c016c29f002d00ae00b8763005610642e784228057005c01180710026014c317800d005600bc211918f005a098c8cd8cd1132641cc3858701081e4ea40268f5f179a16145fd402b8056005c8fb80aa8047008c956802b002e008c20c91f700061d8c0cb804507c200ac00b80231d6200340208fe2808b005c011802b083247dc02e826313a501060158017004610648fb8eb1001a01741c480030c5e0004020801b0df60d8c1198049009a25bc28c94270656125c45682551022042c03740418056005c011841923ee02da011c023002e000c2114023802e000c2b280228057210c00b40238156005e01184bf002d008e011800d14ee016c006844e8047005c25f8023002e016c00684190056023c4568811104601140338127009618c405990cd012618340f38041003606e45fd94dd16bd012e011802b011e22b443088110792005c02d804b009e1734392805506e1013e015804b010e008c03381270792013c0d240558682095437e404f8056011410b804f011e22d4442800d0a7a19745fd404f801a2f32025c0230056014c1e4800d0096122c5e6404b896a3bea022c059002d00ae6ed802b04aa0034a1388ad116e208c41c8045002e10640068b89213e0cac5b34045801a2d12015c05b001a013a012c3d909a1008e0068017097e2f7a00bc01722da09540118025011e22b4430881100b600ac24389c0805744b400b40259582005c3b186f729962eda011c0170ec617140224017801a2f7c011805b001a005c02b40238046005e00b8b6d0845008e006805b004604ac53b4023811e22b44088dcf00b5005e033802300b6003402b800d0046509c4558819004a016c093808700aa005c020819f029a00ac84e943500c2190c590402b804600940069427115a218402d812d0252006c2d78459090e2394600800d004a13ac02d8ad114562d1437b80fb254d005e0118127004a0154015800d167a012c2068017042e08949648633009a46a439d92068097016c00680611711005e0068763284e22d444288ad10422184012812707c6427400d8017009611641c2846d0cae21448604055810e4c5a015c00d17f5008e02d812b0046108c31885991416023c456882110c2004c0068a77011a0f24043805517d6341c7878f0b10ae3ee2011c023001a267a011c6310056014c02d812b024e00347d480b5020629dc60083c900460e0c77680771dc62faa011c631011e22d444288ad1042004c006840d099e0d8400d85af0046481402680af00820b043af807902b6026a03bc383079201040b182c1034a01fc03c89ed12d20d7469992290249019e6a7805b8ec600040068011008e12fc54386f723e62bf202ac5190a4e006c02683848097006c02686091fba0cda022c6810ec601c48f8805a805b16dc2dc873706ca048a006c6f3005a0154025800d052a2dd2016c02d00ce0154025800d16b6102c811804b00aa00340718bbd179202ec1b0874b0ece22b44108077008a006a03bc111001901162db8a12805b019c0258055001a038c2e4807706aa27745de805902f21d2c5e48115179e418445588b50cf24c4402288850f3600b412a82590b66))) (q (q (ReplayFast.packedGroup 6 0x14c01b80330012013c3798050801318bc02280090bad00ce01c80530066086c72a40338072003c00e802100a6194418e8083013200dc093862f008a3a4408d804700ce000413a806100920b0c39a8731011e024c12989d2803b003c01c8053004201040bb801d00ae4bac0198dd880af003c00fc003003d010601c80530136026497540338c5e011c2858068801f011c010806100ba003c02b80910e35003e023806100ba00cc31787330bae014c010800f1e5a02247a44039807202140318077013a008403d8041012a011c030873323f2003c877869300e1027601c808500c601dc023802100c201ec399809523f2003c28590ef013700dc038406980d2175a01cc03900a60266023862f00c21ccc2eb800f1e5900e6031803900ef011c88e40099bb2023c04880930a0e002200fd1a3003e1bcc03b4097802a19e426f40099d2e3cb47408ed700123c8a031c0970c5e17643998062812f18bc0e9803e80831f3c02040959ef60102049c2ad0081024615a8040811f0acc0204081808e0202046ce8d011900160398004811b086c02a408ba856013200fcb35003e45f2044c01f0611021e00f80b0810b007c09d407d803e3f42002d4d3000901ee069800480f31db40024077803e50d2038c01f14b101be00f8b3880db484c002406994360012033d0d90009018e7f9800480c321a4002405f8f0e001202ec7550009016e00f8b7c80ab007c5bc4053803e10f2028c01f14a9013e00f8a56809b007c573404b803e2e22024c0050eda07e2011d0d70009002618286b30046002200cc0050f0a006459b86f50de62a2c0408b2a8037103403b801a801b42ec039840d00ee00345ea40478f0a0012020c801000900fe8f18004806b001400c8bfb006a004c86b8bfc806b00d401cc00500322fec3c286f51fae2b2a01bcf4f000900d6002803700322fec5ed801500022c2c3c28ffb16820d4c37a8acb0d0a00d401c8a7507be2e9c77e403997b62c2c012929e806f007c002801917f62f6c00a80011ff604ec21e8ef31e3e0f7c90f8a75004a36f2019c62f00424e3447340318ce20012017d295000900b67fd8004800f014c003400d801a0c74039807707fe1cec03d402b802a4a7a013c03715e100960e08b0a80471fec026401f9f260012003c12b000d00763178ead265e176200bc6850009002e00c8005800a01bc0054005804a0014011805f0016007400b870100c5007600580030042017c00283830122008c00e802a800b008c00580030c5a007401080b3000a1364a2c802b002d007602f803f00920074012801f0016000c0108fa900b5007e00f804f077e0102011c049077a002a006c00d1525005e3168021008a01e42078079002d007e421800a802f0114019400d81b23ff2005c00d010a002c01c400d801600e437984bf0019002e028801f0016532c0068001002e0d540118015253e1064093812b0c620204059815100c25164529401fa996007600686f5004e007c00e4027805e00c2005d4cb001a1bd4025802f0062009c0168023255a532c20c800b002e41ec03090a70b3218c404080b302a20c2c0349459035635ca005c4190016166431880810166041c18593c51ba201b428c8079090e3f340f34027808e0144005802f008200c4013800107de005a028d4cb0093003437a804a808f532c00686f50096000420c94cb0b32243c85383411e7e098c4b4871701161b849e2402b80560c747a3402181c6011c02492950042017421385b5122e014431681551d22257c7744021a52a011c0108fdb00be210c1f0804f087a3bca028c047252a0142023c049252a011a024d1a3252a000c1c4805480433fec01091410042011c01085b5105a471488d80710092432c33981330af6134c03e80cd13bd01262da8021238a129c000875f1cce05a408b861f0242480a010c0490ef21dc4024862d004101267fa91bb001a017c09b8147004209341c180491c6500861268054803f00bc00f802100bf019c017804a803f3f3c00f401b80be006a01fc001002d003e01f90d7001d01460718054806701c4019403f807e12bc2138e5b231e015201fc427001e00fc14c80510e621b0c4b784750dd1014600784271cb6014404380890972150422f40898dfe1372043c00f007e0a642138cd912de1bfc23c86c8807f0144007803f0e661cdc2da936e807f109c72d862f00a2003c043856f08e633647d5903b01c63f6c7c1803f05761c3c5ca92ff29de22243458cf302ce06bc29a40878526003a028c4a700060154254850b001e109c1a0805105760a644e940518952109c8e6400f801e524c02e800d00060142042c6f70095003e00780890f0a021a007c0891f261e143b68085001e166400c87851e9e023c7eb945681131e143b68019010a0e2c0078f4f1f0602240468a77011f2fac5c48bfb1cda48f45b3408d80262fb45c58a7b17fa39b491e8b68810b3fec042408987b645fa042c019168a02143c28013010f16647eb9374810b3fec5a34083808a01c42ec400f8b4202149588649010a1dd406987cf24261ffc3ac8f7b024e3e4c0008627084e003c2ce8cd12202534c66d90bf010629dc0098a7a8107003c32880870112020c0468adb16862a3c035825b087a50f4740408d802601fc56c8b21151a362c68b8e8303e60baa044cbed00262cea043c08717da) (ReplayFast.packedGroup 4 0xd3c0188be88013000c0238079000e003c0088353005a01545eb800912da206c40e8811106a4a2c7f28ac1255a2f6a004c00300aa003c20d806f00d6006c004400780060044023800b006e003c003807914ee2fac5ef801382561d441a985ad029e3a643eb881b10d6060c0c0896d005217a42f580e9099602fc3d594e3007600f42e89200800f001c005803714ed001e001800b17be003c0088353001604ac0098beb009601b401a929f00ea220400340138ea20d4c2d6814f00fe3a6426d4011801600b45a28003005a0064023802d0022004c9e58bb480230044009c02d233d004600786f5002a004c33c801f1eca004443182550b21007e01680371495004600a802d02563d9443388171f5e2c6c0438a90801f011c0058011001e010ca33400f805a002c008804d006e291c0078b0b01160d1c2c086f5002e2a1a007c047205201ac001800b003e003c25a802d0116014c78e401f809a00dc0168a47005e0074585821b15ba2c1c736858915be01cc206803e803b017c03c80308037000c0bb802504361624006c003001a01cc00d400f8006009a004c0031faa205443287d9101e20640a794db03022d74046840d00ca2f6a003c21b000e4642001c003008e48f2001c02d00c6003c00f8021001e00e4328801d063a020c04a80032346)) (q (ReplayFast.packedGroup 2 0xd1c5db804300dd003601b800d005e29c2006c00700120044007812b06a600aa004c003000e004401b800f001229b400686790ea216b41a98047006e43a43938a4509224f2c535400d808e01e401b8a708013011c03c8011005a00dc00780090256004c3278015083601f400e800c802b011c03c805b06a6) (q (ReplayFast.packedGroup 1 0x240068097000619e41a980370dea29b4560800500b209945ed400d8006001c01b800d14da000c02a86f5008e00b45eb8ac100da005c5ed85810de6) (ReplayFast.packedGroup 0 0x1180010006445404091388007002c60040018002003c0088353000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29976 : (runProg 6 (evenMask 217) (s29976,get4 s29976 0) p29976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h63 h64 h78 h84 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29976 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),Z4598,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1497 u125 125),(R (R Z5856 u63 63) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2295,Z7262,Z2295,Z2295⟩⟩,⟨⟨(R u84 Z183 84),Z3759,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z910,Z5199,Z910,Z910⟩,⟨(R u65 Z1703 65),Z6438,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7535 u44 44) u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4215,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,(R (R Z5381 u63 63) u127 127),Z1129,Z1129⟩,⟨(R Z1839 u44 44),(R Z6843 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4384,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1328,(R (R Z5631 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2030,Z7003,Z2030,Z2030⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z780 u14 14),(R (R Z4672 u63 63) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1556,Z6010,Z1556,Z1556⟩,⟨(R u126 Z2380 126),Z7332,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R Z269 u14 14),Z3830,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z969,(R (R Z5246 u63 63) u127 127),Z969,Z969⟩,⟨Z1749,Z6574,Z1749,Z1749⟩,⟨(R Z2584 u58 58),(R (R Z7619 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4252 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),Z5437,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1899,(R (R Z6880 u44 44) u108 108),Z1899,Z1899⟩,⟨(R u57 Z2945 57),Z7777,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4462,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1375,(R (R Z5679 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u120 Z2073 120),Z7035,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),Z4773,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u127 127),Z6178,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2434,(R (R Z7394 u44 44) u108 108),Z2434,Z2434⟩⟩,⟨⟨(R u7 Z317 7),Z3895,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5276 u63 63) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1765,(R Z6682 u116 116),Z1765,Z1765⟩,⟨Z2656,(R (R Z7663 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z481,Z4291,Z481,Z481⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5493 u63 63) u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1951,(R Z6930 u116 116),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7819 u44 44) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z651,Z4514,Z651,Z651⟩,⟨Z1423,Z5726,Z1423,Z1423⟩,⟨(R u121 Z2125 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z888 u20 20),Z4850,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1654,Z6338,Z1654,Z1654⟩,⟨Z2488,(R (R Z7483 u44 44) u108 108),Z2488,Z2488⟩⟩,⟨⟨(R u7 Z335 7),Z4030,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,Z5341,Z1082,Z1082⟩,⟨Z1813,(R (R Z6775 u44 44) u108 108),Z1813,Z1813⟩,⟨(R u117 Z2757 117),(R (R Z7723 u44 44) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z526,Z4338,Z526,Z526⟩,⟨(R u121 Z1274 121),(R (R Z5558 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1990 7),Z6975,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3069 u127 127),(R (R (R Z7849 u44 44) u108 108) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4551 u63 63) u127 127),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1443,Z5781,Z1443,Z1443⟩,⟨Z2189,(R (R Z7211 u44 44) u108 108),Z2189,Z2189⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R (R Z4619 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1533 126),Z5962,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7274 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z189,Z3764,Z189,Z189⟩,⟨Z932,Z5211,Z932,Z932⟩,⟨Z1714,Z6498,Z1714,Z1714⟩,⟨(R u121 Z2547 121),(R (R (R Z7562 u44 44) u108 108) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z387,Z4223,Z387,Z387⟩,⟨(R u7 Z1141 7),(R (R Z5396 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1851,Z6848,Z1851,Z1851⟩,⟨(R u117 Z2864 117),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z573,Z4399,Z573,Z573⟩,⟨Z1340,(R (R Z5642 u63 63) u127 127),Z1340,Z1340⟩,⟨(R Z2053 u56 56),Z7016,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3609,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u78 Z788 78),Z4688,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1574,Z6026,Z1574,Z1574⟩,⟨(R u126 Z2388 126),(R (R Z7349 u44 44) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u78 Z288 78),Z3854,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1001 84),Z5253,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1753,Z6602,Z1753,Z1753⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z7629 u44 44) u108 108),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z450,Z4260,Z450,Z450⟩,⟨Z1184,(R (R Z5453 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u117 Z1909 117),Z6910,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2949 121),(R (R Z7787 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4468 u63 63) u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1384,Z5696,Z1384,Z1384⟩,⟨Z2078,(R (R Z7049 u44 44) u108 108),Z2078,Z2078⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z4802,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1614,(R (R Z6218 u44 44) u108 108),Z1614,Z1614⟩,⟨(R Z2450 u127 127),(R (R Z7430 u44 44) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3984,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1049 u53 53),Z5292,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1779,(R Z6702 u116 116),Z1779,Z1779⟩,⟨(R Z2660 u116 116),(R (R Z7682 u44 44) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4310 u63 63) u127 127),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1225 84),(R (R Z5508 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1961,Z6950,Z1961,Z1961⟩,⟨(R u57 Z3020 57),(R (R (R Z7828 u44 44) u108 108) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4520,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1428 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2136,(R (R (R Z7168 u44 44) u108 108) u116 116),Z2136,Z2136⟩,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3716,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z4857,Z895,Z895⟩,⟨Z1658,Z6366,Z1658,Z1658⟩,⟨Z2500,Z7501,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4048 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u54 Z1092 54),Z5352,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1817,Z6786,Z1817,Z1817⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7734 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z535,Z4350,Z535,Z535⟩,⟨(R u121 Z1280 121),(R (R Z5580 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1996 7),(R Z6980 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u78 Z704 78),Z4558,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5801 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2212 u44 44),Z7227,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R (R Z4645 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1541 126),Z5978,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2334,(R (R Z7283 u44 44) u108 108),Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5221 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1729,(R Z6534 u28 28),Z1729,Z1729⟩,⟨Z2560,(R Z7588 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z398 1),Z4231,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z5410,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1867 u116 116),Z6853,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2924 120),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z578,(R (R Z4417 u63 63) u127 127),Z578,Z578⟩,⟨Z1361,Z5657,Z1361,Z1361⟩,⟨(R u120 Z2059 120),Z7021,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u78 Z798 78),(R (R Z4692 u63 63) u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1582,Z6070,Z1582,Z1582⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7364,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨Z292,Z3861,Z292,Z292⟩,⟨(R u84 Z1008 84),Z5259,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1757,(R Z6622 u116 116),Z1757,Z1757⟩,⟨Z2620,Z7636,Z2620,Z2620⟩⟩,⟨⟨(R u78 Z467 78),Z4274,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1206 u56 56),Z5457,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1924,Z6920,Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z7797,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4482,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1388,Z5711,Z1388,Z1388⟩,⟨(R u57 Z2095 57),(R (R Z7078 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R (R Z4825 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6246,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z326 71),Z3996,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u117 Z1058 117),(R (R Z5302 u63 63) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1791,Z6737,Z1791,Z1791⟩,⟨(R Z2664 u116 116),(R Z7694 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z514,Z4316,Z514,Z514⟩,⟨Z1235,(R (R Z5531 u63 63) u127 127),Z1235,Z1235⟩,⟨(R Z1974 u118 118),Z6964,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3033 57),(R Z7832 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4531,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1432,(R (R Z5752 u63 63) u127 127),Z1432,Z1432⟩,⟨(R (R Z2161 u46 46) u58 58),Z7181,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3427⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨(R u84 Z902 84),(R (R Z4875 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1678 1),Z6390,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2504,(R (R Z7508 u44 44) u108 108),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z343 7),Z4196,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,Z5357,Z1105,Z1105⟩,⟨Z1822,(R (R Z6802 u44 44) u108 108),Z1822,Z1822⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7738 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z543,(R (R Z4367 u63 63) u127 127),Z543,Z543⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5602,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2012 71),(R (R Z6988 u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u7 Z713 7),Z4570,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1476,(R (R Z5822 u63 63) u127 127),Z1476,Z1476⟩,⟨Z2233,(R Z7248 u28 28),Z2233,Z2233⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,Z4652,Z776,Z776⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5994,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2344 u125 125),(R (R Z7303 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3799,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z947 84),Z5233,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1741,(R (R (R Z6554 u28 28) u44 44) u108 108),Z1741,Z1741⟩,⟨(R u54 Z2572 54),Z7602,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u65 Z422 65),Z4246,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5425,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1871,(R (R Z6870 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7769,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z586,Z4422,Z586,Z586⟩,⟨Z1370,Z5664,Z1370,Z1370⟩,⟨(R u120 Z2068 120),(R (R Z7027 u44 44) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R (R Z4730 u63 63) u127 127),Z811,Z811⟩,⟨Z1591,(R Z6094 u116 116),Z1591,Z1591⟩,⟨(R Z2426 u63 63),(R (R Z7384 u44 44) u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5266,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1761,(R Z6646 u116 116),Z1761,Z1761⟩,⟨Z2635,Z7642,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z477 78),Z4279,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u120 Z1212 120),(R (R Z5472 u63 63) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1931,Z6925,Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R (R Z7812 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4494,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1392,Z5718,Z1392,Z1392⟩,⟨(R u121 Z2117 121),(R (R Z7124 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3692,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z873,(R (R Z4837 u63 63) u127 127),Z873,Z873⟩,⟨Z1644,Z6294,Z1644,Z1644⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7464 u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4011,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1070,Z5321,Z1070,Z1070⟩,⟨Z1797,Z6753,Z1797,Z1797⟩,⟨Z2680,(R (R Z7708 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨Z519,Z4328,Z519,Z519⟩,⟨(R u121 Z1265 121),Z5537,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1981 7),(R Z6969 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),(R (R Z7839 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4546,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u84 Z1437 84),(R (R Z5767 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2185 u108 108),(R Z7192 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3437⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3754,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z906 84),Z4896,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1695 65),Z6422,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R (R Z7518 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4210,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u118 118),Z5363,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1830,(R (R Z6825 u44 44) u108 108),Z1830,Z1830⟩,⟨Z2825,(R Z7743 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z547,Z4379,Z547,Z547⟩,⟨Z1317,(R (R Z5616 u63 63) u127 127),Z1317,Z1317⟩,⟨(R u71 Z2019 71),(R Z6995 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z720 7),(R (R Z4586 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,Z5841,Z1487,Z1487⟩,⟨(R Z2238 u108 108),(R Z7254 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),Z4602,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1498 u125 125),(R (R Z5862 u63 63) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2310,Z7265,Z2310,Z2310⟩⟩,⟨⟨(R u84 Z184 84),Z3760,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z915,Z5202,Z915,Z915⟩,⟨(R u65 Z1704 65),(R Z6442 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R (R Z7548 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4216,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),Z5384,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1842 u44 44),(R (R (R Z6844 u28 28) u44 44) u108 108),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7751 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4386,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1336,Z5632,Z1336,Z1336⟩,⟨Z2032,(R (R Z7005 u44 44) u108 108),Z2032,Z2032⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z782 u14 14),Z4674,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1558,(R (R Z6014 u44 44) u108 108),Z1558,Z1558⟩,⟨(R u126 Z2382 126),Z7334,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z270,Z3833,Z270,Z270⟩,⟨(R u84 Z997 84),Z5247,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1750,(R (R Z6586 u44 44) u108 108),Z1750,Z1750⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7623 u44 44) u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z431 65),Z4254,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),Z5438,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u117 Z1900 117),(R Z6881 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2946 57),(R (R Z7778 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z597 u108 108),Z4464,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1377,Z5680,Z1377,Z1377⟩,⟨Z2074,(R Z7036 u116 116),Z2074,Z2074⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z4778,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1604 u127 127),Z6182,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2438,(R (R Z7407 u44 44) u108 108),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z318 71),Z3919,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1023,(R (R Z5284 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1770,(R (R Z6690 u44 44) u108 108),Z1770,Z1770⟩,⟨Z2657,(R (R Z7669 u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨Z482,Z4294,Z482,Z482⟩,⟨Z1222,Z5494,Z1222,Z1222⟩,⟨Z1954,Z6931,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7821 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4515,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1424,(R (R Z5731 u63 63) u127 127),Z1424,Z1424⟩,⟨(R u121 Z2126 121),(R (R Z7159 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),Z4852,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1655,(R Z6342 u116 116),Z1655,Z1655⟩,⟨Z2489,(R (R (R Z7484 u44 44) u108 108) u116 116),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z336 7),Z4042,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u54 Z1086 54),Z5346,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1814,Z6782,Z1814,Z1814⟩,⟨(R u117 Z2758 117),(R (R Z7727 u44 44) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z529,Z4346,Z529,Z529⟩,⟨(R u121 Z1276 121),(R (R Z5565 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1992 7),Z6976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4552 u63 63) u127 127),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1447,(R (R Z5782 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2202,(R Z7217 u28 28),Z2202,Z2202⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R (R Z4620 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1535 126),Z5966,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7275,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z194,Z3776,Z194,Z194⟩,⟨Z935,Z5212,Z935,Z935⟩,⟨Z1723,(R (R Z6518 u44 44) u108 108),Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R (R Z7563 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4224,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R (R Z5402 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1857,Z6849,Z1857,Z1857⟩,⟨(R u120 Z2912 120),(R (R Z7757 u28 28) u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z574,Z4400,Z574,Z574⟩,⟨Z1341,(R (R Z5646 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2055 u56 56),(R (R Z7018 u44 44) u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3610,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u78 Z795 78),(R (R Z4689 u63 63) u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1579 u63 63),Z6038,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7356 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨Z289,Z3858,Z289,Z289⟩,⟨(R u84 Z1002 84),Z5256,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1754,Z6610,Z1754,Z1754⟩,⟨Z2613,(R Z7630 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z456,Z4266,Z456,Z456⟩,⟨Z1196,Z5454,Z1196,Z1196⟩,⟨(R u117 Z1911 117),(R (R Z6913 u44 44) u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2951 121),(R (R Z7791 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4470,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1385,(R (R Z5697 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2083,(R Z7051 u116 116),Z2083,Z2083⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R (R Z4812 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6222,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R (R Z7440 u44 44) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3986,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 Z1053 117),(R (R Z5297 u63 63) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1782,(R Z6710 u116 116),Z1782,Z1782⟩,⟨(R Z2661 u116 116),(R (R (R Z7683 u44 44) u108 108) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z490,(R (R Z4311 u63 63) u127 127),Z490,Z490⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5509,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1963,(R (R Z6955 u44 44) u108 108),Z1963,Z1963⟩,⟨(R u57 Z3021 57),(R (R Z7829 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4523,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u84 Z1429 84),Z5741,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2145,(R (R Z7169 u44 44) u108 108),Z2145,Z2145⟩,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3718,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,(R (R Z4858 u63 63) u127 127),Z897,Z897⟩,⟨(R u1 Z1663 1),Z6374,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u108 108),Z7503,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z340 7),Z4191,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u54 Z1095 54),Z5353,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1818,(R (R Z6789 u44 44) u108 108),Z1818,Z1818⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7735 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z538,Z4362,Z538,Z538⟩,⟨Z1282,(R (R Z5586 u63 63) u127 127),Z1282,Z1282⟩,⟨(R u7 Z1997 7),Z6981,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z705,Z4559,Z705,Z705⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5806 u63 63) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2213 u44 44),(R (R Z7234 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R (R Z4646 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5982,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2336,(R (R Z7287 u44 44) u108 108),Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3793,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,Z5223,Z943,Z943⟩,⟨Z1735,(R Z6538 u28 28),Z1735,Z1735⟩,⟨Z2564,(R (R (R Z7593 u28 28) u44 44) u108 108),Z2564,Z2564⟩⟩,⟨⟨(R u65 Z415 65),Z4232,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R (R Z5411 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6854 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z580,(R (R Z4418 u63 63) u127 127),Z580,Z580⟩,⟨(R Z1363 u28 28),Z5658,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2061,(R (R Z7023 u44 44) u108 108),Z2061,Z2061⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u78 Z799 78),Z4702,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1584,Z6074,Z1584,Z1584⟩,⟨Z2401,Z7367,Z2401,Z2401⟩⟩,⟨⟨(R u78 Z293 78),Z3862,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1010 84),Z5260,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1758,Z6634,Z1758,Z1758⟩,⟨Z2623,Z7637,Z2623,Z2623⟩⟩,⟨⟨Z470,Z4275,Z470,Z470⟩,⟨(R (R Z1207 u20 20) u56 56),Z5459,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1925,Z6921,Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R (R Z7799 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4486,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1389,Z5712,Z1389,Z1389⟩,⟨(R u57 Z2097 57),(R Z7080 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,Z4826,Z859,Z859⟩,⟨Z1633,Z6270,Z1633,Z1633⟩,⟨Z2463,(R Z7450 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z327 71),Z4002,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u117 Z1062 117),Z5305,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1793,(R Z6738 u28 28),Z1793,Z1793⟩,⟨Z2668,(R (R Z7695 u28 28) u116 116),Z2668,Z2668⟩⟩,⟨⟨Z515,Z4322,Z515,Z515⟩,⟨(R u57 Z1239 57),Z5532,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z1975 u118 118),Z6965,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3034 57),(R (R Z7833 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4532,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u84 Z1434 84),Z5755,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7184 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3428⟩⟩,⟨⟨⟨Z156,Z3735,Z156,Z156⟩,⟨(R u84 Z903 84),(R (R Z4882 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1689 65),(R Z6394 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2505 u108 108),(R Z7510 u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z344 7),Z4199,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1107,Z5358,Z1107,Z1107⟩,⟨Z1824,(R Z6808 u28 28),Z1824,Z1824⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7739 u28 28) u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z544,(R (R Z4368 u63 63) u127 127),Z544,Z544⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5603,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2013 71),(R Z6990 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u7 Z714 7),Z4582,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1481,(R (R Z5827 u63 63) u127 127),Z1481,Z1481⟩,⟨Z2235,(R Z7249 u28 28),Z2235,Z2235⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z777,Z4666,Z777,Z777⟩,⟨Z1553,Z5998,Z1553,Z1553⟩,⟨(R Z2345 u125 125),Z7308,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3800,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5234 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1743,(R Z6558 u28 28),Z1743,Z1743⟩,⟨(R u54 Z2573 54),(R (R Z7608 u44 44) u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R (R Z5430 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1893,(R (R Z6874 u44 44) u108 108),Z1893,Z1893⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z7771,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z589,Z4430,Z589,Z589⟩,⟨Z1372,Z5670,Z1372,Z1372⟩,⟨Z2069,(R (R Z7031 u44 44) u108 108),Z2069,Z2069⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R (R Z4731 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1600,Z6102,Z1600,Z1600⟩,⟨(R Z2427 u63 63),(R (R Z7388 u44 44) u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z309 7),Z3868,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5267 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1762,Z6650,Z1762,Z1762⟩,⟨Z2637,(R Z7643 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u78 Z478 78),Z4283,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5475,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u54 Z1934 54),Z6926,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2963 121),(R (R (R Z7813 u44 44) u108 108) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z637,Z4496,Z637,Z637⟩,⟨Z1393,Z5720,Z1393,Z1393⟩,⟨(R u121 Z2119 121),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3694,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,Z4838,Z882,Z882⟩,⟨Z1649,Z6298,Z1649,Z1649⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7470 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4014,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1076,Z5322,Z1076,Z1076⟩,⟨Z1799,(R Z6754 u28 28),Z1799,Z1799⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z7714 u44 44) u108 108),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z522,Z4330,Z522,Z522⟩,⟨(R u121 Z1268 121),(R (R Z5541 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1984 7),Z6971,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3058 121),(R (R (R Z7844 u44 44) u108 108) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4548,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u84 Z1438 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2186 u108 108),(R (R Z7198 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3439⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3756,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z907,(R (R Z4897 u63 63) u127 127),Z907,Z907⟩,⟨(R u65 Z1698 65),Z6426,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),(R Z7520 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4211,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1126 u118 118),Z5367,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1831,(R (R Z6835 u44 44) u108 108),Z1831,Z1831⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R (R Z7744 u28 28) u44 44) u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z548,Z4380,Z548,Z548⟩,⟨Z1322,Z5619,Z1322,Z1322⟩,⟨(R u71 Z2021 71),(R Z6996 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z4587 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1490,(R (R Z5842 u63 63) u127 127),Z1490,Z1490⟩,⟨(R Z2239 u108 108),(R (R Z7255 u28 28) u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),Z4614,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),(R (R Z5868 u63 63) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2313,(R (R Z7268 u44 44) u108 108),Z2313,Z2313⟩⟩,⟨⟨(R u84 Z186 84),Z3762,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z917,Z5203,Z917,Z917⟩,⟨Z1706,Z6446,Z1706,Z1706⟩,⟨(R u121 Z2542 121),(R (R Z7553 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4218,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),Z5388,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1845,(R Z6845 u28 28),Z1845,Z1845⟩,⟨(R u120 Z2857 120),(R (R Z7752 u28 28) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4387,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1337,(R (R Z5637 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2041,Z7009,Z2041,Z2041⟩,(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z785 78),Z4676,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1559,Z6018,Z1559,Z1559⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7337,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨Z286,Z3835,Z286,Z286⟩,⟨(R u84 Z998 84),Z5248,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1751,Z6590,Z1751,Z1751⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7627 u44 44) u108 108),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z436,Z4255,Z436,Z436⟩,⟨(R u71 Z1175 71),Z5441,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u117 Z1903 117),(R (R Z6897 u44 44) u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2947 57),(R Z7780 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4466 u63 63) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1379,(R (R Z5686 u63 63) u127 127),Z1379,Z1379⟩,⟨(R u120 Z2075 120),Z7042,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R (R Z4783 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1605 u127 127),Z6206,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2440,(R Z7413 u28 28),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z319 71),Z3939,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,Z5286,Z1044,Z1044⟩,⟨Z1771,(R (R (R Z6694 u44 44) u108 108) u116 116),Z1771,Z1771⟩,⟨Z2658,(R (R Z7674 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u78 Z483 78),Z4306,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u120 Z1223 120),(R (R Z5498 u63 63) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1955,(R (R Z6942 u44 44) u108 108),Z1955,Z1955⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7823 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4518,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u84 Z1425 84),Z5732,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2128 121),(R (R Z7163 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z892 84),Z4853,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1656,Z6346,Z1656,Z1656⟩,⟨Z2490,(R (R Z7485 u44 44) u108 108),Z2490,Z2490⟩⟩,⟨⟨(R u7 Z337 7),Z4044,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,Z5350,Z1088,Z1088⟩,⟨Z1815,(R Z6783 u28 28),Z1815,Z1815⟩,⟨(R u117 Z2761 117),(R (R (R Z7728 u44 44) u108 108) u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z531,Z4347,Z531,Z531⟩,⟨(R u121 Z1277 121),(R (R Z5571 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1993 7),(R (R Z6978 u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7852 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4554,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1461,(R (R Z5788 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2207,(R (R Z7223 u44 44) u108 108),Z2207,Z2207⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),Z4627,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5970,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2323,(R Z7276 u116 116),Z2323,Z2323⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u20 20),Z5216,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1724,Z6522,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7567,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4228,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z5403,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6851,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 Z2913 120),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z575,Z4414,Z575,Z575⟩,⟨Z1355,(R (R Z5652 u63 63) u127 127),Z1355,Z1355⟩,⟨(R Z2056 u56 56),Z7019,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u78 Z796 78),(R (R Z4690 u63 63) u127 127),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1580,Z6058,Z1580,Z1580⟩,⟨(R u126 Z2391 126),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u78 Z290 78),Z3859,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1004 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1755,(R (R Z6614 u44 44) u108 108),Z1755,Z1755⟩,⟨Z2616,Z7631,Z2616,Z2616⟩⟩,⟨⟨Z460,Z4270,Z460,Z460⟩,⟨(R Z1203 u20 20),Z5455,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u117 Z1914 117),Z6918,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2952 121),(R (R (R Z7792 u44 44) u108 108) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z625,Z4474,Z625,Z625⟩,⟨Z1386,(R (R Z5701 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u57 Z2086 57),Z7071,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z4815,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6226 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u127 127),(R Z7444 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3990,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1054,Z5298,Z1054,Z1054⟩,⟨Z1787,Z6719,Z1787,Z1787⟩,⟨(R Z2662 u116 116),(R (R Z7684 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z493,(R (R Z4312 u63 63) u127 127),Z493,Z493⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5521,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1965,(R Z6957 u116 116),Z1965,Z1965⟩,⟨(R u57 Z3022 57),(R Z7830 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4527,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1430,(R (R Z5742 u63 63) u127 127),Z1430,Z1430⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7176,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3719,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,(R (R Z4867 u63 63) u127 127),Z899,Z899⟩,⟨(R u1 Z1666 1),Z6378,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2502 u108 108),Z7505,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 Z341 7),Z4192,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,Z5355,Z1103,Z1103⟩,⟨Z1819,(R Z6791 u116 116),Z1819,Z1819⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7736 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z540,Z4364,Z540,Z540⟩,⟨Z1288,(R (R Z5597 u63 63) u127 127),Z1288,Z1288⟩,⟨(R u71 Z2007 71),Z6983,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u7 Z707 7),Z4566,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5810 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2230,Z7235,Z2230,Z2230⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z754,(R (R Z4647 u63 63) u127 127),Z754,Z754⟩,⟨(R u126 Z1544 126),Z5986,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2339,(R (R (R Z7288 u44 44) u108 108) u116 116),Z2339,Z2339⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3794,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z944 84),Z5224,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1739,(R Z6542 u28 28),Z1739,Z1739⟩,⟨(R u54 Z2566 54),(R Z7594 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u65 Z418 65),Z4234,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R (R Z5417 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z6859 u44 44) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z583,(R (R Z4419 u63 63) u127 127),Z583,Z583⟩,⟨(R Z1364 u28 28),Z5661,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u120 Z2062 120),(R Z7025 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3319⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R u78 Z800 78),(R (R Z4706 u63 63) u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1585,Z6082,Z1585,Z1585⟩,⟨Z2402,(R (R Z7373 u44 44) u108 108),Z2402,Z2402⟩⟩,⟨⟨Z296,Z3863,Z296,Z296⟩,⟨(R u84 Z1013 84),Z5261,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1759,(R (R Z6638 u44 44) u108 108),Z1759,Z1759⟩,⟨Z2632,(R (R Z7639 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u78 Z472 78),Z4276,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5463 u63 63) u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z1928,(R Z6922 u28 28),Z1928,Z1928⟩,⟨(R u121 Z2957 121),Z7802,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4490,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1390,Z5715,Z1390,Z1390⟩,⟨(R u121 Z2112 121),Z7112,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z4827,Z864,Z864⟩,⟨Z1638,(R (R Z6278 u44 44) u108 108),Z1638,Z1638⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7457 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4006,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u117 Z1064 117),(R (R Z5306 u63 63) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1794,(R (R Z6744 u44 44) u108 108),Z1794,Z1794⟩,⟨Z2669,Z7698,Z2669,Z2669⟩⟩,⟨⟨Z517,Z4326,Z517,Z517⟩,⟨(R u57 Z1242 57),Z5533,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1976 u118 118),(R (R Z6967 u44 44) u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3046 121),(R (R Z7837 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4534,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u84 Z1435 84),Z5759,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2180,Z7185,Z2180,Z2180⟩,Z3430⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3737,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),(R (R Z4888 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1692 65),Z6398,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u108 108),Z7511,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 Z361 71),Z4200,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,Z5361,Z1108,Z1108⟩,⟨Z1825,(R (R Z6814 u44 44) u108 108),Z1825,Z1825⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7741 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z545,Z4374,Z545,Z545⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5607 u63 63) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u71 Z2016 71),(R Z6992 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u7 Z716 7),Z4584,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,(R (R Z5831 u63 63) u127 127),Z1484,Z1484⟩,⟨(R Z2236 u108 108),(R Z7250 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z778,(R (R Z4670 u63 63) u127 127),Z778,Z778⟩,⟨Z1554,Z6002,Z1554,Z1554⟩,⟨(R Z2346 u125 125),Z7309,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R u84 Z952 84),Z5236,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1744,(R (R Z6562 u28 28) u116 116),Z1744,Z1744⟩,⟨Z2576,(R (R Z7614 u44 44) u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4249 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z5431,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1894 u53 53),(R (R Z6878 u44 44) u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2940 57),(R (R Z7772 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z593,Z4431,Z593,Z593⟩,⟨Z1373,(R (R Z5671 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u120 Z2070 120),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R (R Z4732 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1601 u127 127),(R (R Z6154 u44 44) u108 108),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2431,(R (R Z7392 u44 44) u108 108),Z2431,Z2431⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5271,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1763,(R (R Z6658 u44 44) u108 108),Z1763,Z1763⟩,⟨Z2651,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u78 Z479 78),Z4284,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u120 Z1217 120),(R (R Z5480 u63 63) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u54 Z1936 54),(R (R Z6928 u44 44) u108 108),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7814 u44 44) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z641,Z4506,Z641,Z641⟩,⟨Z1421,(R (R Z5724 u63 63) u127 127),Z1421,Z1421⟩,⟨(R u121 Z2121 121),(R Z7143 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3382⟩⟩,⟨⟨⟨Z87,Z3696,Z87,Z87⟩,⟨Z884,Z4847,Z884,Z884⟩,⟨Z1651,Z6314,Z1651,Z1651⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7475 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4026,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1077,(R (R Z5326 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1805,(R (R Z6760 u44 44) u108 108),Z1805,Z1805⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7716 u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z523,Z4331,Z523,Z523⟩,⟨(R u121 Z1270 121),(R (R Z5550 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1986 7),(R Z6972 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),(R (R Z7845 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4549 u63 63) u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1439,Z5777,Z1439,Z1439⟩,⟨Z2187,(R Z7200 u116 116),Z2187,Z2187⟩,Z3441⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3757,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z908,(R (R Z4903 u63 63) u127 127),Z908,Z908⟩,⟨(R u65 Z1700 65),Z6430,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2522 57),(R Z7522 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4212,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1127 u118 118),(R (R Z5372 u63 63) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1834,(R Z6840 u28 28),Z1834,Z1834⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z7746 u28 28) u116 116),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z551,Z4382,Z551,Z551⟩,⟨Z1325,(R (R Z5624 u63 63) u127 127),Z1325,Z1325⟩,⟨(R u71 Z2022 71),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z723 7),Z4590,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1495 u125 125),(R (R Z5846 u63 63) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2240 u108 108),Z7258,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R (R Z4618 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1530 126),Z5954,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7270 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u84 Z187 84),Z3763,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z928,(R (R Z5207 u63 63) u127 127),Z928,Z928⟩,⟨Z1712,(R (R Z6478 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7557 u44 44) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z386,Z4220,Z386,Z386⟩,⟨(R u7 Z1137 7),(R (R Z5389 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1848,(R (R Z6846 u28 28) u116 116),Z1848,Z1848⟩,⟨(R u117 Z2863 117),(R Z7754 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4391,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1339,Z5641,Z1339,Z1339⟩,⟨Z2045,(R (R Z7012 u44 44) u108 108),Z2045,Z2045⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u78 Z787 78),Z4686,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1564,(R Z6022 u116 116),Z1564,Z1564⟩,⟨(R u126 Z2386 126),(R (R Z7339 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u78 Z287 78),Z3840,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z999 84),Z5252,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1752,(R Z6594 u116 116),Z1752,Z1752⟩,⟨(R Z2611 u118 118),(R (R (R Z7628 u44 44) u108 108) u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z440,Z4259,Z440,Z440⟩,⟨Z1182,Z5449,Z1182,Z1182⟩,⟨(R u117 Z1905 117),Z6905,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7783 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z599,(R (R Z4467 u63 63) u127 127),Z599,Z599⟩,⟨Z1381,(R (R Z5692 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u120 Z2076 120),(R Z7043 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R (R Z4798 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1606,Z6214,Z1606,Z1606⟩,⟨(R Z2448 u127 127),(R (R Z7419 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3983,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1046 u53 53),(R (R Z5291 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1773,(R (R Z6698 u44 44) u108 108),Z1773,Z1773⟩,⟨Z2659,(R (R Z7678 u44 44) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z484 78),Z4308,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u120 Z1224 120),(R (R Z5502 u63 63) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1957,Z6947,Z1957,Z1957⟩,⟨Z3018,(R (R Z7827 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z681 78),Z4519,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1427,Z5733,Z1427,Z1427⟩,⟨Z2131,(R (R Z7167 u44 44) u108 108),Z2131,Z2131⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z894 84),Z4854,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1657,Z6350,Z1657,Z1657⟩,⟨Z2495,Z7489,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4046 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u54 Z1089 54),(R (R Z5351 u63 63) u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1816,Z6785,Z1816,Z1816⟩,⟨(R u117 Z2764 117),(R (R Z7729 u44 44) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z532,Z4348,Z532,Z532⟩,⟨(R u121 Z1279 121),(R (R Z5576 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1995 7),Z6979,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z703 78),Z4555,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5795 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2210 u44 44),(R Z7225 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),Z4644,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1539 126),Z5974,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2332,(R (R Z7279 u44 44) u108 108),Z2332,Z2332⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),Z5217,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1726,(R Z6526 u116 116),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7584 u44 44) u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4230,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1148 7),(R (R Z5407 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1866 u108 108),(R (R Z6852 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2914 120),(R (R Z7761 u28 28) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z577,Z4416,Z577,Z577⟩,⟨Z1358,Z5653,Z1358,Z1358⟩,⟨Z2057,(R Z7020 u116 116),Z2057,Z2057⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u78 Z797 78),(R (R Z4691 u63 63) u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1581,(R Z6062 u28 28),Z1581,Z1581⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7359 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u78 Z291 78),Z3860,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1007 84),Z5258,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1756,Z6618,Z1756,Z1756⟩,⟨Z2619,Z7634,Z2619,Z2619⟩⟩,⟨⟨(R Z462 u14 14),Z4271,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5456,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1919,Z6919,Z1919,Z1919⟩,⟨(R u121 Z2953 121),(R (R Z7793 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4478,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1387,(R (R Z5707 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u57 Z2089 57),(R Z7072 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z4820,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6230,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2453 u127 127),(R Z7446 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3994,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u117 Z1056 117),Z5301,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1788,(R (R Z6727 u44 44) u108 108),Z1788,Z1788⟩,⟨(R Z2663 u116 116),(R (R (R Z7693 u28 28) u44 44) u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z503,Z4315,Z503,Z503⟩,⟨(R u120 Z1228 120),Z5530,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z1971 u118 118),Z6959,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3032 57),Z7831,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4530,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u84 Z1431 84),(R (R Z5746 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7179,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3722,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),Z4874,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1672 1),(R (R Z6386 u44 44) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2503 u108 108),Z7506,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z342 7),Z4195,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1104,Z5356,Z1104,Z1104⟩,⟨Z1821,Z6794,Z1821,Z1821⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R Z7737 u28 28) u44 44) u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z541,(R (R Z4366 u63 63) u127 127),Z541,Z541⟩,⟨Z1296,Z5599,Z1296,Z1296⟩,⟨(R u71 Z2010 71),Z6985,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u7 Z710 7),Z4567,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1475,(R (R Z5816 u63 63) u127 127),Z1475,Z1475⟩,⟨Z2232,(R (R Z7244 u44 44) u108 108),Z2232,Z2232⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,(R (R Z4648 u63 63) u127 127),Z758,Z758⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5990 u28 28),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2342 u125 125),(R (R Z7289 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3795,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z945 84),Z5229,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1740,(R Z6550 u28 28),Z1740,Z1740⟩,⟨Z2570,(R (R Z7601 u44 44) u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u65 Z421 65),Z4236,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z5420,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z6865 u44 44) u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7766 u28 28) u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z584,(R (R Z4420 u63 63) u127 127),Z584,Z584⟩,⟨(R Z1365 u28 28),(R (R Z5662 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2067,Z7026,Z2067,Z2067⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,(R (R Z4707 u63 63) u127 127),Z809,Z809⟩,⟨Z1590,(R (R Z6086 u44 44) u108 108),Z1590,Z1590⟩,⟨Z2403,(R (R Z7379 u44 44) u108 108),Z2403,Z2403⟩⟩,⟨⟨(R u7 Z302 7),Z3864,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1017 84),Z5263,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1760,Z6642,Z1760,Z1760⟩,⟨Z2634,(R Z7641 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u78 Z473 78),Z4278,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1209 84),Z5467,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u54 Z1930 54),Z6923,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2961 121),(R (R Z7808 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4492,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1391,(R (R Z5716 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u121 Z2115 121),(R (R Z7114 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z869,Z4832,Z869,Z869⟩,⟨Z1639,Z6282,Z1639,Z1639⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7461,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4010,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u117 Z1067 117),(R (R Z5312 u63 63) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1796,(R Z6746 u116 116),Z1796,Z1796⟩,⟨Z2674,(R (R Z7701 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨Z518,Z4327,Z518,Z518⟩,⟨(R u57 Z1248 57),Z5536,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1977,Z6968,Z1977,Z1977⟩,⟨(R u121 Z3047 121),(R (R (R Z7838 u44 44) u108 108) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4536,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1436,(R (R Z5760 u63 63) u127 127),Z1436,Z1436⟩,⟨(R Z2183 u108 108),Z7191,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3433⟩⟩,⟨⟨⟨Z163,Z3741,Z163,Z163⟩,⟨(R u84 Z905 84),(R (R Z4893 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1694 65),Z6414,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z7513,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z362 71),Z4206,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R (R Z5362 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1828,Z6818,Z1828,Z1828⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7742 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z546,Z4375,Z546,Z546⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5611,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2018 71),(R Z6993 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z719 7),(R (R Z4585 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R (R Z5837 u63 63) u127 127),Z1485,Z1485⟩,⟨(R Z2237 u108 108),(R (R (R Z7253 u28 28) u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z779 u14 14),(R (R Z4671 u63 63) u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1555,Z6006,Z1555,Z1555⟩,⟨(R u126 Z2377 126),Z7320,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R Z268 u14 14),Z3824,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z958,Z5241,Z958,Z958⟩,⟨Z1746,Z6570,Z1746,Z1746⟩,⟨(R u54 Z2579 54),Z7615,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4251 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),Z5432,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1897 u53 53),(R (R (R Z6879 u44 44) u108 108) u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2941 57),(R Z7774 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z594 u108 108),Z4434,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1374,Z5678,Z1374,Z1374⟩,⟨(R u120 Z2072 120),(R (R Z7033 u44 44) u108 108),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4772,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1602 u127 127),Z6174,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2432,(R (R (R Z7393 u44 44) u108 108) u116 116),Z2432,Z2432⟩⟩,⟨⟨(R u7 Z316 7),Z3881,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5275,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1764,(R (R Z6674 u44 44) u108 108),Z1764,Z1764⟩,⟨Z2655,(R (R Z7656 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z480,Z4290,Z480,Z480⟩,⟨(R u84 Z1219 84),(R (R Z5487 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1937,Z6929,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7815 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,(R (R Z4510 u63 63) u127 127),Z644,Z644⟩,⟨(R u84 Z1422 84),Z5725,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2123 121),(R (R Z7148 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3384⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,⟨(R Z887 u20 20),(R (R Z4848 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1653,(R (R Z6334 u44 44) u108 108),Z1653,Z1653⟩,⟨Z2482,(R (R Z7479 u44 44) u108 108),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z333 71),Z4027,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1079,(R (R Z5339 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1808,(R Z6762 u116 116),Z1808,Z1808⟩,⟨(R (R Z2692 u20 20) u56 56),(R (R Z7719 u44 44) u108 108),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z525,Z4334,Z525,Z525⟩,⟨(R u121 Z1271 121),Z5553,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1987 7),Z6973,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3060 121),(R Z7846 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4550 u63 63) u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u84 Z1440 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2188 u108 108),Z7203,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3443⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3758,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z909,Z5196,Z909,Z909⟩,⟨(R u65 Z1701 65),(R (R Z6434 u44 44) u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4214,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1128 u118 118),Z5376,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1837,(R Z6841 u28 28),Z1837,Z1837⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7749 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z557,Z4383,Z557,Z557⟩,⟨Z1326,Z5626,Z1326,Z1326⟩,⟨(R u71 Z2023 71),(R (R Z6999 u28 28) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z725 7),Z4594,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1496 u125 125),(R (R Z5852 u63 63) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2241,(R (R Z7261 u44 44) u108 108),Z2241,Z2241⟩,Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29976 ok29976)
