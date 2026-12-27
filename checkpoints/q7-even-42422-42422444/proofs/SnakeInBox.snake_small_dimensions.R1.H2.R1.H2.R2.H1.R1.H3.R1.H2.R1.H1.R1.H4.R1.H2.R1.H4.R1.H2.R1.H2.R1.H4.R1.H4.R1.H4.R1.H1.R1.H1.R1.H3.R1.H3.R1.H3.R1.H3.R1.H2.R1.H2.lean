import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s21658 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 7896026204447548293148) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1351106279510458404) (lf 1008926169741606988) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14967038151) (lf 1071957876316946452) (lf 14967038151) (lf 14967038151)) (lf 3260711)) (node (node (lf 663561) (lf 8412535047308448284716) (lf 663561) (lf 663561)) (node (lf 1499191) (lf 1103496267042521096) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 936849888300892192) (lf 6913040483) (lf 6913040483)) (lf 3457393)) (node (node (lf 10268893321) (lf 1053941275965423668) (lf 10268893321) (lf 10268893321)) (node (lf 106115691389089) (lf 6493992579054663139336) (lf 106115691389089) (lf 106115691389089)) (lf 1080994218402152620) (lf 98965375254580)) (node (node (lf 12013887651) (lf 1026938369496236090) (lf 12013887651) (lf 12013887651)) (node (lf 1486246156249423938) (lf 7010501415318493364236) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 16577650871) (lf 8412417942723020161048))) (node (node (node (lf 1089541) (lf 8265006121918684200988) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 981902372551442516) (lf 11879702699) (lf 11879702699)) (node (lf 136354475983000) (lf 6493992586751244533782) (lf 136354475983000) (lf 136354475983000)) (lf 3391803)) (node (node (lf 12013723795) (lf 1116987273641558060) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 134703731900490) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1603336999258325028) (lf 909828290805055524) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3416479)) (node (node (lf 120407060603027) (lf 7896071254737473241142) (lf 120407060603027) (lf 120407060603027)) (node (lf 5570601027) (lf 909828288926007304) (lf 5570601027) (lf 5570601027)) (lf 1974385) (lf 105562445086784)) (node (node (lf 15369347237) (lf 1053947873035124800) (lf 15369347237) (lf 15369347237)) (node (lf 14027448523) (lf 936849886958714892) (lf 14027448523) (lf 14027448523)) (lf 16577847487) (lf 8043600154838469885976))) (node (node (node (lf 1122439) (lf 981870486714220572) (lf 1122439) (lf 1122439)) (node (lf 16174686383) (lf 1053967664244621396) (lf 16174686383) (lf 16174686383)) (node (lf 794709) (lf 7674755344256643710998) (lf 794709) (lf 794709)) (lf 3195211)) (node (node (lf 99516071190661) (lf 9150611975841031946284) (lf 99516071190661) (lf 99516071190661)) (node (lf 136901614280857) (lf 7453115184498247565320) (lf 136901614280857) (lf 136901614280857)) (node (lf 16040911015) (lf 7453277332776530870314) (lf 16040911015) (lf 16040911015)) (lf 1035911486239457304)) (node (node (lf 103914386186389) (lf 1035927976699134006) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042086981) (lf 6272559594774731063308) (lf 55531042086981) (lf 55531042086981)) (lf 811091) (lf 131950455947340)) (node (node (lf 12416589991) (lf 5637767240) (lf 12416589991) (lf 12416589991)) (node (lf 7583965257) (lf 828747003763834900) (lf 7583965257) (lf 7583965257)) (lf 17248952513) (lf 1035911484024717336))) (node (node (node (lf 774704907278172292) (lf 8486511165991677591580) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 8634112174264247173210) (lf 12282388627) (lf 12282388627)) (node (lf 122610245099727) (lf 7453277323980437848090) (lf 122610245099727) (lf 122610245099727)) (lf 3457381)) (node (node (lf 963853893275631750) (lf 98961147363380) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35738356244535) (lf 828744803935240200) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630363545429098538) (lf 1071964475802632260) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1026906486276390940)) (node (node (lf 123708011454621) (lf 5100863546) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023044291) (lf 6051225687487578062860) (lf 127008023044291) (lf 127008023044291)) (lf 2007221) (lf 1026940571136852058)) (node (node (lf 1342104577746755618) (lf 1080987063388209224) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14430134419) (lf 7453232284685629177876) (lf 14430134419) (lf 14430134419)) (lf 3277077) (lf 774704902915325980)))) (node (node (node (node (lf 1335429) (lf 8486322014807327686684) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 1080983764853276748) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430036119) (lf 7674737328758622568468) (lf 14430036119) (lf 14430036119)) (lf 3309867)) (node (node (lf 1204243) (lf 1053936877918699564) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1103478676466827296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15772459235) (lf 8191237162221244547104) (lf 15772459235) (lf 15772459235)) (lf 3506547)) (node (node (lf 10805780629) (lf 8412697181293080428596) (lf 10805780629) (lf 10805780629)) (node (lf 106115557105825) (lf 7453232278088559411208) (lf 106115557105825) (lf 106115557105825)) (lf 16175194347) (lf 1026919680415924276)) (node (node (lf 55528894275619) (lf 1053965465221333050) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314768067) (lf 7453232280287582666764) (lf 129207314768067) (lf 129207314768067)) (lf 25233924214) (lf 774702703892070424))) (node (node (node (lf 4630683653) (lf 85767544700956) (lf 4630683653) (lf 4630683653)) (node (lf 12819226795) (lf 1117010363385823316) (lf 12819226795) (lf 12819226795)) (node (lf 6107586587) (lf 828755799991205910) (lf 6107586587) (lf 6107586587)) (lf 3277119)) (node (node (lf 7748434236364146507923) (lf 1026915279752036396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 1103503967650562116) (lf 101717107974297) (lf 101717107974297)) (node (lf 15906676901) (lf 828755801064947750) (lf 15906676901) (lf 15906676901)) (lf 810731505138958360)) (node (node (lf 1286173) (lf 100061195894838) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 7453340364479616499720) (lf 14161584323) (lf 14161584323)) (lf 202317723467824) (lf 9060384840)) (node (node (lf 125906229436549) (lf 1008911876090396736) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893198023) (lf 7674728317161321299980) (lf 13893198023) (lf 13893198023)) (lf 140753999085758) (lf 1026904284635545624))) (node (node (node (lf 1122313) (lf 1053928081825890332) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 1080990361923141716) (lf 132504104607917) (lf 132504104607917)) (node (lf 696349) (lf 828750302701420570) (lf 696349) (lf 696349)) (lf 3473749)) (node (node (lf 810733705035423890) (lf 8412535051706494795828) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 34638576050203) (lf 5903624711100845686792) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076870067985174806694) (lf 882806693846089776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 810733704162213916)) (node (node (lf 103914654638221) (lf 8412679167994082541622) (lf 103914654638221) (lf 103914654638221)) (node (lf 13222035588) (lf 7305577262904345001996) (lf 13222035588) (lf 13222035588)) (lf 2023669) (lf 123154362794068)) (node (node (lf 12416589989) (lf 125351037075528) (lf 12416589989) (lf 12416589989)) (node (lf 131956429430990) (lf 6051252713483388846100) (lf 131956429430990) (lf 131956429430990)) (lf 3227907) (lf 8412679151501408124952))) (node (node (node (lf 1433739) (lf 8855464061865049227292) (lf 1433739) (lf 1433739)) (node (lf 169328347856916) (lf 8855473106447699329120) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008928926708973774) (lf 999900282681540634) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408231)) (node (node (lf 1253401) (lf 963869282075770932) (lf 1253401) (lf 1253401)) (node (lf 12953575607) (lf 5903651732698609958920) (lf 12953575607) (lf 12953575607)) (node (lf 131407411765419) (lf 1071965575314260038) (lf 131407411765419) (lf 131407411765419)) (lf 810742500255236140)) (node (node (lf 1008911880453062808) (lf 117653516156986) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1035945575865442438) (lf 828747003226963980) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8121147447) (lf 1053962168901124186)) (node (node (lf 129204361732267) (lf 117653516222540) (lf 129204361732267) (lf 129204361732267)) (node (lf 5704933445) (lf 7674611227969055965204) (lf 5704933445) (lf 5704933445)) (lf 3293463) (lf 8412490002516081475612)))) (node (node (node (node (lf 1597575) (lf 963856087936090140) (lf 1597575) (lf 1597575)) (node (lf 103915460010125) (lf 1053965465221333068) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711950551) (lf 828747003898052630) (lf 16711950551) (lf 16711950551)) (lf 3424565)) (node (node (lf 1812127763) (lf 94563100852268) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 134702523793446) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 7453232293481722200100) (lf 15504007363) (lf 15504007363)) (lf 3408249)) (node (node (lf 10805780617) (lf 8634112153373526245428) (lf 10805780617) (lf 10805780617)) (node (lf 7121298999747529801888) (lf 7010555456314998652936) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16175194319) (lf 100064886947894)) (node (node (lf 10773348923200854310916) (lf 105558217130048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173196812426) (lf 7674611223571009454092) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2105581) (lf 8633850929201975492632))) (node (node (node (lf 11074084997) (lf 981870486714155036) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 1053962166686400596) (lf 16040583343) (lf 16040583343)) (node (lf 122060489244874) (lf 855785094336987158) (lf 122060489244874) (lf 122060489244874)) (lf 3440961)) (node (node (lf 46731190542357) (lf 8043744281021662281772) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184567) (lf 5460866824533992112136) (lf 136902151184567) (lf 136902151184567)) (node (lf 61029808136231) (lf 882806693175001126) (lf 61029808136231) (lf 61029808136231)) (lf 83571944030232)) (node (node (lf 15944730714125) (lf 1026920777310109750) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 7453376393276635529224) (lf 15235342531) (lf 15235342531)) (lf 16175177937) (lf 9060384844)) (node (node (lf 161635054706722) (lf 1080969471202066496) (lf 161635054706722) (lf 161635054706722)) (node (lf 16040714439) (lf 5903633724897170210836) (lf 16040714439) (lf 16040714439)) (lf 2105593) (lf 83568521445400))) (node (node (node (lf 83572078723204) (lf 8265105201110486532124) (lf 83572078723204) (lf 83572078723204)) (node (lf 3691421747) (lf 8486484176279750525014) (lf 3691421747) (lf 3691421747)) (node (lf 1576312652513886294) (lf 7453205266386399789082) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3490135)) (node (node (lf 1237015) (lf 98961684119604) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 7305577260705321746440) (lf 12953559221) (lf 12953559221)) (node (lf 2040039) (lf 7453340386469849055280) (lf 2040039) (lf 2040039)) (lf 85770967285788)) (node (node (lf 846764701413228684) (lf 8855419040162426601526) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15302434948) (lf 6051207673089068548108) (lf 15302434948) (lf 15302434948)) (lf 2023635) (lf 128652189450324)) (node (node (lf 1515685) (lf 117653516222536) (lf 1515685) (lf 1515685)) (node (lf 5839167571) (lf 7231844334202947633172) (lf 5839167571) (lf 5839167571)) (lf 3449251) (lf 8486529178191163850776))) (node (node (node (lf 1695919) (lf 810742496027377708) (lf 1695919) (lf 1695919)) (node (lf 103915996995749) (lf 1103463281693196296) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101321377) (lf 828755800662294560) (lf 15101321377) (lf 15101321377)) (lf 3391851)) (node (node (lf 18143619751945) (lf 1035926877187440692) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 6493974564656153624584) (lf 1581121) (lf 1581121)) (node (lf 1062978719843958954) (lf 7674737355146901635140) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 94567328809004)) (node (node (lf 2617548835) (lf 128649974612026) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 7453178237092054122508) (lf 44535120453641) (lf 44535120453641)) (lf 2040055) (lf 1035951068658057312)) (node (node (lf 1053937981860438154) (lf 126450682986572) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1761367) (lf 7231916391796985692180) (lf 1761367) (lf 1761367)) (lf 3277083) (lf 810733700471226396)))) (node (node (node (node (lf 1335443) (lf 1116978477548388380) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 1080989262411497548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16644833494) (lf 828750302432985110) (lf 16644833494) (lf 16644833494)) (lf 3408183)) (node (node (lf 10403094675) (lf 1008900880974053420) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 1103492971191943216) (lf 135802505322647) (lf 135802505322647)) (node (lf 8634112179769926238370) (lf 828759099465662500) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3506553)) (node (node (lf 32437539397651) (lf 981884780365168694) (lf 32437539397651) (lf 32437539397651)) (node (lf 9445602264933327044768) (lf 7674638242969750470664) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040943791) (lf 1053942377691824182)) (node (node (lf 15369281699) (lf 981890277923455040) (lf 15369281699) (lf 15369281699)) (node (lf 5167996997) (lf 855785093665898508) (lf 5167996997) (lf 5167996997)) (lf 1941693) (lf 8043591147639215128600))) (node (node (node (lf 13221601413) (lf 1053928081825824796) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 1035951066443415636) (lf 11879702701) (lf 11879702701)) (node (lf 794715) (lf 7305793441184017317910) (lf 794715) (lf 794715)) (lf 3260743)) (node (node (lf 83418980732527781374738436) (lf 8855419034664868462636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115288703129) (lf 6493884492663606050824) (lf 106115288703129) (lf 106115288703129)) (node (lf 16040911075) (lf 999900283486847014) (lf 16040911075) (lf 16040911075)) (lf 963853892201398296)) (node (node (lf 2214830101) (lf 963870381587464246) (lf 2214830101) (lf 2214830101)) (node (lf 55530505150531) (lf 8191291192222633558024) (lf 55530505150531) (lf 55530505150531)) (lf 141303419117745) (lf 123154362794060)) (node (node (lf 8486322024707295297670) (lf 8486484164185122619456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843418185) (lf 7453160227091591118868) (lf 62127843418185) (lf 62127843418185)) (lf 17249018097) (lf 1080947480969445400))) (node (node (node (lf 1663115) (lf 8412697168098940895260) (lf 1663115) (lf 1663115)) (node (lf 12282405043) (lf 8412724223781565628506) (lf 12282405043) (lf 12282405043)) (node (lf 15101321435) (lf 6272640667264605274138) (lf 15101321435) (lf 15101321435)) (lf 3514795)) (node (node (lf 100615582834835) (lf 1080962874132086836) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058205) (lf 5682272789415183171592) (lf 12685058205) (lf 12685058205)) (node (lf 136355549855972) (lf 936853188446388286) (lf 136355549855972) (lf 136355549855972)) (lf 963856091493089308)) (node (node (lf 35736342732825) (lf 8634103147273783115830) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687883331) (lf 7231799293808627335180) (lf 56630687883331) (lf 56630687883331)) (lf 1728691) (lf 1008923973335646294)) (node (node (lf 1515657) (lf 126450682986568) (lf 1515657) (lf 1515657)) (node (lf 5839151123) (lf 6272631656766815633428) (lf 5839151123) (lf 5839151123)) (lf 3178761) (lf 6641602571436743295004))) (node (node (node (lf 401421) (lf 8855247897879028072492) (lf 401421) (lf 401421)) (node (lf 9002857885867424759956) (lf 134702523547656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17248821409) (lf 855785095008075808) (lf 17248821409) (lf 17248821409)) (lf 3309935)) (node (node (lf 10268893333) (lf 981883680853753908) (lf 10268893333) (lf 10268893333)) (node (lf 175926222913568) (lf 7305631303900850290696) (lf 175926222913568) (lf 175926222913568)) (lf 15906726061) (lf 1026915282100977708)) (node (node (lf 11476967587) (lf 123151745450042) (lf 11476967587) (lf 11476967587)) (node (lf 1477224663142137864) (lf 7231844329804901122060) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 2023639) (lf 7084252369413516525592)) (node (node (lf 26941055131685) (lf 981902372551442508) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104419007622332438) (lf 882806691967041556) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3260709) (lf 8412526031313100505116))))) (node (node (node (node (node (lf 1106053) (lf 8043600157037493141532) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 1026940568519524428) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577716439) (lf 7305793440084505690132) (lf 16577716439) (lf 16577716439)) (lf 3195179)) (node (node (lf 401441) (lf 94563100737580) (lf 401441) (lf 401441)) (node (lf 30239992635415) (lf 134702523580428) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181475939) (lf 7453340377673756033056) (lf 7181475939) (lf 7181475939)) (lf 3482023)) (node (node (lf 12416393367) (lf 1080962874132299828) (lf 12416393367) (lf 12416393367)) (node (lf 106115691323553) (lf 7453223270889304653832) (lf 106115691323553) (lf 106115691323553)) (lf 1957999) (lf 98965375320116)) (node (node (lf 15235113123) (lf 1026940568519524410) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 7453223273088327909388) (lf 120410416439491) (lf 120410416439491)) (lf 2039929) (lf 9150287705672744402968))) (node (node (node (lf 1409359877) (lf 8412580074508629049372) (lf 1409359877) (lf 1409359877)) (node (lf 12819243183) (lf 1026938369496236116) (lf 12819243183) (lf 12819243183)) (node (lf 16644833432) (lf 828753600967917590) (lf 16644833432) (lf 16644833432)) (lf 3440955)) (node (node (lf 14161207443) (lf 963864884029325356) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 134704134553680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 195719848296484) (lf 936849888569327652) (lf 195719848296484) (lf 195719848296484)) (lf 3383707)) (node (node (lf 85772310036618) (lf 8855301946572114755638) (lf 85772310036618) (lf 85772310036618)) (node (lf 5033746499) (lf 936849886690279432) (lf 5033746499) (lf 5033746499)) (lf 62129856716849) (lf 981890281211904064)) (node (node (lf 12148056197) (lf 1080969471202000960) (lf 12148056197) (lf 12148056197)) (node (lf 14027448519) (lf 1071957875780075532) (lf 14027448519) (lf 14027448519)) (lf 16577716415) (lf 83567984459800))) (node (node (node (lf 1237127) (lf 1008892084881096732) (lf 1237127) (lf 1237127)) (node (lf 132504104607919) (lf 1080989262411497556) (lf 132504104607919) (lf 132504104607919)) (node (lf 794701) (lf 6051252716781923729434) (lf 794701) (lf 794701)) (lf 3244363)) (node (node (lf 99516339626117) (lf 819754093328646196) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526425) (lf 7674476113383164837896) (lf 12953526425) (lf 12953526425)) (node (lf 16577781959) (lf 909828291207708714) (lf 16577781959) (lf 16577781959)) (lf 1053925885017407512)) (node (node (lf 103914386186381) (lf 1053942375477051446) (lf 103914386186381) (lf 103914386186381)) (node (lf 55530505150469) (lf 6493920523659648335884) (lf 55530505150469) (lf 55530505150469)) (lf 811059) (lf 136348770959436)) (node (node (lf 1450151) (lf 117653516157000) (lf 1450151) (lf 1450151)) (node (lf 132506252353743) (lf 7010456383720266088468) (lf 132506252353743) (lf 132506252353743)) (lf 17248821441) (lf 1080947480969510936))) (node (node (node (lf 85771370446980) (lf 8855446047466539712540) (lf 85771370446980) (lf 85771370446980)) (node (lf 819754100241744018) (lf 8855491117547673960538) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14967070935) (lf 891813891624452122) (lf 14967070935) (lf 14967070935)) (lf 3506533)) (node (node (lf 7896026202252887867526) (lf 98961684234292) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1432179870104240182) (lf 7231799291609604079624) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 1630361895557480490) (lf 909835988728627270) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1053928084040663068)) (node (node (lf 123708011454617) (lf 5637734458) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023109831) (lf 6125012663782550487052) (lf 127008023109831) (lf 127008023109831)) (lf 2023543) (lf 1035947770123173978)) (node (node (lf 1342130966025822242) (lf 1117015860944044104) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 14698569923) (lf 6494019607249497178132) (lf 14698569923) (lf 14698569923)) (lf 3211543) (lf 774704903452196892)))) (node (node (node (node (lf 1597573) (lf 8855256896282189807644) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 1117012562409111628) (lf 130304007577765) (lf 130304007577765)) (node (lf 16577650839) (lf 8191246162823429537812) (lf 16577650839) (lf 16577650839)) (lf 3391789)) (node (node (lf 1543675923) (lf 1116987273641410604) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 134702523744288) (lf 105015777091763) (lf 105015777091763)) (node (lf 15369789635) (lf 7453376406470775062560) (lf 15369789635) (lf 15369789635)) (lf 3539315)) (node (node (lf 10268876937) (lf 8486484157588052852788) (lf 10268876937) (lf 10268876937)) (node (lf 106115288670369) (lf 6494019600652427411464) (lf 106115288670369) (lf 106115288670369)) (lf 132507192090831) (lf 1053941278180196404)) (node (node (lf 55528894341157) (lf 1080987063388209210) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 6494019602851450667020) (lf 981897982089117834) (lf 981897982089117834)) (lf 3080313) (lf 774702704428941336))) (node (node (node (lf 4630814725) (lf 1008892084880998428) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 1008926169741606996) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 7453250300183650320406) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 1220629) (lf 1035922479140995116) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 1103496271203270726) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369543845) (lf 7453250308979743342630) (lf 15369543845) (lf 15369543845)) (lf 819738704393715736)) (node (node (lf 18143888236565) (lf 963870381587398710) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 7305793433487435923464) (lf 15235326147) (lf 15235326147)) (lf 16175194349) (lf 9328820296)) (node (node (lf 8412526040113556504708) (lf 1026926274868314176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972619) (lf 8781532961585907662860) (lf 14966972619) (lf 14966972619)) (lf 140753998954686) (lf 864774696439644184))) (node (node (node (lf 4899151881) (lf 1080949679992766492) (lf 4899151881) (lf 4899151881)) (node (lf 16174817457) (lf 1117019159478976596) (lf 16174817457) (lf 16174817457)) (node (lf 630813) (lf 7010483408616565243930) (lf 630813) (lf 630813)) (lf 3490133)) (node (node (lf 810731505810817156) (lf 8855256909476329340980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414164371814629418) (lf 6493920521460625080328) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16175128805) (lf 891813893100847152) (lf 16175128805) (lf 16175128805)) (lf 819740903416971292)) (node (node (lf 103914386137229) (lf 8486466144289054965814) (lf 103914386137229) (lf 103914386137229)) (node (lf 125357547602052) (lf 7453151215494289850380) (lf 125357547602052) (lf 125357547602052)) (lf 2007267) (lf 123154631229524)) (node (node (lf 11879620745) (lf 126450682921032) (lf 11879620745) (lf 11879620745)) (node (lf 131956429430990) (lf 6272613642368306118676) (lf 131956429430990) (lf 131956429430990)) (lf 3260675) (lf 8265123213309972791320))) (node (node (node (lf 1695883) (lf 8855473069064303984668) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 8855491120846208843872) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843297) (lf 7674755346455666966554) (lf 1843297) (lf 1843297)) (lf 3424615)) (node (node (lf 18143619768341) (lf 981883680853688372) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575599) (lf 7453178234893030866952) (lf 12953575599) (lf 12953575599)) (node (lf 1071986469458690250) (lf 936859785516154954) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 819749699509993516)) (node (node (lf 123158188531868) (lf 119852807847994) (lf 123158188531868) (lf 123158188531868)) (node (lf 8486466157489704943750) (lf 7010456379322219577356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7986798679) (lf 1080983766665396314)) (node (node (lf 129204227498147) (lf 119852807913548) (lf 129204227498147) (lf 129204227498147)) (node (lf 5704933397) (lf 8781415872393642328084) (lf 5704933397) (lf 5704933397)) (lf 3326231) (lf 8486276978811053899804)))) (node (node (node (node (lf 1204363) (lf 981870486714007580) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 1080987063388209228) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101255833) (lf 7231817313704694988822) (lf 15101255833) (lf 15101255833)) (lf 3473717)) (node (node (lf 5570224147) (lf 94563637723180) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841255) (lf 134702523875376) (lf 105015642841255) (lf 105015642841255)) (node (lf 15504007331) (lf 828755800930730020) (lf 15504007331) (lf 15504007331)) (lf 3424633)) (node (node (lf 12416458905) (lf 9150639001836842729524) (lf 12416458905) (lf 12416458905)) (node (lf 9445602264933595545776) (lf 7231916385199915925512) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16175194287) (lf 981884783653765174)) (node (node (lf 10773348927598900822020) (lf 105558754000960) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388921925) (lf 828759097855049740) (lf 44535388921925) (lf 44535388921925)) (lf 2105533) (lf 9150359763266782461976))) (node (node (node (lf 13221568645) (lf 1008892084881031196) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 1080983764853276756) (lf 1450033) (lf 1450033)) (node (lf 122060489244826) (lf 882806692101259286) (lf 122060489244826) (lf 122060489244826)) (lf 3522881)) (node (node (lf 46732801155093) (lf 8412679162496524402732) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 5534653800828964536328) (lf 12416639129) (lf 12416639129)) (node (lf 13208400242012121219142) (lf 891813892429758502) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 83572212465688)) (node (node (lf 1946378261) (lf 1035927976699068470) (lf 1946378261) (lf 1946378261)) (node (lf 14161633475) (lf 7674737322161552801800) (lf 14161633475) (lf 14161633475)) (lf 132507057660081) (lf 9328820300)) (node (node (lf 12282290339) (lf 1116998268757901376) (lf 12282290339) (lf 12282290339)) (node (lf 16040845519) (lf 6272568606372032331796) (lf 16040845519) (lf 16040845519)) (lf 2105585) (lf 83568521478168))) (node (node (node (lf 1155211) (lf 8486466129995403804700) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 9150566962934502342742) (lf 3959857203) (lf 3959857203)) (node (lf 192420978090070) (lf 6272631660065350516762) (lf 192420978090070) (lf 192420978090070)) (lf 3178845)) (node (node (lf 47832447000599) (lf 981883680853540916) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559213) (lf 7453151213295266594824) (lf 12953559213) (lf 12953559213)) (node (lf 1974501) (lf 7674737344151785357360) (lf 1974501) (lf 1974501)) (lf 85771235721244)) (node (node (lf 846763051944411276) (lf 9150566945342316298294) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 6272568601973985820684) (lf 1630279) (lf 1630279)) (lf 2023603) (lf 136348770959444)) (node (node (lf 1351817) (lf 119852807913544) (lf 1351817) (lf 1351817)) (node (lf 6107603027) (lf 7305631310497920057364) (lf 6107603027) (lf 6107603027)) (lf 3482023) (lf 8634103130781108699160))) (node (node (node (lf 113261375733894) (lf 810742496564248620) (lf 113261375733894) (lf 113261375733894)) (node (lf 99517816152213) (lf 1103464381204840456) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025113761) (lf 7231916398394055458848) (lf 123710025113761) (lf 123710025113761)) (lf 3441003)) (node (node (lf 88520954929301) (lf 1053941275965358132) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356162593) (lf 828750301493461000) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071985919098699946) (lf 8191246189211708604484) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 963864887317676076)) (node (node (lf 2885984291) (lf 131948912148538) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 6272613637970259607564) (lf 44535120437257) (lf 44535120437257)) (lf 16712130775) (lf 1080987064931844192)) (node (node (lf 1053936882281627786) (lf 128649974677580) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 52232641372183) (lf 7453277320681902964756) (lf 52232641372183) (lf 52232641372183)) (lf 3293467) (lf 7896017197248293535772)))) (node (node (node (node (lf 1597587) (lf 864776895462899740) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 1117018059967332428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15034138776) (lf 7231844335302459260950) (lf 15034138776) (lf 15034138776)) (lf 3506487)) (node (node (lf 12013707411) (lf 1026915279751970860) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1103496269726875696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 7010555471708161441828) (lf 1876069) (lf 1876069)) (lf 3539321)) (node (node (lf 50031738724379) (lf 1026920777309962294) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602263833815416992) (lf 8191147077034557440008) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16040911055) (lf 9328820282)) (node (node (lf 125906229436579) (lf 1008911876090331200) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 882806691430170636) (lf 42336231399437) (lf 42336231399437)) (lf 140753864851644) (lf 8412526029114077249560))) (node (node (node (lf 11074183301) (lf 1080949679992700956) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783085) (lf 1053965465221333076) (lf 106114751783085) (lf 106114751783085)) (node (lf 745557) (lf 7453367393773962166294) (lf 745557) (lf 745557)) (lf 3342663)) (node (node (lf 99516071190675) (lf 8412724198492798189612) (lf 99516071190675) (lf 99516071190675)) (node (lf 136902151184565) (lf 828739306377019400) (lf 136902151184565) (lf 136902151184565)) (node (lf 15504007367) (lf 1071957877524906022) (lf 15504007367) (lf 15504007367)) (lf 981868290710913048)) (node (node (lf 88521223397525) (lf 981884780365381686) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734412161093) (lf 5534689831825006821388) (lf 46734412161093) (lf 46734412161093)) (lf 9445818464107209818288) (lf 123154631229516)) (node (node (lf 11879637157) (lf 8855419045659984740416) (lf 11879637157) (lf 11879637157)) (node (lf 62128917192781) (lf 6051225691885624573972) (lf 62128917192781) (lf 62128917192781)) (lf 17249018081) (lf 1116976278525280280))) (node (node (node (lf 1155085) (lf 8855419025868775440412) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 8486511200076538052698) (lf 12148170915) (lf 12148170915)) (node (lf 123710025162959) (lf 7453232287984164061210) (lf 123710025162959) (lf 123710025162959)) (lf 3375461)) (node (node (lf 118209782161559) (lf 1116991671687921716) (lf 118209782161559) (lf 118209782161559)) (node (lf 12684992669) (lf 5903633718300100444168) (lf 12684992669) (lf 12684992669)) (node (lf 1925227) (lf 891820490707484740) (lf 1925227) (lf 1925227)) (lf 981870490002604060)) (node (node (lf 53330676293657) (lf 8855464076158700388406) (lf 53330676293657) (lf 53330676293657)) (node (lf 1468220762355195970) (lf 7453160222693544607756) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1108019663920054450) (lf 1008923973604081750)) (node (node (lf 828759099600830600) (lf 128649974677576) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 102157552558725185994768402) (lf 6493992585651732906004) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3227913) (lf 6715389547731715719196))) (node (node (node (lf 663565) (lf 9150395803058917769260) (lf 663565) (lf 663565)) (node (lf 9002839869819446395028) (lf 1103489669972656136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 141302345375905) (lf 882806692772347936) (lf 141302345375905) (lf 141302345375905)) (lf 3375473)) (node (node (lf 88520954929289) (lf 1008905279020630068) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691421881) (lf 7453205256490795139080) (lf 106115691421881) (lf 106115691421881)) (lf 16175177957) (lf 1116987274916986924)) (node (node (lf 12013838499) (lf 125351037141050) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 7305631306099873546252) (lf 1663051) (lf 1663051)) (lf 2023607) (lf 702645109854011416)) (node (node (lf 26941055131661) (lf 1008923970718318668) (lf 26941055131661) (lf 26941055131661)) (node (lf 14967038163) (lf 891813891221798932) (lf 14967038163) (lf 14967038163)) (lf 3162407) (lf 9150395794262824747036))))) (node (node (node (node (node (lf 1138821) (lf 8264961085922410414108) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 1035947767908483148) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967038103) (lf 7674728321559367811092) (lf 14967038103) (lf 14967038103)) (lf 3244331)) (node (node (lf 663585) (lf 94563637608492) (lf 663585) (lf 663585)) (node (lf 34638307581975) (lf 1103489670912180246) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181492323) (lf 7305793446681575456800) (lf 7181492323) (lf 7181492323)) (lf 3359091)) (node (node (lf 88520954912905) (lf 1116991671688134708) (lf 88520954912905) (lf 88520954912905)) (node (lf 141300197744801) (lf 6494001586253917896712) (lf 141300197744801) (lf 141300197744801)) (lf 62129856929895) (lf 981883684142137396)) (node (node (lf 8338730055520019054755) (lf 1080983764853276730) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509461699) (lf 828753600296828940) (lf 129206509461699) (lf 129206509461699)) (lf 25233924214) (lf 6641602569237720039448))) (node (node (node (lf 1409392645) (lf 8633941003393546321948) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 1035945568885194836) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 7453232285785140805654) (lf 1794139) (lf 1794139)) (lf 3473723)) (node (node (lf 12013756563) (lf 981879282807242796) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 1103490773510832196) (lf 106115288719541) (lf 106115288719541)) (node (lf 15906676963) (lf 1071957877390688292) (lf 15906676963) (lf 15906676963)) (lf 702645114081869848)) (node (node (lf 119857237680266) (lf 100060658991158) (lf 119857237680266) (lf 119857237680266)) (node (lf 13356277955) (lf 999900281473581064) (lf 13356277955) (lf 13356277955)) (lf 202317723713616) (lf 9060319304)) (node (node (lf 15369412773) (lf 963875879145603136) (lf 15369412773) (lf 15369412773)) (node (lf 14966989007) (lf 7453340366678639755276) (lf 14966989007) (lf 14966989007)) (lf 16040845503) (lf 83568521330712))) (node (node (node (lf 1368199) (lf 1026906483659014172) (lf 1368199) (lf 1368199)) (node (lf 12953460909) (lf 1117018059967332436) (lf 12953460909) (lf 12953460909)) (node (lf 794653) (lf 6272613645666841002010) (lf 794653) (lf 794653)) (lf 3277139)) (node (node (lf 6641530511650192507012) (lf 819754093865517108) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711688377) (lf 5534689829625983565832) (lf 16711688377) (lf 16711688377)) (node (lf 15503777959) (lf 936849888971980842) (lf 15503777959) (lf 15503777959)) (lf 1116976279532273688)) (node (node (lf 88521223348365) (lf 1080963973643927606) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 828743704692031500) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 679987) (lf 117657073008724)) (node (node (lf 1515687) (lf 119852807848008) (lf 1515687) (lf 1515687)) (node (lf 15034097870) (lf 7231817312605183361044) (lf 15034097870) (lf 15034097870)) (lf 3162371) (lf 1116976278525345816))) (node (node (node (lf 94567463469188) (lf 9150593952646429409308) (lf 94567463469188) (lf 94567463469188)) (node (lf 1482805) (lf 9150639022727563657306) (lf 1482805) (lf 1482805)) (node (lf 14967070927) (lf 909828290133966874) (lf 14967070927) (lf 14967070927)) (lf 3539301)) (node (node (lf 963870386017198214) (lf 1026919677798449204) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 174826644299834) (lf 7453160220494521352200) (lf 174826644299834) (lf 174826644299834)) (node (lf 131407546245323) (lf 936857586492899398) (lf 131407546245323) (lf 131407546245323)) (lf 1080949681804935196)) (node (node (lf 105563922071704) (lf 131948912115770) (lf 105563922071704) (lf 105563922071704)) (node (lf 963883583311200390) (lf 6272586616372495335436) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121147495) (lf 1035947770391609434)) (node (node (lf 1342130966965354539) (lf 1117018059967332424) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14698569875) (lf 828755799856988180) (lf 14698569875) (lf 14698569875)) (lf 3227927) (lf 7895981168451274506268)))) (node (node (node (node (lf 1204359) (lf 85767007715356) (lf 1204359) (lf 1204359)) (node (lf 103915728511117) (lf 1026943867054456908) (lf 103915728511117) (lf 103915728511117)) (node (lf 118211661586583) (lf 7674755343157132083220) (lf 118211661586583) (lf 118211661586583)) (lf 3375413)) (node (node (lf 1812111379) (lf 864785691555921964) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1103489671583268896) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789603) (lf 7674737335355692335136) (lf 15369789603) (lf 15369789603)) (lf 3252619)) (node (node (lf 12416393365) (lf 8855419039062914973748) (lf 12416393365) (lf 12416393365)) (node (lf 141300197695649) (lf 7453250292487068925960) (lf 141300197695649) (lf 141300197695649)) (lf 132507192090799) (lf 100064886734902)) (node (node (lf 55528894275589) (lf 1053967664244621370) (lf 55528894275589) (lf 55528894275589)) (node (lf 1053955576127045770) (lf 828755799320117260) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2039993) (lf 8043555118842196099096))) (node (node (node (lf 9463472261) (lf 85767544733724) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 1026940568519524436) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066955) (lf 8191120063133374562326) (lf 122610245066955) (lf 122610245066955)) (lf 3375425)) (node (node (lf 29139004465171) (lf 1080958476085788716) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 1103503967784779846) (lf 12953526455) (lf 12953526455)) (node (lf 9003074083391570215076) (lf 828759099599880230) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 83572212318232)) (node (node (lf 18143888236557) (lf 981884780365316150) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 7674728314962298044424) (lf 13624729795) (lf 13624729795)) (lf 16175194321) (lf 123154362794056)) (node (node (lf 1368103) (lf 1035933474257272896) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 7674755338759085572108) (lf 16040714443) (lf 16040714443)) (lf 140753462083774) (lf 864774696976515096))) (node (node (node (lf 1188989885655097348) (lf 1116978477548601372) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1080969475564880044) (lf 1080992560946430036) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12839366270349736509468) (lf 7231844337501482516506) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3539285)) (node (node (lf 810733704834072708) (lf 864790088797077556) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814629402) (lf 828743704423596040) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892581) (lf 909828291610361904) (lf 1892581) (lf 1892581)) (lf 85771235573788)) (node (node (lf 720662262378037388) (lf 8265123229802647207990) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125357547602052) (lf 5682272791614206427148) (lf 125357547602052) (lf 125357547602052)) (lf 2007251) (lf 125353386082388)) (node (node (lf 1450149) (lf 131948912148552) (lf 1450149) (lf 1450149)) (node (lf 16107962577) (lf 828750302298767380) (lf 16107962577) (lf 16107962577)) (lf 3293443) (lf 8486484142194890063896))) (node (node (node (lf 1433735) (lf 9150638988642703196188) (lf 1433735) (lf 1433735)) (node (lf 169328347742228) (lf 9150666047623862812768) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321425) (lf 828753601639006240) (lf 15101321425) (lf 15101321425)) (lf 3457383)) (node (node (lf 13745439023113) (lf 1008905279020564532) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 6051252706886319079432) (lf 12819292335) (lf 12819292335)) (node (lf 1071986469458690218) (lf 1071971072872398928) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 94567060308012)) (node (node (lf 123158188531864) (lf 123151745384506) (lf 123158188531864) (lf 123158188531864)) (node (lf 44535120453701) (lf 7231817308207136849932) (lf 44535120453701) (lf 44535120453701)) (lf 7986798647) (lf 1117012563684425818)) (node (node (lf 783720904639398026) (lf 123151745450060) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704818709) (lf 828759098391920660) (lf 5704818709) (lf 5704818709)) (lf 3162395) (lf 9150359765465805717532)))) (node (node (node (node (lf 1335435) (lf 1008892084880883740) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 1117015860944044108) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711868569) (lf 7453178242589612261398) (lf 16711868569) (lf 16711868569)) (lf 3522869)) (node (node (lf 5570256915) (lf 94563637755948) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841239) (lf 1103489672657010736) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772442819) (lf 7010528450110397169700) (lf 15772442819) (lf 15772442819)) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 100060658876470) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9445602264933595545760) (lf 7305703361494888349704) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040943847) (lf 1008906381418037302)) (node (node (lf 11611185315) (lf 105558754033728) (lf 11611185315) (lf 11611185315)) (node (lf 5436448843) (lf 7453277316283856453644) (lf 5436448843) (lf 5436448843)) (lf 2007277) (lf 810731500911099928))) (node (node (node (lf 10000375941) (lf 1026906483658948636) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446957) (lf 1117012562409111636) (lf 62126769446957) (lf 62126769446957)) (node (lf 122060489179290) (lf 909828289865531414) (lf 122060489179290) (lf 122060489179290)) (lf 3547567)) (node (node (lf 46732801187861) (lf 8265123224305089069100) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 5682227753418909384712) (lf 16711622839) (lf 16711622839)) (node (lf 13208400242012121219110) (lf 909828290939273254) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 83571944095768)) (node (node (lf 1946378253) (lf 1053942375476985910) (lf 1946378253) (lf 1946378253)) (node (lf 15235375299) (lf 8191246156226359771144) (lf 15235375299) (lf 15235375299)) (lf 17248952529) (lf 117657073008716)) (node (node (lf 12282355879) (lf 8043744292016778559552) (lf 12282355879) (lf 12282355879)) (node (lf 1712209) (lf 828744804740546580) (lf 1712209) (lf 1712209)) (lf 2105569) (lf 981868287690899480))) (node (node (node (lf 1269899) (lf 8855401011470265925660) (lf 1269899) (lf 1269899)) (node (lf 3557187603) (lf 8855446079352376918102) (lf 3557187603) (lf 3557187603)) (node (lf 123710025195735) (lf 6493992588950267789338) (lf 123710025195735) (lf 123710025195735)) (lf 3318163)) (node (node (lf 1252030384833749010) (lf 1026919677798334516) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 12953559197) (lf 7674512142180183867400) (lf 12953559197) (lf 12953559197)) (node (lf 2040037) (lf 7674755358550294872112) (lf 2040037) (lf 2040037)) (lf 85770967351324)) (node (node (lf 846764701413179532) (lf 8855446061760190873654) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 56629748359235) (lf 6493929530858903093260) (lf 56629748359235) (lf 56629748359235)) (lf 1859795) (lf 981902375571374166)) (node (node (lf 1515697) (lf 123151745450056) (lf 1515697) (lf 1515697)) (node (lf 6107619411) (lf 7453205263087864905748) (lf 6107619411) (lf 6107619411)) (lf 3547567) (lf 8855464059666025971736))) (node (node (node (lf 106505) (lf 8043591158634331406380) (lf 106505) (lf 106505)) (node (lf 103916265447573) (lf 1103469878763061256) (lf 103916265447573) (lf 103916265447573)) (node (lf 17248821457) (lf 7305703374689027883040) (lf 17248821457) (lf 17248821457)) (lf 3457387)) (node (node (lf 84122774184073) (lf 1080962874132234292) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028272) (lf 7010483398720960593928) (lf 175926223028272) (lf 175926223028272)) (node (lf 16175177963) (lf 8191291225207982391364) (lf 16175177963) (lf 16175177963)) (lf 1008900883591462956)) (node (node (lf 2886000675) (lf 117653516222522) (lf 2886000675) (lf 2886000675)) (node (lf 1477224663142154308) (lf 828750301761896460) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 16712130743) (lf 1117015861950873696)) (node (node (lf 1053937981793255562) (lf 131948912214092) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248672326) (lf 7674638249566820237332) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195173) (lf 8043591149838238384156)))) (node (node (node (node (lf 1597603) (lf 864776895999770652) (lf 1597603) (lf 1597603)) (node (lf 8707709974640019669132) (lf 1117019159478976588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136354475983000) (lf 7674566193072293806102) (lf 136354475983000) (lf 136354475983000)) (lf 3522871)) (node (node (lf 14161191059) (lf 1035922479140929580) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 134703329247300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 195719848542276) (lf 855785095276511268) (lf 195719848542276) (lf 195719848542276)) (lf 3187075)) (node (node (lf 1270046982634954770) (lf 864791189114060854) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1597507) (lf 882806691161735176) (lf 1597507) (lf 1597507)) (lf 16040911023) (lf 123154631229498)) (node (node (lf 12148121765) (lf 1026926274868248640) (lf 12148121765) (lf 12148121765)) (node (lf 5436448837) (lf 891813890684928012) (lf 5436448837) (lf 5436448837)) (lf 17249001711) (lf 9150395792063801491480))) (node (node (node (lf 13221666949) (lf 1116978477548535836) (lf 13221666949) (lf 13221666949)) (node (lf 132503030849709) (lf 1080987063388209236) (lf 132503030849709) (lf 132503030849709)) (node (lf 745549) (lf 7674728322658879438870) (lf 745549) (lf 745549)) (lf 3457353)) (node (node (lf 99516339626131) (lf 8855446056262632734764) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 7231754255613330292744) (lf 12416622745) (lf 12416622745)) (node (lf 16577847527) (lf 7453340380972290916390) (lf 16577847527) (lf 16577847527)) (lf 981868290979348504)) (node (node (lf 88521223397517) (lf 1008906378532257846) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530505183301) (lf 5682263784414951669772) (lf 55530505183301) (lf 55530505183301)) (lf 974947) (lf 125353386082380)) (node (node (lf 12416508069) (lf 8855446067257749012544) (lf 12416508069) (lf 12416508069)) (node (lf 62128917192777) (lf 6272586620770541846548) (lf 62128917192777) (lf 62128917192777)) (lf 17249018049) (lf 981868287690965016))) (node (node (node (lf 42334217805837) (lf 9150566931048665137180) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 8855446081551400173658) (lf 12148170899) (lf 12148170899)) (node (lf 15101321431) (lf 6494019610548032061466) (lf 15101321431) (lf 15101321431)) (lf 3391845)) (node (node (lf 118209782145171) (lf 864790090139303988) (lf 118209782145171) (lf 118209782145171)) (node (lf 864795044384964764) (lf 6051207670890045292552) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 61030076604459) (lf 909834889216999492) (lf 61030076604459) (lf 61030076604459)) (lf 1008892087498440732)) (node (node (lf 106113677893785) (lf 105558217064506) (lf 106113677893785) (lf 106113677893785)) (node (lf 1468229558448218178) (lf 7674521151578461880332) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 2040053) (lf 1008926172358901850)) (node (node (lf 1400875) (lf 131948912214088) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 6272640663966070390804) (lf 14698602707) (lf 14698602707)) (lf 3260681) (lf 774704901707366428))) (node (node (node (lf 270345) (lf 819749695282135084) (lf 270345) (lf 270345)) (node (lf 9002857884217955877012) (lf 1103490769484300296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1153045214564843680) (lf 891813892027105312) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408241)) (node (node (lf 101715631349911) (lf 1026919677798547508) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691421857) (lf 7674566185375712411656) (lf 106115691421857) (lf 106115691421857)) (lf 16175177901) (lf 819754097556504628)) (node (node (lf 15235063971) (lf 128649974677562) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 7453205258689818394636) (lf 58829979623499) (lf 58829979623499)) (lf 16577781975) (lf 702645110390882328)) (node (node (lf 24741897609229) (lf 1026938369496236108) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134471) (lf 909828289731313684) (lf 14430134471) (lf 14430134471)) (lf 3211559) (lf 819740899189112860))))) (node (node (node (node (node (lf 1204357) (lf 8412535038512355262492) (lf 1204357) (lf 1204357)) (node (lf 103915460059301) (lf 1053962166686400588) (lf 103915460059301) (lf 103915460059301)) (node (lf 16577650887) (lf 8191237155624174780436) (lf 16577650887) (lf 16577650887)) (lf 3260715)) (node (node (lf 663601) (lf 981879282807029804) (lf 663601) (lf 663601)) (node (lf 11437512784544503578662) (lf 1103492969447112726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504023779) (lf 7674728328156437577760) (lf 15504023779) (lf 15504023779)) (lf 3391859)) (node (node (lf 101715631349909) (lf 8043744285419708792884) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115557171361) (lf 828753600028393480) (lf 106115557171361) (lf 106115557171361)) (lf 201218144985190) (lf 1008905281637974068)) (node (node (lf 1351717) (lf 1026943867054456890) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 7231871351402665394188) (lf 129207314800843) (lf 129207314800843)) (lf 25233924214) (lf 774702702684110872))) (node (node (node (lf 2483200005) (lf 85767007830044) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 1080981565829988436) (lf 11745452199) (lf 11745452199)) (node (lf 6107586635) (lf 6494019608349008805910) (lf 6107586635) (lf 6107586635)) (lf 3211583)) (node (node (lf 14161240211) (lf 1008900880974118956) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 1103496271069052996) (lf 12416639157) (lf 12416639157)) (node (lf 15906676933) (lf 7453340379872779288612) (lf 15906676933) (lf 15906676933)) (lf 774702708119928856)) (node (node (lf 119857170497674) (lf 100061195862070) (lf 119857170497674) (lf 119857170497674)) (node (lf 13624713411) (lf 1071957875511640072) (lf 13624713411) (lf 13624713411)) (lf 202317723713584) (lf 9328754760)) (node (node (lf 125906229502117) (lf 981890277923520576) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040730831) (lf 7305793435686459179020) (lf 16040730831) (lf 16040730831)) (lf 140753999085790) (lf 981868287690752024))) (node (node (node (lf 1630343) (lf 1035913683047972892) (lf 1630343) (lf 1630343)) (node (lf 16174686381) (lf 1053968763756265556) (lf 16174686381) (lf 16174686381)) (node (lf 696397) (lf 6493974574551758274586) (lf 696397) (lf 696397)) (lf 3391829)) (node (node (lf 702645114753925252) (lf 8043600170231632674868) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9150449853405433594008) (lf 5682263782215928414216) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 131407143526599) (lf 855785096081817648) (lf 131407143526599) (lf 131407143526599)) (lf 774704907143184412)) (node (node (lf 103914654638229) (lf 8043744286519220420662) (lf 103914654638229) (lf 103914654638229)) (node (lf 15302435010) (lf 7010429357724455305228) (lf 15302435010) (lf 15302435010)) (lf 1666396739890462770) (lf 119856096297044)) (node (node (lf 1368201) (lf 123151745384520) (lf 1368201) (lf 1368201)) (node (lf 16107839694) (lf 7305604288900155785236) (lf 16107839694) (lf 16107839694)) (lf 3195139) (lf 8043744270026546003992))) (node (node (node (lf 94568470126730) (lf 8634103132980131954716) (lf 94568470126730) (lf 94568470126730)) (node (lf 169328347856932) (lf 9150666044325327929434) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967038159) (lf 936849887898239002) (lf 14967038159) (lf 14967038159)) (lf 3359079)) (node (node (lf 963870385950048390) (lf 98961684267060) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691372719) (lf 7674521149379438624776) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407411962059) (lf 999907981276201030) (lf 131407411962059) (lf 131407411962059)) (lf 1116978478823964700)) (node (node (lf 123156108116120) (lf 5637767226) (lf 123156108116120) (lf 123156108116120)) (node (lf 1035941177349128326) (lf 6493947545257412608012) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147479) (lf 1053962168632688730)) (node (node (lf 1342130966965346338) (lf 1117024657037197384) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 981902380672499858) (lf 7010528441314304147476) (lf 981902380672499858) (lf 981902380672499858)) (lf 3277079) (lf 8043555121041219354652)))) (node (node (node (node (lf 1335431) (lf 85767544586268) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 1035951066443415628) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798001593970114710) (lf 6272586621870053474326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391797)) (node (node (lf 5570207763) (lf 864785692092792876) (lf 5570207763) (lf 5570207763)) (node (lf 135802505339063) (lf 1103490771094913056) (lf 135802505339063) (lf 135802505339063)) (node (lf 15772475619) (lf 7674755349754201849888) (lf 15772475619) (lf 15772475619)) (lf 3375481)) (node (node (lf 101715631349897) (lf 9150566944242804670516) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197630113) (lf 828759097586614280) (lf 141300197630113) (lf 141300197630113)) (lf 16175194343) (lf 100064886882358)) (node (node (lf 10773132750418740527108) (lf 1053968763756265530) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1053962173398212746) (lf 7453250294686092181516) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2105589) (lf 8412490000317058220056))) (node (node (node (lf 10000343173) (lf 963856087936237596) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 1035947767908483156) (lf 16040452263) (lf 16040452263)) (node (lf 120410684874907) (lf 7453277321781414592534) (lf 120410684874907) (lf 120410684874907)) (lf 3408193)) (node (node (lf 29139004497941) (lf 1116987273641623596) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719513) (lf 1103496271471706186) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892455) (lf 7453277330577507614758) (lf 1892455) (lf 1892455)) (lf 83571943997464)) (node (node (lf 2214830107) (lf 1008906378532192310) (lf 2214830107) (lf 2214830107)) (node (lf 14161600707) (lf 8191237149027105013768) (lf 14161600707) (lf 14161600707)) (lf 132507191877809) (lf 125353386082376)) (node (node (lf 161631833481250) (lf 1053947873035190336) (lf 161631833481250) (lf 161631833481250)) (node (lf 14966972615) (lf 5682272796012252938260) (lf 14966972615) (lf 14966972615)) (lf 135255903944894) (lf 83567984574488))) (node (node (node (lf 10268778629) (lf 8043744272225569259548) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 1117024657037197396) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 7305631313796454940698) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 810733705035423876) (lf 98961147248692) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1414162721943142426) (lf 7231790284410349322248) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1974503) (lf 936849889374634032) (lf 1974503) (lf 1974503)) (lf 85771235688476)) (node (node (lf 846764701413228692) (lf 8486484158687564480566) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 125357547602052) (lf 5903633720499123699724) (lf 125357547602052) (lf 125357547602052)) (lf 2023651) (lf 125353654517844)) (node (node (lf 12416491657) (lf 136347495530568) (lf 12416491657) (lf 12416491657)) (node (lf 1728595) (lf 7010483405318030360596) (lf 1728595) (lf 1728595)) (lf 3326211) (lf 8855419023669752184856))) (node (node (node (lf 1695879) (lf 810742494819418156) (lf 1695879) (lf 1695879)) (node (lf 101716973740181) (lf 9150639028225121796196) (lf 101716973740181) (lf 101716973740181)) (node (lf 17248821471) (lf 7453232291282698944544) (lf 17248821471) (lf 17248821471)) (lf 3359083)) (node (node (lf 18143619768329) (lf 1026919677798481972) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935550638) (lf 6125039683181291503624) (lf 105565935550638) (lf 105565935550638)) (node (lf 1071986469458493610) (lf 7674755366246876266558) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 94567060373548)) (node (node (lf 1335331) (lf 125351037075514) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 7305604284502109274124) (lf 40136939708425) (lf 40136939708425)) (lf 7986667575) (lf 1026943869403299936)) (node (node (lf 8633859947400709554314) (lf 125351037141068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531270608053633044) (lf 7010555462912068419604) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195163) (lf 810733699934355484)))) (node (node (node (node (lf 1597579) (lf 1026906483658801180) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 1035953265466703948) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16711950489) (lf 7674539171474529533974) (lf 16711950489) (lf 16711950489)) (lf 3359031)) (node (node (lf 10134659219) (lf 981879282807177260) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 1103490772168654896) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772442787) (lf 7231889378995314442276) (lf 15772442787) (lf 15772442787)) (lf 3473785)) (node (node (lf 1269787) (lf 100061195747382) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595480224) (lf 7453277314084833198088) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16040943823) (lf 1026920779927552054)) (node (node (lf 12148056227) (lf 963875879145537600) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 7674638245168773726220) (lf 44535388921869) (lf 44535388921869)) (lf 2007229) (lf 810731501447970840))) (node (node (node (lf 11074117765) (lf 1035913683047907356) (lf 11074117765) (lf 11074117765)) (node (lf 7583834161) (lf 1026943867054456916) (lf 7583834161) (lf 7583834161)) (node (lf 120410617757850) (lf 936849887629803542) (lf 120410617757850) (lf 120410617757850)) (lf 3178821)) (node (node (lf 83417800140907063963435012) (lf 8486484153190006341676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526453) (lf 5903588682303826657288) (lf 12953526453) (lf 12953526453)) (node (lf 13208400238163494748198) (lf 936849888703545382) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 83572212531224)) (node (node (lf 18143888187405) (lf 1080963973643862070) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 7674755336560062316552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16174948529) (lf 119856096297036)) (node (node (lf 15503646887) (lf 8855401031261475225664) (lf 15503646887) (lf 15503646887)) (node (lf 53331750395977) (lf 7010438369321756573716) (lf 53331750395977) (lf 53331750395977)) (lf 2105537) (lf 1026904284635693080))) (node (node (node (lf 1400971) (lf 8265123215508996046876) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 8486529212276024311894) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195727) (lf 7453223280784909303834) (lf 123710025195727) (lf 123710025195727)) (lf 3342687)) (node (node (lf 1252047977019793426) (lf 1035926877187293236) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12685058221) (lf 8191020976244990836744) (lf 12685058221) (lf 12685058221)) (node (lf 2040049) (lf 909831590682116158) (lf 2040049) (lf 2040049)) (lf 85771235786780)) (node (node (lf 1318945) (lf 8486529194683838267446) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 828744804203675660) (lf 56630687899719) (lf 56630687899719)) (lf 1859763) (lf 981902375839809622)) (node (node (lf 1450121) (lf 125351037141064) (lf 1450121) (lf 1450121)) (node (lf 5839151171) (lf 7674566191972782178324) (lf 5839151171) (lf 5839151171)) (lf 3383707) (lf 8634112137980363456536))) (node (node (node (lf 270349) (lf 8486313016404165951532) (lf 270349) (lf 270349)) (node (lf 9002857885867424759972) (lf 1103478674856214536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206689) (lf 7453277327278972731424) (lf 15101206689) (lf 15101206689)) (lf 3285391)) (node (node (lf 101715094462613) (lf 963869282075836468) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028256) (lf 7231844327605877866504) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906726117) (lf 8191291226307494019142) (lf 15906726117) (lf 15906726117)) (lf 1008900883859898412)) (node (node (lf 6644129827) (lf 119852807913530) (lf 6644129827) (lf 6644129827)) (node (lf 1477224663142154248) (lf 7010483400919983849484) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 2023655) (lf 6346382606463792283672)) (node (node (lf 1417261) (lf 136347495596108) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672278) (lf 855785094202769428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3227941) (lf 8264952078723155656732)))) (node (node (node (node (lf 7158066364012550996100) (lf 8043645193033766928412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 1117024657037197388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16644751512) (lf 6272631657866327261206) (lf 16644751512) (lf 16644751512)) (lf 3359035)) (node (node (lf 10403111059) (lf 1080958476085723180) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 134703463465030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 195719848542244) (lf 891813892295540772) (lf 195719848542244) (lf 195719848542244)) (lf 3219847)) (node (node (lf 1270064574820999186) (lf 864791189650931766) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 4765294659) (lf 891813890416492552) (lf 4765294659) (lf 4765294659)) (lf 8855513644349823500462) (lf 105562176585792)) (node (node (lf 11611185285) (lf 1035933474257207360) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 909828289194442764) (lf 44535388872717) (lf 44535388872717)) (lf 16577847519) (lf 819738700702728216))) (node (node (node (lf 13221798021) (lf 963856087936303132) (lf 13221798021) (lf 13221798021)) (node (lf 12953460911) (lf 1117015860944044116) (lf 12953460911) (lf 12953460911)) (node (lf 745501) (lf 7453376400973216923670) (lf 745501) (lf 745501)) (lf 3490121)) (node (node (lf 99516339658901) (lf 8634103141776224976940) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622837) (lf 7305541231908302716936) (lf 16711622837) (lf 16711622837)) (node (lf 16040911047) (lf 828759099868315690) (lf 16040911047) (lf 16040911047)) (lf 1026904287253135384)) (node (node (lf 103914654638235) (lf 1026920777310175286) (lf 103914654638235) (lf 103914654638235)) (node (lf 55531042054213) (lf 6051198665889813790732) (lf 55531042054213) (lf 55531042054213)) (lf 974899) (lf 128652189450316)) (node (node (lf 1368229) (lf 8855464081656258527296) (lf 1368229) (lf 1368229)) (node (lf 6510223433) (lf 6493947549655459119124) (lf 6510223433) (lf 6510223433)) (lf 17248952545) (lf 1026904284635758616))) (node (node (node (lf 95118293049477) (lf 8412724189696705167388) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 9150612001129799385178) (lf 12282388643) (lf 12282388643)) (node (lf 15101321423) (lf 7010528444612839030810) (lf 15101321423) (lf 15101321423)) (lf 3424613)) (node (node (lf 819738705199775878) (lf 8043645206227906461748) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564735) (lf 6493929528659879837704) (lf 1564735) (lf 1564735)) (node (lf 1630363545429098570) (lf 936856486981271620) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1008892087766876188)) (node (node (lf 123705863938201) (lf 105558753935418) (lf 123705863938201) (lf 123705863938201)) (node (lf 118211393151171) (lf 5903651734897633214476) (lf 118211393151171) (lf 118211393151171)) (lf 2007269) (lf 1008926172627337306)) (node (node (lf 58827831877675) (lf 136347495596104) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 828753600833699860) (lf 14430134467) (lf 14430134467)) (lf 3178773) (lf 7084324429206577840156))) (node (node (node (lf 401417) (lf 819749695819005996) (lf 401417) (lf 401417)) (node (lf 9002857885867424645268) (lf 1103492968507588616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1859683) (lf 909828290536620064) (lf 1859683) (lf 1859683)) (lf 3441009)) (node (node (lf 10805780631) (lf 1035926877187506228) (lf 10805780631) (lf 10805780631)) (node (lf 106115691389105) (lf 8191075019440519381000) (lf 106115691389105) (lf 106115691389105)) (lf 15906676909) (lf 98965375107124)) (node (node (lf 11476983971) (lf 131948912214074) (lf 11476983971) (lf 11476983971)) (node (lf 1486237360156401730) (lf 828752500785184780) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 16577781943) (lf 8043483061248158040088)) (node (node (lf 26941055082509) (lf 1080981565829988428) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134423) (lf 936849887495585812) (lf 14430134423) (lf 14430134423)) (lf 3227943) (lf 819740899725983772))))))
set_option maxRecDepth 524288 in
private def p21658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3602c838c872301641c841b9808a06e20fac05703e907b602b81ec83df015c0f741f180ae07c2300c0571a1107ce02b81f286cf011c1b340e580860392073c04301cd0186029806080cf014c03340e38086038a070c04301c112b62af84ac84f3158413c427f8ac209fa13bc56104ed048e02a812286d3011c1b44365808e0d922f9c32d1a5117960198d1c8633011467e42e5805a07960a28d5481ef16d42cd40df846235d2044c0890bfe2ca2044c3190bca03dc6d6808917062c24586804302ea180c5a580de81132c3457580f300860b240f280891b26037a044c175011217c403f8ad302622b020f2cb8917c207ec046813103ca360c08e40f3808603cc30040f786320b946308caf19820b240ba81e70c1219542f98ccd1b4e31dc6d98bf301ee36cc3c38bf29b670234095811c9b4f010c07e80df000e022469142e58bca0b945864d8d892a007a3c3c0970c4f010c06f42e58bca0c643c382e516122bac301c60301f2040c5fe42e596122bac02186030c020b92301c175011a17c4095807f15f50b960ba82c903ce180c34f862705ca2f523c3c5e506321e1c6c68d9381fa01fc5904d8d82ea010c06f80070112348c575c07f15d5362616982169a47014c6c685f08f0f2c242f2c5e50f0d2dc602180fb01bd1e1e0ec8ccc8bcb0c642f28c150f0e2dc25c1c08318a12d2e04480970be22e0c096812b16952e0e5be813117a92dc60ec808318fd1e1e02180fb01be022404b8d890f0e01e45b8478781f605d416485f10252348c3c38b9f02622ff23c3c1cf060e0adc10a878710df07ec0fc8b828f0f1e1c4378079015e2d2a6c4c04301f6037c0038089002605d403181290be2076463245f18592369c08e45e59956316c16485e5010631ba2f2c04301f6037c0098007011230940318065825204742f886770c0e01940f24319863217942ffc1d919ad17962ff8c61195e330461782c9012205d414281e70c0a180c304868d0d3e19542f286270be632446c4811d01d20bc40ac812902ca31da2ffc5ff184a364c5c7c079171d364e6d9828502ea364c6b4cb7103f635a26c9c2851b55309603c8b888bff30942ff8c1583b2330a2ffcd93182a0a140ba8d4b0bfe1a3430281e303f236de62b81cf18c9364e0ba82c903ce181434685ff1b2636ce0ec8c3499230a146c24c2598b630940488cab059236bc094811d0be219dc30381e702e632440e78cb49b5f00b46aa4319965236bc18c8db285cb0bcc1724db588ee0f2a6d9cdb315d601fc6304db39b562c346604db188e2059a6d7ccaf161301fc5844dad962e01d45ca436b808e0daa6d5c2c902ea36a60f386050d1a17fc6a54b2999a201fc5944da79b06079a586c07f161936962848da38b6616b26c1cd830be10c661428c2f00fe2b92188c3190b260c426d0ccb50bdb0a1461a40d98d3a17b2054c0d90151342e02b8d0a9b3f00cc6874d9d875e13226cdc02d1aad36661d180729b2f0e940394d95847e01ca2f0c6770bc1364e1428d4a9b23133c1e34d8f89661a1c3344d8d8252018a320c69f0c81362e23b83c48d0f1a8434385469b130b2417146298cee18a26c3c6550c1118ee315863a9b0b024406a46218d4218826c1c6770c0d35b602982091ad9360634986309aff182400086550b991a4e34a86928c8f1a843234d7d84a609a26b4cd691a9535ee0dd829c9a7f34fc1334d7982c20c5a6bbc25304cd187e30a86350d36340a2ebc2cd0bae187a6bac3a700e535ce087830102c935c634685fe8bb71a342ed460d8c1a0b326b7cd3f0b0d014601780509aa3151c6a8865a9adb00dc0304d6b82ea06c46b4c1e30bfa359e34f86029acb058418d438f80b20e3a6b1c053005a01826b0c02d005e054a0d8c175036101960fb80649abf11dc0b64d5d80b20e840394d5b8d1a17926acc0371aaf014c032468180a605143404d5580a6018a2fdc69d0bf517be34f85ee824b01540924601812e037a2f3c5e70cee18026a9c02d1a39354635186849a9b015c6a64d4f82c211f2338c6a10ce1353611481f09a9705d40d74d49839a0c6a340c03500c1174e2e986809a5f113c23e461d834a34ba093c055024d17562ea861c8c1b183430f4d4781b60a826a2c5650b0934d669a861e9a87094c6a0c58904d234fe348860f8d42183a69ec5611a79174634985d10c620bd22ebc5d70d1e16221fac56b06ae0fd269ec25904f118b617b82890c5a185e35186168c1b1a8c3064d3b84a209a269cc0d3051122ee45d8443113534de2b885a89a6b1a8c347464f8d46193a308c6950c21090e12180729a67006400d849887ef15bc06983f68c6f08a40f64345868a000431b869d0b8934c6003801b0691081e0bc820703d934561968d149a5f158415b82d104ed04162db82d30b350146020810500a134b633b85e689870d9c25d84c30ab534ae035806f003d05f60bd817d0ab534a602383a906c9349e2c68d258226108a691c0fb02c934861d980729a3f02741f34d1d808204440284d1b812e031a68cc4731a2f0e941e54d1580b20ea41c54d1388f6166a688c3a30795343e0208050833706a40cd801e9a1b0b542cd4d0b845607c2684c17f03d9341e2c3849f1a0b1a4432ec6a10cb9340e2b485889a0308d42944cff84ae0b841654cfd82fe089c0dc4201846a080267dc3b9077a285267cc35706e9) (ReplayFast.packedGroup 6 0x1fc5cb42a3891e13aa107c2250a5e08361d3851e83cf11840e7c3dd086105a604f81228277029409140d5850a0352087c3dd08aa10c207ec0990276048a06fc4f7021d029e0918125014e10c2031c0630be203f40318a7f164201f4040807506aa05a40e78c65039e03a406f8b9f0d02051401a820d0545037e0e780e905c62e7c06f8cd703ce357a06fc0530086088c18180df15a621bc0b2816d0786052423d824d0b4e083c2a48d12839f0c2c2f64169975a33ac55780e90616073c62080ed181a1a040a2820f041a0d640b441cf98d6073c1728cee8c53125c6c646078932156a151c2090f21079e0ba81e7054517b60748d5e85c72cdc61a41e782ea0b240f386070c520bc417182810bda2ff4313808d000e348a59bc0ed17f92a860178d0e950f088c12646758af6169a197c331065e156a2fbc2d904ed03f603180fd0be3075466140fd80c62c8403e808101fa3144635853708ee0f322f3c2850116352c2f380d481fb2c8403a806301fa07545cf45d9822605b207ecb2100fa018c07e81e506a90c3e6d08cd681fb2c8453f806301fa01f4187835583aa31fa187c081061e2ff4675822300a6197c18185f70bb2008c0268675186a2a8467182ef06de0a6414a85f119b90c3e18182230bee17640e7830f004601341aa822300a6197c1818675150e30fc1b782ef18760a3c14585f18072176e195834886ab073c33a8c40861f19d45dc40fd9642020403e8a7f02ea03f46418bd5191e0b24046802303ce18142ed8d710b920c7402681b106aa12bc2f88c8a81fb2c840408a7f00c603f40ea8bfd011a008c59b8cd686130c3c184859a966f05d416481e70c0a176c6b885c9009a06c418e8355095e17c467142e582ea0b241728da68be30e8c1b340fd82ea33bc60682c9011a079c2f886050252356c6488c4101fa33aa598c20f1aad2c8603181d703aa2c82594c5110b4d2c3612c8276961315e42da845d0b550a8e1518b9e81fb0c2c07e816485470a8c5fe4b038a2e169a575c4f515cb142427746758606088c17782810ce92b4e02180728a7314e4299859a958316dc2d44a998b1a108a08ec2c9023929fe03181d5196921be1118d9680cb05cc0f1806503211e4606380cf013609da351c31f06b50226285807280c7018c0448ccc81bf010c06f408980c60224661468d86560d32344c2311a41043e24484f08113018c0448c6480c7018c344868d172a043c03b8c76821f2e540878075162d043e1808b95021e05b403d847719a91a8612982ca8d13018c0ec868d195e2c5c344807d18ed1a266308cc1039e07946178bf301da1a2234ec0d71a5a172a344c69d0cea0a041808a990d420524344869e8d43044c0b2469f878e14d629a85310b351a760408cd48d1b07643468b0c839f0c0407e81cf02d91a5600e834a8d1b07640448aea8d17163420f4679817a065c00f408981060222108c21105dd199e05c85e10b95022603f80888bef05d42fd81af05020bba261c40d09850d7603682ee86b311e42cd4089811201e456081d9173d086631d835c811319e40448063010e063c59b8b2101d20c046af421385de15e4108c2310b4d073e1468666831f03a434140898112018c03c818f16fa2b0410881cf173d084603c8175042a21bc0f186051ae206bc1408b9f060235cc08780510431063e33c80630112354c0c78087166e2c8453f8301022608441098d1302d9063e0ba8b0303f235ac0f186051ae206bc140818f03ca2b4a0c7cb0303f2078c30285f71ab612bc0438b37011a009c59085c9031e0c74132868b01fa2b9406b83f106b22cc41d1836a8d170c0416384d7078e1a2603882ee8d0b15e42d34683805a343a10cc79102a6166433684ee842b08642cc82148cf32bec0ec8c7e842300dc108814900c119de00c80a104f206aa33acd4b0bce3612337c23100e519b611882ee8c131944304466b806a0182195c32b0652156a109c0370426355a044c0891611199e07282ef046217fe2da857908ba169a044c1d9196901962fb860480c70224031806518c23304668817505920b961408da8854704c42ff4065854601945c742a380c605d40328089050235a40ba82a303ce078c16481fb17490196031808905020b9403286671619079601a81e48ccf018c04481750502199c6a585fd1ace078c0fb81f91ab2329a333c28102ea352c2fe8d6703ce078c16481f703f2356462b45ff811a17c2032c06301120a0403282e599a231846d58cc0854718146b881ae85370a6c2a982a280cb30540318089050205d46a585fd1ace079c0f181f90bfe0b246db4063995e30946578b0900a6316c65e8cab059232bc041802d18de018c1728be1011a0192261c0470985197e0238d988cb31a5433546358d2a197a305c6a10c15172634685c88bef1a342fb45c58d3a1712319c6350c65185631a86148ca31964328464b8cb2192a31fc6590c7d198634186748caf1a0c336463d8d0618f232ac6830cc1173e35185ce8ca71a8c33746458d46199a315c62b0cad18de32a867887b719dc1ed45c78d3e171a2fac69f0be9151e34585468c131a242a345cf8d0a151a226c65308990f6e32283da8003173c00045cd8b9a00022e5c5cb000117262e480008b8f171c00045c58b8a0002301c0570c6d081e02b8206871701641c5427b8ac209ea13ec56104f9)) (q (ReplayFast.packedGroup 6 0x1cea355c43b0ebd072622281c887ef062c6bb41c98392016402a86ad0d56110421c86b70e8e340c6b38435086e1a3c3a2844f079e193c1fb46bf8ea2037c3a746ad88821b5a355c05300aa3562353cbcd178204b45a242858d22183c6be41bd858a1d4c0de82850d561bac15b86e905861a9c12b85690de202cc6a046ab848a0b4c02980570436085427c84ff030e0adc35585890d2219743078d770e162f0c38446ab8a7a15a437e87171aee127c354c6550c250a1616282850ea5187e169805300ae092433042ff80a601540a941bd858a1d4c0de8285850a1c32164c2d500a601545d9428585860adc35686ff04a20a1436680af0c3e09a2142c6ff04a2014c02a82d51a061a443078bb104d106f668281bc83ef1c540e4c4410e2106f615b82c303ee034402c80530026001402b801500aa03140e4830b06020bfc14281df0d520b245b38c55037a06ac5b180df00ba1cfa164c013000a031402982c90e062d1c0fd8bee8d53077c0fb805900a6001402b80150dfa1aac38c80af01be2cf40d587170592062c5c0428586020c2c0098005018a014c02b82850dfa1aac0578b410c230174387428580260014062805300ae01543088b8b0e062d040ff8baf17ce2f6414281bd17b918465b28c0f18ba317c14281ff18b206f462942ff80a6015c02a86cb0d92095c17f86a9059e2d9462e862303fe18446bb46a983ee01640028057002a077c5b386e318aa037c0d542ff8d4a059c02c805716121b6406986a903be0b2437180df05fd1aa602c805700aa30ac6d88435185a10ac36d42ff8d9207dc029800500ae00540d586e103162e0464a41c985860adc162875303921b2c36487030c3e35f20e4c0130586001415b80c503ee034402c805300ae005402a8b7303be0bfc59e81c9169a2d7c07586c30d52037c0d586bf03162d8217fc2c3056e004c00280c516e6077c02982c902361c8c17f82fb167e1d843824b3f989611243a847618236004c00280c516e6077c0fb805900a6015c00a8bb70d7a037c05781ab0ec2062c5e4812d167d07260fd81fd026e311c0e48c42967b014c02a8b3d03f607f45df81c917752d8e5a68b63050a2daa5c5c05300ae2e2c0988be29897016402b8055086e10d42aa84f30b6e169418b4bcb8d22183c6bb4b6780a601540fe81f916cd2e065c081fb19352ef602c805508b210d25b9c057177a2dcc096813117952dce5de805300ae2d040958b72976f312c3714bb382c2054239dc73b08821cca5d8c0ab02a52ebe5d98baf06022eda381cbb10e061aa405a86b68e0702c4057870297631a9436480b30dad2ebe5d78b3b025a2ec25d9cbb305922eba684c56f1a711d4e68286e708921d4a682c2d500a6004c002805505860adc065815298ab014c02b805516c2314c0fd8c54988b16dc2d544b98972156a316c2d70c59034600980e70c4e03446828c451a4210fc6844d698ba614925e7c2d300a6015c5e7466189fa086a312c6610c49342620a86e69a0b004c6b380e6988b10543b64bbd80a6015c02a8b65188a04dc5de4c4b82361da2572c05900ae2b925e7c24504352f0e241849e8c5b067410e440b8e462f0a068cd050026189c068810301fe03e46908d811ad10346009862701ce102c07c84051ace341406887130c5a16dc12b8b7705be16aa5bbc5691ae11c8e6848bcf02622dda316cd051a421b6c389856904ae0344034805305de1c8c170862d0512342416686210c312f0e5e18c4a9b03046c6b9c05300aa31245b48137178135c614485890baa1a6a5d6c561175917160ba85c49ad310ec36b4d6780b201541ee84369a43004c69086269ab30b540ae81509a53014c02a815f02a118b62b4825705c218b2691c05300aa0542682c0130c4e34143668d2180a6015407c80ff02993416009862701ce104c6824c3585a630d2689c5090a752f0e5e1813716d53426095812d168d3416222871c830306040c1855a99fb355c16d8d5499df01e40418ab699c7030413f4cd797fe0dcc5fc4cd587620da2668c53707460f1a101c221040633360bc81ec9987088c18182ee806300c46874a678876299a660c4831a0d297e21d8a5e997b34142c3473d89061282397c72f0e4a0cfc39e472f86820cec3974caf887a27ca655c43b14c9282e2238a0a994f149c648c5d30d2d323e5578d0299170e2c27944c78762169a198c4010662169c26383669907088c1774c7f80ae08a40394c779aae13f41e440a5814a049a637c5b50b4d31ae248857f0ab5319604f80e698c310041d7c3af06d116e61d485b898b7096416c827898af08a41774c51878e11f261fc481093d30d6122831a85830b04617c0bf04f130960ce8276982b16f42cd4c0d87ba10ca067c09902450326067800701912ff627a859a8b730cb41b343518b72166a135c26b0a8612821a3c34700160d425f9c039064e0d225f0c61504cd2f5615c827e977316fc2cd4bad85a2166a5d2c25904f52e5e1688278972b188c3088d7c971f12242754b8982c20c525c1c5c104960c6a5bec5c10b3514fe29f826896971234245801e8a7f14fc2c44b378aa210c211ec23d00e52c86289851100e52abe6c082f694ff055c23e46818462147a339c2c3063517c612982ce8bdb1a4c33944e3848a0c4a23dc48309c511861d6851e86ab014c03942e580723552171c08100ea) (q (ReplayFast.packedGroup 6 0x33dc238807d19191c66265871908da11c403e875d808e004400183490eb332141b88c868e330044001807d0e320dc41a4874999ea11dc6444719808e0044001834919e51c1e08686478e961a7a265c76f15a61c643ba8ad709961dc42b285850d22183c323875906de108c3a483ef0892151436e8269017e1c1a3acc7190ede2ad456984cb0ee22b5c1ab875900822c943a4843b08c61d72265cad715a61c643b7806f008200440018b29169a2ad41a684cb07961dcc1e08b22969b1dbc56b8b2900de01045a68b1d06da2d745914b4d8e322ad43b74b298022000c5b1837100de011c26783cb16b22d0256bc76f164e1c6402380410846043458f875f16511bd616d86f48e731ce41a583b909a61dca3b7cad7008e1dbc6048b270ec11dbe0238ad7181611b45698ad7076a01bc1e584d3099e1dbc3b887190eea15942c286970c7a0dd419f874895af2b5c5af873506e22d345ff4b5f95ae0dbc1b88b5f08da11c403e8bd696c713341a64b5f980e2c9e008800306912b5e0208ad7164e2d7c2098acd16c62b54693808515912d8e0208b6316c92d7e22e8041159a1cd456a8041010a021c5648acb061605b2593c04115ae2c9c572804108e22d7c5644b6b8b0a173c3474b2780822b345938b6582262b22593c04115ae2d945934b678aee13225b2c04116bf11b40428ad495a701bc020846b077e2b4c5af83c515a92d8e020806f079614dc0418aca96bf11ac5af4b618e6a2cca5afc06f15a60f145af46998c7e1a625afc041077e2d645914b5d899e0f2a5acc71915692b4e38c8ad3156a2d62136c60f04d92d6656983bf0e6a2d360ea807f17e92cf6089873a95a70efc0378ad3078a2ffa569cb3d02122b4a5a3cc3301de31ea5a0cce5167f0dbc66f4b3d877e1cd403e8c809677052c0304b2980de011c1e28ce4964f1c6420c4ae995d2313c0988b7a95d304dc0958b6e95cb1c642104ad38e32108a253c4a70b352b1e008800309f60d2a55ac10d08452abe240849c850b0a142c547818e3a2b24558812d158d1c7638e8ab702622ba238ec13702562ad2251c18b09451c6e27a838c8e331c642c6871d008e010400880030f022c7c38d875e8f030104008800306e20db43c0479b8ebe2c7a3c0c71b16391db60208b1c8ec3011c3b0837106e6300a3b0c04700822b441b68ace8e9f010c020874e8ebf0dc41b98cda8eb7129c1a6475389fe166a0fbc1f7187d1d3e3a1874f159a010c020875181d62b823a7c0430e860104579474b801a000c06382d901951d0e3a180ef01e22ed23a1cbcd01da306239fc0ed186d1cee0b682d502cd1cd603783c48e5b05b40b382d50e4701bc29a83ca8e33163438c46c18c1e09a2357c6c10d5e0d5c35c471d8e521104396471980de004400184d707961c6438dc4d506991c660208b23008e339466f836f0e52135439746098ad618241fa46bf80de1afa38bc5550ab2061238acd2b06cd1c4e1d883668e1f123c279470d8b662ca2385c32707151c262bd85a88e070cd42ad434f807a0d3a37fcaaf0b151bf60a080ce8df725fc22389728dd31bc43748563177a0f7422e85ff021e0eb437d840f0d9e0cb428a838c8df71ba42ff83ad161208c456946f7875a139c19a838c8de31bc421e843b13e91bc651986eb888e2822374c567144e111c4ff46e7822e0b32354c6a90dce1e0405988448dcf02bc05a87be8d531e6c3fc80b111f91936348865d0939192628785418aee169a250c5810ab509ae19f826b07de15042a284a10d5209a2135c6490c9a195430a826a8dc70cfc370c48309391b7e06d85810d9d1b661548c5a8daf15ec1748c448d9f0f7421885b9081d1b3619e849c8d8f16642c88d788d7b141424284de8d6708cc29346a599c22c9c1b78ce88c6b2c1c658836f196518466548cb509ba32ea215c6350cfd0df6241849f03ef2f84332406380c600520e4c37d19b9018e0298057048a067410a405d833a09fa00ac01500ba1c7416486cd08921c6a02ec4410e3500560fb86110592072400a86c708921bc200ac1bd08220b2406880150db2017437181df00ae105c35280d31851017620886d900b2005c002805701be1b8420b86d70d4a1b3c1a680d3067e30ca00ac1bd002a104416480d10d7a109408d805500a62da402e8013000a015c20b80c71ae611dc2388c6900c61cfc39a86b303be034c6074063800a343c02c801700ae015426d80df00c60d3439a86b301a610aa35ec411059203440298013000a105c0638bbd0eae1d1c39b86bd00ba02c40698b3a8393184416481c9037a1bec373805300aa1d0c02e8bbd0eda046c5b446db85be16a2369c2d104ed1aae0ff8b8c8c2318446b386d30d561d2a369c6111ace110421c87468c2318443ad84410e891b2e1dc85248857014c02a86c90e6e1c9c2158ad9182e0dcc60946c98d922d741c98b588d930e5c1cd8c3c8c2318441f882d500a601540a8815d08351afe29683ca802b01a400a84d10371184630886f708821bc2308c06b00b2014c00b800500ae0f141a486110dae1d2c399872b00ba0edc5c88ba903be0cf435f46118882112436f41f783ee06f436482c90d96046c30886ea8d932ef4389461180a601543088b688d5b058c18d41c983921ab436486d308961cca369c1c90d5a1124364c6d7088e1b4a361c4f515c91ab6164874b088e) (ReplayFast.packedGroup 6 0xc7c01440d580820352036c04b0bd218dc1ba811301d2003c020806d0d7e0c8c01480d595ee01160418b128053022c022804100521b545778af501aa178c2e3817103a22bb236ac02901160114020808316222c1406a85e30b8e05c40e88b008d7f010457d8083162d01b61ba86bf05f601b2368c0ab00821c740a686d506761b4235fc5e90d6203bc020855f0e5e29ea35cc00319f91ac602585e9008218dc06283750226020c201406d80da0acc177463783aa0dd22f4c3750226012c1b785e900fa18dc3a086a580fe07546394637964e01f4025836f06ea044c03a8b788bd3012c1ba811300fa0dbc3ae452187ce156a283c33b0d610dd600780ab06ea1d3c020804b0086141c57083710d5e1cfa283c00f06ea03b4593804114f2003c05583750e9e03a4025876d06da2c8c23b872c86eb010438f83751646012c1b6874c86eb010438f8b270d7217a42f586370a0e2bcc290846b08da0dd45924521808201bc1e5853701062c3a283c04b00820114583806f008e11dc1e586bf0a421a9425885068d7301bc6c580410e3e003c0218ae1011602ac08a80d707e22b9402080430e3e2b84025800f0156045435c83f308da2c9238fc07f00ea012c1b8836f0e3e333c664874117251c7e037871f0a6e0f1a38fc04700960dc45938b4088a70fcc06b404b808e1c7c02584530d5e02046724741899601bc0018cfd0d3d1c7e02580810096114c02386af03aa2c6a383c23505f11bb608985d902ca11e40a4859a88a7011c2298c7d0dda075463a46ef8006355a376c07f009514c61df86dc894b00340a1812288df0f44304445380fa012a185c4750b35012e0238041000629f458f830b15f2012c0428b3300ee2afc67e84a4809701040238b1f06162be439a804a8617011c020846f16c2176402080470616114a237c047008211dc59981d508a7021c58a404b810a2cca007c06f001e0f140258b27008e01042298b1f163a0db45914453964e012c377800f021a2a62201c04700822bdc57e836d15f1052e561836d15790316589836d1631003e0258b270806011c020800f0296031457c8ad108ee2ccc0f2807b157d031602080c5159e2bdc23b8b2d03ca01ec55e40c58082114c23b80c503aa2bc2062c04108a611dc564810d08ea14c41ac859b018a33ba1acc44f0b320d62229c36d00821bbc57e81e51586075403c8b188297003c0258b27008e010458f8b1d15e60db423b8b22801f012c59380470082003c53c8acd163e2c741b68b2300ee2aec252877302960b5c23743758082011c58f804315c20fcc3158452801f012c5938403008e0104298800f15a204343a5837502ae113c0778041008e2afc595847d166616442e185bf073e07440ea87410e3e087c58a82350dd90dd60868157089e03141ba84a588ea12942cd40c5818a1dca252c59100de2b4c1e3400f8806113c0ab8b270096003c2c8847d0082129437c8ace894b0434201844f02ae003c2c884a508f91be603783c709f61cba379c04300822b8c1b68ae6801f2c9c02585310806003c07b46ef80821d8456a453180820034001856114e20434065435980de16442ca869f08f9041e0378043008229cc571836d0d3e2b9a007c0430082003c1ac8ac4801f07441f9844f000633f404181d50b3201b4020800f15962c4c5808ab9021a031408381ed0e0d0d66086874a820f1bcc56b84ad0dde0cfc37c40ef80de1a7a025c04b0a6203bc083847708ea01f41ac446f801a000c0664359808e2f4c63e8a8f021a11ba083c06f078a03be29880ef06e6012c5938403089e011c6728c090eb604342c6842306ea041c1ac453181de0dcc02585311652011c3b88c088a6303bc1b98b2700de011c2988b4096531634086840300de075459485310b22113c23e8422965303bc1b9804b008e1abc58dc07f19a51abe23b873481df012c593804701de020467843758b6a11f2077c735164e012c0238043187211dc64280ef076a336c601810d06ea163431e86c50c8f1a5c2c542e388a218ac2f5404b86e20dbc593840300de010c171864700961ae435783f31b2230f2323cb2706de0dc4323810d06e20dbc593806f008e2d041e3807f0a6e3322171c37106de2c9c03780470c8e0b8c0868413078a2d02323c06f180a0f1c29b807f17e10b8e252837106de2c9c0068003018e0b8c03e8c8685c70dc41b78b2719be05140ea82e2894b129403786469617077c67f4ad7808e010c2aa854f081d2b1e2a9840e8eb72aac1b98aa4818b003400182d705b6031213ac06f158e0f1a0a3c75b0b35041e083800d000609d40a380c495a7000c67e8d57156b13f42cd477380062cea3b7c5690e6335bc69d470783fa2c2a265c0110006157c1a6440389960104383840308da11dc5928aff0082020c0ea8b1a88071c1c020877308062ce41b68b27165d100e26587070ee611c4201836d0e611d365938b1c8e630104593808515ed129600680030ac2032a237c74b0b35100e265876f0e0e010459180410b1a0434540846f001a000c3a580cb083e166c137840307f62c9c2ad8b2d094a1cbe3978731067a1d323b9c707008e01043b98b328eeb0fc420f47738e0e010402384cb166a11c40428af88e3313a40fa470789961dbc38387188ee301bc298c531078d1c1e1b7837300de011c3b8846d19ce2ab43834771808e)))) (q (q (ReplayFast.packedGroup 6 0x8ac1ae4af18b620d741d9847895df00741f349ef888627ba576c6630c7e0de2511c4d715d91efe49f87bf01a6288a576c5010b352b9e281844f0e5d2b961ef819a95c716dc13a84690b592b862bb85a895bf140c16f835c95bb0f7c35a4adb857a100a56cc3df0ab52b5e11a85268cf7191433d4a3f888e284a47dc4410886239a476c8fb088e23b250aca150882110c4fb4a15947e111c50a4ad587560e3217cc44313e5056e0ad82f895a7355c0a94a73801200741a447718ee229ca4eac9c1088627522e8c2350ba11236070829a833312340cc84ac871f0e3c568c3ab075a1cba567c4850a0a1382565c16d1a4524862c485690ace2482564c16d029d07be11081ee958b16442d44ac3864e0e32560c697077235a255fc3b106c91cbe2d8872e957b189c20742418482076a432c0ab1a7520f655e883d0886219255ec44b088a28523fbc7f70886111441a4821957a266c2258820957b110c222881a8fef2834225885e8fdf1fbc476844b0fed1fbe22184450fdd2ae621e882c956f24a421e893a892713f42494a2b945610e421f8842945728ac22288408ba317442c34ab5887a2652559ca2f087a27c254cca2d087a27ba547ccbd0dc12a1621e89f694e729cc21e843913d929ce4f58443145529c647c843d11cd23be224882291d70f445294839889220e244dc43b088e280a419c4471065215e21d8447140d20e621d844110ad20ce21d8896906310ec3b9434d807e0d323bcc25116d51dce22388ea8ee310ec223844114011db622588948ec3239c22587f08ebb111c41e475b888e22823acc44710711d3e22487e08e9b111c44d474b888e11243f74749888e23ba39fc3570e7d1d0622088048e7f162434b865709651cf624085651a0d1ce6128856d0b9d1cd62bf82a08d771aec681472f8ae2169a396c44b13dd1ca622388348e4700dc030471f83161c7612882668e070ccc38146f98aa210ca379c6f30dea20b422188428deb111422589ec8de7111c220844910651bbe01b8d548ddb213422589f68dbb2654225881c8db308cc10b46d5866a1262368c3a1075a14ea362c3a107191afe19683a907191aee1288d3e8d7314b42d346b58af2156a358c29b0202076a136c26d0b111abe156829a8d4b0b4c253468b85c2323a33cc5b108f119de08b85f08ceb006c00580ca8c9b15742dd859a8c930f7c00f46378b6a150211ec23d0a7518ae2db85a68c0312142b28b6a8beb34fc2c545e98d26162a2eccc010a462ffa2e3ccd7159909b613686908b7f347c2ad453187c2156a283c0b501661de21a8c55d06a113a62df847c899715242cd44a78aba3052252c3570965124e124806c844f000c394417f82fe089c0fa44798ae216aa23ac54504d10cc6203833088a3068c33c442f812e19da077c56701dd100e16c8c2e85830b6416042e38b6e0b8a1f8c4f7171d081e1148206877f02fc36c43758b6619221aec5b11a6d0d661138600863f00dc0d5430d81fe059a17dc3b3045601ca171c2e90e1109d62bc8ac0835f32442c541938ab20a820b8c3ad045613a428f414b88c630320a3c5b50b55041e01d80cc81ab10ec06a40f586821cf2077c3d107f10356224844710610316017809701ea031a037c493003d01b62e0853a809719d4177404585b616fc55a402982ba0b542db8314802305c40d781930bea17f2007c565090219342c340038086010401483750096004400180c5001e03540378a7315b61abc022814700d901be021806f0022000c1b78371020e0f140368c1d0696011425340d580fa01040148043001e031402580d500da2b9c1df801100061ce206ac041008629cc391400f86ea031459e8043008200a4025806f01aa2b6c00783c515cd003e020802900860dd400783bf03a22b740ea8adf01de2acc25286ef15b20b6c09586dc81df0efc007813703fe1bd429840d5967a010c1b8873500fa3072062c0290096031407780d4820f010c2658a8481df0dbc23b804300fa306c3a08075169d03560628043008200a40258a7301aa0c2c35c8ab30086010401480c508ee01dc56d40d58b3209d408340c5809600a4593806d80861bcc1b78371187900a60258047164e03141b7837101aa00a4077875908e201b43a440ef80fa0312014c3750b1a00a421140d58d5e0314025836f164e0dd403e86a480db11ac00780c501da012c014808b07e6114c2f586b50c5601b2062c029001e0dd4020800301aa03ac54c80c508ee11d42368aff14ea075457883590b3633f4020847701dd0316007837500522c9c06a80eb15321a2c0238043080611c406281138a9a152420740c5801e012c1ba8029164e03540758a99080611e408980410b36075418380c50dda052a089c04b164e0dd402081d5018a044c0a5c0790295044e02080031aae13fc3978087165903be03c8ab681ab00a41ba8a9900520dd406a858d0d8903560148583083e00a4593800f0116012c35a80d506da10ec1f8846b00821aec22a8b2f05c6114a06ac0290b161a5c31e86b50a0e0de2036c43b08a1011618685d880532c9c2f48375001e012c03786370d6201b41e280e90226035401480450e5e03bc2af86f9061503be0018cfd01dd0116020804481df01bc008838d07160bec2cb872f0da212241ae842f051e0a2c2ad40d58082000c53a8af101de33f4677402981aa) (ReplayFast.packedGroup 6 0x28a5b4c04100e52d56247833496a307645a24a03972a086225ec471081d12e625e84b88fb309dc69e803b018d1e1641a877d887e280a353cb690d4d101e3a1877d08761dfa1fec40707fa156a3bbc77703fa07e45aa477796a207ec610440b88161ddc3f180b30fb11dde05780b110e5102e3c58777016a1e12179c40b05e62da45e642f385e62da45f64b47968e2c726a8c45f0e1917e62f085f8975b00f40664725975a0b5406442278006089c22387249a6b112422589f08e8f02fc17f47379a0634d467f462d80a6015c31647338e6e1d1c21e873297b707f40fd8bda8e1f016402b870e8cc3014c02b866096930f5439c4ae995d22d226a7c069002a0bba6a3c1df0d55138e16984e2837b0ab40de4d3f803a006c1314d39833a2dba1a8c4fd06a134de69b88150882203a69bc445089225e221bc123086d34ae695843f0876203a695c813089225da342c05700b2037a134c2d7033a085a12ac4630d0902b612a80ad04d1349e2af854b0a92157426c81c30991348e26484d89a43187c00a4d05810201fc54d42678a86099a67bc3a1078d33d66a8849c962f058c58b4cf38abe0d1a678cb210bfd33be233870c8ff7213405987fa946f110c4f849ef93de28da674c25303be0b3a673c4f9091e13b236cc1dd0db12bfe11a8afe99c3026c00f4cd78b6e0b4c17484e299a7033c21b4cc985be0b2a36dc2f50a061b6a34ac0090d29331e2c1842298130ecc6044cbf8a2a1cba488c3dd066521de43b88d703be244265ec59902a132a61748b210e1121be397886f06b9312665e86e296d332a46248b689977026404e8432995f0a9c5864ca9826e2da2652c51f076616aa626c22b03e92dd62db8c070b552db65b6813102562de25b6cb6d026e31325a4cb7516912f1e5e2812d17a12dd65e9812d178d2da65ba812b16d131260988c48994330e429445ef8bde047a3f3c43d0fcd327616a8150993706040f64c9587561c2a649c1810c052b0e1d08ac2991b001c6464c9184ae0b32148c29705220c42646c01b0695322600e801b04c60caa1d4c2db09f2193204fc09f01c1032e01780ca86d70ea4196836a988f13dc6234c878d06076a642c4fd1b1131d66ad85c907ae035a635c459086531a604b80e28d8302cc3604c5f82ba0b5458b403f807e06aa62ec89918b3110444a43358aaa10cc21b833515a91b461d5838a88570ee419e852508561272285c6d10a1613aa1adc2d106b5315616881a506b5314e1c48430989f0a9469e435b854a2c320e7c463039d07c6191835a830707c40f6818309d50c1618282fd0b35312e2368b7a988f12242764c458a1213b2621c1170433094c16640018432000261ec621059530e66488586985f094c2e74c2d8b661c22143c25705c20a1a615cd55043d2dbe16c8b6e9457170c6a746f588921bd241cc839145511e62d8847885832e2c160423b847601ca602c5b51809309601e8d31018d11e62b885a7046211e260ec2d71849306e2bb851d0b51250e10785ac926b250c2238934982f140c2924c1585ae166a609c03d0691303e12e8278981708d457f84a2981308940394c0785d601ca602c45908f9300e02a8059086d300616a816117051d463a88999088e269a39bc43b088e1cda5fac5570a9e0a7a0c2c1b303092fc616a816102a92fbe0f3807293ab27542208447138d2ebe01e80ca95b30f7c19b4acd8b022b620d4c1a9175d2ad622a8c0c8ea310ec55a47438e862bcc3a88acc97cf07e417a45318afa14c2355ccbf0d56324a5e0c05917812f8646e843b11bd2f76220844313292d860908b6089430f742504221844208942764bd7844207b25ccccc7173207fc64e4bc9813e189a5e0c327003d2efe03881ec81af022c06b4bbb8492087a5dbc22903e92ece46d887a86670ccc1c54ba981c20a82572c55f1762157c5d48ae4975f0b645d74bb184b21282514c3e5024228a456a8436945310c4219838d024234aa475ca2911d628d25d7c19b171602f413c4325864a2e2a489c2a10147028c2ad48db91b6077c4894ba98b0214c25c8c4f10a1a07b25c7c0bd003d2e2e12d825d003d2e0612f8261003d2dee1d283c496e716046a340db81b60a6a5b7c0bf04fd2dae1dc8cf88137026c04e855a96cb098414e4b638b1a337a5b0c3e508652d7e1f1838c965f004c5974b5d89061b325accc65029d2d3e0d982a0969b324c65284dd19412d0624184de967b170c59dc501175920ce0c58832967310ec496c4471259191e0c585f58bea150c3234b35914a2cce21e8894964f2c6413b43d387a60f444da490f86822c9a480c43b121d23ce4798447120129c64188a70965f001406582fe965b10f447c44a58a0a1292503ca07087632ba503ca07088e28c2595c43d13d12ca60df82a0950b0aec18a4a0b941610ec5424a0b941628d2593c33f139d2c962c68c32963f117c2d64b1b8b6a2c842d34a2987a60f54514492f927a111c49744918882110c494406f8afa156c248806e8c8f191c24f4b19832e068c00f4b1785862e0a58ac3df18d52c065808a36962711044f746478caa191a588c4670b4d2c3e0d1827c8ef315a43bc4b0586820cfc4e64b01888e2832135c0b304d52bfe332865d0c6619f417a8adf0a4d288e2d88a2295fb1c7c4a84afb822e053a57cc63f0cc5056e11a815a95ef09440c5837c95eb)) (q (ReplayFast.packedGroup 6 0x9fc02e817b0b890136026832504fe06740bd4325864a01322f3c471042117762d48c090b5501360018bff17420134651827f04f62e9416b82d104ba096c0918c67026217146678bd7198a07f43ed87dd0fbe0b84076cc8319b101365ff804d186e171466782030376331465b80ed0bba179c66c45dd8606088c17782590af60a82076c1cb01d9171603c8ba0809b3204026807717410136026832585ae000c033417b80061c8a026cc81000609fc03b8ba1006e0674030400380063204192807d1645000e19282d904f2097413f812917fe0994591802302f630dc076808b016e177c2f085dd009a01fc03a8003199e2e8410181bb00a6331465b85c5163105ee62d817b01fe2f220bdc2d904f2097462d8d6918b603440218bff18ce023401182d904f2097413f817b0252099405b85df00ea01fc5d08ccf006e06ec101801f196e33142e2c31d0b890c9616c81d304fd0a9636b82e9054a0c923dec2a718b51e760d08d908f33061c6bb46cd89021b323c1c1eb092e0612197c57b08b2051a130c32f099102a613080a88eaf217c21f8a588d271454151415982b21e0c16d88388c47014c10a460d88762172066c01b001603322f4c79d087e112c4cc415988260562109c45d0425067e0ca819f003d14fe6988bac816b36a43de80b50f31056630684110f060b5c2c987570fea11240ac82df161105660ac87bd0f8a1e9408d82190bd2188a0acc159015e14fc318c43f146914fe17b862f0c62183c349853e8feb112448287970af211742d581591b791d5e3c182db05ae1d5c3fa843b0fe11d5e16b841105b61e0c3ab877f957221023abc46b087621743bf88130eae369c6a1460d8f060b6c16b82d30f3a164c5f08449134e1eb44af80af0af211742d58253023635f416f860c8f3b207c21d881c8f070b6c61840b18f061fec05880af12091e0e3e28783016a1e726f0c4430896218a6ebc2e1192131e62cc84ad19e20cd2618c3dd0b2e164c23182551bb2375a5fbcbf718f203ac6184ddf838605fc10a4ddd9b5e076a6edc319037208bc6234dd98dee10c26ebc3dd029604ec35a4dd582462ad26e9c50904a9131e23384c69ba302840734c8b8a2a322a28ec3bd0a392d4e2478b528a1713d42854a29803228a20d7c46b035d373e14b89b88a1b16cc2864d39857a34e266bc2ad19ad32161248c8481f703ec0b64c4589ea31125ddc4fd177530ee2da8c3a99df15e4677491384c2244a5c8c4f5172128a60038a28885f001c2174bb18ac22ec25ddc2d3177505e60bc86029b9b00e4193834a832715440c9479b8f3633926e5c2e11b8937261568d7b8b6e35ea386c4650e192bb6366833d15d9371e2c68c8086a30b6c1a84dc584ae34226e1c1b5036e147a653cca70b0d2bee0558afa9b8306dc3574dbf82be11f23a9c55f0ea536f616f86fe9b7711643974d9985a617046cc4db987da003a0fbc18b03ed36de03984650a2e18aa5a9c515054613cc27c83588eef15ec5d4405b80b61ddc5a94dad83b636ae11681b89af70c942d54ae584b22b926adc2df0b5d33c627b8d5a992f095c34346df88c61b7a133c18b0cba183c133849e960b2c144ee833d13e9313e05780b31039151e240856b0a8d2a162de82d1150930ee2bb845f184f146c2d343258b6e0c4c60485a8808f011c1924c1f8d9230ea5eac2d90c99016e02d8777183e07fc61341fb80b607ec355432f865e0d9252ec0090032031a472c8e511c20d044714a5b807a1a32528c1ff03f6325a500c2b90da5084610885aa937308b417749b587420e2a324c151006a053a312c1df159d027604e864889c3138431282ca8d4b13e4352494f8af216cc2d4494782162a82496c2bd16dd143628485a881131434044476985ae2e2c13e476785a22f523b2c2d106b600ec62742a984b20aa4060827a8eaf06bc3b8475582b21bfa0d7c1af0bfe159c2b489470ac616d42d485a70eae1d5422f82ed00e51d8e16d814e8a7b0b5c0ce8cae8a3b0ee4500450f85a209641ad82a51af60c4a0d7cdab0ec6143c52e81af0ee1137e1748b08835f146c28e81af0ed21d9c03941af8ad206bc26f853d125a24ea29ec45d0dae1d4226fc1af0ace15a44a389b505d2137c5c48dac89bf159c2b482ad128d06be28184df076a06bc29244df8a061d9422e85670a7a162c34886970ce2174c26f8525072a27e23b2c5b50ac6051c23e82df0ec91d8e6d585670aca15a44a78a5b14a216d422e8b090dae0b7c11889b90ec6147c1d3847d0ecb055c37f47638aca159c52887630eca33c26dac9c51b67111c4e94dad909e112c4fc4dab8aca14545178565140b111c5024a5d8dd229726d4cda7108202bc47c4da7816202cc3fa4da180b20eac03945918b22166418940ed986e2ffc0768b229713170c16a8b889b3309241894c158ac230526c9c5050a49364627f84ac9b1b140c62346b389f2339c10b85030d652d665ac81149b13155c2a7829c9b0b03a4064874296fb0b545be4d8185aa0c5a6bccd5700161b126bac2d1189d2d0e25f8cd495632ac45a14d73808e01cc00b83669ad303a431342b385660c426adc4890959356629683a7078d355629683a71b69308662b85b70a811c661158718979b11b42344b51897e31825a2c2251ae906060c081f4956301fc5a88ab096872d0c0ea8b44972b0cbc1b340a38142) (q (ReplayFast.packedGroup 6 0x19ce2f984c88ca330f4348461b938a000461b85338a66275230cc22705aa16cc3618bfd0a921c34603850c8a67089c16a8459177a28ac1fc80f70a660f0c60386c68bab111c4c842ab8a1216cc6d285a70a9e0aaa2a3c449179514a659b8b8e89cb089c2bd8b1a87f3089c5de84590a922c6a109c21316110f3e19c89d48687158416c8bfc8673142422c8b8f09ce3694155c57b18ae3112152c1871785064e0ef84e0800300044ea417785aa10541ee86d70e5e15c45b081cf094e189c27286bf081d00060c983470a5215c421689c508b22ef46dd84170822051c36b80e505be0a944eb89c113a21ec449382ab10520b140004119814e10d2000c56f04ae034c6198d0906720d0c30c861b0baa188432883cf19220b2c1fc8c970a8e04640bb8000854b15c422c814705be1b5c5de84171b7611ac2248447104e1ebc15282030576271c47086c10c310aae1628203844e28ac5a289048327064c4e689dc8327272429485710b6210b44e289d508b236ec20884170ce627044e880b716c2084407082ab11c6094c0c983a9197e224c0fb89d88327276c241850308f2134415a89d90a3e080c2b58ad10cd212d421881ad032519ce2d88417082211645de85710892111c41389c30f5e0844155867311c10aae22c8b61082e104416c82ab0dcf09645b88b0c8ce70f4412980b31afa18544b0854713950f3e1e785450dce31aa226c57b16050bde2818d5a81b3095c6eb82e116ee0bdc048812f023e0364226452993aa284c4ef89dd13821cac5d885b7138a116436b89270ad2161434b85d3016e0b540b08a2b12c20ed45708529046619ca509c9d5138a2ec422c86d7177a27242168c41088e284c4924bb1939210b44e28c37132627544ee89c113be02dc22c872b1762238c323858b11261a4434b82db0cba174c4b089d904062abc4ed839d09f2149407b85030a922e3a5d8c45913be1cac16c8bb1124e0b846818c8f0d22055c3108dd712c2045c57080bf029d30de4ea89c5177a11644e4842d188230dc2248447104e26444708a13124a191c2bd8891028e0b6c16f858b050a1bfc34880ab02ae1884621814e9883111c4e74c37977a11642248447104e284c4928bb18af60efc5c7841f07ba043c37b8bb0942715a44b08a13139527264eb84471391307e680870714ff0ed453f4c0d8aa6155c12d8c098a1a180c6224beb83ea313411485a897d30b4c122805d02120c6a5b8c1bf0eed2c0e11382e91b9108f611385b31aa2365c11e43338452060c1998c9295df2bac5b88c44854b1c9c12b8253124a238416882270af60a924b0c2270aee18dc61d866f028d10b6216896092c70064577442d888e258a199c551066610b45814be78a2e1cba5f0c48f0a2a13ca5edc5770a2a2b1434949c597b6271421d89c097b710f46d94bcb888e209a4f2c67d15ad273622389cc921f277c48789e4979303042114bad844e0e64629801e89cf11642aa854f0862139c5c74629844e18a24e3c925138e342420889c2971f11646374b27844e2c9a5bfc227032e2c6424a85c496e312543684b5b83ba3632570c41f0af230345e486ce8e4b16643924adf8a2a1502567c2c3062100a61748028958313e42cd4ab9844e030c5c74a599582161250bc09701c1028e05180e0894b12142524a1389023514348865d13e3325c1f48aae93330ae416889658b86058c18a494f8b8611dc18d41a7834e087a482c5c305aa359242fc0b31a85217622785030c55207e27b859a903b045c6eb48138a0a2b5a3fdc4550d9d1fd61708be719fd1f7e2b28505194d1f762da8ae08fb712041e8856b067e33d23cecc071af51d8e0df8d22845713ac278822b19351d763ae8961077625923aec3b7077a25ca384cadf05e91bb65908c07129d003600d800d0f7a1144657405580aa01ca364c6c91742021c5c946c980f201ec66745978b1e165c18d45fb83f22dfa2f6c62b05dd10b621683ab066517861ea89a6863b0c7423445df8b6a306a2e2c55b07330f941cc452382be1d8a1ccc3e3003d0c963648c1f16b60e7c620431d8b6a16a217dc44b13e909c6181824c8407197433886e107321af20bdc4890f3905d602585ac82d705d40f1413188da0f3202ec2d700b904ae6f0883b088a284a08ec05705f503c60388c5081db272c4f8833f142d039e5e5858481a335142f68ace808301040178ce0816f112c2238828809b0094026408d8fc6111c3f0404380861bb2026cbe317d6148c5f4404388921d72012cbdb1561000e5ff8265000601340b48c67011a010c2c982d705a203441408ba502f62e84012813101da02dc2ef80d90bf603c41038dcf01ce3312078c131011a336408e8cc5199a08ac38440ed81d2059464080f103a62c8a073cd4b196d034602182d7009a0344050827b02f62e8403c8ccf039601d459140d180860b44001804d02d2319c5ff80d1025632040b586270826039a068c04d0c4e03a402182d7009a034413d817b0b8a2e82068c04305a20b5c5ff8003009a05a4633808d04ca09c412d8ca3004e02dc2ef80d901a22e846b18b2300fe333c5eb8cc5023a03b2068c5c50099010e5ff8003009a05a4633804304ca34f413f827901a209741928ccf1ada080c0dd8ba1198a32dc012813102ea178418e8b188bc302342e585e11ad202da2e2c07700ea32045b88b22864b) (ReplayFast.packedGroup 6 0x3d62bb80f504b206dc153829d05da1b6c61d8073177a1cca36dc6db01ea310c1df86f28db703d412c8577054e06dc15086db097317fc2b083ff09711b6e07a8259054e06dc5b98cc6895f0b64565881a81eb0bd407a4439834600f413f42f58b6e2cea11bc439088a216207ac0f50aee12bc36d8237100e0bd43a0c741089210ec4014741927610fc3ff4237900e08dc17ac2d915b602fc0af814f04ba049a11bc5690b0a1a4431087411a56095c11b88250b0a1a442418a8f10421a1a11bc5690b0a1a6c31982e1046e0bd236dc0f516e912be07a876083631a6c31986970ba608d436d8ad681eb219c15e80f505a2018c2db8ae518dd03d6433841310ce0af42bb8001095e160c0d882d915b602fc496855705fe061c40d8361092215a43b185850a061a4434b8a590cba174c29283bd133603d45088c531131219e2c189bd05a2018c4338422937b331c4c3c5b50425260e4c38439130520964128449135d20861f485e18bc22692403c5b513791d064038a4083631d0441c88211a6e15a421282e104ae161c64786910d1e188430b8cff1bae06c4143427584ea327623387b0813305845f8809919392d6616a82c302ba2d6264dc5b50aee26f217cc2f9147531be2bc879c967b31bc4a249f388b225824a1c2b7120a091459e46f78dee08261048d5690cf0adc411483580360e32411c57718761e72403c449100e219c3f4882318a6205a3b3c1a301821d9a3bec83508961df2424c257059d1dfe06a877f089610fc4f5475992861d6442449438892112c4f9477f81aa1dfa17dcc5b05f50c5e4a1831699230b4c1228b5e8d030e942fec3a70bd917be58486810bfd06c60d88289025e02442f785fc985715a42b28956978335dc38e891a976300240ca8c2a84370b4c27e821b190925ee44d8a9892df25ec223896e96fb118c1084a41915225ea49fcbc1176122a649f8a4111522c2c4d5494b8aca252a47dc13b019e09e227dc4fb0abe2df2476c8fb11d92af648a8447122d24be48f844712391246248892e903724f40d18197103526261ee8b61157924f616c85f704fe030c360481b85b22ae4360827881eb25b44bc898701ea262236ec6dd0892111c40d47418e8224f24edc25b13b53206640892908961ffa640c449088e1ff24a5c5670ad2252a61ec54f187928264a08447126520ee504883b087a216a504c44b087e282251fcd430b1202ac348814f0c4228fa63fc1a5125928e651c898685f70bec4254a6b824e26f622c8210917b29ac4de8955117a314c4c5403980722fc2637c447126d316e2248447107524f649e84450ffd1d06224874098a7077c39b4c4d989a24fa50cc33b1431115e22b89aa989b111c49840d79a5a035a621c5830841310622c8b8f073211842184c3d8aaa11646ec8b8e986f111c21e88a4985b0b6c3a94c279b360552603cd5719792fbe04d80c68def00dc01d815484ab073c37b825497970bb42898c2c9773117423e4a3f822e33a251bc5c31a19283e0d28cae93eb09144824845946e283a377c9f5088228fa375c43b0dd5069e27f81a68d8f0b645dc421b8dde086a0cdc19b09161b1a396cd3301351ca6394872d108923be47789aa9787111c4cf4bc18892111c41b4bb19a6a211a51bc441146d2e7e512844910a528e6220897a941f283c2238a389717001c6ab46498c92355c64e4b81830613ba146c259051a038404b82788ec3160c20f474b8e961d825bac583083127d651e844313e923d6481844711e92c4e36b83b305c500a61578028933b21a42248a42906b216421e88348e5311243944457888e26721c1c457086228ac1c183870d892c065898b00881b10342ad491392262ea2154c1a3055101be1ef806e96e3277c1198ca096bf0b0c3394b4b9a7623ca567c163159d2bbe1c484ea93bf170c0b08d808d5b0adc02e46738b861ab22a3cc4113bd0f3e2a383ce854719cc15143338b66142427a850d06662bba5a2cca50b512cde051829a82730a1409c86fe964308e40394b1f8b6a084258dc5770a2a16ba58cc46700e517762db83030bb90e7e58c8397873e0e5c1c98b9a873f33741cf8b9e96332e84675839b19bd2c0e1748d4f0f612b962bc8467184d113616a844c95bb049c64e45df85da177a509c1d316b109862aa855904c1276e52e827c93af16dc4eb46ed99de1bb24ebc2430c362c7a113c187187d0476113811c80ab089c02a479d844e1e722e2c2270b890e6611383988bbb089c2ee419f844e067a4e8c2271b6d27361138d7a8ed3089c3b449cb844e368204ec227013901be113806e8113089c04446ed844e1bb24e4c2271ab9271e1138b448cdf089c33749c5844e2d2a4e1c2271b2927061138ca89323089c5ba486f844e21ba11dc22704751ec61138c068583089c16047af844e2fba386c227178106a611381a88d8f089c57246c1844e2e2a344c227170119a61138b188ca3089c63f4355844e0d5230dc227164114ce1138d9688a3089c22844e5844e1a22121c2270485066e113819a80e7089c039401f844e007a216c6710cd10fe60e6853a879f20a422589c086eb125456e417788b231ac5af8434816f118c0bb40018002135c000842d138a186c4e080b70a66270405b89df13260f3c4ed89d50e5611641fc837509ca01144ec89271126095c1708d4503be194230dc61b0a8d))))) (q (q (q (ReplayFast.packedGroup 6 0x2b424d855f017210a43b883dd09a61bbc2e48845039e1edc243838d1a7e1ad205cc44711da110c05c897881df1bcc3df8d3911da03640ac80ef09a61aec0c384ff08f503be3df8129133603a4056c0ef088e110447680ad141903be47683d913dd036606c80ef07ae17842b485d50b0e1a5c2e982fb0b6a0fa41e78449088e256c3f5810d0fc1036626980d8821b15dc0d840d987ae178423585690baa161c34d86330d22188432e87290efe2a3c212800116ba312406c842e81df1784077856105ae2c3c07782d707ae178407785690f7e1ca43bf8cc10276061c13e810d04ed0f5e07782d90bc21efc0af80bf029e31940aa83d71b360af408a45e18de617844d480ee8bc303bc2ea87bf0bf21bcc152c2a50bc117e61eb86f287d7315c2d643d78f7e34e407741e1836221ca077c3d70e960f5c5ba80ef03c10fa61e7877f08b216d42c386970ba61cfc49f85770c6e06c428186cb112903be2ea877f08b21094235849b0f7e03a41f48449088e03bc2bb8b1e87d315a42c3869b0c661a4431083e9089603644b343e98172203a077c5690b0e1a3c32786970cae209c41b80ef105d0f5e5ba81e10ad217542c386970ba60fa426983eb11ea17e422388310e0227cc1eb45f991ce238c433887287d707845e18b7487d32dd43df81e1093615a42ea85870d22183c07482511a76134c5e185f90c860fa41f584470876180444e8c9b112d190e2b485870d3618cc34b85d30e0e021468043e982520fa22fcc803088e227c629897288f71334377884508f61b6406845cd888e22622e4c5690b0e1a443078d3b0d2e174c347848510261ce41f583e888f721143ef86ee884f20fc423835710510fa605c888487af15a42c3868f0c9e1a5c32b88e711d2238407788f086ff110c4b3419192da25cc441875d1a0102e635d85690b0e1a443078d3b004e094434786170c42314c1708dd70e6e0a240488173032217e405c41e18baa1efc2e686670e9603a42358729015b15a42c386910c1e34ec35d80270d3618cc338862109062a3c1ec8af703120fa43bc844b015a10fc21383d701b21724302864303c20dfc23d46678cce1bd43a488fc8deb199c2b485870d221974547893b11c9199e3df85cd0ad217542c386910c1e34ec05580e902520f643df85690baa161c34886210cce148c40e896e8ccf15a42ea85870d2218844b78c530e9a22a22e6c5cd0fde17342ea87bf01d21fdc37a83d88b9b2c0409485d50f7e03a447683d98ad23304547802b0b0e1a4433884830c42183c69d81890ef20fa42e683d707b2199a45dc257119d178651c8c5311750f4e1e985e08bab175436e47ab857a01722eac7bf0baa31fc4cd85d5134615a42c286910ea223343d58569193629325e1c55f17730b6c5874a4d87a21a1c2428bc2934726942b484d30b0a1a5c32b84cd1345175652685690b0a1a4432e84570dc617524d4cc7f0f7d266e5ee89a9088e266a152c5690b0a1a4432e82a4972f1e8c21e87a6919b094446645078a0e313c3d64b3b8aa2051a587c4ff01ed2c2e17c8447142311045084adb9a661ad2396c72d018d2906520897c9343268422389ae94c703dc2114a59877a364a466c257119922f607a871f8b0613621f4cd030d1e15a412883e88b9b1c7c2134429917a21c2213c02b090634ec0c487790642023c2e685cb1b0e0f6c213842908f6375c0f04a4d8ad21614348865d135626545ae8992848f091c27e88089483111c4b840ef87a215a40774a2991460d5c455473f890a204c28288930e7e228a4fecc9b128112de22384490ef50a0e223879481df12143008357096e0a0c07749a3935a26c42528992926326c422389a28d8f158436348bf934a1eae22389968d7b1eb422387aa872b141435e83950a49202e49888be9013085c10f8319190d1fae3f5886b10ce20da400c80b10021294404495b8ba6195c28284a515ae1f924acc95b12ae256425289488663131c19849c18b6a2ee2006c2d9001909c61118270937f16cc6e944c78af2131a4dec01b1451261614a8dd08127024c63a47d984b21f624a1c5c1138107ee11981fa8e4b164c39244a58ad612920d4c1a9127924ee5ae8c4911cd24c63fa898c917b2c2c46748678772340242cc1cd12091ffe01e879081c731a4071825d172d03d607a87ff057a307469c86f302761dfa412c33f067a24a43d980d313d11ffe07a85830ffe067415b86ad048a208416b8791120a108a410c035005e377c0ed47638afa155c3b186c08fff03d429e87bf937a1d823dbc57700e2146c61d82ef0b5e11943b8413b8ab204ec6354755867e0cf43d940f5899a03d22e7cc030e6512e61958c1281eb133c07a44af8f7e111c49889fd01a61eda217c33f067a259a17ac56114b62c3c34640f585ea10bc1df80f505f510be2c182f50afe09640db82a7054212bc168835b085e1f644a18422895f0bd412c857f054e06dc14e82a105be03d42b084b9051a038448982d90036025c23f8ba5030e12bc3748d07137e1f543aa8868897309641538561162a12bc12c857f054e06dc25c82a0895f12bc09543e989062a3c1f485ce85eb0bd407a8821100610ec64d87fe904322f422088039362251452688ad18a625fa3ffca63137625444c28c5311711d8e1b084c88db709642bf82a7036e0a842b080dd162a19a2152c2a51259) (ReplayFast.packedGroup 6 0x170c15c841e8777279c4e783bb13c50ae60ae80bf057111ae069805a862f1ec418b44278be618321e7c601160d059e28083048263059c188406185a2158415b806102621b4c13f85530aae00bc0858bee8263074c030c06105a215843188131084e0adc03082d109ca0f3c1ad89db08d6190c302ccf109b10f3e0d28347079e13943028427083e025c15b812a8c0b18141688131056e253a302c42708351396213860482630adc213806105a2092c122823f039a0d6c4ed846b0da609fc67885530aae2f5c3c8800b09ca181426c841b026204ac1e745fd9606145c22f85ec826304c423b83c70bfa2a12302c4d1083d13962f98abf09e5109e15b82d10c0a0d6c500825b084e170412584cf0625109e302835b1402096c15b82d1084e1394321c5bd09a20c4a213c0610ece1814500825d04b609145eb8653084e13641ad86430831194e678870d01bd190e03182b705a2208a213c2b7084e134426a8637812e0d1c09580008c6317045fe460d99aa13ca302c2b705a2073433986f28c0332cc1b88cb68bf313b427780590c51178616882bb0b7a0c6a2eac05104fd138601e8bee80c3138403084d7083d10a61a3812a85730ae4168842906291726369825b0625138603082d109ae2c5c20c42f585720bd2030c75900c2160c270841e8adf006c00580c689cb0ae416886730831138627081630de5138603088bd05720b4427086d30aa62c345ba85c30ce626642ea80f5041e2c0c22f847c841f088c236820f0bd913860d288bd00c10c2e280830a885b0964291442984f2261408a4427882e0f32189cdad06250bd616881d3021609fa095c79b02562cfc59141e599da33ac26e8cc48327140425341358aae0cda04bc3af19aa1cba030c0610836107c04b844481c70ee45764097826a0aec2b88427012e0b4426884d500c610a44e682df01c6064c52b88b31302121428281df09c2095c4a441938dc6196c329844910a61f94312881081c70b442b882bb012e018c4e684291a9a13542688135084e038c25b819303ca256448d8957085a22020f2c6e30cb61124322880083270f44069856f1852064c224881703be1fa20c9c483067e30cc67a824f05e902b6056878f0fa210b43d441358ae20aec213809705a204d449c89750e8a095c4e682df057613442148a250326228a09ac42709ca0aec04b80e30ae20aec04b82d109a2018c21489cd1a9a17240698c29026a203c0ef87e2826b0aec16888fb182204cc09a812f176a2d5c0f28c188b93250448b887f094a10b6216862489cb0aec2b8809705a21e7c35b87a5139a095c16f82bb09a210a43e0878b032712142828192888b1354000442798b60aec04b80e305a2212c3e18945144e25fc06988fb1822046c519845902322b440bb406180c20f0620b8042877b0ef4224860c877b18c4426406180c220f21dbc3b7143d01862de82b905a201841ad8d7502123522095c75f06da2c72030c4d100c204ac4158861100a210c4288863102a1214282856b04ae0f441ab8d8e82570ae42b883c108f218ac66a851f074e1354000812b077a339422084268783135415c85710b7a0b44000812b00c62fa41de89cd1a9a1e7468b84e519da331456884dd19d5018626882b90ae216f416884450bc217e423c862b11f6147c1d384d500021d9c5f48061078217222fcc2b90ae20b44031879d08ca20e22f0c95514d229544f0898b147a15bc12b848506ae0f44304885d1b1d175616887528b93000c2e481091b8d1726633812d1741148e13b82790076346a243c2250a3d11ee19f83d119e911ae3ff827e88530b4412286ad033a20843c8409785760b441ad8d7504b215d43ec809716510fa64fc843f105d0f663b687e287af20c459642f9854a112c3f342a58fc210fc44b42898af611645c78119075a0e340bb822f8036048a113c88708762212086c57b171d02b63ea84a50fa1024e0568093126902b60498c81021a02b4049892f03c62f0c2698227088e24dc43e82350fbe326c4994227812602b4086892f03c62f0c4a2887f046a1f7c4fe410d821a024c626410d8f7e02b4209810c83c72ce455b4159845e16a2086c093021a111c495856718922492086c9291272159c547833d124d03be6bb8918815b1244049c093021a02b42b487bf1342161c34886210eb2057c05f82d9148220740a74093815a23cc049849b134229042b485870d22183c38e869b0c6618843fa82a4812702b43ac810d012615a407785870d22188405687bf02be02fc16c814f022e375c4c680ef0ad2161c348862101261efc05f810d02be0b640a781171bae197405680f5125a089c4c740938f7e03a4056815901de23cc35d85690b0e1a6c31986910c42202c2b485870d221884347861704a2350435d80270c8e062444482e119fe0a1c14481e31ad618142408093185d0a962b485870d22188435d82511a82009c0328cfe82b30564056875882b302b415287bf021a03bc2b485870d22183c0ac85230c42045c6eb8970854b03bc2b485870d221efc08680ad0c1e056429185690b0e1a4431081171bae02b4223897c82b302ac05f8b4a821b04340568a11088e043605682f881df02b44d040d980ae014c10e40b98af22df2056c0ad01b2104c3df40ad8de603bc4cd87bf015a31fc15240ad8f7e036407781291336340c348862101d2)) (q (ReplayFast.packedGroup 6 0x2dda0b5c08d073a2af42b486fb0b121a5c34d85d30c6605ac4ae844712bd05ae2da816b12ce221421e8d010e0e109c4bb416b8b6a10ec223888302d625aa213c45914fd0e762da8093085a1d44497845904262b7c49086910d2e1a3c2e98617126215a445f8427132a1eb44d68dc5001e0b7c1ce8c170b59109e22383d1084e267a216c5b50126136c21686e90b12084c34786170872111c4a28a271b961f0a21cc9370f72372c4ff442d8252162c34886970d1e1a6c31085d30c2e18cc21c84510e22078c43f892913e63404216894088a315a4170811f0ba22cca21cc621025216d421d8447023e2ce443e816b88b2307a08fc56904ae1cdc1708dd7050e2ddc2e880918122047c6c1816a811b1b7417d8c810b161a44310808d025f04bc407844b12cd04be2248447101902362b4868b05c2375c2e8812f0119109e2408c9680571bbc58082a7092215a42c4869b0c661a3c30b80110126136c15e899b0056056c39b82e1050e17446b5415b82b605ce2218095888e25e2015c5690b121a6c319868f0c2e1a443108011054e024c26d8481001e1cf401584270fea1cdc6eb8c97050e05ac0b98095064235fa213c2bd02b6110c213415b910625b40ad87a2885b0e740074427868225e21efc75b115d0eee525844714390e5e2b7836684d313e413440ad815a1f4a1c4c6e1155e1f5a1b4c4d5068d0d8e435886910962154240846e862b075c5cc4191832225720b3c1a3033a15642a9825d04e60c540b343618f12111c3c5420995e6082463d435f88ee301a19dc25d02cd0cde05f8b6f02be284a18acc03021e115440d832d0826262204ecb050139091e2678246826b156409a430f8e8e2b2a123c19d1a72091a185c1a519e10bd66cd811102a9080e24a820285cf089412642d183a604aa152c389066d099613282a514890ae60d18ce2856f153c10142a586760cfc50d4265867a0cfc4fb424399f60eea107ccf109ee1c34115420b881204aa056c7c9015a1f52104c36f18f9080e27a8b9109d507961b48bbf084d06ee28b85ac833715e428b8b1082cf049c5694131847e04c207ec49509e5018e21d895280c3299c52740218f76111c3e240118042004403082d1056e104c018c0311a1e00bc13f4021856e0082023c215043e13e40c04021802200840e9835a80431bcc00882d10042057405f8d39184d0086031881b0016343c008c061056e0044010804717120b9c48282c91aea02f412c835b05a2158451b819b0486082c40d8acd00e6125422d830b1455011e0088021008e0efc037c4d70845011e010853d0042315401080610b020adc12c876506b615843468047002e01ac1e5806f01e704ac39384470e5501be2c081bf09860a82023c02104b201842c08011056e15841ad83bf10362b3424a84230b7a143c0e681670bc1008600882b7004224145c4822300c2104c164881b008e006c1ef80730c3a189c22d835f158d011e00882b7004224145c4822300c2104c164881b00360f7c039862708b60d7c515840f1392153c1a38ad88043018c01080111a72008400882b705a2206c0ce8245003a03ca010c02109aa004407e82b705a206ec00a8011056e00840d4800b05a2108c05f804716dd008603784d705a20adc008802100de170418d80fd82ba108a037c01105a20adc07e8279018602f413b801500c215840378573094e11441ef855b092a1402037c56109b201bc40d40fd8042004415b82d101fa05740ddc5b7063503f600a8011056e0184168881b08460d1c2de85570aa615643ce8ad1098e0cda079c643084500860e68020813b286452140478412055201dc33d067e2252010c2b70022018400a893d047e008419687af0ee1008615b80110bee154c1688061002a2dbc13f84230ab217745428787193a103a008c01106b601842c082b704b21bcc0108b2905a219cc216402180221bcc15b80610826160412c835b05a2148c0dd82a080230184010801108721bb2010c24b002300440ce80110de6170c15b806105a20054023867306360ae401082790ab2154c12e84bd00c210440d2866906c21362010c6f3008e0054008803b05a20adc33985c306360ae40308411034a065c04e84d90afa0082023c1cd00231bcc15b8061008e0914008404780c61b4c2a9855905a209fc2e1831b05ea03cc010c2030979004615b86f300220c0c369855300c2008402384cd041e2702023c0610de6104426c80f50085008611f86d30aa617f2008c23f056e0b4413f866b0da6096c5eb86f300c609742ab85530ab2170c030841104ca0c5407980fd097a2ad403983630cbe16e41af80470e2606e438a84f30042136424d87590c2207945a68397054a004403d8b8c8023004418781fd09ba2e8a21cc2d10cc20052101c561087200ec13981970976080a21cc4c503b50bd616885c885772f243b140478872011a15cc0f3181e189a121c5391456116c12141cb8bfe0e9c2f7412d95d21e041b78b6d1562072c0968bc4840714c4037801e83972f441b78bd280c30b4410182b700c20bd40e581d70bc1072e01885d480c30adc1018061083224140e58b6f083d080e03084e505760ae4101890502c20b4413f86f717e1080e03080c309ca0ae415d88590576241416481610bee2f545988cbd014a36ec22c82028573018427285bd0572106a272c0610832) (q (ReplayFast.packedGroup 6 0x31604681d50056067416b827d0aae14f4008809309f218b410f826900be07a43b4807301770e1428b84ea811b1bcc01580110a7a024c27c82d70ac203da01ec02b033a004429e809309f20c2c31682d7011a00f405d827704b609746ed870d07e2145c0628c7f16420b5c0ce8ddd034d0316008802b0a7a024c18582d7033a023405d827704b600f412e870d07e2145c27c862d1642202205dc011005614f4049830b05ae15840ea826f034e12e45f983f10b3a1d4a046c02b002214f4049805d0f56075413481e90b060bbc3b08b09084500ae01584cd0056069404682a7174a283c2cc82a5095a1bf463c80c5055202ec39989c4818b031401581a5011a0a9c1528a0f174a15ec2c9825902e2134c5a28599095a17dc2c180110ec20cac14b824d01f90cae2aa84230662072c25e89c0854b023412c802b0ac215ec19581a5054e304c5d240c5805602340d282a7174a0c2c01e82590bee0a9405d8a73018a194a152c259034a0a9c5d2830b0bee3092046c02b0022024c27b830b0b06158404682bd054a0cdc19982d914c50cde2ff8422866729cc24485190a2e07b406f89110e161ad409d8422854b02340ddc5830375088606989b6841f00945ec41bb857a107a0d7c32b0a4106a62da85590aa608ac09d8c950421042624484f70d0a15840d485f7064e0ca42a9822a81eb167c36884ea81830e2c64a81ba811b00ac0d2801101260c2c5398d31011a09ec01e86530e1a07b428c83f0811b0044049802b034a0c2c5398ddb1a62134c24484f70ac215642a9820f0066076c110824c8057023426781af0212065c07a80c104b202342b0802b066e1dc4105c6c70a5617fa015c0c1035e00ac12c8109037e074c046857b054200041a386f30bfe14b410541af821203d40608259005615840df82b7077e030407a8109054a06ba15bc57b0eee34cc48941af830e1bcc15b85670aca06bc21d8a24856f0e743be42a585121bca0c1c3ad02310426060802b174a09642fb808d0ac215ec52d818319de000437985ff08ba14b44e08109072e01440954183805602340608259174a32bc2c1841f0af6060c07c82a08307060c20c429f893216fa0c1c57b0b2603e414f81830a5a11b42d341838b3204242d28182851b0224276420387320a920c1c593038614ea084c10909d103161ac860317ae031414d41798bf2015c3148aef003d03d604684f5018215ec5e585090b661b0c2d380f50a660fe207ac08d0056030412c8ba50bee03d42bd85b30a12169c3618bcb14ba07b457583ab00e503d65d2857b0a1a1b0c2848bcb09ea09642b082a9017617e407a83591926060c00e8b7302f20f9a060c0110126023428484f50b6603041fc81970ac20a342168427053a153c1018385188a180c5e68da4851b004419c850909ea16cc1fc8b7b05550306060808d0022024c0158561181a09ec2fb8093085a15bc52e80930b060a3414ec4f50b66142414e84270a76153c5eb8c44851b0ce420e40c18182023400880930b6614242b083328183030404680110126160c0cb80110ac2142427a85b307f20a34213829d0a9e080c6228385179a180c6d1429d884e26d415b428d86721062060c08d0022024c0158583018105e6361838700e5030627a85b30a12004406080090032007412d84970bf209ec27583590212042c0ed853708320ce4368847c818313d4284817904f6030408580bb0bf20d6412081ec82f3154c2ab8c0882e315ec17681b5053903f615080c5818a076a07ac629003e1c0c27584f10a3207b2046c08d04b200ac2b080fd077e0b642fb81710afe06dc39a80f5053a0a3424781790db62c54250806b191505c60b8808d04b200ac07e85f7030e0d0a1cec58519821a4432e8c3f14c210ec523434384c21cf44bd4261956610ec5024171811a15ec12c802b01fa17dc0cb87bd018602f41df85830ac205c4130833789421b540e742618af61ddc0da841d177a31020b8c5f705b200442b0816715962dfa07ec0fd011a096401585610af605c40db873501ea145424784c9081a028a0b8c08d002205c42bd8337107105c607e808d005605c461884631a7a32ec3ec417182e2159c2b28b9e82e303f4046802b0b0a1a5c32b8171030b1ca42bd82590ac21bcc08684e70a06244c49f81ad090212d207ec08d04b200ac2b080fd0afe06dc07a8b73091e156c0db857f0a2a1bcc61d826081fb0234008857b01fa061419bc5b50b1617a417c81b11075061641c80fd811a03f40b8c6f302d70cbc22c810d05da118408c40fd811a0aa4379857b04b2158422c810d177a139c08c85c502e2065c0c2408d81fa0044015808d02b605aa0b3c459177a2d8440d801d00162eb20adc2d908062dbc0b382d9066d047e2bb8515091e1f741a185ff09920bbc2f9822917c10236008808c81fb00ac00880930de6047c00885770a2a123c38783431036132400e832d01fa180c5ed411f802200ac37981290126136c3b886ef09222c0442284250b161cf4348868f0d36266c0c386210c2e18cc08f8b6f02b50d0e24785150aee0d6427689b9158900ae00882a700560e741a1442d8b661424199c579137e0cca1a1c0930b660d0c37944278b661424199c3330b4d0e7600882a7012600ac27a83390d8e1dfa015c2a700220af4015816b82d625bc2da8213095e313422b825705c2) (ReplayFast.packedGroup 6 0xac00182a7007a0b642da809d033a023413e8c3b0aee02f453581771415027601e801100060a9c26782d90ac203dc08f84cd0a01023600182a709f20232026c5e714d6053a020c3dd0d6900c601583bc8007010400182d903d60044026853d033a307469c809d0aa6096c05685b1006205640ed823905de2d12056c1eb009a307412e853d0056004450a85530ab2084a026c04100060b642b0804d09aa288a02ec33107f9016e23c851e809b0714020800305b207ac2b080f7009a096450783bf195e140410581bf056d01362b0800305b203dc02081eb02b601340d28501083e17fc5848cef0a26353c039404d802200ac0f5800305b206e413b404180b6000c0f58561008202742164041809a13e402080ce809b016c056800305b207ac2b080c7009a030c05e83cd068e000402e8259195e0dd40cb81d3017d01760f58003018e00041a380ad079a013405e80c300b6158402e819704e6074c1ba80bf8e2a04aa02ec05b019e16c4001804d017a004405c812703d602fc05680c30af20b642b0827704b605640b6859b00ba0542067c02b015a2852026c1eb0006016c16c827904fe096c12e81a3009a0bfc2318bac818f0694084830a815b000c0f5805b082200ac0b38a0a813b0b6429e824680b7016c001809d1a72106a04ec00303d602b4201825b0aae0b6415c809d00b600441a3841903ca096c2ab80bf05b20c3c19d8203058102b602d841a813b016c00184d518fe108202dc00305b215840f5816701ee13e402680bd00b602fc373405b800607ac0b3856105b203dc27c804d017a030c27b85b50022016c13b855304b6049c0ac805d0bce054202ecd9b1662076a02dc1eb0006056c2b082d901ee0d1c000841f012e074c093835f0255013616c827904fe068c19d404999a62b5406784328087099448740418b623052001c6f3000600ac2088042805f0eb42d340038de6000c01583c080070104001802f0512106a017c003002200f42b888070835000e41c804103d6158406381a70ae2000c12c82b7036606fc0c2827a8007069c2b881eb018e00041a38041012e00442b0822100061cb4017812a800700440d381eb0ae208840638001068e025c16881eb034e017406380010082135c00180ad0eaa0e24331863f002215c42da85e7044204941a3809704f6093c58f844f025601243418379054a02741dc877a800716d402081a70ae207ac02e824d0022135c2f3822101ca04940638001068e025c095868303a6075c13d824f163e113c04e812d0b4a0134001805b07720afa026c04d05f1016e00183b90f0a0be402d823501d6209463941858ade0a7a063c02b09aa282a020c041035201040c281eb0022096412e80c7005e15bc0e085610aae154c270802b141616c404b80010836084422f8bcd025506160208185035304ec20d4185883601040f582590aa600440c281a5034e025c0e98347057a00020c2c04104b609642a981eb00ba06ec2ab85590022158413f8599045606a427680591a2a33c428c8517000208845b4812a813b0d8c04e82a4825b04b447782bf067a0ee45b1412d97ee0bcc09683b9000504b63fe82e11019038e543835c808307ac008856101c604b40d68a5d0ade0d3c01e84d70ae2025c20d8c3d08b22ef46dd80410a062c7c50b8001053a0bec0c283b9096e1eca14ec41b000204ac1da8477030a26745828b46830b149433e867f0cba19643948185127e15ac3668aaf067e27a20d6c0e303d6158413d8197034600f42b8841b187a2ef42e2412d834a0c2c612827a81c707ac60e8561025a29742b78d1f053a07041a780e30af6156c23f81a70b62025c50b82a1035a071c000841b107615ec3be812b076a11b42d385030a4a10ac33f8659127e0fa42b584b481c704b42b781c1069e07ac0158011141615c404b841b0002038c0e982bd825608862368b1e81c71584096856f1a3e004401581eb183a19ac52e829d038231a450585710ab611fc0dd841b0002025c1a782770b322c7c22f8bcd0da213bc2d282bd02561af402481d7057e0c9407182211245038e07188ee857f22344cb846b12390af63a082f91a5604ac1708314825b00440f58c1d0056158413d8187034a04b42bd8427141606fc489847f10761ca436e82f915fe127a096c1eb183a09ec39181a504f200440e981a70ae2025c1a3841b0002164c07281250bce04b420342bb8d7e2622154c3e115b50a965b68bc7156107160158a148373282c22c8b610ab2154c0e24159837236ac0ac42a3906a048a134c5b30d7213a2126cd0b1a9a16a2109c1c5141507ae15382bd057e00ac0088a150b6a084c20f41c58b6a29ac63541c198260c2a0ddc1ed0c0601c428c831d0b5d069e0158a0a81fb002c00485190a2e07b41c584f0818b13b42778495071500f60158042806b164c1f5402b8056031402e82d7033a09dc008853d012613e401e848f0aee14543168583006a070c15185ff057500d6015819d002214f404984f9007a133431684cf00020b5c062827700ba1454349848f0aee087c67b8dcd006a1b0419684c9038e04aa046c51519ce1a4c24785770a2a07141518b671a2a118c6108b1a807b00ac29e82d7018a02341238583007a1362062c08d0056004429e809309f218b40ce85610376031413780c3017a0dd43148ab90d6a07ac38b81c104d1)))) (q (q (ReplayFast.packedGroup 6 0x1b94039415182a21d2a044c0110e5203ac044815102e5022612582ad0b8613f430f8c8505a6138c5d88651176e02241e1849282e703ac1ad874a81d7004407581719922042439481518c8e04be1ec84470e9d03ae00880eb0e52000c2c1874b0bea06240c68c810eb215a412884830b0e1cc43bf8a8f0d2210941f68687011e0c842e5877507b503ae008872902a20424323800302e232042b485870e621a4434b840b0c42174c16986b303ba04bc35082df01d505460a882fa82e30544008871e82db17fc20f41678a222c0a0a8c1510efd01b603683c31605054626781511922160c22c8ae082a3133c0a840cf8936033a05dc49501750566124821a82af06fc6ef40b5825202d20a8c0110002000c394874b127e191c09dc03b001d04c611786c4824f15e4233862a820b13e40828bcf0a92274208fc6f90c550456164816105aa16dc08f8a2a81d714543ee40df85920e0c03940cf867a0002061c2df16e1012602480ce805312841ee81148023133401480110b061dc421185830dbe1062014c0df0b6a30b400880c30052160c2698131083e04c40af813b0b1603ac34b85d30cae1a443388a070ea209843788565072a12146c98505102612cc1b6889081d716d42c586910d2e1a3c338863d0ba6193c3788a070ea20984093881301d504ee086832f180a0bb410641318bde072c58485ff13820b7c1d6815703ce1bfc3a841278876111c44b86eb04c2215c312896a81871a1427b80df0022157c07b82db024e030a06fc01101be004434286f30efe049e04e810c822b0a5420740df80ca1bca06ec15d06350196144877e8053019400880290b6e0ba42bd82e3044a092c2668ca48093049c5c58048819f058416a86488067070c6c44029899a160c0198011019e00a421140d196ca1232067c0330de5026617482e302623292019c01100660ab4482404982c2026456e40338022160c0198599019e1dfc20f85811baa03743fd403380661dfa01cc2ad0a9e155c1748171168900ce00882ad0066160c03284ad0aae153c2458555066a01240b482a1038e03443fd841e80670044001855f1a6200cc16a890513be033c145828f175e00e42ed40cf855e19ca019c77f019e000c29f80110b06037c019841f01a3058c06840df9a6229cc1a4870d065210da068c2ad03b60a4408a40cf9a6237543bf40c782c60aca032c01100ca1a1422640658de613dc2af8a3719e2019412282d305ca087a032c01105d20cbc061404185d215ec4e6402785ea2d62008c0270922009c0f180cf0022024c164816109a6009c49a8459180a0ed42c586970ba62cf44b08d93141100460138491004e078c2af80cf004e13dc2698a37167a160c26689870022252c61c4027804e01040328092808304ec0638583091233c4001855f14e634c413180410831019627f855f0209009e00180c7004e033c266809309f615a42c386910d2e183c33885d311da1c743778b0b108a1f7c068806503f20132032c7df01a20e5406f40278ad2054406384d30b0e1a6c31986910c42183c26d8003093623b4398871d004e05644cd806519fd056634b85d302e606420a8c4f7019e157c16a85b70b3504ee3b880c7819e157c5dc80cf0ad21614348860f02a2024c063816702da21940b082d50ad22fc46cd8159030a34ec51f8197087a04ea0cbc97701661e9a0c2c185087a10ec44a4185986e225a0b6c151018e281a0b3c003018e29c20adc45d138225840e5415988262d62063c0cf02a2024c16481610b86134c2b485850d2e174c34880030b0630141da81590156031c4f985250a062e3c2a88c6b022e1dbc34b85d30d2218844798d9311ae21dc42440c78c42183c69d80c682b305846028bf11b3635e40e78b59083d031e43c88f311b2095c0ef82cb018e0b7c08b80bd02ed054606180cf0ad2161434b85d30b06004427b80cf0abe28dc22c85690b0a1a4431084d30df62c7c2a88c6b022e375c49840658fea0192008c4f70abe28dc4c3845901ee16d420f8dbf076a305c008413b8876259a096c1e9042d047e1e18316819f134c067410980061d2a067c6f3019e170c2af85830efe04ec22c8c3d0082107c0b18c0501e2272408c40df83f22262067c09319e204246238517019e037c5f982150d0a2c82084c09319e234c4539877f0de613dc2af80f708b2201c2a884370e320042067c0cf0de503f65248a2706ae2772075c8a3114a224c4558cf907aa0fd41da8d2e819f000c04984f70abe0b7407b40c389ee33c42448a731a62030c28c80fd03da194a063c5f1059e095c46540c3988e0fc40f680710e1502fe342809c817b0e9c1d285ac815b13f42d185a50479027e0be8606813b146428b8072809b110c62c403d8af2073c23182ba806b16dc1758c1a806315a412b8d70805702340494011806a311a006c2370ead000e00184d1001a00440d38d67000609642b082a7036e1cd458a80dd164e164c0b88ae500e50046008800d130e0712006c00309a20714001804d001a00ac1df810d0a2a0a22015c00d000601342bf8259007a06dc39a85611226027c5aa400d809a00341df8030801b000c026857f04b200f40db802b1752004c00683bc809b0044001802b0099023628a8ce70fba07a4177404d9936282a01ec1c5007a0b6400182a70aee00442da808d04ba09bc026408d8022) (q (ReplayFast.packedGroup 6 0x7c3798771009a00c405b80ad083500c650a8cd7004e017200fc029003e013401880910d22017c58586710c42183c3b88a15000615ec4768d77030e004458080950296073c231811706f6086417b8b40812b007c20c40918b16285202fc4f90ee21bcc16d860f0c42024400188ed1aee35f40c380ab01b204b402f821d02a6077433b405f89f20b6c02f813d07322b2404e80a88123183c27c87710de60b6c00188ed1aee35f40c380ab01b2053c0aa812100be04b404e817880631dc4212899b003e285437981290126124426d85690b0e1a4434786210c2e00a4170803119fe375c048828680bb07a4580401f803e013202cc2e701c5007e3b880e1003d00a60e1809512d9007e2688029003e000c37982db0b6202e458586ef092223b4422875304a215b42828485160200042158059088203b44f4405993da11ec4fd40298de60b6c2ae8028803f1bcc16d855d003e00a62d88ac0803f007c26a8b00803f2c2c15a85750006157400f818711da16c426881d3079a01644ea837d0256093c02e81b2803f1bcc4de801f056a15d42d885a909a219e45788dc3090e118c35880d0803f126c2ba855d0b62134417683cd068e275400f841b04aa118c36784090051007e15a84d10aea1b7c04b812b03ae071c0278101020a01cc150801f15a204d2070c04d06a21bca063c651023a0c7202cc4ab068d0096012820e80af1a140c2401f803e1a245a740338b860bf423e401385d2170c15684e309be004c4b28163018e166411f80331386015c5c089c90345015e4e383b308f900ce02b8059006613c2009c2ad0352015c009805901c205b20e6c1cd00c907ae2bc862a80830ac402041e9834200420f3c26713c907960c3801083bf30ec2ef80728397001468741c5800623b20e1c44106fd00de01b8cfd18ee0f242d9859a82fb258c0be41c188e2048c21941bb8e060e2a0dcc22306b906de5ce8abb06de2e6a0dac5d917d903462bd80d083670ebc66a85a6835b0e9c39741a9855a15ec17480d103860ab42bd82e90dae03440da8b130a660d5436441a7876636720d2cbff17f20db45fd40a9815205e202dc05b0e5d067e0cf8214815b16f405641a3875611f20cec1d3095906562428d8e813316dc04c804185aa01020c6c2d300810096558802503fe2f8a0b6cbf5053605b427841898fda02bc3c94185813a0b8a051c0a31a6603820b6c1c30b21059e58984690dad04b612f812c82730f4409c415b8aea15742aa85591225054619f88e6827304e433140ed81da296209cc64b07dd03b633d84a481d7126c076834101d504be1218a6d076e279a096c1950f0500e62e184df05c62c4c30d803900e5045619f833d1329041602b862281bb006412f81b31751009e0018026818715441c1402f939600ba056c24501b900f6232851b0a81009e09985b7004e091406e80ad0b161a4430786210d1e185c08a812d0186162c34881330b0612442b481050ee200f420e4105825e259c08287a281bb0b5416180dc820b10ec059896b04da061c082412f8c1e35dc0c381050ee1030e12285b705aa05841648c9113be0b7c17580c30f4624541288d09025e25a2096c0ad022a009c2c586910cba183c310868f0c2e111c09c8245026605446bb81870ee2110c0828a3b019e1b82082c2d509f204b40824151888625e209cc2450b6e04cc16a8161059232444ef82df05d6030c48b87a504a234244ba812f82b6066c03940c39afa2bec10c40278b161a4408a82670266030c013826718b9009e2c586910c1e2254441887d0ad20b546be885f01561e242098026818702b408a858b0d22111c1338133115a21fc0618443114d030e1288569088e099c44281610c42183c16a8d7d015630dc0a78c05022e0ed406182cc822b02b42c5868f0c2e1a5c2e98133022a23b41228161059232444ef82df05d604bc46188cf0f2a3714474857913821a04039412f8936111c48188c511a21e5c6e288f70bfe04bc000411591da162c09982c9022a239c4618569119e1a4432e883113e623c424089f0822b04cc1648161015a162c2db844710e6240c46288d10ad21a5c2e986910c42197412b83d708b230144f983b511fe14946508c3f0a0607e466485ac809b01342e688a6815b160c09980ad18be108a056c1330b06092c4ef82eb0592317c0a884cf027202b408a415182ce05b209cc2490b82277c022854b0a1605440394133800601940c385f50e9502262d9808880cb01940c2408f8a1217fa044c4f51a25019600186f3011e0194099808f01121d2c36e8189087e11244f58967065e0b7c09c4189901a20b406a810d0a2a20dc6dc8284826704cc047844b087a111c3798289108104ce223843d0896023c3798841021a145449f80cf001d04be28186ca8213191c447408f8de602240848647011e00ac097408f811206740018c810dba1d2c49f856904a21cc400786bb1a8a06240c6848107da1a44343882d0c420c840478133068a375c217419d8022000419e800f127d06460d8887482a313d4114828c8113022437940eb867a2762044c0110e5203ac0448c9106b605420c2c0110e5100e6174857b02e60b8c1568519036a00e459b4173855a06dc6e08b6501c1022604480eb055a0d6c06482e90dae335c22c812505c62c4c281858b0d2e174c238831100ce08cc11f86a70a4e) (ReplayFast.packedGroup 6 0x29e3ed84471175028619e86cd15f22daa025c04b0af2264401685191631025622487f281232cac510407b844a06e202fc4c71729015600188fe809701ac28b802c80930b6c5604045803e00645cb403d81820e4201bc54f01e900c6158818c805f08045ad8ad68037272c5a981a6803300bc00d84590b6a15dc00c8210805f006c5de81de8037006c22c8bbd0c3600bc6028031028e154467b84308063006c5de802f180a00dc337401b88b216d40178c05006e00f422c85b50b5a00645c78551006200bc00d804b045a04346418c570bfe10c41b5854f0e5e000c602804502aa166416d84ed01260eec56186c5008600741ef804900ee01ea024cc7314a22de2022cb8f0aa231ac2a48c05006e050c34f401b805e11642da85ad021a00645c7855118d6315c218854f180a012c091801b008a11642a88431180a00dc2da84cb0e3603c2022c59909da1b1201ec4d318a100de22c83a1074e14a2018c03d0062105c001803d006e116400c82ab197614fc0838604806f00f40178c05008a2e3c1d3803702ed011660284590aa210c400180cd0d8900de01b8054807b00bc6028459007a15442a4843118d60e840a0869e807b00bc6028b8f074e00dc01e402f977a00bc2bd8045005e017c024810d075a043c20f405f865e043422c8bbd02be060c3374049805e15ec0868bbd0092145c0224049882200bc20b857b006e0cbc086845909ae05ac28f8b61075a10d4218813f027a15640248271056a055c5d440498c9a1164086857b006e147c1d684310ab2104420b816b16c216345d4817f037e085426a8500805f006422c85b5005e15c4108402f803200bc19c8459000601240488b8f0aa215242188c6b19860bbc038809502ca017c163813f0a6a1b22048c091009102560af82a2812300643364049805e2ef422c85b50c3616b2017c04908b219e40174085816204cc3544049803219b422c872f005f136400c84590b6a00bc2188551042100be00c84590b6a00bc5c785ad0aa231ac62b8c47009205d40af80710545017e09e816480931164017872f15c100be1d6802f177a116402a866f167631aa017c3ad006e1544635845908f214641c6801b08b2048c0af8ae080332ef422c85b5003200bc0b087b1023201cc0a385ad0a3215441518c6a805f006404884590b6a00bc58185ac805f00bc602801908b22ef44c8855118d6012428c80848093006401ecbbd00e500be22c85b5005e277c0a385ad044a017a017c01901222c0a00cc09108b21b5c2da8071003230141d080bd074e012408c40198b6a00f4038809108b21b5c0b0811907420eb401785ad000615442a481c1060a00cc18083030032001c68e8313000e006425481aa8123116436b85b5012202540508431014e0e8401e8ad1180a058c57040a78b6a02545de82d3014e2b042a4803713a102565de84591456025417586d700e6030c34040a788b2024405082a3086102861f28122812311642da8c6b086a047c2a683e3075a02441c640958b6a277c05e823a81230b4c560408b830e0192042c131014d01ee5d38bab09622e1a03acc71171a04dc5f240498bda012402fc55101bd017631380a10551014e1418796803b007400581aa809b094c0fb404580e600de22c8b8f0462051a016c27503d5008e0168b0701c600b401183a301a20f1a016c02d008a31b4088805e805b008c0228c6d08ee04440378d1080472a440228c6d005a008c07f84770e760252016ccb7012200b405c8b85008a31b401b815f0d0500de016804518da02e45c2813d029232dc0118a910102021c5838cad1ac202a407d402d805a00dc6d780b9170900de0168091196d00b60228c6d08ee0114636830d00470114636802302221a0c0228c6d170a02dc05c4023984632cc0168cb500ba2f7c02680530046035c0f8402380a601745ef8b07004600dc611808b005a32d46598323008a31b402683cf1aaa312c65c84530d3a178c0b786410702136c308807f00ea32b45c2820503dd014e5838c2319660fcc65c8c4b01c500de02e8bdf1846022c0168cb519660114636804d1522021465b807b19620e6c5c28053015a18d406c8cb9074a11cc29983c9006e090206bc0d70c7102b60228d5318d901ee0228c6d015a2e1403a807a81c311cc5bd40ad810a32dc0228c6d15220b940a4809588ee02b2042c02d196a01146368393012a32c203dc5e5160d011603e808301c100b60228c6d005a0212022c045196e0204583811100f61a0c5c240b7822202da070cb0703ae32b206cc45307e617ac31d86a281a32c1c29b807f195900b61d0802d1b1631b203dc07b196e01161d08d8a805b0e84548807d160e0f1c1e280d1170a00b46ab80451b5d034623b80d080bb01740708b0701b2038e0408cb681b3007c23b80d881c3042c018405d80ba2e140a280d998da251c03e8b06810b021465b40d180ee31b205cc07b196d017603a8947160d01360268c6d00ba32dc07480b788ee01bc1e640ad8a6a0f3202ec05d012102a6598830880bb063c02e40958bca02460408b0680bf32dc341805d80f62e12026c07d160e03a43418077170900c600180c8805303e450b401f803e00c42c1800311da024401486470d222c043078799002100c60e2803109aa2852018cb01142a007c0c580310c26195461f84d1108900c601483f7003f))) (q (ReplayFast.packedGroup 6 0xc095869519120d341894013802615dc2db85150b520c0417e870f15be123c01a801b0f39004e00982c50042058418085b7037a02742d48549004a0c1c40f84d8804b13d430c80268043004c162800d0042008e00c83bc8043004c162802c8027008c0098003006e0034010802509b1004e01b80230b6e135c0008013079a00f40cd834700a604ac0e5804a80a7000c02f840106ce1b5c69f40138ae2004c3528471002a2f9c4c8403d883600de0118163006e135c20a83cd022218da01bc15d02c600b6006883c804f16dc0134023801a1a14269805709aa0eec01b8163017e0f340978c4707e200b4676831906d6008c2588ce4806f135402b86850b6e012c01b84210032058405f8c4700a60fc418c84ab064e076c181803c80a7311c27b85b702f606643018db10b5900de2448d9f006d011635580850bf62e4a006c00d003e00442af805d0efe0b5425480f6806f13dc0ce402b8b560ecc2d440278b5216b457180bb006d003602e800d004e25ea006c00d05d20ab45c4801e801b00ac2bb800d008a0ba436b82e309821abc2028172808b0174036400d808a009c02e817100190116015805d05d20b8c15784c101b6059c0e68ace805701742c184d900560b0c03380a9008a2c4c17482e31286059c2968005002e036c6b9834b038e03ca022c05d004e260c001805d04960b0c0138c2b0b6e348403782df008a022c0734045919224243fc88d504ae046c2eb402b8056000c2c184d9004a014c022858b0d22183c0458d7680db009c3be406784962d7c6488163159e166403685a100cd00ae0e88064801f007c015800f135a1c840ef400f801e02bc4d9400f801e13544d540af801e26ac0f2858b0d22183c00188dd1aee257a007c00f136202bc4d9858b0d2e174c0588527010e1492058c00311ba02bc4d9858b0d1e1594240850312be30bc00f80190bfe0f4a057c00311ba00ac00789b10e4202bc2818505135e257c12981f7111e007c15a872f0006105c22f83a908da2c840648507036902be00789b1090202bc4c9402b803e00ac4d680b11356120405689b31326247c4ca86cd0cb6000c208801911ba26945a489a6816302b426a89b2815b264c01589ad123e15b42c386910cba265436680ad135500ae01584cd135500ae00188dd09a226cc0158108815f10ac4ca40ad8022061c00186bb11b9003e4c984d71366134c4d584cf135a045400740a980e20bac2898ae281471c74051843b122d028600f809f8032282a04ac45f018d022619e815080bf16c42b8855d00be025a033c5a504d101362c6812a808306044b181f48063135c0184039938e21ba018c6f1008200c46da803900ce0cf44f540398006007c20b8411144200e46da865b0cca191430a808914621294026408991f20ea44208977016a35f2033caaf009b13445174041806200e404f801f082e035400f84471b6a0cfc2d8855d00921ed442b841101661b8c09c89f8807300e402080030ee501066da8039067e010402686630cca192c30a80890f1a02cc23a83ee809b36d419f8aaf09a222da020cdb5067e302a01cc00311f2029c4524031806201043a88003007223e445284d1145e01344bb403980ce36d42ae833f011202542a18545093a198c32583ef003e00e412981968073000c3828039118d019e24d80030502019c04a825104ae234a033c00300ce23e204acdb5000602240508095003e1344208890b0fb6241a04acdb5012a09aa050cdb508821f2c20884d1015902566da8441031622d42688411116e1f6c4584041806236d4001890d0ed628cc4dd88b9067e128c33286150892216c0208afc806302544dd80890ed600c44a88db514660cfc24d87cf0892028400f4095812a1d4424d8cd70152019e0338976815302246da844119ae02a43e587a10822134412880ad8f8e1f6c3e640a9888202a44a682c513ea3202054cdb5067e126c22480a1058a14741e6834719bd028620880e5068e2c94069884f058a27d204acdb500061c1446f8031058a134412288c7003e242c482841101420252053c23504ce079c317870881471c74077409f800629c2015c02b003d022620b801e810b1aac0fd81fd193101d625f84d880df01bc2c8861b15c602f429d406f82c6275c188406793a628b40138a350b7a0b1412984d1145e07dc4528c3513d60d1c19e83b9003e11dc66f405d8032007a028c019071d00961258051013e007c04484d7078600946cc865102b1009600f84d301d2027c12583c300ba074c6c58d0f0012019455080670622180c042802507bd0176125805109ea133c00f852d0786017404f81db1b1611b45c18311040e13b40628555086605a46c2405d80260c6427684971b56362c1884051813e135c269800101d2014402e807500de11dc04283470b8d01be074806e813f03a426b80a680eb029c064405d80a2133c269824b0b8203a42cb8b83186a0c4439280e90e86017414b82950532076c051801d07fe027a02ec05d01c9014626b824b01d2074c3418bbb00a22e0c18882d505be353403280a9154201d435380ad1766045c4458189140501460e980e90d062eec687800903e6367c02884d709a6000412580a700ca02a4056887b114223040c4833d17f102b63558025015e236a054c86d0fda351c40c40a79802108a04ac09511ed028605380a111cd) (q (ReplayFast.packedGroup 6 0x102c0a68bf100020d8405280b3003a0e7c4384007801600842dd800708f9002e2dd857104220ad439784111686008400484d50016071c00b400b8016155c20884170ae20a843bb8029191a004a005c4110ae2051c2dd8021082e001400c800300160ad426b84d501ba323401f801b08fa0a4c2f2827103b5002e0018571082e1044010872f00160ad4009c417004200242088571028e1cbc5a1804d03961a0c002800305d211e40d281d303ae004c022807315a213541cf800106c202cc438401386b2056c00a400b801219d40098abf175e032c0264005800a074c005802188da3564397400b8822008c004800b002f0d1c026400b834200160058005082e15c42dd806b08be00ac01c802108fa00cc16d8164800b00242088417005a001400b81cb06ca0d24026846d078e14bc397402d80f601ca013c43b0001008623c85bb0ea601cc39783a70762075c1a3804d0011002e00c857100420854208800f08f2009c5f3800a804f041401080270429003e00c809480030004007402780e6194457a402189ae104420b84d5004200243418347004b0134011c4d1012d008623681ad078d002e0058040803b002c0dd401b801606ba00ac00b1925004e005809a80230034018800d09aa25ea006c00d1415002e008800b03b2004c0278a931a3a020c54540138022002c3418a9300f22a0a008c01314f2004c0088a7d001233cc53d836d1502002c53b801b0045004e00a801180261574008840108da1062008c0130022002c2c7859516a214ea00ac009002600541b9836f18962aaa00ac0090abe0d1c009800b003a2a5407080831519004e01080150026006c012800b00fe2a22012c07d0041004e0098021802a00842ae8025083100860108015076a157c2ae811306a600241a38a7b0086162c34c8376804300542ae8021084600960058a7708ee008e0418a748043040c53c401d954a2a9c1b88a7a802b005403f8a81001634140438a76802300440108a81010e0072010c0110016341200ec011002b002c54d808114ed004600e844f0a92163c2d380150012002c2af801100fe2a5c1b783471529007600a8c4b0012157c2a4858f0b4e0044556836f068e2aa200ac01514ea002c0418a76802b157423b801501fe108a00dc55d08ee349200ac55d1a3211dc1e584190746044a009c00b00fe2a4a008c55f0aba01d2005c00b0abe0d1c0ea8a9d0012004466881d506e62a8a008c1d5153e075400483711546004429b89c71a4d00462a685ce801707540eb8a788013111400685468003000c00084110016006401885b50012004c00a88f709a206cc02a835700360ea41a380510021006e00188d100321fc4092811b18c5005626885b5001210440d980190002002c0188347002a033c07589e909020f541ab856b085e094c6c78ae70c11005666d826106ae0242009c2f109ae000420885b50016002426881b30026005400d818b068e00ec66d401b80060bc44818873046a016466540138006004c47b835700a900562da8009082213440d98001082e157400c8003193e074c00e834d02fa04ac18f8d5f036e01dc104401381fa029c514401191e6239c04481c8801b007c0068021002616d40088c2d0b06000c16d801503be136200acd29165d003600680130b6a004461680210b06006c04684d88023008c00a858b0d22183c01085b50032003400480110ea21bc40c381b11aee089a011c58b004216d400c800d0012000c47a80230876064446f40238012000c0f0800e802b162c348800300320054538889b004a17d2010c009004235442da80190036023c28484f50b4e031c062402180321ccc5e580091aa201ca00ac00314e225ec1338b34802700643bf40098006007c00c8a7100460054004801f0b6a15ec2b18549002601240998065030e35bc5e0401380460054009801f003215ec0108025906625ea011c015003e00642bd8011030e008635d81e2802b15c405040098ae215e42bb857b003e004c00c801b11d6005401083bb0012158c0008a5f067e33d412880628043006c00c80031201006e0068092802b007c26980190ae2018400f80190ae2004c0018901003e00642b880130af6018c00f80190ae215e400980150876294a00ac01f0ae215dc1dd8019002600542828caa802b09442b885770776007c00c857911d6158c00a8db514ca0d5c0ca40158876004e00f8571013e004c00881870af600340498003002a007c26980ad0032158c2c386910d2e182c30785d3003635dc051401b90e600bc47a4015802607a42b8801f0b6a004c61680228027007c00c85711416007c00c8a990af600342b185890d22024c00f85b5003215dc2a4800302660124000801304ce29c2009c13b1155002e00f801912f50026240848514dd001e268800708e20b1426b84d5079a318400080090ae2001c2688c6109ae11c41e682c50aba004c2db800b002a0b4c12284e305d6169420d812707f60d5402381d300350056009857109a2001c23884d7058a002c26a855d0b6e00542808021060a2d12010c57100e21cec3ce400b96260b8c04c80690a3d00260888428800f1cbc33c83011aaa1b5c66182fd09a2004c26b805b0762006c268801309ae016c035857109aa19e436b8cc305fa16dc0888d0f0d060024003800b17d6067c0c9401b8ae21354000855d0b6e) (ReplayFast.packedGroup 2 0x1f00020064006400188220da40008021004a0022000c00708be105c0e5800100f62da2000c0030002105c0e9858d0d06001c2088571001e0112001c411004500062c6841706d2008400480190022000c26a8001034a032448280268003105c3418369000e11c422f8021000a00642b880030156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21658 : (runProg 6 (evenMask 217) (s21658,get4 s21658 0) p21658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h64 h79 h84 h93 h100 h102 h106 h108 h116 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u20 := (R u84 Z970 84)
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
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s21658 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4957,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5725 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z2220 108),(R Z7136 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3503⟩,⟨⟨(R u8 (R u7 Z341 7) 8),Z5216,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1341,Z6010,Z1341,Z1341⟩,⟨(R u57 Z2509 57),(R Z7448 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3829⟩,⟨⟨(R u108 Z581 108),(R Z5378 u106 106),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1638,Z6795,Z1638,Z1638⟩,(R Z2821 u102 102),(R Z4272 u102 102)⟩,⟨⟨(R u65 Z854 65),(R Z5553 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6950,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u121 Z3060 121),Z4745⟩⟩,⟨⟨⟨Z35,Z4984,Z35,Z35⟩,⟨(R u71 Z1158 71),(R Z5753 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z7204,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3591⟩,⟨⟨(R u65 Z427 65),(R Z5266 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z6546 u28 28),Z1391,Z1391⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7525 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3875⟩,⟨⟨Z632,Z5434,Z632,Z632⟩,⟨(R u1 Z1668 1),(R Z6842 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2878,(R Z4432 u106 106)⟩,⟨⟨(R u84 Z903 84),(R Z5604 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2007 71),(R Z6996 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 Z3255 127),Z4805⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5013 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1215 84),(R Z5775 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7278,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3663⟩,⟨⟨Z480,Z5301,Z480,Z480⟩,⟨Z1436,Z6725,Z1436,Z1436⟩,⟨(R u116 Z2646 116),Z7637,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4030⟩,⟨⟨Z684,(R Z5468 u106 106),Z684,Z684⟩,⟨Z1729,Z6889,Z1729,Z1729⟩,(R u57 Z2945 57),(R Z4542 u102 102)⟩,⟨⟨(R u84 Z1001 84),(R (R (R Z5653 u100 100) u102 102) u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u8 Z2049 8),(R Z7058 u28 28),(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u126 Z3305 126),(R Z4863 u106 106)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5037,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 Z1277 121),Z5828,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2438,Z7347,Z2438,Z2438⟩,Z3780⟩,⟨⟨(R Z541 u79 79),(R (R Z5352 u100 100) u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1554,(R Z6754 u28 28),Z1554,Z1554⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7747 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4100⟩,⟨⟨Z800,(R (R (R Z5521 u93 93) u100 100) u102 102),Z800,Z800⟩,⟨Z1805,Z6918,Z1805,Z1805⟩,(R u126 (R u121 Z2998 121) 126),Z4628⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5690 u100 100),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u121 Z2125 121),Z7101,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3417,(R Z4926 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4961,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R Z5729 u102 102),Z1114,Z1114⟩,⟨(R u108 Z2224 108),Z7153,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3524⟩,⟨⟨Z387,(R Z5231 u93 93),Z387,Z387⟩,⟨(R Z1364 u28 28),Z6306,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2538 121),Z7465,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3840⟩,⟨⟨(R u108 Z585 108),Z5391,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1646,Z6812,Z1646,Z1646⟩,(R u127 Z2853 127),Z4292⟩,⟨⟨Z873,(R Z5568 u93 93),Z873,Z873⟩,⟨Z1914,Z6965,Z1914,Z1914⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4773 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4992 u100 100) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),(R Z5759 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2302 46),(R Z7228 u28 28),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3610⟩,⟨⟨Z436,(R Z5271 u106 106),Z436,Z436⟩,⟨Z1423,Z6618,Z1423,Z1423⟩,⟨(R u116 Z2599 116),(R Z7568 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3988⟩,⟨⟨Z652,(R (R Z5454 u102 102) u106 106),Z652,Z652⟩,⟨(R u65 Z1694 65),Z6850,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨Z910,(R Z5610 u106 106),Z910,Z910⟩,⟨(R u71 Z2016 71),Z7011,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R Z3259 u125 125) 127),(R Z4820 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5017 u106 106),Z141,Z141⟩,⟨Z1223,(R Z5780 u106 106),Z1223,Z1223⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7297 u28 28),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3712⟩,⟨⟨(R Z489 u106 106),Z5321,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1461,Z6733,Z1461,Z1461⟩,⟨Z2665,(R Z7689 u28 28),Z2665,Z2665⟩,Z4060⟩,⟨⟨Z692,Z5475,Z692,Z692⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6894,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u121 Z2949 121),(R Z4562 u106 106)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5657 u100 100) u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2080 u72 72) u102 102),Z7068,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,Z3321,Z4870⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5044,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5844,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2449 u79 79),(R Z7359 u28 28),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3786⟩,⟨⟨Z546,(R Z5364 u102 102),Z546,Z546⟩,⟨(R u127 Z1586 127),Z6764,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2761,(R Z7753 u28 28),Z2761,Z2761⟩,Z4192⟩,⟨⟨(R Z807 u79 79),(R (R Z5533 u93 93) u102 102),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R Z1816 u100 100),(R Z6922 u28 28),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z3022 57),Z4636⟩,⟨⟨Z1053,(R (R Z5708 u102 102) u106 106),Z1053,Z1053⟩,⟨(R u46 Z2141 46),Z7113,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3428,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4970 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1119,(R Z5734 u102 102),Z1119,Z1119⟩,⟨(R u108 Z2274 108),(R Z7178 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3566⟩,⟨⟨(R u1 Z398 1),(R (R Z5247 u100 100) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R Z6410 u28 28),Z1375,Z1375⟩,⟨(R u121 Z2547 121),Z7495,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3859⟩,⟨⟨(R u108 Z590 108),Z5408,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1653,Z6830,Z1653,Z1653⟩,(R u127 Z2859 127),(R Z4332 u106 106)⟩,⟨⟨(R Z887 u20 20),(R (R Z5587 u100 100) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1922 u102 102),Z6977,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u126 Z3201 126),Z4780⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5004 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1175 71),(R Z5764 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7248 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3616⟩,⟨⟨Z453,Z5277,Z453,Z453⟩,⟨Z1427,Z6713,Z1427,Z1427⟩,⟨Z2632,(R Z7589 u28 28),Z2632,Z2632⟩,(R Z4006 u102 102)⟩,⟨⟨Z657,(R Z5458 u102 102),Z657,Z657⟩,⟨(R u65 Z1701 65),Z6863,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2916 116),(R (R Z4514 u102 102) u106 106)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5614 u106 106),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2022 71),Z7038,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u126 Z3291 126) 127),(R (R Z4839 u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z5022,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u57 Z1239 57),Z5791,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2423 u15 15) u39 39),Z7301,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3722⟩,⟨⟨Z493,(R (R Z5330 u93 93) u106 106),Z493,Z493⟩,⟨(R u126 Z1539 126),Z6741,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7699,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4078 u102 102)⟩,⟨⟨(R Z702 u110 110),Z5485,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),Z6903,(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,(R u121 Z2956 121),(R Z4576 u106 106)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5663 u100 100) u106 106),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u57 Z2086 57),Z7074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3333,Z4889⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5197 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1319,Z5958,Z1319,Z1319⟩,⟨(R u108 Z2487 108),(R Z7424 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3803⟩,⟨⟨Z557,(R Z5368 u102 102),Z557,Z557⟩,⟨Z1606,Z6782,Z1606,Z1606⟩,⟨(R Z2770 u125 125),Z7798,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4216 u106 106)⟩,⟨⟨(R u1 Z814 1),(R (R Z5538 u93 93) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,Z6926,Z1825,Z1825⟩,(R u127 (R u121 Z3045 121) 127),Z4654⟩,⟨⟨(R Z1073 u93 93),(R (R Z5712 u102 102) u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2189,Z7120,Z2189,Z2189⟩,Z3446,(R Z4942 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4977 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,(R Z5740 u102 102),Z1125,Z1125⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R Z7192 u28 28),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,Z3574⟩,⟨⟨(R u65 Z418 65),(R Z5261 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,Z6510,Z1386,Z1386⟩,⟨Z2556,(R Z7512 u28 28),Z2556,Z2556⟩,Z3863⟩,⟨⟨Z605,(R Z5423 u93 93),Z605,Z605⟩,⟨Z1657,Z6834,Z1657,Z1657⟩,(R u127 Z2866 127),Z4356⟩,⟨⟨(R u84 Z894 84),(R Z5600 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u46 Z1929 46),(R Z6992 u28 28),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u126 Z3208 126),Z4791⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5008 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1209 84),(R Z5769 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7265,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3647⟩,⟨⟨Z462,Z5289,Z462,Z462⟩,⟨Z1432,Z6720,Z1432,Z1432⟩,⟨(R u116 Z2640 116),(R Z7594 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4014⟩,⟨⟨(R u46 Z665 46),(R Z5464 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1718,Z6875,Z1718,Z1718⟩,Z2924,(R Z4526 u102 102)⟩,⟨⟨Z969,Z5627,Z969,Z969⟩,⟨Z2042,Z7047,Z2042,Z2042⟩,(R u126 Z3301 126),(R Z4856 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5030,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1265 121),Z5817,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u127 Z2430 127),Z7320,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3763⟩,⟨⟨Z522,(R Z5337 u93 93),Z522,Z522⟩,⟨(R u126 Z1545 126),Z6748,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7736 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4088⟩,⟨⟨Z770,Z5495,Z770,Z770⟩,⟨Z1779,Z6909,Z1779,Z1779⟩,(R u121 Z2963 121),Z4594⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5667 u100 100) u106 106),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u57 Z2099 57),Z7083,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3351,Z4921⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z5205,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1337,(R Z5990 u28 28),Z1337,Z1337⟩,⟨(R u108 Z2499 108),(R Z7444 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3824⟩,⟨⟨(R u108 Z576 108),(R Z5374 u106 106),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6786,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 Z2807 126),Z4230⟩,⟨⟨(R u65 Z843 65),(R (R Z5544 u93 93) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6938,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u127 (R u121 Z3056 121) 127),Z4738⟩,⟨⟨Z1077,(R Z5717 u102 102),Z1077,Z1077⟩,⟨(R Z2213 u44 44),(R Z7129 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3493,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4958,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,(R Z5726 u102 102),Z1103,Z1103⟩,⟨(R u108 Z2221 108),Z7145,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3519⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R (R Z5224 u93 93) u102 102),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1355,(R Z6062 u28 28),Z1355,Z1355⟩,⟨(R u57 Z2512 57),Z7455,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3830⟩,⟨⟨(R u108 Z582 108),(R Z5379 u106 106),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1640,Z6800,Z1640,Z1640⟩,Z2825,(R Z4276 u106 106)⟩,⟨⟨(R u65 Z856 65),(R Z5560 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,Z6953,Z1908,Z1908⟩,Z3071,Z4749⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4985,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),(R Z5755 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R (R Z2294 u100 100) u106 106) 108),(R Z7217 u28 28),(R u108 (R (R Z2294 u100 100) u106 106) 108),(R u108 (R (R Z2294 u100 100) u106 106) 108)⟩,Z3593⟩,⟨⟨(R u65 Z428 65),(R Z5268 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z6550 u28 28),Z1392,Z1392⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7526 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z5440,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u1 Z1672 1),(R Z6843 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2888,Z4440⟩,⟨⟨(R u84 Z904 84),(R Z5605 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2010 71),(R Z7000 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 Z3256 127),(R (R Z4815 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5014 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1217,(R Z5776 u106 106),Z1217,Z1217⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7293,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3665⟩,⟨⟨Z483,(R Z5316 u102 102),Z483,Z483⟩,⟨(R u84 Z1437 84),Z6726,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2647 116),(R Z7646 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4036⟩,⟨⟨Z686,(R Z5469 u106 106),Z686,Z686⟩,⟨Z1731,Z6890,Z1731,Z1731⟩,(R u57 Z2946 57),(R Z4548 u102 102)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5654 u100 100) u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2064,Z7059,Z2064,Z2064⟩,(R u126 Z3306 126),(R Z4865 u106 106)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z5039,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1282 u93 93),Z5832,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u127 Z2439 127),(R Z7355 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3782⟩,⟨⟨Z543,(R (R Z5353 u100 100) u106 106),Z543,Z543⟩,⟨(R (R Z1574 u15 15) u23 23),Z6756,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7748 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4108⟩,⟨⟨Z803,(R (R (R Z5522 u93 93) u100 100) u106 106),Z803,Z803⟩,⟨Z1808,Z6919,Z1808,Z1808⟩,Z3018,Z4630⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5691 u100 100),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u121 Z2126 121),Z7107,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3424,(R Z4927 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4963,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1115,(R Z5730 u102 102),Z1115,Z1115⟩,⟨(R u108 Z2225 108),Z7155,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3528⟩,⟨⟨(R u1 Z389 1),(R Z5233 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,(R Z6310 u28 28),Z1368,Z1368⟩,⟨(R u121 Z2541 121),Z7468,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3841⟩,⟨⟨(R u108 Z587 108),Z5392,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1649,Z6818,Z1649,Z1649⟩,Z2854,Z4300⟩,⟨⟨Z882,(R Z5569 u93 93),Z882,Z882⟩,⟨(R Z1919 u102 102),Z6971,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4774 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4995 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1171 71),(R Z5761 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z7232,Z2310,Z2310⟩,Z3613⟩,⟨⟨Z440,(R Z5272 u106 106),Z440,Z440⟩,⟨Z1424,Z6634,Z1424,Z1424⟩,⟨(R u116 Z2602 116),Z7572,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3992⟩,⟨⟨Z653,(R Z5455 u102 102),Z653,Z653⟩,⟨(R u65 Z1695 65),Z6856,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2905 116),(R (R Z4476 u100 100) u106 106)⟩,⟨⟨Z915,(R Z5611 u106 106),Z915,Z915⟩,⟨(R u71 Z2018 71),Z7015,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R Z3260 u125 125) 127),(R Z4827 u102 102)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5018 u106 106),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u84 Z1226 84),(R Z5781 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7298,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3713⟩,⟨⟨(R Z490 u106 106),Z5324,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6737,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2693 116),(R Z7690 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4064⟩,⟨⟨Z695,Z5476,Z695,Z695⟩,⟨(R (R Z1761 u100 100) u102 102),Z6895,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u121 Z2951 121),(R Z4564 u106 106)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5658 u100 100) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2081 u72 72) u100 100),Z7070,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,Z3323,Z4876⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5048,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5847,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2454,Z7383,Z2454,Z2454⟩,Z3787⟩,⟨⟨Z547,(R Z5365 u102 102),Z547,Z547⟩,⟨(R u127 Z1588 127),Z6773,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2766 u125 125),(R Z7754 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4196⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5534 u93 93) u102 102),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1817,Z6923,Z1817,Z1817⟩,(R u57 Z3032 57),Z4640⟩,⟨⟨Z1056,(R (R Z5709 u102 102) u106 106),Z1056,Z1056⟩,⟨(R u46 Z2143 46),Z7117,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3430,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4971 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,(R Z5735 u102 102),Z1121,Z1121⟩,⟨(R u108 Z2275 108),Z7180,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3568⟩,⟨⟨(R u1 Z402 1),(R (R Z5248 u100 100) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1378,(R Z6494 u28 28),Z1378,Z1378⟩,⟨(R u121 Z2548 121),(R Z7502 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3860⟩,⟨⟨(R u108 Z591 108),Z5413,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1654,Z6831,Z1654,Z1654⟩,(R u127 Z2860 127),Z4340⟩,⟨⟨(R Z888 u20 20),(R (R Z5588 u100 100) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1925,(R Z6982 u28 28),Z1925,Z1925⟩,(R u126 Z3203 126),Z4782⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5005 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,(R Z5765 u106 106),Z1182,Z1182⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7249 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3619⟩,⟨⟨Z456,Z5279,Z456,Z456⟩,⟨(R u84 Z1428 84),Z6714,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2634 u52 52),(R Z7590 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4008 u102 102)⟩,⟨⟨(R u46 Z659 46),(R Z5459 u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1703 65),Z6864,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2920,(R (R Z4516 u102 102) u106 106)⟩,⟨⟨(R u84 Z945 84),(R Z5615 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2023 71),Z7041,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R u126 Z3292 126) 127),(R (R Z4849 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5024,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1242 57),Z5794,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u63 63),Z7308,(R (R (R Z2426 u15 15) u39 39) u63 63),(R (R (R Z2426 u15 15) u39 39) u63 63)⟩,Z3742⟩,⟨⟨Z503,(R Z5332 u93 93),Z503,Z503⟩,⟨(R u126 Z1541 126),Z6742,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7713,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,(R Z4080 u102 102)⟩,⟨⟨(R Z703 u110 110),Z5486,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1765,Z6905,Z1765,Z1765⟩,(R u121 Z2957 121),(R Z4584 u106 106)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5664 u100 100) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u57 Z2089 57),Z7075,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3335,Z4890⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z5198 u106 106),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1322,Z5962,Z1322,Z1322⟩,⟨Z2489,Z7436,Z2489,Z2489⟩,Z3805⟩,⟨⟨Z573,(R Z5369 u102 102),Z573,Z573⟩,⟨Z1614,(R Z6783 u28 28),Z1614,Z1614⟩,⟨(R Z2771 u125 125),Z7800,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4218⟩,⟨⟨(R u1 Z817 1),(R (R Z5539 u93 93) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z6934,Z1831,Z1831⟩,(R u121 Z3047 121),Z4662⟩,⟨⟨(R Z1074 u93 93),(R (R Z5713 u102 102) u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2207,Z7122,Z2207,Z2207⟩,Z3447,Z4943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4980 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,(R Z5741 u102 102),Z1126,Z1126⟩,⟨(R u108 (R (R Z2290 u100 100) u106 106) 108),Z7194,(R u108 (R (R Z2290 u100 100) u106 106) 108),(R u108 (R (R Z2290 u100 100) u106 106) 108)⟩,Z3578⟩,⟨⟨(R u65 Z421 65),(R Z5262 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,Z6514,Z1388,Z1388⟩,⟨Z2560,Z7513,Z2560,Z2560⟩,Z3864⟩,⟨⟨Z609,(R Z5425 u93 93),Z609,Z609⟩,⟨Z1658,Z6836,Z1658,Z1658⟩,(R u127 Z2868 127),(R (R Z4384 u93 93) u106 106)⟩,⟨⟨Z899,(R Z5601 u102 102),Z899,Z899⟩,⟨Z1931,(R Z6993 u28 28),Z1931,Z1931⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126),Z4793⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5009 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1210,(R Z5770 u106 106),Z1210,Z1210⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7266,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3651⟩,⟨⟨Z469,Z5292,Z469,Z469⟩,⟨Z1433,(R Z6721 u28 28),Z1433,Z1433⟩,⟨(R u116 Z2642 116),(R Z7596 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4018⟩,⟨⟨Z679,(R Z5465 u106 106),Z679,Z679⟩,⟨Z1723,Z6884,Z1723,Z1723⟩,Z2928,(R Z4528 u102 102)⟩,⟨⟨(R u84 Z997 84),Z5629,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2044,Z7054,Z2044,Z2044⟩,(R u126 Z3302 126),(R Z4857 u102 102)⟩⟩,⟨⟨⟨Z247,Z5033,Z247,Z247⟩,⟨(R u121 Z1270 121),Z5818,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2432,Z7326,Z2432,Z2432⟩,Z3775⟩,⟨⟨Z529,(R Z5338 u93 93),Z529,Z529⟩,⟨(R u126 Z1546 126),Z6749,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2719,(R Z7741 u28 28),Z2719,Z2719⟩,Z4092⟩,⟨⟨Z777,Z5496,Z777,Z777⟩,⟨(R (R Z1787 u3 3) u39 39),Z6911,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R (R u121 Z2964 121) u125 125),Z4596⟩,⟨⟨(R u84 Z1017 84),(R (R Z5668 u100 100) u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2105,Z7084,Z2105,Z2105⟩,Z3353,Z4922⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z5206,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1338,Z5998,Z1338,Z1338⟩,⟨Z2500,(R Z7445 u28 28),Z2500,Z2500⟩,Z3826⟩,⟨⟨Z577,(R Z5375 u106 106),Z577,Z577⟩,⟨Z1633,Z6787,Z1633,Z1633⟩,(R u126 Z2809 126),Z4248⟩,⟨⟨(R u65 Z845 65),(R (R Z5545 u93 93) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z6939,Z1871,Z1871⟩,(R u127 (R u121 Z3057 121) 127),(R Z4740 u102 102)⟩,⟨⟨Z1079,(R Z5718 u102 102),Z1079,Z1079⟩,⟨(R u108 Z2216 108),(R Z7130 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3498,Z4950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4959,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R Z5727 u102 102),Z1105,Z1105⟩,⟨(R u108 Z2222 108),Z7147,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3521⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R (R Z5225 u93 93) u106 106),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1358,Z6202,Z1358,Z1358⟩,⟨(R u57 Z2518 57),Z7461,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3833⟩,⟨⟨Z583,(R Z5380 u106 106),Z583,Z583⟩,⟨Z1642,Z6807,Z1642,Z1642⟩,Z2826,Z4284⟩,⟨⟨Z859,(R Z5563 u93 93),Z859,Z859⟩,⟨Z1909,(R Z6961 u28 28),Z1909,Z1909⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4768⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4987,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),(R Z5756 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,Z7221,Z2295,Z2295⟩,Z3594⟩,⟨⟨(R u65 Z430 65),(R Z5269 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1421,Z6602,Z1421,Z1421⟩,⟨(R u116 Z2587 116),(R Z7530 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3976⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5443 u100 100) u102 102),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u65 Z1689 65),(R Z6845 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4470 u100 100) u102 102)⟩,⟨⟨(R u84 Z905 84),(R Z5608 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2012 71),Z7003,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z3257 127),(R (R Z4816 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5015 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1219 84),(R Z5777 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7295,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3703⟩,⟨⟨Z487,(R Z5317 u106 106),Z487,Z487⟩,⟨(R u84 Z1438 84),Z6731,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 Z2649 116),(R Z7647 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4042⟩,⟨⟨Z689,(R Z5470 u106 106),Z689,Z689⟩,⟨Z1734,(R Z6891 u28 28),Z1734,Z1734⟩,(R u57 Z2947 57),(R Z4556 u106 106)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5655 u100 100) u102 102),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z7060,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,Z3317,(R Z4866 u106 106)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z5040,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1288,Z5833,Z1288,Z1288⟩,⟨(R u127 Z2441 127),(R Z7356 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3783⟩,⟨⟨(R Z544 u79 79),(R Z5357 u100 100),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R (R Z1577 u15 15) u23 23) u63 63),Z6758,(R (R (R Z1577 u15 15) u23 23) u63 63),(R (R (R Z1577 u15 15) u23 23) u63 63)⟩,⟨Z2748,(R Z7749 u28 28),Z2748,Z2748⟩,Z4112⟩,⟨⟨(R (R Z805 u72 72) u79 79),(R (R Z5529 u93 93) u100 100),(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨(R Z1813 u100 100),Z6920,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z3020 57),Z4632⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5696 u100 100),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u121 Z2128 121),(R Z7108 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3425,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4968 u93 93) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1116,(R Z5732 u102 102),Z1116,Z1116⟩,⟨Z2230,Z7158,Z2230,Z2230⟩,Z3563⟩,⟨⟨(R u1 Z392 1),(R Z5236 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,Z6318,Z1373,Z1373⟩,⟨(R u121 Z2542 121),Z7469,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3854⟩,⟨⟨(R u108 Z588 108),Z5394,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1651,Z6823,Z1651,Z1651⟩,Z2855,(R Z4316 u93 93)⟩,⟨⟨Z884,(R Z5573 u93 93),Z884,Z884⟩,⟨(R Z1920 u102 102),(R Z6972 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u116 (R u108 Z3117 108) 116),Z4776⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5002 u102 102) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1172 71),(R Z5762 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2332,Z7235,Z2332,Z2332⟩,Z3614⟩,⟨⟨Z446,(R Z5274 u106 106),Z446,Z446⟩,⟨(R u84 Z1425 84),Z6642,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2611,(R Z7578 u28 28),Z2611,Z2611⟩,(R Z3996 u93 93)⟩,⟨⟨Z654,(R Z5456 u102 102),Z654,Z654⟩,⟨(R u65 Z1698 65),Z6858,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2910 116),(R Z4486 u100 100)⟩,⟨⟨Z917,(R Z5612 u106 106),Z917,Z917⟩,⟨(R u71 Z2019 71),Z7022,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R Z3261 u125 125) 127),(R Z4828 u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z5019 u106 106),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R Z1232 u72 72),(R Z5783 u106 106),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u46 Z2370 46),Z7299,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3715⟩,⟨⟨(R Z491 u106 106),(R Z5327 u93 93),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6738 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7691 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4068 u93 93)⟩,⟨⟨(R Z700 u110 110),Z5481,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6901,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u121 Z2952 121),(R Z4566 u106 106)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5660 u100 100) u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z7072 u28 28),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,Z3325,Z4878⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5052,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5850,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2485 108),(R Z7413 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3789⟩,⟨⟨Z548,(R Z5366 u102 102),Z548,Z548⟩,⟨(R u127 Z1597 127),Z6779,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2767 u125 125),(R Z7762 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4210 u102 102)⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R (R Z5535 u93 93) u102 102),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨Z1819,Z6924,Z1819,Z1819⟩,(R u57 Z3033 57),Z4644⟩,⟨⟨(R Z1070 u93 93),(R (R Z5710 u102 102) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u46 Z2154 46),(R Z7118 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3441,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4972 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1123,(R Z5736 u102 102),Z1123,Z1123⟩,⟨(R u108 Z2278 108),Z7182,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3570⟩,⟨⟨(R u1 Z405 1),(R (R Z5258 u102 102) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1379,Z6502,Z1379,Z1379⟩,⟨(R u121 Z2550 121),Z7503,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3861⟩,⟨⟨Z593,(R (R Z5420 u93 93) u102 102),Z593,Z593⟩,⟨Z1655,Z6832,Z1655,Z1655⟩,(R u127 Z2862 127),Z4344⟩,⟨⟨(R u84 Z891 84),(R (R Z5598 u102 102) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u46 Z1926 46),Z6986,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u126 Z3204 126),(R Z4788 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5006 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1197,(R Z5766 u106 106),Z1197,Z1197⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7251 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3620⟩,⟨⟨Z459,Z5285,Z459,Z459⟩,⟨(R u84 Z1429 84),Z6715,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2635 u52 52),(R Z7591 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4010 u106 106)⟩,⟨⟨(R u46 Z661 46),(R Z5460 u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1704 65),Z6866,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2921 116),(R Z4520 u102 102)⟩,⟨⟨(R u84 Z948 84),Z5617,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2030,(R Z7043 u28 28),Z2030,Z2030⟩,(R u127 (R u126 Z3293 126) 127),(R Z4851 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5026,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1245 57),Z5799,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2428,Z7309,Z2428,Z2428⟩,Z3756⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5334 u93 93),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u126 Z1542 126),Z6743,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7718,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R Z4082 u106 106)⟩,⟨⟨(R Z704 u110 110),Z5491,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1768,Z6906,Z1768,Z1768⟩,(R u121 Z2961 121),Z4590⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5665 u100 100) u106 106),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u57 Z2095 57),Z7076,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3339,Z4891⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),Z5200,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1326,Z5970,Z1326,Z1326⟩,⟨(R u108 Z2497 108),Z7437,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3806⟩,⟨⟨Z574,(R Z5370 u102 102),Z574,Z574⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6784,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2800 126),Z7809,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4226⟩,⟨⟨(R u1 Z823 1),(R (R Z5542 u93 93) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6936 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u121 Z3048 121),Z4666⟩,⟨⟨(R Z1075 u93 93),(R (R Z5714 u102 102) u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2210 u44 44),Z7123,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3489,Z4944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4981 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1127,(R Z5745 u102 102),Z1127,Z1127⟩,⟨(R u108 (R Z2291 u106 106) 108),Z7197,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3579⟩,⟨⟨(R u65 Z422 65),(R Z5263 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z6538 u28 28),Z1389,Z1389⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7522 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5432 u102 102),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1659,(R Z6840 u28 28),Z1659,Z1659⟩,(R u127 Z2869 127),(R Z4396 u93 93)⟩,⟨⟨(R u84 Z901 84),(R Z5602 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u46 Z1935 46),(R Z6994 u28 28),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u127 Z3242 127),Z4797⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5010 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1212,(R Z5771 u106 106),Z1212,Z1212⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7267,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3656⟩,⟨⟨Z472,Z5295,Z472,Z472⟩,⟨(R u84 Z1434 84),Z6723,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2644 116),Z7599,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4020⟩,⟨⟨Z680,(R Z5466 u106 106),Z680,Z680⟩,⟨Z1724,Z6885,Z1724,Z1724⟩,(R u57 Z2939 57),(R Z4530 u102 102)⟩,⟨⟨(R u84 Z998 84),Z5635,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2047,Z7056,Z2047,Z2047⟩,(R u126 Z3303 126),(R Z4860 u106 106)⟩⟩,⟨⟨⟨Z267,Z5034,Z267,Z267⟩,⟨(R u121 Z1271 121),Z5820,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u127 Z2433 127),Z7332,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3776⟩,⟨⟨Z535,(R Z5342 u106 106),Z535,Z535⟩,⟨(R Z1547 u93 93),Z6750,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2735,(R Z7742 u28 28),Z2735,Z2735⟩,Z4094⟩,⟨⟨Z796,(R (R Z5510 u93 93) u102 102),Z796,Z796⟩,⟨(R (R Z1788 u3 3) u39 39),Z6912,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u126 (R u121 Z2992 121) 126),Z4622⟩,⟨⟨Z1023,(R (R Z5669 u100 100) u106 106),Z1023,Z1023⟩,⟨(R u121 Z2121 121),Z7095,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3355,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5211 u102 102),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1339,Z6002,Z1339,Z1339⟩,⟨(R Z2504 u110 110),(R Z7446 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3827⟩,⟨⟨Z578,(R Z5376 u106 106),Z578,Z578⟩,⟨Z1635,Z6788,Z1635,Z1635⟩,(R u126 Z2813 126),Z4256⟩,⟨⟨(R u65 Z847 65),(R (R Z5547 u93 93) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z6940,Z1879,Z1879⟩,(R u121 Z3058 121),(R Z4741 u106 106)⟩,⟨⟨Z1082,(R Z5719 u102 102),Z1082,Z1082⟩,⟨(R u108 Z2217 108),(R Z7131 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3500,(R Z4955 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4960,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1107,(R Z5728 u102 102),Z1107,Z1107⟩,⟨(R u108 Z2223 108),Z7149,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3522⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R Z5227 u93 93),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R Z1363 u28 28),Z6210,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2535 121),Z7463,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3835⟩,⟨⟨Z584,Z5382,Z584,Z584⟩,⟨Z1644,(R Z6808 u28 28),Z1644,Z1644⟩,(R (R (R Z2850 u23 23) u39 39) u63 63),Z4286⟩,⟨⟨Z864,(R Z5566 u93 93),Z864,Z864⟩,⟨Z1911,Z6963,Z1911,Z1911⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4991 u100 100) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1167 71),(R Z5758 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2300 46),Z7227,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3608⟩,⟨⟨(R u65 Z431 65),(R Z5270 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1422 84),Z6610,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u116 Z2598 116),Z7533,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3984⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5444 u100 100) u106 106),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u65 Z1692 65),(R Z6847 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4472 u100 100) u102 102)⟩,⟨⟨Z908,(R Z5609 u106 106),Z908,Z908⟩,⟨(R u71 Z2013 71),Z7009,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R Z3258 u125 125) 127),(R Z4818 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5016 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1221 84),(R Z5779 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7296,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3708⟩,⟨⟨(R Z488 u106 106),Z5319,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1443,Z6732,Z1443,Z1443⟩,⟨Z2651,(R Z7688 u28 28),Z2651,Z2651⟩,Z4056⟩,⟨⟨Z690,Z5473,Z690,Z690⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6892,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4560 u106 106)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5656 u100 100) u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z7061,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,Z3319,Z4868⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),Z5043,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5835,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2444 127),(R Z7357 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3784⟩,⟨⟨(R Z545 u79 79),(R (R Z5363 u102 102) u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1584,Z6759,Z1584,Z1584⟩,⟨Z2757,(R Z7751 u28 28),Z2757,Z2757⟩,Z4116⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R (R (R Z5532 u93 93) u102 102) u106 106),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R Z1814 u100 100),Z6921,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3021 57),Z4634⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5705 u100 100),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R Z2131 u106 106),Z7109,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3427,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4969 u93 93) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,(R Z5733 u102 102),Z1118,Z1118⟩,⟨Z2241,Z7176,Z2241,Z2241⟩,Z3564⟩,⟨⟨(R u1 Z396 1),(R Z5237 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1374,Z6322,Z1374,Z1374⟩,⟨(R u121 Z2544 121),Z7474,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3858⟩,⟨⟨Z589,Z5395,Z589,Z589⟩,⟨Z1652,(R Z6829 u28 28),Z1652,Z1652⟩,(R u127 Z2856 127),(R Z4328 u102 102)⟩,⟨⟨(R Z885 u20 20),(R Z5577 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1921 u102 102),Z6976,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u126 Z3200 126),Z4778⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5003 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1174 71),(R Z5763 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2339,Z7242,Z2339,Z2339⟩,Z3615⟩,⟨⟨Z452,(R Z5275 u106 106),Z452,Z452⟩,⟨Z1426,Z6654,Z1426,Z1426⟩,⟨Z2613,Z7582,Z2613,Z2613⟩,(R Z4002 u100 100)⟩,⟨⟨(R u46 Z656 46),(R Z5457 u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1700 65),Z6860,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2914,(R Z4490 u100 100)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5613 u106 106),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2021 71),Z7037,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R Z3263 u125 125) 127),(R (R Z4838 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5021,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1235,(R Z5786 u106 106),Z1235,Z1235⟩,⟨Z2401,Z7300,Z2401,Z2401⟩,Z3716⟩,⟨⟨(R Z492 u106 106),(R (R Z5329 u93 93) u102 102),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6740,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7692 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4076 u100 100)⟩,⟨⟨(R Z701 u110 110),Z5483,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6902,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u121 Z2955 121),(R Z4568 u106 106)⟩,⟨⟨(R u84 Z1010 84),(R (R Z5661 u100 100) u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2083,Z7073,Z2083,Z2083⟩,Z3327,Z4880⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5194 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1317,Z5858,Z1317,Z1317⟩,⟨(R u108 Z2486 108),Z7417,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3801⟩,⟨⟨Z551,(R Z5367 u102 102),Z551,Z551⟩,⟨(R (R Z1600 u79 79) u93 93),Z6780,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2769 u125 125),Z7782,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4214 u106 106)⟩,⟨⟨Z811,(R (R Z5536 u93 93) u102 102),Z811,Z811⟩,⟨Z1822,Z6925,Z1822,Z1822⟩,(R u57 Z3034 57),Z4650⟩,⟨⟨Z1072,(R (R Z5711 u102 102) u106 106),Z1072,Z1072⟩,⟨(R (R Z2160 u44 44) u58 58),Z7119,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3443,(R Z4941 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4973 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1124,(R Z5738 u102 102),Z1124,Z1124⟩,⟨(R u108 Z2287 108),Z7183,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3572⟩,⟨⟨(R u65 Z415 65),(R Z5260 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z6506,Z1384,Z1384⟩,⟨(R u121 Z2551 121),Z7504,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3862⟩,⟨⟨Z599,(R (R Z5421 u93 93) u106 106),Z599,Z599⟩,⟨Z1656,Z6833,Z1656,Z1656⟩,(R u127 Z2865 127),Z4348⟩,⟨⟨(R u84 Z892 84),(R Z5599 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,Z6987,Z1928,Z1928⟩,(R u126 Z3206 126),(R Z4789 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5007 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1202 8),(R Z5768 u106 106),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7252 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3632⟩,⟨⟨Z461,Z5287,Z461,Z461⟩,⟨(R u84 Z1431 84),Z6716,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2637 u52 52),(R Z7592 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4012 u106 106)⟩,⟨⟨Z663,(R Z5461 u102 102),Z663,Z663⟩,⟨Z1706,Z6869,Z1706,Z1706⟩,(R u116 Z2923 116),(R Z4524 u102 102)⟩,⟨⟨(R u84 Z952 84),Z5622,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2041,Z7044,Z2041,Z2041⟩,(R u127 (R u126 Z3294 126) 127),(R Z4853 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5029,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),Z5802,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2429,Z7314,Z2429,Z2429⟩,Z3757⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5335 u93 93),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u126 Z1544 126),Z6745,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7735 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z4084 u106 106)⟩,⟨⟨Z758,Z5494,Z758,Z758⟩,⟨Z1773,(R Z6907 u28 28),Z1773,Z1773⟩,(R u121 Z2962 121),Z4592⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5666 u100 100) u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u57 Z2097 57),Z7077,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3341,Z4894⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z5203,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1336,Z5986,Z1336,Z1336⟩,⟨(R u108 Z2498 108),Z7438,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3823⟩,⟨⟨Z575,(R Z5373 u106 106),Z575,Z575⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6785,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2803 126),Z7824,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4228⟩,⟨⟨(R u1 Z830 1),(R (R Z5543 u93 93) u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6937,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u127 (R u121 Z3055 121) 127),Z4734⟩,⟨⟨Z1076,(R (R Z5715 u102 102) u106 106),Z1076,Z1076⟩,⟨(R Z2212 u44 44),(R Z7128 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3491,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4983,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,(R Z5750 u102 102),Z1128,Z1128⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z7203,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,Z3589⟩,⟨⟨(R u65 Z424 65),(R Z5265 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z6542 u28 28),Z1390,Z1390⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7524 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5433 u106 106),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u1 Z1663 1),(R Z6841 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2874,(R Z4426 u102 102)⟩,⟨⟨(R u84 Z902 84),(R Z5603 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1937,(R Z6995 u28 28),Z1937,Z1937⟩,(R u127 Z3254 127),(R Z4803 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5012 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1213 84),(R Z5772 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7272,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3658⟩,⟨⟨Z478,Z5299,Z478,Z478⟩,⟨(R u84 Z1435 84),Z6724,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2645 116),(R Z7633 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4028⟩,⟨⟨Z681,(R Z5467 u106 106),Z681,Z681⟩,⟨Z1726,Z6887,Z1726,Z1726⟩,(R u57 Z2941 57),(R Z4540 u102 102)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5640,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u8 Z2048 8),Z7057,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u126 Z3304 126),(R Z4862 u106 106)⟩⟩,⟨⟨⟨Z290,Z5036,Z290,Z290⟩,⟨(R u121 Z1276 121),Z5826,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u127 Z2435 127),Z7334,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3778⟩,⟨⟨(R Z540 u79 79),Z5344,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1553,Z6753,Z1553,Z1553⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7743 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4096⟩,⟨⟨Z797,(R (R Z5511 u93 93) u106 106),Z797,Z797⟩,⟨Z1802,Z6917,Z1802,Z1802⟩,(R u126 (R u121 Z2996 121) 126),Z4624⟩,⟨⟨Z1032,(R (R Z5670 u100 100) u106 106),Z1032,Z1032⟩,⟨(R u121 Z2123 121),(R Z7097 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3412,Z4924⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R Z5212 u106 106),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1340,Z6006,Z1340,Z1340⟩,⟨Z2507,(R Z7447 u28 28),Z2507,Z2507⟩,Z3828⟩,⟨⟨(R u108 Z579 108),(R Z5377 u106 106),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1637,Z6790,Z1637,Z1637⟩,(R u126 Z2816 126),(R Z4260 u93 93)⟩,⟨⟨(R u65 Z849 65),(R (R Z5548 u93 93) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z6949 u28 28),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u121 Z3059 121),Z4743⟩,⟨⟨Z1088,(R Z5722 u102 102),Z1088,Z1088⟩,⟨(R u108 Z2219 108),(R Z7132 u28 28),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3501,(R Z4956 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21658 ok21658)
