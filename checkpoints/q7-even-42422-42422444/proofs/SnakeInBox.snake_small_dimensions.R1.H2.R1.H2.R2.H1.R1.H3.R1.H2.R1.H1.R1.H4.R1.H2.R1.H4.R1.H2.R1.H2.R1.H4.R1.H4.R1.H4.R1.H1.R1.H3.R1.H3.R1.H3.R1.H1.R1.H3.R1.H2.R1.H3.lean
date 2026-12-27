import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s29245 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342703) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 837769594705231926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 7453115184498247565320) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 855775192826560534) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155211) (lf 102263037575179) (lf 1155211) (lf 1155211)) (node (lf 11745468587) (lf 1117009263874179136) (lf 11745468587) (lf 11745468587)) (node (lf 99739700883462732043010058) (lf 7010510420318724866056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 909811794104107034) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 1117024658043895920) (lf 12013756563) (lf 12013756563)) (node (lf 4362477585) (lf 9150666049822886068324) (lf 4362477585) (lf 4362477585)) (node (lf 9003002018649834291348) (lf 909804095509020684) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 7969903257133114802212) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 1026915279751872556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 3825655861) (lf 1103483074110750746) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 909808493555531796) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 7969876242132420296752) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335431) (lf 85770966892555) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 8486484158687564480566) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 720650709317632008) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040878251) (lf 999903577189629974) (lf 16040878251) (lf 16040878251))) (node (node (lf 112711552966797) (lf 126453166161984) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351104630041640972) (lf 125352782102592) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906480325) (lf 7453277314084833198088) (lf 15906480325) (lf 15906480325)) (node (lf 7986798647) (lf 7453250305681208459296) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408773) (lf 9150395794262824747036) (lf 14295408773) (lf 14295408773)) (node (lf 12282405043) (lf 1103486371437723656) (lf 12282405043) (lf 12282405043)) (node (lf 1108004270019068102) (lf 7969714092754625363980) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211543) (lf 7010591501604692099110) (lf 3211543) (lf 3211543))) (node (node (lf 8117414155484147122316) (lf 9150666019036560490540) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 32439015923739) (lf 1103490771363348516) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810593) (lf 6493992585651732906004) (lf 1810593) (lf 1810593)) (node (lf 3408201) (lf 7969876246530466807864) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630618117) (lf 1035922481355735084) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 1080966172667019322) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026932878448541828) (lf 6493947543058389352456) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676909) (lf 720660609754202138) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 9060728904) (lf 1433745) (lf 1433745)) (node (lf 6936768500368374268044) (lf 125352782102600) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1974417) (lf 7305793433487435923464) (lf 1974417) (lf 1974417)) (node (lf 136905573990584) (lf 7969903254934091546656) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14563942537) (lf 1080949679992602652) (lf 14563942537) (lf 14563942537)) (node (lf 103916265447603) (lf 1103490769752735756) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711885015) (lf 8191102043237306908684) (lf 16711885015) (lf 16711885015)) (node (lf 3244321) (lf 8191237165519779430438) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 1026919677798383668) (lf 12819095707) (lf 12819095707)) (node (lf 12685107373) (lf 1103500667773452336) (lf 12685107373) (lf 12685107373)) (node (lf 1603338648727339076) (lf 7453313349478921994260) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473749) (lf 882809987549134910) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 100064886784054) (lf 188423) (lf 188423)) (node (lf 7046897701) (lf 119852807815232) (lf 7046897701) (lf 7046897701)) (node (lf 126457193447558) (lf 7969714090555602108424) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175194289) (lf 7969786158045244817434) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456909) (lf 116557293273172) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 9150611997831264501844) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 666609712141336588) (lf 14698569875) (lf 14698569875)) (node (lf 925761) (lf 7231916400593078714404) (lf 925761) (lf 925761))) (node (node (lf 120407194837147) (lf 1116978477951549468) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123407855654) (lf 134700107366420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245001371) (lf 7969849200743446724620) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506477) (lf 7453340383171314171946) (lf 3506477) (lf 3506477))) (node (node (lf 1319057) (lf 9150611980239078457396) (lf 1319057) (lf 1319057)) (node (lf 96114251522628260181950494) (lf 1103512763877933126) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029808136231) (lf 972858890352525332) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 972886378143219782) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 155659) (lf 3506547) (lf 155659) (lf 155659)) (node (lf 3557138469) (lf 963870381587300406) (lf 3557138469) (lf 3557138469)) (node (lf 13624713411) (lf 666607513118081032) (lf 13624713411) (lf 13624713411)) (node (lf 8121032807) (lf 909820588183601174) (lf 8121032807) (lf 8121032807))) (node (node (lf 1155085) (lf 112155286831115) (lf 1155085) (lf 1155085)) (node (lf 11745452195) (lf 1035945568885194816) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 7969741112153366380552) (lf 14698504387) (lf 14698504387)) (node (lf 2040053) (lf 8781623041275036631066) (lf 2040053) (lf 2040053))) (node (node (lf 46732801187861) (lf 131950724497520) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 1117019159881777254) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 6272586616372495335436) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 999889284209819684) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 94566456229932) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120639543) (lf 134700510019610) (lf 8120639543) (lf 8120639543)) (node (lf 12913148743045081579550) (lf 7010456383720266088468) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309887) (lf 891809490222497840) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 918820094950866972) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 9150611981338590085174) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 792708304429301768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130857723248810) (lf 108858631045142) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 7527046286980976582794) (lf 136347495432203) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 1117024657037197376) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 7231952413996934955016) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130743) (lf 792721502327144480) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230220957683957892) (lf 8412535038512355262492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550856883) (lf 1103500665089097736) (lf 12550856883) (lf 12550856883)) (node (lf 48934106603593) (lf 7010501415318493364236) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326231) (lf 7969822193439333613606) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 8043600170231632674868) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559979) (lf 1103512761596231716) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913040483) (lf 738671709728833556) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 8191246182614638837816) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 98960341893131) (lf 9463472261) (lf 9463472261)) (node (lf 2617548809) (lf 102263037689914) (lf 2617548809) (lf 2617548809)) (node (lf 1630279) (lf 7453178234893030866952) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 7453223280784909303834) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433735) (lf 954875276826345483) (lf 1433735) (lf 1433735)) (node (lf 8707709974640019669132) (lf 131949851967560) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 882780300735184904) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 6789149506826970382372) (lf 1941725) (lf 1941725))) (node (node (lf 118757994430600) (lf 1026906483658915868) (lf 118757994430600) (lf 118757994430600)) (node (lf 101716973625493) (lf 1103466581033435156) (lf 101716973625493) (lf 101716973625493)) (node (lf 2040025) (lf 765688909446594572) (lf 2040025) (lf 2040025)) (node (lf 3408169) (lf 7969903258232626429990) (lf 3408169) (lf 3408169))) (node (node (lf 1318945) (lf 98964502741044) (lf 1318945) (lf 1318945)) (node (lf 12684992669) (lf 1103490772705525816) (lf 12684992669) (lf 12684992669)) (node (lf 1603338648727093284) (lf 7453340371076686266388) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424599) (lf 7969903271426765963326) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 100064014286859) (lf 1368199) (lf 1368199)) (node (lf 7046832137) (lf 136347495497792) (lf 7046832137) (lf 7046832137)) (node (lf 57729259987013) (lf 6272631650169745866760) (lf 57729259987013) (lf 57729259987013)) (node (lf 974899) (lf 828747000811290650) (lf 974899) (lf 974899))) (node (node (lf 1187977) (lf 1080981567373705302) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 1117009264277127252) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522516036) (lf 6124985642184786214924) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227907) (lf 792723701350400036) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 9150395803058917769260) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 101717107957927) (lf 134701314785302) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253801626) (lf 882782499758440460) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391797) (lf 7969903260431649685546) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 9150666023434607001652) (lf 2886000675) (lf 2886000675)) (node (lf 105015844192430) (lf 134705073422430) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407143526599) (lf 909811792090447894) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375461) (lf 8781623067663315697738) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1080963973643763766) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 7010429355525432049672) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 972874282441244694) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000833945388945089052676) (lf 117656804573248) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 1026940568519524416) (lf 1417261) (lf 1417261)) (node (lf 182524098199564) (lf 7453250292487068925960) (lf 182524098199564) (lf 182524098199564)) (node (lf 8523817079) (lf 7453223284083444187168) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537312403) (lf 6641602571436743295004) (lf 10537312403) (lf 10537312403)) (node (lf 1080961229026328720) (lf 134699301388296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511405016791359471638) (lf 7453178237092054122508) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260687) (lf 7453250308979743342630) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638221) (lf 8855392013067104190508) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120705081) (lf 1103486373048336416) (lf 8120705081) (lf 8120705081)) (node (lf 14967070879) (lf 693635713455046676) (lf 14967070879) (lf 14967070879)) (node (lf 3195205) (lf 8191327243009885143088) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 1080949681536499740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 1116992771602710582) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907840311491) (lf 891787497707847688) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974509) (lf 118754235842582) (lf 1974509) (lf 1974509))) (node (node (lf 385041) (lf 9329164352) (lf 385041) (lf 385041)) (node (lf 103915460059277) (lf 1117009263874179144) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 8191183105831576469512) (lf 6375989323) (lf 6375989323)) (node (lf 1117028512710705334) (lf 828750299346173984) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517546408279781031942) (lf 837755301054070812) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824083) (lf 1103463281961631756) (lf 12550824083) (lf 12550824083)) (node (lf 1549287205854937160) (lf 7969732107153134878732) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3277083) (lf 7305766428382346068006) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 837768491032854580) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 1103500667102363686) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789603) (lf 7453232284685629177876) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 8191264197013148352568) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 1026919677798285323) (lf 10000375941) (lf 10000375941)) (node (lf 7046832167) (lf 963872583295090746) (lf 7046832167) (lf 7046832167)) (node (lf 56630151012419) (lf 6051252706886319079432) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175194343) (lf 7010510430214329516058) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957193) (lf 1035940073541779532) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 9150611993433217990732) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 8781541966586139164680) (lf 14430150867) (lf 14430150867)) (node (lf 8523735135) (lf 747687705076613156) (lf 8523735135) (lf 8523735135))) (node (node (lf 972878685320413320) (lf 7896161312436369653788) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9002839869819446395028) (lf 1103475377126588436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558297154224275482) (lf 792710507210866700) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 8191327237512327004198) (lf 3195179) (lf 3195179))) (node (node (lf 1297071879269629968) (lf 98964502806580) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35738356244527) (lf 1103500668712976446) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099008066820260004) (lf 7969876226739257507860) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342681) (lf 7969885260326791331908) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9740205138888510980100) (lf 954865384644313146) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10920940896786848202760) (lf 1035940071326974016) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57729259986953) (lf 7231862342004387381256) (lf 57729259986953) (lf 57729259986953)) (node (lf 1666396739890462770) (lf 8191210137324945391642) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 1035953267949748324) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 1080981566769725526) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 7010429357724455305228) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 828752498369429540) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 8412535047308448284716) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802505322663) (lf 134703730999318) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853197) (lf 8191264172823892541452) (lf 14832853197) (lf 14832853197)) (node (lf 3522869) (lf 7305739412282139934768) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 837769591081353270) (lf 11476967587) (lf 11476967587)) (node (lf 860289795624386718) (lf 5682227753418909384712) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 135805189808295) (lf 972865486348091414) (lf 135805189808295) (lf 135805189808295)) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 99517413499013) (lf 918834387998048310) (lf 99517413499013) (lf 99517413499013)) (node (lf 8338874188302428700867) (lf 7969660047360073564168) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121098345) (lf 101162049536022) (lf 8121098345) (lf 8121098345))) (node (node (lf 95118293082253) (lf 125351036977163) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 119855223881792) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 6789194527430081380360) (lf 13758980237) (lf 13758980237)) (node (lf 8523800679) (lf 7305658338692754096160) (lf 8523800679) (lf 8523800679))) (node (node (lf 10537312389) (lf 8486276978811053899804) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 1103473177297993736) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631495) (lf 7010483400919983849484) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195157) (lf 7305703377987562766374) (lf 3195157) (lf 3195157))) (node (node (lf 6936696433977169445004) (lf 8855464070661142249516) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711622837) (lf 1103473179177041956) (lf 16711622837) (lf 16711622837)) (node (lf 14967087265) (lf 7305631310497920057364) (lf 14967087265) (lf 14967087265)) (node (lf 3227975) (lf 7453340390867895566392) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 94562295316491) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 963872580610555962) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840311429) (lf 74773770190856) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177957) (lf 7231844337501482516506) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044590002182) (lf 125353386082376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 119855223881800) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 7453340364479616499720) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437720) (lf 7969876233336327274528) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12416360585) (lf 963856087936139292) (lf 12416360585) (lf 12416360585)) (node (lf 1387139475112869924) (lf 1103472078054785036) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 136903762043093) (lf 7231871351402665394188) (lf 136903762043093) (lf 136903762043093)) (node (lf 3490077) (lf 855775195645329446) (lf 3490077) (lf 3490077))) (node (node (lf 6375858207) (lf 918833285130879028) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844155546) (lf 1103492970789290026) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859779) (lf 7453277320681902964756) (lf 1859779) (lf 1859779)) (node (lf 3539277) (lf 999900279326097464) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221666949) (lf 98964502642699) (lf 13221666949) (lf 13221666949)) (node (lf 3825606693) (lf 1116994970625966138) (lf 3825606693) (lf 3825606693)) (node (lf 98531217821735768226848774) (lf 7010483398720960593928) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957436235950) (lf 8191102050933888303130) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288473609) (lf 963886877550231636) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 1080976069211586636) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 8191327221019652587528) (lf 14698602707) (lf 14698602707)) (node (lf 1040497) (lf 7969759141945038684196) (lf 1040497) (lf 1040497))) (node (node (lf 85232590831888008332066826) (lf 1026906485403975708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638441930791) (lf 1103490770289606676) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350171) (lf 8191183108030599725068) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326251) (lf 7969786166841337839658) (lf 3326251) (lf 3326251))) (node (node (lf 1319071) (lf 8412679166894570913844) (lf 1319071) (lf 1319071)) (node (lf 69823216705591) (lf 1103500669115629636) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 891794097059708948) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 972885278631592004) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106507) (lf 981886982677020730) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 963886874261880896) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57730333745161) (lf 738665112659066888) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007219) (lf 7969885237237047148570) (lf 2007219) (lf 2007219))) (node (node (lf 5570224147) (lf 125353654730852) (lf 5570224147) (lf 5570224147)) (node (lf 4362477613) (lf 1080983765792981082) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834406084) (lf 7969660049559096819724) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211529) (lf 855774096133701668) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 94562832351276) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107989974287311014) (lf 134706147213334) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1810589) (lf 972854492306014220) (lf 1810589) (lf 1810589)) (node (lf 3359035) (lf 7453340386469849055280) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 8412553067204515938358) (lf 12013854883) (lf 12013854883)) (node (lf 4362592289) (lf 6272523563778688778248) (lf 4362592289) (lf 4362592289)) (node (lf 1108012517094375590) (lf 909817289648668694) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 100060390490166) (lf 1351717) (lf 1351717)) (node (lf 6644342851) (lf 7969624018563054534664) (lf 6644342851) (lf 6644342851)) (node (lf 57731273498697) (lf 891803990382395414) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 102263910547514) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 116556688949312) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175202411205714526218) (lf 7231871349203642138632) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1859763) (lf 8781559990880253329434) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 1117024658312331376) (lf 14161240211) (lf 14161240211)) (node (lf 7583834161) (lf 1080989263351119972) (lf 7583834161) (lf 7583834161)) (node (lf 1761367) (lf 972854491231731724) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 909817291662245924) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 1035922479140831276) (lf 88521223397525) (lf 88521223397525)) (node (lf 66524279136309) (lf 1103489671180615706) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232909938767) (lf 972858889278242836) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211583) (lf 8191237171017337569328) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597575) (lf 112159246352395) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049378) (lf 9150566945342316298294) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55530505183301) (lf 738665108095549448) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040681643) (lf 909834881834975254) (lf 16040681643) (lf 16040681643))) (node (node (lf 6346382602072256233604) (lf 131948912050187) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 1080990361923141696) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13758931085) (lf 7969786148149640167432) (lf 13758931085) (lf 13758931085)) (node (lf 7986667575) (lf 7969759139746015428640) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295670933) (lf 6863008536317934354460) (lf 14295670933) (lf 14295670933)) (node (lf 12550840499) (lf 1103489669972656136) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568621101254) (lf 720652913172807692) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3227927) (lf 7231952430489609371686) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615890572) (lf 1080958477025542188) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1414164371814629418) (lf 1103500666968145956) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1777825) (lf 7010501419716539875348) (lf 1777825) (lf 1777825)) (node (lf 3457353) (lf 8191237175415384080440) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 1035922481624170540) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1116994970222854202) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 6789095448238279049224) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906480301) (lf 6493992588950267789338) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 8456306699) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486564) (lf 1117019159478976584) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16107798672) (lf 7453367386077380771848) (lf 16107798672) (lf 16107798672)) (node (lf 2007277) (lf 909815092638990368) (lf 2007277) (lf 2007277))) (node (node (lf 14564139169) (lf 1116978477548437532) (lf 14564139169) (lf 14564139169)) (node (lf 99517816152213) (lf 1103500665357533196) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885013) (lf 7305676342096147333132) (lf 16711885013) (lf 16711885013)) (node (lf 3277089) (lf 882796793409601574) (lf 3277089) (lf 3277089))) (node (node (lf 14966579355) (lf 1035926877187342388) (lf 14966579355) (lf 14966579355)) (node (lf 12685107357) (lf 134701986414640) (lf 12685107357) (lf 12685107357)) (node (lf 1603338648727339044) (lf 7969822183543728963604) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3490133) (lf 7969885257028256448574) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 954863182198259723) (lf 319495) (lf 319495)) (node (lf 7046733833) (lf 125351037042752) (lf 7046733833) (lf 7046733833)) (node (lf 126458200121478) (lf 8191075019440519381000) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175177905) (lf 7453313352777456877594) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187981) (lf 116556688949259) (lf 1187981) (lf 1187981)) (node (lf 11879702699) (lf 1026937271729553492) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 5682263784414951669772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162371) (lf 7305703376888051138596) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 6715425585324827770924) (lf 120407060603027) (lf 120407060603027)) (node (lf 93696104703966975552176150) (lf 1103512760522489876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 120410684874907) (lf 855760901994168332) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522861) (lf 7969849217236121141290) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 1026919679543509044) (lf 1335331) (lf 1335331)) (node (lf 105015911309487) (lf 134703731245130) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118798886) (lf 999880488116797460) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3318163) (lf 1071965570348154950) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3539315) (lf 548875) (lf 548875)) (node (lf 6778363941) (lf 981884780365217846) (lf 6778363941) (lf 6778363941)) (node (lf 14161584323) (lf 5903624711100845686792) (lf 14161584323) (lf 14161584323)) (node (lf 7047274569) (lf 972870983906312214) (lf 7047274569) (lf 7047274569))) (node (node (lf 24740957921293) (lf 116553870213127) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550791339) (lf 1080981565829988416) (lf 12550791339) (lf 12550791339)) (node (lf 981896882577490058) (lf 747672311913824264) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007269) (lf 7010501426313609642016) (lf 2007269) (lf 2007269))) (node (node (lf 10182836931262867980292) (lf 136348502573176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97318457409680) (lf 1117024657439916144) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106488855) (lf 7010456379322219577356) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 1071946878650482724) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186389) (lf 1026915279751938092) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362543157) (lf 1103472079396962336) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357382309134366) (lf 7305604288900155785236) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3350935) (lf 7969903263730184568880) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 954848891969896476) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049348) (lf 1026920779055136822) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 97926681115941660810297348) (lf 828737101985136648) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130857723052202) (lf 972888576092618774) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7527046286980775231620) (lf 136348770959424) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460059301) (lf 131949851967552) (lf 103915460059301) (lf 103915460059301)) (node (lf 130305886822541) (lf 7305739390291907379208) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781975) (lf 7453313356075991760928) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256632915856606773254) (lf 819740902544556060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 1103503963624030216) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 7231862344203410636812) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162395) (lf 8191183122324250886182) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 8412535051706494795828) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559963) (lf 1103483074916057126) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504023779) (lf 6789149498030877360148) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 891813888269008952) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 98965375156276) (lf 10000343173) (lf 10000343173)) (node (lf 7046750245) (lf 918836587021303866) (lf 7046750245) (lf 7046750245)) (node (lf 47833655337027) (lf 7969687068957837836296) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826438291503) (lf 7969732114849716273178) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433759) (lf 981896874993221643) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 136347898544200) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933443) (lf 7969885227341442498568) (lf 5704933443) (lf 5704933443)) (node (lf 1941693) (lf 7305658340891777351716) (lf 1941693) (lf 1941693))) (node (node (lf 118759605141652) (lf 1116978477548503068) (lf 118759605141652) (lf 118759605141652)) (node (lf 103915996881045) (lf 1103469879568367636) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 7305703363693911605260) (lf 1794139) (lf 1794139)) (node (lf 3457321) (lf 8191264187117543702566) (lf 3457321) (lf 3457321))) (node (node (lf 35736342732817) (lf 954862082686779444) (lf 35736342732817) (lf 35736342732817)) (node (lf 851282596235411612) (lf 1103500668310323256) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 125909316706469) (lf 855765300040679444) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178841) (lf 909831585313407038) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1630343) (lf 102258876825611) (lf 1630343) (lf 1630343)) (node (lf 7046897673) (lf 8456306752) (lf 7046897673) (lf 7046897673)) (node (lf 40136939708425) (lf 6493992579054663139336) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 7305766421785276301338) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 1117010364392734806) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 981902374967394390) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 6272559594774731063308) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260675) (lf 7231952429390097743908) (lf 3260675) (lf 3260675))) (node (node (lf 8043492070650799079562) (lf 810742499382820908) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015777091751) (lf 134702522892310) (lf 105015777091751) (lf 105015777091751)) (node (lf 990912328639266970) (lf 7969885229540465754124) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424565) (lf 909820590197129258) (lf 3424565) (lf 3424565))) (node (node (lf 3422871587) (lf 1080962875072053300) (lf 3422871587) (lf 3422871587)) (node (lf 105015844192414) (lf 134706147213416) (lf 105015844192414) (lf 105015844192414)) (node (lf 131407143526567) (lf 972862187813158934) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 999917871512141912) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 1116992771199598646) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235342531) (lf 7231790284410349322248) (lf 15235342531) (lf 15235342531)) (node (lf 8121032805) (lf 909828284765110294) (lf 8121032805) (lf 8121032805))) (node (node (lf 81000834017446539126980612) (lf 117653516058635) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1035947767908483136) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 7969759126551875895304) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147495) (lf 7969732118148251156512) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925139) (lf 6715389547731715719196) (lf 12147925139) (lf 12147925139)) (node (lf 131953275027600) (lf 1103466580228128776) (lf 131953275027600) (lf 131953275027600)) (node (lf 119311441748167) (lf 7969687071156861091852) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293455) (lf 8191120071929467584550) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682637) (lf 8412679162496524402732) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416639157) (lf 1103489671583268896) (lf 12416639157) (lf 12416639157)) (node (lf 14967038111) (lf 6051252713483388846100) (lf 14967038111) (lf 14967038111)) (node (lf 3260741) (lf 972874283515314224) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1089541) (lf 1116978478555529244) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 102259413745722) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182403) (lf 909801896485765128) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941733) (lf 122052770775062) (lf 1941733) (lf 1941733))) (node (node (lf 647185) (lf 112159246352456) (lf 647185) (lf 647185)) (node (lf 103915728511141) (lf 116556688949320) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 828737105206640648) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 7453340377673756033056) (lf 2039929) (lf 2039929))) (node (node (lf 10805747849) (lf 85766739329052) (lf 10805747849) (lf 10805747849)) (node (lf 6863008549520194945170) (lf 134699569823756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691900403601495457864) (lf 738667311682322444) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293467) (lf 7453340380972290916390) (lf 3293467) (lf 3293467))) (node (node (lf 6375596059) (lf 9150422829054728552500) (lf 6375596059) (lf 6375596059)) (node (lf 102816351084699) (lf 1103503965637296166) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892579) (lf 747678908983590932) (lf 1892579) (lf 1892579)) (node (lf 3440973) (lf 909828286778523704) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074117765) (lf 1026919680415924276) (lf 11074117765) (lf 11074117765)) (node (lf 3825524745) (lf 1026922978078392378) (lf 3825524745) (lf 3825524745)) (node (lf 98530627489893313900199942) (lf 6125039683181291503624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194287) (lf 7305658335394219212826) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 1080976068271767563) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 1026932873683042380) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 7969903241739952013320) (lf 14698586323) (lf 14698586323)) (node (lf 8523735103) (lf 8781397866791225835556) (lf 8523735103) (lf 8523735103))) (node (node (lf 1269787) (lf 8486457122796149047324) (lf 1269787) (lf 1269787)) (node (lf 9002857884217955877012) (lf 1103483073708097556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558295504352788506) (lf 7010591487311040937996) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 972868785957175334) (lf 3244331) (lf 3244331))) (node (node (lf 1297071879269613584) (lf 9150503893848021368884) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 69823350956091) (lf 134702925938750) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099004218327990436) (lf 882786897804951572) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359067) (lf 8191246189211708604484) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9731907717) (lf 954865381221548043) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 1080976068271767616) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 7305649318299359805448) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023669) (lf 855768598575562778) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 1080989262411497483) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 1117010363788755030) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237829) (lf 7231790286609372577804) (lf 121510599237829) (lf 121510599237829)) (node (lf 3350935) (lf 7231979450987862016036) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 819749698637578284) (lf 1286173) (lf 1286173)) (node (lf 855785096552530086) (lf 134704670638102) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14832853149) (lf 909804097522712588) (lf 14832853149) (lf 14832853149)) (node (lf 3359031) (lf 7453313364872084783152) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 7527109351664846848054) (lf 12013838499) (lf 12013838499)) (node (lf 35738356228145) (lf 5903588682303826657288) (lf 35738356228145) (lf 35738356228145)) (node (lf 1108016365720846534) (lf 87967909806102) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 954863185017077814) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 8191020976244990836744) (lf 1613893) (lf 1613893)) (node (lf 7584161865) (lf 891817184522125334) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293049477) (lf 125353654517824) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 1035953265466703936) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793849541) (lf 7010555456314998652936) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523800663) (lf 7453232291282698944544) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147990677) (lf 8855211860285916020764) (lf 12147990677) (lf 12147990677)) (node (lf 3959857203) (lf 1103475376321282056) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 7231844329804901122060) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227925) (lf 7453277330577507614758) (lf 3227925) (lf 3227925))) (node (node (lf 8117288054694580748428) (lf 9150611975841031946284) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 136351858475188) (lf 1103483074781839396) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827033) (lf 7453205263087864905748) (lf 1827033) (lf 1827033)) (node (lf 3260743) (lf 7969849224932702535736) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 918828887084204043) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 981886979388473402) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377182341) (lf 5903651732698609958920) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177933) (lf 7305631313796454940698) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187979) (lf 126453166161992) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 1035953265466703944) (lf 130304007577741) (lf 130304007577741)) (node (lf 1974477) (lf 7969849198544423469064) (lf 1974477) (lf 1974477)) (node (lf 136905708437688) (lf 882793494874718240) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14563844233) (lf 981870486714056732) (lf 14563844233) (lf 14563844233)) (node (lf 1387139475112869908) (lf 1103473177566429196) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14564384981) (lf 7305658327697637818380) (lf 14564384981) (lf 14564384981)) (node (lf 3522845) (lf 7305793449980110340134) (lf 3522845) (lf 3522845))) (node (node (lf 10805829787) (lf 954862082686713908) (lf 10805829787) (lf 10805829787)) (node (lf 846779546229620890) (lf 134701583761450) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1859747) (lf 7969786154746709934100) (lf 1859747) (lf 1859747)) (node (lf 3375445) (lf 1071957873766760504) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 837769595577647158) (lf 13221798021) (lf 13221798021)) (node (lf 3288637449) (lf 112155286896704) (lf 3288637449) (lf 3288637449)) (node (lf 98531217821735768159698950) (lf 7231844327605877866504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 7453250302382673575962) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 981901276059746388) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 1117004866230616140) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 972852293282758664) (lf 14430134467) (lf 14430134467)) (node (lf 1040449) (lf 765702103586127908) (lf 1040449) (lf 1040449))) (node (node (lf 85232590957989897477251082) (lf 1035913684658733084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638441930775) (lf 1103492969312894996) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733373595) (lf 828739304229896204) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375405) (lf 792726999885283370) (lf 3375405) (lf 3375405))) (node (node (lf 10805813393) (lf 9150548929844295155764) (lf 10805813393) (lf 10805813393)) (node (lf 69823216672799) (lf 134703328591940) (lf 69823216672799) (lf 69823216672799)) (node (lf 61029942616135) (lf 7969903248337021779988) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539291) (lf 999906876395864132) (lf 3539291) (lf 3539291)))) (node (node (node (lf 221195) (lf 1026922978950807610) (lf 221195) (lf 221195)) (node (lf 10994520702001000833034) (lf 1026937269984591936) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12101532535098123534404) (lf 6272640657369000624136) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2023651) (lf 891797395594592282) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1117019160754192486) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 1117012562812010586) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834406036) (lf 8191020978444014092300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 7969876235535350530084) (lf 3227913) (lf 3227913))) (node (node (lf 18143888187405) (lf 954857684640202796) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974220161190) (lf 1103469879971020826) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 8781623033578455236620) (lf 14832804045) (lf 14832804045)) (node (lf 3391803) (lf 7969849220534656024624) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 8486340043499488362550) (lf 15235080355) (lf 15235080355)) (node (lf 35737953509409) (lf 6493884492663606050824) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108016365720617126) (lf 972867685371379734) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539303))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (node (lf 3557072931) (lf 918834384642506806) (lf 3557072931) (lf 3557072931)) (node (lf 5033746499) (lf 8190984947447971807240) (lf 5033746499) (lf 5033746499)) (node (lf 7047274597) (lf 909818389160312854) (lf 7047274597) (lf 7047274597))) (node (node (lf 1400971) (lf 9060286528) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 981902372551442496) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 7305658325498614562824) (lf 13758980291) (lf 13758980291)) (node (lf 1728691) (lf 8191327230915257237530) (lf 1728691) (lf 1728691))) (node (node (lf 945853788618653843) (lf 131950456062064) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 91882494649641645491191824) (lf 1117018060370149476) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106587159) (lf 76972793446412) (lf 48934106587159) (lf 48934106587159)) (node (lf 3244301) (lf 8191327236412815376420) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 1080958476085624876) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543159) (lf 1103490770692259866) (lf 4362543159) (lf 4362543159)) (node (lf 69825364451415) (lf 81370839957524) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244351) (lf 7453376415266868084784) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 116557292929035) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 981884782781349942) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042054213) (lf 747672307484508168) (lf 55531042054213) (lf 55531042054213)) (node (lf 15235375275) (lf 107759119400982) (lf 15235375275) (lf 15235375275))) (node (node (lf 7526974222789667537028) (lf 131950724382784) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 1117019159478976576) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738445) (lf 792708308187611144) (lf 14832738445) (lf 14832738445)) (node (lf 16712130791) (lf 7453277327278972731424) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136348821) (lf 819740898383806492) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 1103490769484300296) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553951430) (lf 6493992581253686394892) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3277079) (lf 7305739406784581795878) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 1116987274044571692) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629402) (lf 1103503965503078436) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060556402848) (lf 7453223277486374420500) (lf 122060556402848) (lf 122060556402848)) (node (lf 3490121) (lf 882806689014251576) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630683653) (lf 1080958476085461003) (lf 4630683653) (lf 4630683653)) (node (lf 3288653861) (lf 102263037624378) (lf 3288653861) (lf 3288653861)) (node (lf 8412670172895966150788) (lf 7010456377123196321800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 7010501423015074758682) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 9329164360) (lf 1433739) (lf 1433739)) (node (lf 8707655931444491223180) (lf 126452293746760) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 7969876220142187741192) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 972865487422292000) (lf 2007261) (lf 2007261))) (node (node (lf 14564139145) (lf 85770363207708) (lf 14564139145) (lf 14564139145)) (node (lf 103916265447589) (lf 134699570495500) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777877) (lf 7453250294686092181516) (lf 1777877) (lf 1777877)) (node (lf 3227943) (lf 7969885243834116915238) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 1080962874132135988) (lf 14966841503) (lf 14966841503)) (node (lf 12685058221) (lf 1103486374658949176) (lf 12685058221) (lf 12685058221)) (node (lf 13134550210374361710628) (lf 828743702276407316) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3539285) (lf 8191246185913173721150) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 981884783653765174) (lf 581639) (lf 581639)) (node (lf 3825606665) (lf 126450682888256) (lf 3825606665) (lf 3825606665)) (node (lf 1035945575395639430) (lf 720650714149552136) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507124990128) (lf 7969822186842263846938) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805715081) (lf 116557561708628) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 1035944470984310868) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 5903624713299868942348) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7453277329477995986980) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 810742495222071340) (lf 120409073885339) (lf 120409073885339)) (node (lf 93696104730988573316399126) (lf 134700912082966) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999920078253867210) (lf 7305793435686459179020) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309873) (lf 855777394668585002) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 9150620987438333214772) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309471) (lf 134704670769240) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214755541699262988326) (lf 747682203089190934) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342687) (lf 8191327257303536304202) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 3557072901) (lf 1026920777310011446) (lf 3557072901) (lf 3557072901)) (node (lf 15235326147) (lf 6124985639985762959368) (lf 15235326147) (lf 15235326147)) (node (lf 62129454227529) (lf 882802288551657494) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217805837) (lf 116553870213131) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550758563) (lf 1117010363385823296) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 6494019600652427411464) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 7231862355198526914592) (lf 2007253) (lf 2007253))) (node (node (lf 10182981046450943836164) (lf 136347898544139) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 131953275027628) (lf 1103458883646619656) (lf 131953275027628) (lf 131953275027628)) (node (lf 52232641372183) (lf 7231817308207136849932) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 6789167522324991524902) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186381) (lf 1035922479140896812) (lf 103914386186381) (lf 103914386186381)) (node (lf 66524816023605) (lf 1103473178908606496) (lf 66524816023605) (lf 66524816023605)) (node (lf 105785658223678075989245982) (lf 7453178241490100633620) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3547567) (lf 8191264192615101841456) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 963856091224653852) (lf 1597587) (lf 1597587)) (node (lf 3691372583) (lf 1035927978309894198) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115943859833552900) (lf 855758700152012808) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 129757540335786) (lf 111057654333462) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 139275) (lf 9060728896) (lf 139275) (lf 139275)) (node (lf 95119232770189) (lf 136347898544192) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 7453313342881852227592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781943) (lf 7969822190140798730272) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777031044682629126) (lf 837755296893321244) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 134699302060040) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 7305649320498383061004) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 828753597881057318) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 9150404814656219037748) (lf 6375612447) (lf 6375612447)) (node (lf 103916399583387) (lf 1103490771497566246) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876195) (lf 7010510426915794632724) (lf 1876195) (lf 1876195)) (node (lf 3260747) (lf 8781541992974418231352) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074084997) (lf 98960878764043) (lf 11074084997) (lf 11074084997)) (node (lf 3825606695) (lf 9150539925943575281722) (lf 3825606695) (lf 3825606695)) (node (lf 47834058006599) (lf 8191047997842755108872) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503521126143398363182) (lf 6272640667264605274138) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 783713206245867654) (lf 1026932874287022156) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1433647) (lf 9150539935839179931724) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 8191246156226359771144) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 7453232293481722200100) (lf 1810621) (lf 1810621))) (node (node (lf 118759605043336) (lf 85770363273244) (lf 118759605043336) (lf 118759605043336)) (node (lf 9002857885867424759972) (lf 1103472078591655956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232909840411) (lf 7453277316283856453644) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522857) (lf 909818391173873702) (lf 3522857) (lf 3522857))) (node (node (lf 10625612834976808796176) (lf 1026919677798449204) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1564735) (lf 1103503966845255736) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 7305793440084505690132) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227993) (lf 8191327250706466537534) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122313) (lf 102263910039610) (lf 1122313) (lf 1122313)) (node (lf 10920940896786848202788) (lf 954875276826345536) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57730333745223) (lf 6789140484234552836104) (lf 57730333745223) (lf 57730333745223)) (node (lf 811059) (lf 7453340374375221149722) (lf 811059) (lf 811059))) (node (node (lf 1319057) (lf 117656200593419) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 1026938371241181270) (lf 12819226795) (lf 12819226795)) (node (lf 1531270608053633044) (lf 6493920523659648335884) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3285391) (lf 7305739405685070168100) (lf 3285391) (lf 3285391))) (node (node (lf 8043618172539944263818) (lf 6863008545114027376684) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505339063) (lf 134702925594646) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810651) (lf 891789699013197836) (lf 1810651) (lf 1810651)) (node (lf 3473717) (lf 8191327239711350259754) (lf 3473717) (lf 3473717))) (node (node (lf 6644097059) (lf 1116991672091082804) (lf 6644097059) (lf 6644097059)) (node (lf 105015844126878) (lf 5460866824533992112136) (lf 105015844126878) (lf 105015844126878)) (node (lf 127008828350631) (lf 999883785980035094) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424613) (lf 1071975465952804952) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 100064014368822) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 7305577260705321746440) (lf 14161633475) (lf 14161633475)) (node (lf 7047258185) (lf 972878680487821334) (lf 7047258185) (lf 7047258185))) (node (node (lf 81000834017453136196747268) (lf 119852807749643) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 1080983764853276736) (lf 26941055131661) (lf 26941055131661)) (node (lf 182524098150412) (lf 8191120055436793167880) (lf 182524098150412) (lf 182524098150412)) (node (lf 8121147479) (lf 738678306798600224) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 774704902110019612) (lf 14295408787) (lf 14295408787)) (node (lf 131953275011216) (lf 1103469878763061256) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610110881991) (lf 693631315408535564) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326223) (lf 6789194543922755797030) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 8855401020266358947884) (lf 103914386137229) (lf 103914386137229)) (node (lf 136901614297269) (lf 1103500666699710496) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610177982622) (lf 6125039689778361270292) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162439) (lf 7231979461982978293816) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 85770362912779) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 918836583665762362) (lf 100617059360931) (lf 100617059360931)) (node (lf 125908377247941) (lf 972852292208476168) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941709) (lf 6051252716781923729434) (lf 1941709) (lf 1941709))) (node (node (lf 647199) (lf 112155286896651) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 1035945568885194824) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 7231979435594699227144) (lf 6375989319) (lf 6375989319)) (node (lf 8120901689) (lf 7969849211738563002400) (lf 8120901689) (lf 8120901689))) (node (node (lf 12416458901) (lf 918820090991345692) (lf 12416458901) (lf 12416458901)) (node (lf 1482805) (lf 1103466580496564236) (lf 1482805) (lf 1482805)) (node (lf 1549304248486510664) (lf 6789149493632830849036) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3375389) (lf 7969849215037097885734) (lf 3375389) (lf 3375389))) (node (node (lf 4228112407) (lf 837768495193604148) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844221098) (lf 134701315325990) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15504007363) (lf 7453250299084138692628) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 8191327247407931654200) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 1035926879670681652) (lf 13221601413) (lf 13221601413)) (node (lf 7046897703) (lf 1035930177333149754) (lf 7046897703) (lf 7046897703)) (node (lf 98531217785703672605851654) (lf 6272613635771236352008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192058031) (lf 7453232287984164061210) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 1117004866834595916) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 1035940072937799756) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 8191264170624869285896) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 7305676355290286866468) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738724379) (lf 9150539909450900865052) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857885867424645268) (lf 1103486372243030036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765570287405265141786) (lf 7453313345080875483148) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260715) (lf 7305703380186586021930) (lf 3260715) (lf 3260715))) (node (node (lf 10805829789) (lf 9150539922645040398388) (lf 10805829789) (lf 10805829789)) (node (lf 35738356211759) (lf 1103490773510832196) (lf 35738356211759) (lf 35738356211759)) (node (lf 9003074083391570215076) (lf 7969885233938512265236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440987) (lf 891820485338775620) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79174032212100) (lf 963872583899070522) (lf 79174032212100) (lf 79174032212100)) (node (lf 32438747504683) (lf 1117004865827602496) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166948361) (lf 7453223270889304653832) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007267) (lf 882790196339834906) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1117018061242564708) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 1026940570264436826) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 7305577262904345001996) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 7453340379872779288612) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 837764092986343468) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974287311026) (lf 134705073340438) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1810645) (lf 8781559983183671934988) (lf 1810645) (lf 1810645)) (node (lf 3408183) (lf 7969822198936891752496) (lf 3408183) (lf 3408183))) (node (node (lf 15235063971) (lf 7822257256844736544822) (lf 15235063971) (lf 15235063971)) (node (lf 35738356228129) (lf 6051162634893771505672) (lf 35738356228129) (lf 35738356228129)) (node (lf 1108016365720846502) (lf 747687700647411734) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359079)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 9150548930943806783542) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734143692867) (lf 666607518621007880) (lf 46734143692867) (lf 46734143692867)) (node (lf 8121032777) (lf 909831583300042774) (lf 8121032777) (lf 8121032777))) (node (node (lf 112710479093893) (lf 126452897726528) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510458404) (lf 1080989262411497536) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713566560397) (lf 7231916385199915925512) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 7969741125347505913888) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295474325) (lf 810733699129049116) (lf 14295474325) (lf 14295474325)) (node (lf 3557187619) (lf 1103478674856214536) (lf 3557187619) (lf 3557187619)) (node (lf 999917878962176198) (lf 7305631306099873546252) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3277077) (lf 7969786164642314584102) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615939732) (lf 1026915281496997932) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1531963) (lf 1103486373316771876) (lf 1531963) (lf 1531963)) (node (lf 1826977) (lf 7969714097152671875092) (lf 1826977) (lf 1826977)) (node (lf 3293511) (lf 855785091249979448) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 963864887317676076) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1026922976333267002) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026937276964839618) (lf 6125012661583527231496) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175177901) (lf 7453205266386399789082) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187975) (lf 136348502523976) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 1080989262411497544) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679505) (lf 8191210127429340741640) (lf 1679505) (lf 1679505)) (node (lf 1121531563521802424) (lf 7969885240535582031904) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139157) (lf 1026906483658850332) (lf 14564139157) (lf 14564139157)) (node (lf 1387137825643986964) (lf 1103483073171226636) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885015) (lf 7453232280287582666764) (lf 16711885015) (lf 16711885015)) (node (lf 3178785) (lf 7453367402570055188518) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 963869282075672628) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 1103489672657010736) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 792714905257377812) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 7305793463174249873470) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 100064618348598) (lf 1105927) (lf 1105927)) (node (lf 7046832165) (lf 116553870278720) (lf 7046832165) (lf 7046832165)) (node (lf 127008023044291) (lf 7305631303900850290696) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175194349) (lf 7969759136447480545306) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 1026937272333533268) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 963886876946251860) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 999873891047030792) (lf 14430134419) (lf 14430134419)) (node (lf 991345) (lf 6789194542823244169252) (lf 991345) (lf 991345))) (node (node (lf 85232590957989897410068490) (lf 9150666010240467468316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 31339772698647) (lf 1103500665894404116) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066955) (lf 7305766414088694906892) (lf 122610245066955) (lf 122610245066955)) (node (lf 3440941) (lf 7453313361573549899818) (lf 3440941) (lf 3440941))) (node (node (lf 1319069) (lf 9150566944242804670516) (lf 1319069) (lf 1319069)) (node (lf 96111964126363120197550110) (lf 1103500669249847366) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616103) (lf 909808495569223700) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211615) (lf 1071964470836527172) (lf 3211615) (lf 3211615)))) (node (node (node (lf 352267) (lf 1035930178205564986) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 1035944469373550656) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12101532535098123534344) (lf 6494001586253917896712) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2023635) (lf 7969903251635556663322) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 126452293746699) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 9150621013826612281444) (lf 35737416605713) (lf 35737416605713)) (node (lf 9002984002601856041108) (lf 666609717644263436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 882795693897973796) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635348) (lf 963864884029161516) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1515577) (lf 1103472078994309146) (lf 1515577) (lf 1515577)) (node (lf 14832803997) (lf 693635708220522516) (lf 14832803997) (lf 14832803997)) (node (lf 3440955) (lf 855780693203468336) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 8855274924974350483510) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 7231754255613330292744) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 792724797103849494) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162479))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (node (lf 6778298403) (lf 954863182198341686) (lf 6778298403) (lf 6778298403)) (node (lf 13356277955) (lf 630578721601978376) (lf 13356277955) (lf 13356277955)) (node (lf 7584161895) (lf 972868784883023894) (lf 7584161895) (lf 7584161895))) (node (node (lf 1663115) (lf 4832362507) (lf 1663115) (lf 1663115)) (node (lf 12550774955) (lf 1026938369496236096) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 7453232278088559411208) (lf 14698520779) (lf 14698520779)) (node (lf 1108019663920054450) (lf 972862188887408666) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1220629) (lf 131949851967499) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 1080990362862747750) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775721031) (lf 6125012663782550487052) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 972867686445547556) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638235) (lf 1116987273641459756) (lf 103914654638235) (lf 103914654638235)) (node (lf 66524816023607) (lf 1103500666297057306) (lf 66524816023607) (lf 66524816023607)) (node (lf 69825364451407) (lf 6125012668180596998164) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277119) (lf 7969885249331675054128) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 85766202163211) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 8486529194683838267446) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55531042086981) (lf 765686706262425608) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857723248842) (lf 972886377069330454) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 7527046280383705464964) (lf 136348502523968) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 126452293746752) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906480269) (lf 7010591485112017682440) (lf 15906480269) (lf 15906480269)) (node (lf 16712130775) (lf 7969786161343779700768) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136283269) (lf 7822239228152575868956) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 1103492968507588616) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 6789140486433576091660) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 7453313359374526644262) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 819754092523339828) (lf 2214846491) (lf 2214846491)) (node (lf 1414162721943142426) (lf 134701181108260) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 7969732111551181389844) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 7969885253729721565240) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 94566456066059) (lf 4630814725) (lf 4630814725)) (node (lf 3825524773) (lf 1026922976333332538) (lf 3825524773) (lf 3825524773)) (node (lf 1026937276964839556) (lf 7305604282303086018568) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826572574823) (lf 7305649328194964455450) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302663) (lf 954875280248963148) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486540) (lf 1117024657037197384) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 8191237149027105013768) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 6494001601647080685604) (lf 2007229) (lf 2007229))) (node (node (lf 101165808386184) (lf 954848888547246108) (lf 101165808386184) (lf 101165808386184)) (node (lf 103916265447573) (lf 134700106694676) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711885013) (lf 7969759128750899150860) (lf 16711885013) (lf 16711885013)) (node (lf 3309863) (lf 891803992664358950) (lf 3309863) (lf 3309863))) (node (node (lf 999903581619609754) (lf 1116991671687970868) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12685058205) (lf 1103489673193881656) (lf 12685058205) (lf 12685058205)) (node (lf 1603336999258325028) (lf 7305766418486741418004) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 891817186803892286) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122439) (lf 1026920779927552054) (lf 1122439) (lf 1122439)) (node (lf 7046897713) (lf 131948912115776) (lf 7046897713) (lf 7046897713)) (node (lf 48933166964805) (lf 6125057697579801018376) (lf 48933166964805) (lf 48933166964805)) (node (lf 974947) (lf 8191183115727181119514) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 981902375571374166) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 1080980467258097748) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 6051198665889813790732) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 7969786163542802956324) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 7896017206044386557996) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091763) (lf 134701180551190) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867162) (lf 7969876222341210996748) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375413) (lf 882798992432857130) (lf 3375413) (lf 3375413))) (node (node (lf 2885984291) (lf 1035926878798266420) (lf 2885984291) (lf 2885984291)) (node (lf 860289795624386718) (lf 1103512765085892696) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214782563847118569510) (lf 855768595756695574) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3514795) (lf 972888577166475338) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 6778429477) (lf 1035927976698970166) (lf 6778429477) (lf 6778429477)) (node (lf 13624729795) (lf 6789068426640514777096) (lf 13624729795) (lf 13624729795)) (node (lf 7584161893) (lf 909823886718533654) (lf 7584161893) (lf 7584161893))) (node (node (lf 80999653353768227677749252) (lf 117653516058631) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 117656200593472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336231399437) (lf 7305676339897124077576) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007221) (lf 7305649331493499338784) (lf 2007221) (lf 2007221))) (node (node (lf 10182981059645083369476) (lf 136348771008632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1080961229026328720) (lf 1103463281693196296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151174) (lf 7305604284502109274124) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 7010528451209908797478) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 94566456295468) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120639541) (lf 1103483074513403936) (lf 8120639541) (lf 8120639541)) (node (lf 14967070935) (lf 7969687075554907602964) (lf 14967070935) (lf 14967070935)) (node (lf 3178821) (lf 909823888732012592) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 1035913685262712860) (lf 1597603) (lf 1597603)) (node (lf 6912663591) (lf 1080963974583681078) (lf 6912663591) (lf 6912663591)) (node (lf 117111747289283) (lf 882780298318888968) (lf 117111747289283) (lf 117111747289283)) (node (lf 130857051963562) (lf 999917870841004054) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 253969) (lf 8456241163) (lf 253969) (lf 253969)) (node (lf 130303739125925) (lf 1026937269984591944) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 7969822176946659196936) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 8191183119025716002848) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044239291965446) (lf 7822257242551085383708) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824099) (lf 1103512759717183496) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 7453223273088327909388) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244315) (lf 8781478932684030279718) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 819754096684089396) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 1103492970520854566) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789635) (lf 7305658332095684329492) (lf 15369789635) (lf 15369789635)) (node (lf 3293515) (lf 7969903268128231079992) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221568645) (lf 963869285364187188) (lf 13221568645) (lf 13221568645)) (node (lf 3288653833) (lf 954865384040333370) (lf 3288653833) (lf 3288653833)) (node (lf 56630687899719) (lf 693629116385280008) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361578709332299202606) (lf 6789149501329412243482) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187857) (lf 1026932871938015243) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 981896877409255500) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 891787499989942280) (lf 5839151171) (lf 5839151171)) (node (lf 134156258083004) (lf 7969741127546529169444) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 118759605141640) (lf 8412634117704157593628) (lf 118759605141640) (lf 118759605141640)) (node (lf 9002857885867424759956) (lf 1103473178103300116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1558297154224275530) (lf 7969786150348663422988) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 8781559997477323096102) (lf 3162411) (lf 3162411))) (node (node (lf 1297054836638056464) (lf 1116991671688036404) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 35738356244535) (lf 134702523285560) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260036) (lf 7453367392674450538516) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277145) (lf 972881980096708670) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4899086345) (lf 102259413696523) (lf 4899086345) (lf 4899086345)) (node (lf 10920940896786177097736) (lf 963882476215304256) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 48933166964745) (lf 7010501413119470108680) (lf 48933166964745) (lf 48933166964745)) (node (lf 679987) (lf 7969849208440028119066) (lf 679987) (lf 679987))) (node (node (lf 1450129) (lf 119855223881739) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 1035945570495938646) (lf 16040452267) (lf 16040452267)) (node (lf 1531272257522401300) (lf 6789068428839538032652) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293443) (lf 7453313358275015016484) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 819749694476828716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135802102669479) (lf 134703328296982) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 7969903243938975268876) (lf 14832853205) (lf 14832853205)) (node (lf 3506485) (lf 7231952435987167510576) (lf 3506485) (lf 3506485))) (node (node (lf 11208532131) (lf 837769590544482358) (lf 11208532131) (lf 11208532131)) (node (lf 105015575691422) (lf 630578716099051528) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407143297191) (lf 909815090625380374) (lf 131407143297191) (lf 131407143297191)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 100064014434358) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 7453151213295266594824) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642313) (lf 999900278654697494) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 95117487743109) (lf 119856096297024) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 1117012562409111616) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980293) (lf 765686710423339016) (lf 13758980293) (lf 13758980293)) (node (lf 8121147447) (lf 6789149504627947126816) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283283) (lf 8412490002516081475612) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 1103472077786349576) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 6051252709085342334988) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178773) (lf 7010555472807673069606) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 981879285223211052) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622839) (lf 134700912672800) (lf 16711622839) (lf 16711622839)) (node (lf 1827037) (lf 7010483405318030360596) (lf 1827037) (lf 1827037)) (node (lf 3211591) (lf 7305766438277950718008) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 810742494416699403) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 954865381221597242) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289221) (lf 999873890375352328) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941677) (lf 7010483408616565243930) (lf 1941677) (lf 1941677))) (node (node (lf 647215) (lf 119856096297032) (lf 647215) (lf 647215)) (node (lf 130304007577765) (lf 117656200593480) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 7305766411889671651336) (lf 7449731143) (lf 7449731143)) (node (lf 13872496543862660726840) (lf 7453367399271520305184) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14563942549) (lf 954848888547180572) (lf 14563942549) (lf 14563942549)) (node (lf 31339638464533) (lf 1103469879031496716) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564384981) (lf 7010510422517748121612) (lf 14564384981) (lf 14564384981)) (node (lf 3440925) (lf 8191210143922015158310) (lf 3440925) (lf 3440925))) (node (node (lf 6375596055) (lf 98960878862388) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221082) (lf 1103512761730449446) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504007331) (lf 7969759133148945661972) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 972878681561825336) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 1080962874132037643) (lf 11074183301) (lf 11074183301)) (node (lf 7046750217) (lf 1080966173606936634) (lf 7046750217) (lf 7046750217)) (node (lf 98531217821732469624815622) (lf 6493974564656153624584) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911023) (lf 7969741122048971030554) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731785) (lf 1117004865827602443) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 9150666036628746534988) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 909801898499457032) (lf 14295916691) (lf 14295916691)) (node (lf 1040505) (lf 7453250307880231714852) (lf 1040505) (lf 1040505))) (node (node (lf 85231410240267290920763402) (lf 9150611967044938924060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1499191) (lf 1103489670777962516) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 7969822179145682452492) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309867) (lf 7453277332776530870314) (lf 3309867) (lf 3309867))) (node (node (lf 10805829789) (lf 954862085505450036) (lf 10805829789) (lf 10805829789)) (node (lf 69823350956087) (lf 1103492972534120516) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099008066820014244) (lf 8191246162823429537812) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3473755) (lf 8191327254005001420868) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 963872580610506763) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 112158642372672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 7969732104954111623176) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007251) (lf 7453376403172240179226) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 125352782102539) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1035947769519194202) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 7453151215494289850380) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 7969849213937586257956) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236557) (lf 837764097147093036) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107986675685277862) (lf 16442523670) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810637) (lf 8191327223218675843084) (lf 1810637) (lf 1810637)) (node (lf 3522871) (lf 828759095439196208) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 7896044233139708969014) (lf 11476983971) (lf 11476983971)) (node (lf 35738356162593) (lf 6124949611188743929864) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071983720075411622) (lf 792723697592205334) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 963870384271835190) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412128323) (lf 693629111150755848) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040960203) (lf 972881979022753814) (lf 16040960203) (lf 16040960203))) (node (node (lf 112711552835717) (lf 126450682822667) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458380) (lf 1117018059967332416) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14832738501) (lf 7305703361494888349704) (lf 14832738501) (lf 14832738501)) (node (lf 7986798679) (lf 747685506053357600) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925125) (lf 8412526031313100505116) (lf 12147925125) (lf 12147925125)) (node (lf 3959873587) (lf 1103483072902791176) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568621101266) (lf 7453205258689818394636) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3162391) (lf 792724800862027814) (lf 3162391) (lf 3162391))) (node (node (lf 8117414157133615939724) (lf 1035922480751755308) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 34638576050203) (lf 1103489671851704356) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810649) (lf 720657311219318804) (lf 1810649) (lf 1810649)) (node (lf 3342663) (lf 7305793459875714990136) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 1026915282369413164) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 1035930175722225722) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 954875284410613892) (lf 6272586614173472079880) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676941) (lf 7969714100451206758426) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 136348770959432) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 1117018059967332424) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174915729) (lf 855758702970912776) (lf 16174915729) (lf 16174915729)) (node (lf 1121531563521802424) (lf 891800694129475616) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416458889) (lf 1035913683047809052) (lf 12416458889) (lf 12416458889)) (node (lf 1387139475112755220) (lf 1103489670241091596) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1777879) (lf 7969741114352389636108) (lf 1777879) (lf 1777879)) (node (lf 3211553) (lf 7969876236634862157862) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 981883680853590068) (lf 14966595743) (lf 14966595743)) (node (lf 12685107381) (lf 1103490772168654896) (lf 12685107381) (lf 12685107381)) (node (lf 57731139018789) (lf 7305739396888977145876) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 7969876249829001691198) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 100059853537291) (lf 73735) (lf 73735)) (node (lf 3825508361) (lf 117653516124224) (lf 3825508361) (lf 3825508361)) (node (lf 117661100425350) (lf 7453205256490795139080) (lf 117661100425350) (lf 117661100425350)) (node (lf 132507192107185) (lf 7453277323980437848090) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10805715085) (lf 1117009264881107028) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 981901275455766612) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1071931485487693832) (lf 14698569923) (lf 14698569923)) (node (lf 991297) (lf 7010555471708161441828) (lf 991297) (lf 991297))) (node (node (lf 102815008792731) (lf 1080949680932519964) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307581975) (lf 1103503964429336596) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 7453340366678639755276) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457325) (lf 828755796904312874) (lf 3457325) (lf 3457325))) (node (node (lf 10805813393) (lf 981883683269722164) (lf 10805813393) (lf 10805813393)) (node (lf 96114251527134608588390430) (lf 134703462809670) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 57731273252903) (lf 8191327227616722354196) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244383) (lf 8191327255104513048646) (lf 3244383) (lf 3244383)))) (node (node (node (lf 614411) (lf 1116994971498381370) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 1080980466318344256) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 6789149491433807593480) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 8191264180520473935898) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 126453166358630) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 1035953267077333092) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002017000365523092) (lf 8781316788803793485836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 891802893152731172) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305635340) (lf 981879282807078956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35737953558581) (lf 1103473178505953306) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832738461) (lf 720657306387398676) (lf 14832738461) (lf 14832738461)) (node (lf 3506491) (lf 7305793455477668479024) (lf 3506491) (lf 3506491))) (node (node (lf 15235113123) (lf 9150422830154240180278) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 7305541231908302716936) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 828753594659684374) (lf 62129454243941) (lf 62129454243941)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p29245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ec8798752817306c403d806305ba44f46508f571c1e35341cf81e901ee034401a827d0ea61d44406881b0dd21c8c3a2870d002204c411980b907fa114428185d91f0a11960358464a27b0b7403181b100f6152c89b839f03d209f43a98751101a206c391878321e20f8489dc24f06020fdc6198c5f01ee04c4856d0ad0a06335489cc1bf0b2944de1278c90a26b160c05c50ad85ba161c2c290aca2673ccc7bc9131849e32e2893d127225b3954894cc49049e397a893d12900f606c489381b100f60b748968f571c1e0e7c0f480f702ba44be863827ca25b44941278c9118020e7c14a89ef12de44ae1e083b8a24b0b740d8807b049e0be46488c33073e03dc8925129a25239541af8de8a25301ec0d89123224f3c6c7888e051a7a0b4c1cf80f7052a44960ae827b218f431c398512386be383c1278c328f131f8c3c45121849a094c650511f9ee6093c656511da23a38141ad8f26a23b0d7c1ac8e128f631e2c3d8472b90321caa88dc07901aa0a6401f808e825703cc09551198106070c87e511783de089288ac0192009444e07382e5062544465208aab07b22842388c7110171439e03190e6a21f039c06650a38042006403a5085a146024a491c92307ae24b238ec7ff0e391c3e02f80b900be1c3c4068723210944361fb81cca2170d7c37651098f2a1bda883d07f0f2d441686481d0a2071e5c3d4c81b0f51440604282e301991e6618480cc8ecb02e43b2812c8e1702e4385870f1032203437b879900e2001c22950cd80d2433287fc2e921f942b60d8807b215943f607780cca15b03dc1af90aca1f709f40068156a1f300d404947158e2a02e287bc0bf01960c2a87ac3cf0399207638580b8900f20744038670a1e7203439190d0a1e30e7c1ee50ef8ea2206c39f81d0a1db1ffc3a181cea1d7017c01d847700e1193e05f80cb0daa193c32d83128f0f1ffc3c350e985220c2a873c0f7035e01f41cf835f02ae4344872d0910e5d41f600880b920fa1b9a871c7e30ead437e0d8807b21bd43860f882c68f3f1e2c3cf50df87ba055c3c487e30e65428e85180b8a1bb014c15690db83e2088286cc70d0171435e0f7908ea1ab017c068808f00e2434e37d8704a1a303dc0954277873e09da831c06920c5433e03e82768ed320743b450cd85ca0332865c2e506151dee40e877aa19342443a050c78ffe1d5280ac06700964052862c7570fc61c22861c0e1056a0c2a860c08101c20ad485450bf85ca08ea85ec76d0e97200c3a5506385ca418a3dec81d0f7942ee18d833aa1730c6c1d250b786360ce21f8c1c107e142d618f83d90749419e06f90668e331c6440d86f8a143037485050b386920882855c31b21551d3e40c874ea0b7416c4d250b183d2178411950af8e821bee40686faa15b018405c8765026142ae19c904907491de640f87788ed31da419c470390361c0a834c67120d21fa2854c0530145429e40d8750a14b069c0bb80b90122428e38588190e014286040804901451bce3cf80b90de61c5284fc70f01711e7640687988e8f1d1c3f1879ca13b1014286845aa13701348025099809a404a389c7130171425e030812aa12b021c06650938eca02e2376c6ed0171424640687228ecb1c8c406870e8ddb1bb438847138e260c14378c6f10ec9419e040818f20cd1c7e40c871ea11f0bc4034836b047542363ff8730a0ef019c83b508b85da0fb2844c04920091bb637687250255421e1ab83e8a10b08ec1ab812aa10706bc095508185e20dda372c6e50e3d41fe40d872c8f2b20643ca507d90361c3283dc2e707d941e639887ff0f5941de024807482db020c0b65075837a0fb2839c0b90e161b9637290718e7a073a837c71f10321bda836c73f20d7206c38c5069903e2012115c6f10e8d088e11180190455419e02880a2a0cb01a4178906383de08ea830c06905e207bc11e505f817e03041f6505d8dae416e36f8988a0b3006c0178220a0af013c8024777934a1b6c4c343eb934a1b644d04171810605c21f4c3eb01960fa237ac6f50eed4126824877883f707e40fd8686a0ab05540be5053820e0522828c81d0ed1413e347904e8a1f1a7c227850ea09f0c841a7504d83ea00c24ccc30313311dce40f8772a0971a34268853b0afa047427d5049903e1d9a823c68d0646048c1a75045863208bc1b05043898203323dfc8130f7d1f4e3e9881f0e6941064ce86db130140fe2a883a50fb21f9c3bf503d8f7640ee40f87d28d731a2435c503981d60c2a3e3c81f0f8d40de39b876b90261daa81ac2ed051d40ce2949031898e13a2817c017005a10fa816c1f303e20eea815c1f105560a3a814c40f091511861e083ba88bf01ac23086ab08bd409e3cd90258ffe1c92811c3bf06460d320fac1f303ea1a1a28ec6ab0a3a40860358460a03f01ac22f501d81fe138a80dc67b0d02147a35fc6a50d7d40664c383c114851b0634486c0a02f019c80ac0e700e9404e0338074a023044c1098030a01f0ba432c448b810e122a291c5230cfa1472806c5a10d9d402e2cb86cea013147c28e86ab200d400604384092001401e035840708c1401603380e900e9400e0338460a003125c2454fff843e085c0184ffd8afe1b3a7fdc1f7051d1fae40e87ea9ff315dc3674ff7820605aa7fac4d509ae00c27f9c1f705d6090a7f8c4cd0a9d3fbe117838504d9) (ReplayFast.packedGroup 6 0xbf484480b922620d5c0f482d1049e3124619839f04fa1d4c8489082903b03d44064379a1363bd21b9c3730cfe0de23a3c74708a90bf605c83571caa3ccc7888f1b073e0b640d882fd1a7a44e414a827b0eaa1e1c8a483f707e63a6c392c1351e4d0bf67998f111e3602e41ab82fd190e39543928e0487bb1d543c383dc85fb3ccc17e8f1a8e1f01a4387464f8972193a386c1b70e191d5e16c8756903701e4842481981a6429228ec51d0a3d204e08f9010901b0b6487d427780fa09da405c06521612026258909c900701e486a412b835204aa03ac06b00e9200603590fc8fff01e487c47fd80ae42ca038c05f00e1055e03d8156812701e4049409580f2025213cc07d04f1056603d815882bb01ec0ae445780ca115a22ac06508a9023e03c808e890701fc241445380ca114a22dc06508b51166032845882b701ec0ad423380c608ca098c061026104b6030812c825f0184097448180fe1202048c079012109f603e827c84f701f413d47c990261f223f6c8130fd91ba640686e88f9b20343e6471b901a1c6a3f3c81910391b8e40c86e28f4f20643fe478d90321e9a3c0c78d0f011dc63c687708ec71e343b1474d8f1a1d3239dc78d0e751f663f387d88f871f9c3e147b78fce1eda3d2c7e70f491ce63f387388ff3200c3fc47b590061ed23d1c8030f451fbe40187ee8ddf207c37747f5903e1fd23c5c78b10011f963c587e48fa31e2c3e847e18ffe1f823e7c7ff0f9d1d0e3ff87428dcf206c373479190361e42338c80b0ce1201640486708ddf201433840118dde0042375c6eb00211ba637480108dcf1b9c00846e38dc600428a4c39f03620b641ee508381ee01848415135834e44d285fc069217d411e1df9046a06b021481a46bf8d121afa815c085205502ae04080aa814f020405345d18d1617421a8c68f06a10d4e3478352847701a411d424380d2090a11fc069047d08f6034823c848301a4120428f810a0a3a7fdc0851ff513ee34684fa814b020405240a38102028a054c0810151173e34585ce8baf1a2c2eb45d38d16174a2eac68b0ba91406346850089fb1a3427e44f98d1a13e227fc68d09fd0d3e347834e86ab1a3c1aa434d8d1e0d3235dc6890d751af634486bc9fef020c7fb416b810605aa0b4c08302d105be041816e88c701ac23151478d4a1ae2811c68f20454516207901ea287013480b4ff380d23fca8a0c4a70d9d44fe15e86cea24b0b4c62f9125180144f61488782a277305c0bc8c00a27301f469e8db1052a03d40bc827b218e055a89ac07b01ea05d40ab512f8b7200c2896c2a122531db43afc8030ebd449e253900c8337190c15e8ff88333066c3668198a24b035414a81770ead1f8e3f1817702ea33da3f1cd1f02f2366a3abc07d073e09f43ab87e30e1243ec001808ea1f701f40d8839f225e055a3a8c1cd0e5b01f43a1873f0ffe206c3aa872d21f502e605c87511e663de47368f6105a201ec0f490f11d66036c8448d5f052a05dc13c87570fc61c24047803d1b9204e41268f98a247426477a50f382663722878c24d027e3e623a8c7511cbe3c6c7ab8e0f00f60e7c16e81e922451d4684490f30ea2396c7048d4501aa43c475083f702ee43460d88731219207323a8c2d300fa07a48688de91a0206c41cf80d5052a09f43ab87e30e121ccc3a8813f1bde05dc047800302ad43460f4807d05a606d41af91251a220a5413c90d10ea51e163c2912583d201f4169839f224709f4391c753101a1c8c39850f385a63c4472a8e051a7a01f40d8839f01ee0a5413d87570fc61ccc0ab817702f23a6c0998db0a1e304fc877c24d1eb9434640690d121bf093473150d180c61c8c09590a9827236323c2c24d027e398a3a8c24d1c251cc60d8806306be434217ecf111caa381403e839f03621cc406d8e9b02823d243a880db1d36381407b839f00fa0374169827b0f0a0bf40b990df027e44723a8c0f700c21d4c3ab880d0fc61c8c399812d02ba140c284854b22723d2a398ce0500c206c4788839f01ba0b4c39881730f0a1d4c3a8880d10361c8c39f90d1223a04fc74d874587ee0742398ce0501ee01840d8839f00fa055c397872d101a206c391873f21a2447409f910d1d3502e689980b90e8a3c6c7888c871caa381403e839f01b206c407b8725223a1cc40ae815721523a6c1fb81751b6243bc028807d05a609f413d81e303ce0a448598ecca15305cc2a5805f00fa0b4c06f87850ea6203439190a91e9604b42819138a153036402f82d30e191e1603e808104fa09ec0f3829121523b32386c7530ea2203440d87230e1a44d4096473181ee06c406c839f00fa0b4c397872d0e62203440d87ff0e361cfc3aa827d04f6078c00281e705223b3402987851d360fdc0e68175216636c23c2c0530102037c83380a31b6205cc0858783866a0882392c1b100be0e7c03e82d321a21c9439187ff101a1d543c2827b05f243c23a2d12322520b74031807b03621d141cf81e904fa1d4c3a88757101a206c3f187230f061ccc87883e11f0a43cc8688e0ea1e7152c0d8806322753e160d8807b02ba449407b8e0e8e8b44dc7ab40b9a26602e488e91231e363c446438e551a7a0b4c03e839f01b200d414a827b0eae1f8c384808f02ee05e474d81351b6102e68969133224e01ec0d880b91e363c446438e051a7a0b4c1cf805f052a)) (q (ReplayFast.packedGroup 6 0x1e1c83887108e4b097c392507185d23d3c25c819b8b3a3d2a0c8d0b3190e02e40c882e722d241c20c8d16b1e22395479991651caa3c440c88e9b1e6645ac8598c8701ae44f479380b9033636c48b48ecd069244848b7880c832345ac05c80e12166321c7888e55175e45b40c78191032636c401b819b1e660b9c87d830a833703d40cd516b817242cc643817322d545be07b8e04a2db42cc64380b922d74304766916984c63d328b3c1c507cd45960018005101943561cf82d90e561d3c86a800d04f9458e17380e12182037c02982b50326029c7b983108337203486a81e303ce1cbc766871b00a6066a890c1e303ce3b3402982b5044143561cf81b102ad432619483baa16702e48908e5521663a6c8648f2721aa09847a6513d85b20e7c1fa8750a19334f40698177034e039c788913d1e660b9c1858291027205146d88f491c0a03d401e90c9011e3d2c0e2913ea27b44f409c8db0a16734f478881331b6203d401e8179027e3c9c89e8f3305ce06f470281af21661cbc0ab839d07d942ce07a871b212242ca89ec179007a03d416c839f03621d5c0ab81e303ce1cbc3998ecd0e36438c026810b227a09ea890cf1b01711e0e1738782a1fb07147c250fb85761b3a87cc65921df16cc3164751834e1d4286fc3ff08a543568a18ecca0e3430c7664f738c761b3a78dc0e720ed1e0e0e290fc8337042c15a87828173066c78d80b91ee641c489050a980b610fa838c19b1e3602e47b9824721363b927f4c1cf01223e3e381873e866f010c19b810a85fb4294221419b833602e417e90ee9f1b0d748414f8585ea03327abc5ad0c593a96047810b1cbf1c6c3824e0f8b6617e22c1c6310c590bf60cd80b921be066c0f482d10b060a5413c87550e86035417e81a71b7305dc0e74583833602e42c1824d1aa9160e0cd80b92112093c1268cac87433fa425c8fe4817302e41d08f851e363d5c85485831f1d353639581588b0704e46a68e5f1d4a05dc0698db91e360b5c0d380f500f6018c838871f0e561f9c0ac8583025a383a2c1c54b0a06160c7c681c50b29434614b90faa15304fc7c750858df61c6c84890d500e140b601a80d121f13e161d080b9033640b48688f8505a2396c68881e92152036c0bd803d2109434612790d0a2830c6c1d150d1a1a232441229137a1363b5a868c1e905a2091489b803321a2401461950d185a207a412281a701b64504697829502ee43428a6c57b09f544de89b914ca28303dc0d38c01052a05dc13c90c7073a458289bc0db02ee421614a90f8a05b066c8168e3d027e3e12816c19b05fa4214750419b9caa066c78843a1a1120e8478d8f8f9942095c7c744cb825a100e81286ea874342241d091371e210e8684480b9059e132c03181e901c609141278c75164e312402982fd0742065c816840304f140b6029819701c60a4405180a7032a4502201cc491866014c593909d01461ff40ca902d22c1065e0718197094a02921d0cc49182e0df461982cf02ea069c07a90c707420e7406d8c7500a6038c03e916104f20a4417c80a7039a128c3a08cc30e364244022812d21061ba43518402a2c31d4c1f4909106ae420a8afc02f0881457634486cea19314240e790c90259456e09691598e3e1c5a265c19b1ca9100e20184caa2af139c086515585ea19628a9c12d21ca05628a8d09b1bf10bf617e819aa29f101c232514d980234be84d8d2e85fb093c12282fd18be447e84d8e9085fb4534126824505fa447a8a6c251049e04fc66b50c782ae431c13e514b8af61b3a265c10b021a42dc26586ef0ecd449e89380a4a1e318dc16142c5807a05e404742c1858a1b2c16040df80a6037c15e819101450bf684d8eee8337066c74d82fd190e09a47a642fda1e20bf289fc0f7034e1c1438090910e56425c0ab8357073a0f9a89cc407088144ce07184a3014d44c62038442a1e303a487851258c6e0b1a87dc03f03ce43e604790c504f143c60d381391b6205d487890991d9943c606d82cf0526079c868c27921da1d520cdc19b1a7a0a5406a90d1190e00d41328f27026a050c7028db11e9206bc07b8179011e200c382871b212243560868529025942b61ab90aca1a304cc6d8817901ea00f404787050e36424409f8f271c0a42ce8418381021542c60c881930d9d42b68418e04a14b103420586868957014c15f84ab014d427615f913e860341bc841419b81be2ebc1808c8704b63b340cd819103261b3c02982bf1ef318d4053419b80a6037c051819b0149207e3b98766860304fc17ecf2704b2426c76640b981720d5c17e83011ef11d5e0bc881c8603207c17e83010eae3d846a28ea11cb638240bb80d520230fdc868475785fa091412787571c92426c624475785fa02e41ab81e905a2207c8088753049e1d543c3909106020dcc3ab912522651d5e84e8757210638723abc0d5052a1d5c09c87e2a13b347c6af83f72291404613c9011052a3442180c0b905fa0c041b99085827e44da3c2c13522750c0617e881f01720d5c1b983011cda37a43c28f85849e3122180c1e905a240443a98755212242343c3824f060243c465c4301849e0b441cf81b122920f84180813f18663e1407b81310a9642b2808c27d04f20e7c14a8d5e903f0bf405c8357103e3de67bc8e5f1eae0e7c16c81e904fa1d4c84890831c1d207e84482fd226e) (ReplayFast.packedGroup 6 0xada0cbc0cf04f60ae415d805102722c9c0cb43f99e7a2eba1bcc19103d201d405880b907f2153c1bc881d1a7a03d44068d819abe034c7594d3d9b36034c67b481d819e41da1bcc19103d202e403a80b107f2153c40e8db11f32091c1bc481d832207a405c807501620fe409f854f9972207460b43f983d20fe42a7839f04fa1d4c8488d8087f305cc7a58dc9056f07a45d782b703d24304850829104f21d4c8488d3d0e620fe26e4c13f175f07a45d74d818e6236026dacc1702ea317a6c0cdef02ea36022a7cdc902ea3aca19bc4c90a9d08ce0b98335021501d603a81910466095c7b5423380ea396c0c880b9192208cc19b82e701ce04e478d830b1c1236d46a2813f052206bc01e81791d42369604790ed0e0d2d6e190834c846702e403a8c9103223d8411983379eba0a7612391368467396c0d882f706fa04e478d8db51a8a03d401e817904661c0c835907f066e023c0858157216e44a414e42338e4208ca19bc03d0e0641ac047820902150b5e07a833684671cc47044075832202e403a823308a20b5c0f48d8d0492095c1298fb301de0b9c185829104f2438c3848d730ffe40b4246817916b605dc7614b5b826a36945ad82b307c13706173830a9b1b0b9c124825721863c0a119c07504660644228c2571d0108ce0c8807504ae3f2c16b81e9073e09f43a990910e6238b2115c6350c59037e06f90c1056a014c0c983151ee6029a03ac191017208ac1198c491bd201d40d482c59c7a04fc162407581ce019c17382d703d201f4031830b06260a4431e82790ea6429c84890d908a2373c73f81c5019a00546c681390276398c73e835d025e142c03a8e769b1b38f46c68dc106ae04aa6e7c4b90cc23a0a6e0c3e708c21a0c316445182663634079813f212e0d7473142c59cc6091c228423381de08cc61982c51ae332b412a8cd6858b03dc0d782e705ae07a41628c010f0a317c0bb8d708f0b1e141ee42c581ee06bc17382d703d20b146b8d0c7073a45846b842c5858a317c593827b02ea0aec15c8c1700a2065e0cb86ce858b0f740b981bd01022c9c17380cd0026449c15c80a2846708cc16282d703d238146e08dcf21a245448a18e911dde1b947c64e49802a404a70ec5ad0b9d373e04487510fc5370604482e702720c2c3f1829104f2438c384808f007a010482b8dce858b04fc17382d703d204cc185829104f21d4c87190910e120b14386cd811f1a3702119c2330e1935c687482788e1b0b5c0f480631c0a41dc680870d1a5f35541238d2e8e1b03dc173807d06160a4413c87532122420c1ab81390fc6431c386839d22ce35c2386c755211a03dc38681589c0b069c0d78dee96e30fb41f783c3219108ce119817307ba34045b89163027e0fe66fc82471c250f760de82e705ae07a40d780f7218e0e741f3835707ba420a119c1bd05ce04fc1198d011c2643041238df884670b5c0f482331aaa3e341eec7210616429c14882788467019c04080cc845702e4077819101720f747368c491bd208cc688822b1c7a06ac031835f0ea236340bd812b0e3e1cf41fc81cc8ea3012c80942339bd208ac71e823322863922119c35f0ea205cc119875785ae07a4031812b008603cc390906b214e042c10482788ea30b5c0f490c12142392414882790ea642446f4806306be04ac119cd8d048e04e4731422b846608ac6f4813f1cc60d640c78d8d02e606d407990970e4241ac19b8451a1363922119c751045734446f4835f036a08ac0998d8c84570b5c0f4807d00c600f407990970e421c9c81286e704561c441fe823308a217648108e768ea3430409f8e49048e398a1eec19105ae02e41ee8e051d361d5c65c8c5f073e0fe43a8475785ae43443ab91431de91d5e0f4875721ce387274dc2d703d205dc759839f04fa1d4c84887311bdd38167a58e9b1c093d36174830a9d370b5c868912303d21d5c8738e9a9e970b5c0f48179175e3cf687982d703d20e7c13e875321221cc474dc1331b0138766f78d81227a04e47094e059972439c6194db183d2203487380f51b0134f670e8f8d1f310f760c882d703d20f745d7ccb9073e09f43a990910e6230ca1eec2d703d241dc15bcd5f073e09f43918d0084f705cc85080a318be01440ba8c16833735541cf81b106b20f7413e419181723c440cd82e7032203bc6d84191817203bc05c8e552166321c0c88d3d033609ec74d81a7056e0b9c068803500be01ec5d78f4f06160a4404787010fce12e47a581c5227e381213dc0b91e2242cc0c88d3d04f6066a766c6630d9d09ee07582e704f636c616d8f4f175f1984189427b9caa09ec643472d8b52171a13dc2b701a206f407582e7006a0c2c148808f0e0a1c04848874f04f60e7485683e6856f05dc0bc8e9b1b6204d415b8f268e4b0b6c84f42b784d63d320cdd0b3190e064469e80d11e22395479982d9073e06c415b872d0336073c74d43e181d6130c331900c833702e40758e551e22064469e90b3190e00d479982b705b203448688ecd21aa1c0404886f700e2023c14883e11b62066c18543e1a1aa1c5c07a8757021604340f183350842088402d8f3c856f395478890b3190e064469e80d1175e02e40bb81791d3636c407587251d9a066c18582b7056640320cdcf3303620e7c16c805f05d23d3c8388135223a0f8436a819aa0e33ccc0d882d900f6))) (q (q (ReplayFast.packedGroup 6 0x284163517984160be415151778a8a37228bac055015543be043808521dd45ce63f8f2308d63c9247ec8fd0fe51af62a386bca2e3031404380850cf61a948b2516f841617228b6c6a50d7545ae0629169804e08ea402c8050f8613a28b3c6390d9d4596316862f0c6219628b1c6510cc945862e191578fde1db28a8c319067545262ba913f8a6e35d2429c2090416214a6bfc60f0b8535f66be8ce102ee35fa89ec33b22771dc43e2513791561b6c487512f88a20b22891c63d058d44763f785c09b2f082c74049098dba1b5c4844d0b9a16346688e8d9702f2346271bc77b0ee9342e6858e36a1a700d403890d30ffd448636f911f8dae22c26c4c6a70d79342e6c4817b1a1544760ba817719e143ee0bc8d20a1e71a9c2a086bc91070f5c44150e985d607dc11e50e7a1d641bc84b50e585ca434286ac055014d07f60fe81ff0d0d43460f7823ca19f37bc1e480a488b3178422c50c981ee1d92863c07f09621f9a862c269210e3cb2860c0d501b62fca859c1c1076205a2075c0eb215b06f406650a3837e0332849c2e3054a07c41475087a10e32941298f1ea10f099c12682651915233636e88cca0ef1b74838c6d71591419e81a90670db21b6c554506796161b8455650358dba1b5c466c6df155522e67bc80cd01060eea459c8b91166109446648b9884e108445c43dd87ba114a816c62f0c6a122a7e5c06b0a453ece14a808f218a433a7ccc1af01ee055a7c6c04522ad3de604282ed01993dce8148f6b8c6a18a27b0d00119ed1c6623a84e70e3201c27aec0f301ee338a7abc2e707dd1c6638c810c8ecb01843b24f4f81e605e47a5c1af02ae43940964f3d80b600c278dc1e7052e433a77ac5b51ddf1ab43434ed7a14608f2761c51508c53ade0d49093025d3ace19083c7069d3aae1d890349d431aa41ca86bc862b0384053430d862a03041864e9b8afe02840d14e9187320d3a741c5490d81381e794835b1c0d3a062d485c29cff1fd43f44e778a9215e42d24e718aea1b3a736c57509f1398e35486ba9cb713642b34e3d81f605a2716c6810b9d388e17683ee9c27134c27c4e0985de40aa702c5431b9137e631886ce888f103c810443d887a006c2234def81c6029a6f6c409087d37a635c8de78cf6174247ec7710671227e47e86db113d373e3eb87b5092537262b784d309f536d619183ba9b631ef43f585c10cd613a26cdc427092515562c285549b1b134427e4d818d0217442e7805b081610fa6bac4d109f535ce19083509ae310d42ea4d5fa09242ea6aac6af06e9351614384609a7b16b431345718ae2121c2b24d2f8b6200c268fc5b10b5e00c23ccc3070f31077e1e086ce83af077c0eb80cc9a0304941a94bb9821206025d7c7b90ec60a8239ac7790e6920761438628901b16b42e847e3850e0ed21d3c31b074d1e2e03f807909211e1e264855287e30bb41d883f08f0b15c42b54759880e407a3abc1cd1f1e023a398c05501491c361a48057044d06e60dc81af0e1906e60dc8de7036e39c20dcc1b5036206e46f6470d836606c47104709837e193607680cc8b3300f403080d30a9e04ac38f87008a9f05ec04744518d1e1a2c113441f8b66189a1fcc57903450f76884807086f30de47c384751efd0de6235846f1f010b1602480a48577190c25642b78abe3fda14ec101064605a213dc0e70397013c809419b836a0d7c84b419789b215b42c78564832303ec0dd818302d1037e1118225064a0d3a067c6331ead02e60b4816d02061592056c5bb225d01d620984110d0d004605c819100ea033c00880ad1922035c0688ea11a8a2ee412480df1dad02b60088075019e02b475080d320ee3512056c19100220a7409f8f5c80230644008845100ea00440688191015a095c6b940ad80ea004406b8191017202b412482571d86419c15a8f02815b00440c880b91b1a00440c88075016202e412482571bba03d47e581e9073e09f43a990910e6220340b990c11bf1004603a81910022312440e8d1101a60b12008c075019e064405c81970022066c0568c0101a6317c6b88785186502b609c81330159066e008827b05ce430c63a824b19ad018e15d8f7880230b9c0f480af0162066c0088c172276300407a80d3218e317c1ce90748023004403180ad815a034c69740ad9d56091c88f406380220b9c0f480ad0162033c031830b052209e43a990e30e364244384870d01ea072c0bc803d07ba04343748095083e415c71141cb9a023e346aa401185ce07a405980b1019e018c09f831306161f8c69e865b052203d413c87530eb2438c38d90910f1600440698d0121061984117864d1ae9004638480ad1a3e00f404a810d0022107c82b8eb6833702bc05880cf103a305c0cd8db5019e02c4057819b18be03d40f490c7073a0b9c8618c3318ea421c3ab419b964e458c63a819b048e32b20cdcb2701ea0b9c0f48c330286334c185829105760ae413c86cf0ea616648488cd50a1204b20cbc07503220de40cb819b056e36040e58c0101a6317a0e5c13903950ade1bc819100ea02c45d7827b80a2033c80941cb83d202c41cf90e704fa1d543c38def223a384c1fa914883370de40c88075016204cc5d7419786f2041c0c881e900ea02c41fc8e9b032e300468f8d5f0272072c0cd41978172064403a80b106f2041c1fc81970162041c1fc8e9b02e6) (ReplayFast.packedGroup 6 0x455c2e448df9cce2f62417c13705fe01ac034882f1e8a095c7f047fd85661ff2417c2ff08f2302c09b882f0b2e237a658c0bd0942475426148df80d601a47a3824f1f1201ac5ef80691e8e032405e831306163b3415982491dfd2346296852911bd210617b824f1e3120f61248ee2905f01ac7ef8fa908ea385c7e948198aee10fa17fcc0b026e32c4033859d029e302c09b8cb10b3a165c06380bd00d601a40338023003e004c17f84c31f6220f42368473164a321462e8cc123c610fc8ea8bff2016206433085f719a21774468811d105e02340bb8841192f311c627c3c102d12066033806b00d232141288818907b3ec405e84c30b2e01ac033883d189e472c8f18bff08ce2ff2627c0bd0986019c73391e3180d20f6034806719163ec4035806723d6333c73380bd098647548058023002610fc03c859d00ce017461c8c650a1606a4069883d0cc2337c16f84b70bc2469241ec0670b3a31940698c390a164754063801f0cca32946279191192e0a5441e811d0b1e05ac8008fa2a3230324010828f075a188c7d14c4f80ce167463280d31872142c06383c1079246446278fa302ee40042c7882ca3d701ac03391e9999e119c66451a58eca4784007845a9f6301ac0338ccb1f62019c2cb80bd09862ca48f18c030046004c2208cdb0b2e47a41a3859d00ce31840348c8900d6332c06385df23d60f041e49191189605dc41791a5228e1ab41cd51eb819202f48f5830b103147ae034806704a232228f4c067165201ac66586cf19b647542348cc4a3c702f400990cf1bde3abe31e86ce85ff302c09b8cb105fe3aba8e5c06b00ce2ca4592846716453abe03580671d5e46ce6658fb1998a11a466d4eaf9d5e12ec03580671f6233042398ccea193091464f4fb188ce019c638806700d2320c06480bd0626091464e4eaf818e007c0098021069246cc3fe845120160f240948e6d09a2134c2ca42ff981604dc65884a11cce402c17f8347003e004c01087fd0e1a0f2421a812885ff04dc25d80c9017a0bfc189881980d6019c75742ff981604dc658848d092e128c2508e67201612ec2ce80c9018e01ac034801f1f620f0c1e0881902d60eb42c790f905fe20f42fb91cb10813ec62518c0b018e399c25081371962402c8c8848d092e167440cc06900ce430402e8fb11f4632246308cd3180631dc62582d100fe12bc40c4fb180d601a40338c85048a31ca7d1c06900ce11b461c8c8b18ca335c627850b05a206a403f84af21913abe6528c9f08da328a474c1a903a10bfe03382ff11d201ac0338c0317fe142c5f748e9852a0a6463442ff91d2224417f883c9ccf008c009868d0d16110a658c06b00ce33646588ccd08ce331c70bc8dd1bc7008c009849f09ee10fa46ec1350b4904de6058067026e166c09e8cb0918f032405e8312916722cc463842311b904de605813708d601ac2cd8de2826f302c2cd81369ab3008c00984430c7e10fa09bcd59027a04dc7574d5980d635646f1c13d1f5135662cf85451ab204f47d14d5981ae01a402e80230026110c21f868b0c7e123424b84a30d9e04f471d8e671e56385c7d88d5901ee06bc8f14dd7996611a46544c0b9816019c0358c151bae376423c859b1ba9302e605847108de37842cd8de2a3cf008c00991e58a8a10fa8f1c4af045b05dc11641ed8d4e14f435c41eb83da07ac3774c0b80ce306c8f1859d1815478e0338c1b0392166c0a451e18f361e74812909f001204b28efc5ab0ba1206601f8818a36b1a0433d8520a35746d464547a58d1e46aa2fdc7a5102d17de2fd867b0bed47762bd8d74a3b3476423c91db88de3eaa8eccfa708e23eda8ebd1d708ee11ac7d551d79f3e11c47d24e5f80d601a479282571f5538ee063801f0026062c8c883bf025108b603c803501221c1438090910fce08b484b4d1d82f6397a687cd0f1c7605e468e4d0f82f605d46874eb786be0b7475b51d58046004c31d86390881474e202848087a306bc86441cd899213a43dd903b0ef215440ba9135039a0f441d151d1841e42da8e7d1cf17e605e461d51cf82f605d45f851cd8422172272fc0911cbe04328e5c06b00ce182c2278ccea3630f0c8d851c98c72173a8e3c5a90b81143e263850ea38b190436751c38a1637d278cc06b00d2019c6428ecb9d96096c78c51c1848a092465148fd91fa3a028dfc319041e16a474086a120d146f603584d10a4146ee1cc8226a373230436d8884a36f019c61b835f197946d61228ca4a367004c010863f0c8608a274dc3c91d3546c62b98165033946be1288c6aa35b0efc36751ab878e3ff28d4c2a50615469e2b986cea34b01ac03491a38b5617e2897c6c7225d189631186250be546863578074a33f0f041db519d87fe119c229519b8b6618ba7d9c49d0e671024245455f81ea05e40ac40058abe05c2001c39f052a00140ab8003001a3eca002c733211a438c3838277000a023a8ccc0a3014e465e1e18ffc82bb15340ae4fb3859e3eca098c1af01ee04c28cac4170d0d464e05e80bb081201640185191831638f28c7c069047a009c06647d38fa605fa8c6c4d123171abc343518989aa11028c3c6a90d713ace1c98eb2a30b134c2ce85a30ace06446e45183837a3de28c0c4251b6138262d680cf1c12189a8bfc7b70fe137b62e885cf00b637b28bec327022e0d4a8bdc3c90c86)) (q (ReplayFast.packedGroup 6 0x7440b9817b04fa343c0b482ff07820eac6ae83f70616352a17fc0c702e6007c03580b9012a09f4687816b0ada05ec17f8cb11aca11dc6b642ff80d62d04367427d82ea05cc03580c7017a007c00980a50aee128c13e82ff02d6236c5ea8c1691b702f400980a5093215dc035847511b619dc5ee859b0ac9236e05e8013014a15dc60b42ff80d62e1460b427d817a05cc00980a302ea031c0358069003e0af41e081691c8e0924729409580d6019c05c80c9017a004c5928cab186203cc17f8095199609f462e81a9025a42443a0859f11b6034c06d8bff193e305c15c90cf09760c4246dc59f00ce01ac61881a9164a073c60a817b182e2ffa255c17b095521d605e8013055a028a438c07d03d21b9a255c0d3012109f60358067012a050c66541878d5e0dea04ac06700d6008c00984ab09ca139c660843f030e09f42bb809484fb019c2939052812b3564033806b164a1b3c033806b186203cc0348c85018e007c615812d0e42429c04a8c4702d230741ce83ad196e323c16e81e904f90256033806b186203cc096872120d61c0c0118013087e123404a84a317fd0256079803d1e9e05e404a810b073a0a4419a83ca830f12ac2728023002601ac03384e7198210fc2468d59186203cc08380c902e615fc4388bff007a21d40c38c47034206bc1e4812d0e421c0c04880d5195121d6033806b17fe041c62e81a301a630520c3c06700d62c940c386ce90e3008c00984a3087d12ae033806b0a4e041c063801f192e32b45ff84ab188e05ac0c281488957019c0358107192e32b45ff8527164a02f400984ab014a028c3218ccd094a21c4473815503be21d2438c64323ba236c0aa81df10e1333641691dd105512ae033806b186203cc0d7812d0e4241ac6568bff0a4e041c0b9810d008a010c6608c73029202f4255806700d62c948584cad80ce01ac61880f3195a311c0d7915b188532b601e806700d630c40798069190a0324063801f02d605c40b9810d0e2e1c6c38f8705033604b465b80af03520ec40478c5d191e0a4414a8ca9a072327a64bc52700d6372446c858f0a45310e01e817902191cbe38d872e983b031c00f8c1c9857019c0358c31018e007c0da81af196e311c60ec187075605a260cc023002632a260ac06700d630c40d480f300d2321406480c700ba30540e787410e7e424483f812b03360d5c65b83e7073a0eac89a8c46982b01ac033817b17fe031c05e806b00ce007c009817302ea325c051490182f63fa217fc06700d602e4083802300260bfc2a28549120212ec21f8cc118263874459490180d6019c667861d00d6019c667861b12010bfe17f8c0980ce052217fc06700d630c42ce85a3199a1424665422d8b9e1a0427f40b9845a02e4035806705fe375c65542ff845a0bfc0358067181204f460a4c178d9e02f425391e30985304e05e84c30c7222ca604c2ff017208b46044c0f80ce30bc2348c389813303c03384691811303e033813d1839302609e8c12845b302423b822d182e303c0358dd8982f02e403591d6981b0a640494c09845a02e417f806b1f3e04f46e648eb8b56173a279c5890fca1ca2116c47108d602e417f806b23ae04f46e940b985fe008c00991e509e60bfc09e80b8826f019c0d681b7184102e6246813711d612d473382ff0b02032406380bd00d201742bb8c09036e143460684711b6632c424b84a30976168c6ee8cfd1b3e1b3c03f80d1045a093c75b8d911b7a372c1d583111d3602e2606c48d096a01a4033805d181a307424b85df182e202420287970f531ea42414c0980ce30242388d84981f04f417f4905818e007c0b883c302d508b606b822c91d70bfc279813d00ce01ac60a80691b5e095c6ec44f389e6019c0358e5f195523563e28771067d13ce011801311aa10fc24b8cb109e6019c73382ff026e16044758c0f185632b428686cf1c7614fc62185690a9a239a475c13711aa0bfc2388e190a1a008c009843f097614fc2a48819903223aa46ac06705fe01ac27a8c0f1b7e11c46e248d18392051a40cc6d70dba2412279c2ff0046004c279881885ff008c00982ff11a2235460c8ca9893e15d421f4c1980d6019c470c8e1195611d47cf48e188de119c65448d591a20bfc03580671b8632bc7d38de308d63e82468c2ff026e16047e58023003e004c2b685770af215d421f88d1183204a41cc8fb111aa236c2c288e091ab04dc2c08fcb05fe15dc2ba85790046004c21f88d1003e306409483991f620d240348067098e13ac3e188171baa23542108cc51e7e092477d4dd58d2a187435b48d1803e004c6ea81290732234446c852f11d5375603580671baa305423a8dcc9bab11bc2338c12983301ac0338c191baa11ac6e8422d81ee08b27d8c8911f531b7c4754c0b849e3d1246ec46d08e6330217fc06b00ce0bfc46e8c15183211b460e48dd85fe2374238846f1bc123760358dd508f2376217fc13700d6237417f91d891bb160446e806b00ce32ac657846d1965237e46f8fd108f23f5246fc47508ee3f82417c7fd17ba11d45ea47fd88d611c42378fd885ff160446e4137981604dc17f882f1f6211ac2378fd311be11c40338fd919621b3c7d4814f00d200843fe8f0704923d4a7e9cde30b2e3f5a7d8c13705fe20bc237847100d23d4c1278f929f53167409a8fb49f47084470bc33f19a3) (ReplayFast.packedGroup 6 0x8e011848b0d8e22cc41485ad0a22158c1b683670d0d08ce2cf86ce833703cc033805d04660ffc234819b016e02d4059883105ba10743a28c64883b019c65242dd80ce32fa119c0f300d2019c02e8c8318b6327465a82d10352036c1fb883103a1079604a88411032208c30b82ff028602e4079806900ce017420e87a9095e10140cd8c8318b6327465a82d10352036c885419b81e601a4033805d008a0b746298c5718b20b440da819b06be1bb439090c120d61b9c43881e518aa08cc62842dd808a03cc034806700ba06a44198c9b18fa066c1af82dd0e421bb483586e710e2034c0f28c8d17f631ac119d0dd046621d2419c46900d2019c64580db035203cc02e82d10dda2414286859b236d1ea60338cc308d2335a20ec09510822064411861705fe050c05c80f3019201a4033805d0042107462f8c87198632840d483ff008a036c168844d20fe1c0c373887103ca324463a87a91d560a3c624839d02ea3e623d4c291055a153c600441d85fe025442088190c2e050c05c80c9018e02f4033805d002612bc202841d106609f4867848d17660f9c1ab87a90e4204ac8418c3a97671b1c36580bd00260f048cc48339046050c079806900ce166c2a288331906327466382d10a1a316c482c1a901b61d92419c6cb0d9a12b4063801f002600844598829120a0eac288856502d20e4c34083c9105708842ea4829820e019c8e7819910561084414441d812a0bfc42088191046185c0a180b9083a167c2a288330d9e18d403480671826320c64e8251199120ce03386c30d162c8c25688b2883b12bc079806900ce166c20e8b2b162a2c6458e8825836e143406d82d10ec9208e5d9883300fe019c41184a50932129c59386ce904720cc03388230a8a1074412842116452ece03c806717fa11a4603483380f601e403e80c9018e019c00f802110662fc45fc83ad051e0f240b4483380f601fc05e8067002609f4867849918911136390844d21b120c63a0873d21221f9c226c44d0259185e40c884105fe025430b80b88eaf05ec06987568c2f167c03388310622050c4638ecd0a922e140638067003e0a441e483c505720f041cd816906ae473c2cc88330c3a301a188c143017a130c30b859f0b3614fc2a48643062120c659684691645185e06480bd061d0c4606480c7017a019c00f86cf06220f2415c83c102d2473c419882d1062143430b8cdc918f019c62d846918c9206640c809508e2210417f814300d23a7c40c809508e211ac42082ff02862ecc75d84710286399c8f3849f04923a544638ecd05662e125d9c81910820bfc04a8143049e11c475448199082167c04a847108d602e44208819049e06a406b803701e6008c009859b0a8a302c5d9843f091a12ec48080c9017a0c4c6a84bb3835203cc5d990910e82073c0bd8d68981706a406b80c9017a004c1f08bb321221d040e7824902e6029405184bb06262ef484e8ee0976707ac7ed43e19cce0f8240cc1a901ae0254238846b017200dc42080f300d2166c2a2853f0a92206460581eb17660f847a04c0b81ae02f4034801321221d040e781731816029240cc8410b3606a405c80f3012a01a440c8d391e8205ec37281ea903321042cd81a9017202540348023002610fc24684bb1202350428688189817128c7a14c0989c61a1a420c0b9020e019c420814891b705ec0ba8d12908302e42ce8fcb012a210407988db012a11c42378fea91b706dc25a850d03d6224439487e50db6162a420c0b91082025428582ff11b616842ce81dd1f9622444168fa91f96142c0838399109e042446c84fb11cf19f435c48db820e3022420c0b9020e019c0a480b9012a03cc06380bd00ce007c009859d1f9633640db84b50a1a07ac39481dd0fca20b42c4854b02d6312c0bc854d1806334c407c499014908c601e807901e606a425580d30e0a1c0484886e90fce08c484b43e1996202f400984a3219e306436742ff85fe168c03383e1017107ae0db850d025902560f58e5f01290f86083814c83d707ac04a80b900d60f8440788411f0e11e47c44841901e02540358069108211e41278f46908301ac0348c0a9043125c80088159b9210fa407c14303d51f1e14c808e87c3203c3e383e0901f168c0358cb111bd0f8603581070046004c407814311be0f8421f84410b4213ec34085d105662ffa407c0c9017a12ec18947c780d6399c5ef87a388ee2f520f5c09503d601a40358e9904ae3afa288c0c9018e0eac1f342ff8172041c033814684fb031c05e801f0026063462780a283d707ac0d4809500d601a470182571c5107ae04a80b9020e02f4035801311b61d040f5827d05fe433c25d8511014620c415c82bd0c3621047c44511819202f4035801300423a6c1e3830f0442305217fc27d01ae00dc035806905fe380c5d680f3210a10747a242ff80ce041c12482ff029210762cf8c1685ff01ac009802108a22e820f5c095017200dc39f8703020e01ac034806700ba239c1fc82ff1042052429385450a7e1524415882d1066131c34a861d0d6e205440787a30f8e11ec2888421083a03cc25586e703d634ea473c0950172035c01b873f0e0601ac473854f0522397c5c28bff182b210441e8f1897ff004c010834504412e1606480bd0615239e03580691a76095c6b648db812a02e406b80c9018e02f4035801f039e)))) (q (q (q (ReplayFast.packedGroup 6 0x44f42774df38db6298a6f1c4c70ddd37762a491469bb3006485f4dd786321a843774d2f8bae174421c8d2e9bab0c6419c4dd38d5a0dda6e6c3971cc5241607989049b871abc28f4dbf86fa1aea6d7c3970d753696249917f0b8d365e02980aa9b0b1acc650491d8db624726bfc56d22b9356620a9194882f00bc00d84169a7b270436d89e29a7702342494d3981de0c2a415c211011a0a8219ec7710679105e20b84091055347602980a4903f0d8440f91509a0b042466ecccd18731b7c61c466f8fe21fcc3b887c30cde0cf266bc2c3058e014c66b466f8cde13b266bc0e30149333e34a8a8e999b258436d8942999729d436d8ada9993083c7404cc1884e40c2658c6ab0bf932b60c885a49953329436d86d7152d329654c86df15f5328664f86db17e5327e54186df15d132466488c978dbe2732648c9ed0db6271a643c1c107d931d600d822698cb136c0184c5f8aee457262ec4ed18b71f0c3f84c59882e315e20485ce98ab07fc0f885d098a703bc1894c518d4a17ca627c0310662310e26e8686987713243c3903d09d130e636b894498571a248334c218db61b7c52c4c1d874e412485b4c1998322a0c36c8a7e98331b6c3708ae6982f1efc2764c15884a40ca609c37f22a1303e21c8c0d843a1752600cc0118171b6437089c8980327ac36d89c497ff06ec0664bfda026052246ac8d509dd2fde5418bf38dae2a025d9c6d715412e164e389cd8dae27222ffc5ff11f9000e1698002929301b4862491f81a6369204ac4b5012902f606d80bc922f034c02e49118d8644ba480c0d7039d185e0408616833718dc0cd48f781ea310a46fc03f18191ff63fe88de91e71b2c704415d8366057246dc5752309235e346918c91a7077473b4459896e1162075c2e701d5210607b8f4a8a9f00f42a74555899a155213bc2d904ed202e16d880a901301944044803806a200a0fcc1f9108107960e181e4895700f425548cf81c6433a406c6391019018e07180628257018409547ff81a21ffa463c323118d21163198d3c800b070c002478b82363aca15bc1c3056d18361758ffa892318c43c5863311e6236c306807900fe01f431b84911089232e2b38685077522d603d807d074d1ee617780cc8f1718cc31b88db0f161ee43b186d911691e2e46d878b0c19232636c86e1115d22d603c807d108e23dc10882a08923084424882a0907707bc11d44918ec21edc248460d8c66183431a88ce8c1b183431a863111a51836306863511691d6e1078d7e8c1b183431b863510751836306807b00fe01e403e821105421d743ad876b0fda40ec2e185c90cd619b42128553067a1b7408386351196232470288d691b718c442b86d910b1231e1df83b4916718146cb487585ca0902438c60504161c2e1378e8107bb1fac3a4400b8056005c11340018e16000400583dc90830da411f483d83de08fa419c5ad0c661742418d02d0c5120a63428376904b0c8c1df83b688af0ffc22b482381c602a240cc05702511f1e46d90fb1c7d1ea62ba84fa8f1b1abc35684648ecb039c1894745939a2abc08489488ddb186c30c8abe800b040c002461780ce03747c242c581ba0b12288c1f1044911362b684d30acd112e0e18e3c883b16dc01843e19d96093c41e431187321aea17fc6350b721214313427d84fa2444107891684fb0824105891e84630c2c31e8312839b15e41e48eae83370a1c16140b985ca08f204ac07b00ca141c0d986f32339008e04a80230172066c23784711c61066e0338c3508da30e209bc57f034502f60bd87c68173008c17f8095017202f42358471026e066c2cf86cf196238920cdce6716dd04de238859b0b4604dc6f981ad1c6504de23885a31be611c423581371c4a0f84682413781ae00dc034817b120236942468291170a2ffc09b824f04b637d209bc46b23ce383205ec59b0b46019c011809501722c446108c37026e066c11980bd039a2fba05ec4b500ce02f400983e1219e09f4617848d0932307c1ff8c3301ea05d42a6848120f205620e6c06700462c4404a819b0466168c2cd8c37026e308405c803d01a605ec61c81cd052236920e6c067004601a461281cd0496308a0e6cbff05fd066e6588c0e821719dc3398524816f1324274405d807a2402011c84101720bfc04a88190046066c1888e670836050c8f3848d046200f403c852701e601a4033805d016e314c63e8c87035205ec06984ab095e101468e87050e021c1c38d90910dd21cac3c687e70e86042c0f5831d09020b3c0e640b78112019c02e80b718ae317c86082d1095e101420e81b70b36318a20ec05d016e00f4044807901e6019c00f86ed089a0d7c381887118b2024462a81732166473a05bc03d00f203cc0d480d3016e12aa188c14301e601a403383e118022fcc5fb807f095e0c445fd82d1120a14342cd8c048623479c733823189760c420cdc0230336210205bc7050e064244226812d016e112c11842dd854e0c2a0f2c56102d5066e24b91e68047206442082ff0172025430b81e50286208c463819b01e6166c2a282dd07fe011420e88b300461a2c6098232883b06a4033848d0932107405984b51202301220ec06900ce017420e8c7d04622fea20ec1a901e601a403380db12022fdc4128c04804702f400990cf00450b760d4806900ce320c64e8cc705a2036c28684b50ec9) (ReplayFast.packedGroup 6 0x153e069854e9cb715b472d41638ae6058a912c641244949861df92609c2715bc709512781c6449a327c2e10c9d478603091e0a55b06a492c43d180f60f42955c04d20994aa63e087ef22dd42ee08490baa54f048c94f52a5878a1b3a951c059087d4a8681b90baa53f15143d4529d8c5218342fe529b9896392c1248e56a533020404384aca3671ff48d95291a04214827efcfeb1fbe11c466c438da45e48d21c1d291142a0e0c4e44387870e0e344df49a99b861a146aa438d8706282a1c3c38d070e26a294bca31155a0dfc4f640dd81ba029a94ac5af0866173a941d28315010fce1f98f7b07f63ad2001c0d500054a4e2eb85d10b5e10fa948c387071a26ba947d07f0df14a3626484eca51707141f65289a0ea051a912c5b1042a17420b8c1bb02e1296652c8aac882f489420b50798d5e41e2943c11d03ba15142d28199000a13ea942c6ad046e0dda941ca690a522a32940c391071e26da93fc6d71f3d274e1c589d2a4fb0e3c4dc527b844249e60f7921ca4ef04743d4527586423bd2939c6530c51396e2c78e5aa40b07741fc44178976481420b925f823a45da902c4bb0c721a2c92f9204882f18e43459205078e0f0c2d684170ba1083610690b6a4e310cc26a84fea4df19443144c438d56310a92dc08724b53b6676c8f591a9e0a5c7734ed99db20a4c14c8d469db334c414a8ed892db0f5c1e9896ca4db02ec062830aa41317dc8fe914482c7058c9044fb1a3fa3ec2935c2e305d218a2934c5ad0c72477c32890930c51497e2d686390786497c2e8526785c60a3a918c5ad0ba248c4932c05b0b9d458e31c9162a4c7417c6e04417882e49120f9c68303e64302930c323069d497e31c85ad1bda49127a4cf4919a6093c7c5525d882a138a92dc4090061002600487e6a4b303cc0964417882e122a92bc415091537be0298deea4ab04748c5c5450a014216345918b0d1648d48425253878e4812928c0bf0b2927961c589e4a49f12ec6f7524da43a3554925c2f10479492673083f71c7d491e1bd839a94b329641e78a30a48b16b431c88450c5a07c4919518b8642462a0b0c1610acd241603f84b31209490e1e19204a4531ab4917868693ff27fc91449f187a627c2920c609158930761048c1c93b7276c91fc38b151948f61c8838f137948ee1c78391137548e6104826ca46f082485b4a4d95020f4c52652358d5e310a919c62d0ca60a3a918c5ad0c5a436c2e84327864a0c9c018522f865648ba899c055226548be1968030a45b3df465f824f1e7148ae179823ca453290c1ec8a12a44f151427d5225879218e434592049f3f3e7c1c7838b1559488e6598f77049e3cb2910c6af09ba0cb4343521f89b640824eac9d515014876357837686ab046c1aa49f787a60f5c4fb521b955a4866535852f1505485e7cd8f7507ee3ab21f9c3f307ea3a9a000c0650001485651b83d9140d27561c589d493ff0f5c1e989fea10f421c135826704aa31f2909c57922b9484607e80ff0d0d483e31b86ce98af315c78a825719313e7e7cf89eca41b15fc15d520b99b6200c6bc4ffd879218dc7fe4a57945e0f3c52b520989c2159a759c38b1551315e128826918fd2dc64d383d9136126b67eb89ac91970f242d68637050e18a462b81650ae6232c1dc82f5038a2dc262bceb30b5a18dc143862d18ae122a903cf75195e093c7944f4b8c6e0f2490249ad9e9626b41c289c6a40b15e436752038e9e1cf27ebc38f1fad4806535852d151d47fe8ff86db0db226128ffc9a30dc226228fec6ab0be933466688338a3f71b6c51851f98db627b28fbc0c1017e0fba45cc4c1117147d640886b6a3e71b7c36e8984a3e313242638a8494ff1b7436f8a7ea3df109c66551ed8a921ae2533cac90db6299a8f5c7ef0b91479e56591e58db629a28f1d13d0545476625d9066a3ab47548ebc6db0dc22be28eaca99152b1b6454a51cf884a18548b751cb804622122dac6ab0d0e10762da841c9cef39dc01851b780b611048d2c02f0449288e54b837f144546661c58a96a32b0fbc17a82f10bed378e6f187e8a27744ec27641378e221f842c4409d813a04da8c8c20f12d536be3528daea31b1aa48c2c3950d75459e08e854709f5456e10891cd054244f63b187f2a25f08bc2f1510b805e138a87dc6031d0143761088dd4a19f01d423250c598b61722860c5cf00b60882842c4db1ffd41e626d8686a0db41ac3cb5053a0761542714c319041238a281ec67f0d75388e1dd8e23076d3a7e0de8e9ea05b108481945d38b56174a7fdc63923bd3fa63da87c09fb30064017843e9ddf1a2c2d58eee9faf0e241c889a69fa70e3c7a5c3811e953f4619783b49f63407c2fb4fa985c603841874f9f872227227c4c3b7077202141974f85810602141dc432f865e0cc401841a1810602040d04f4f83b6068c06e81489e970e2c509410d821a41b40e74f198736051a77dc68b22cd3b2e10483389d6f407c2fc4eb38d1618fc8cb4eaf80a2028a755c63d03bd3aa68ab8e809d3f404c0a74e9985ca199273bc6ad0b6e1a1a733c6830769398e08381809cbf15bc26984f91b921024723c059088123ae31c88ea9c7729dc04689889c671aac34344178c72105a1eec3dd04d930ee2138c3a9c530e0419c4e25960a1b6c54f4e0d80b6110a6d8c4271b61382625e80a29beb19cc33a85f289df)) (q (ReplayFast.packedGroup 6 0xe7c43f50efa1de219a45dc6a50d760e5c06280270476321400a824b2375219e45d935d0c0a4d6c0628015004e08f4642824b045e31cc4338395044d4d7630288f4a6b745c435d51bba37631ca45dc8f10c2a22ea697c63f1a5d4d6631f85cea6af0f0415482e7077607040665355810a021c0674c0d8c8210ec6065353850e0f040cd9351859203840524d718b6208546b85329a046498402b9328a27b0a8c89e85c6a69f07bc95a534d8dae2a3a91fc38f247d491e33986790d121a3c07590cd248d043608686890d1a3282682c6d715c504369a6810d03ba1a24682534d8d1e1a24648410d8a4e041c0868148a2ff12548bf85c8a69719b419c47698ed21dd20edc0d700e104360ed810d09ce415c5ed534982f609f28a1c68f0d16013411381f104461b1c361908922860b1a9a3c7950f9504369a3810d21362e2a086c0e9213242248098b390066034c0bd810d16cd4d1e0ed8043172e42245a280d302f604345bb43058db20c12884d10925994d1624c934381c6130a834c5a920d217029a0c70309554cfe0d68916a67b1274222533b81c6128c39849578d161a2434789e10212255a45ec1b524b120b645e882ca6731b1499bc1d90b261692939c6750d8649ca4a5c6890d1a1a3c55889cf0212252a99ac6c503b24cce0e285a4a6634cac45e80cca65f013c898530b8d161a3489841d783ae03340e1930aa65719cc33b8b01837e147a563c66520cd2abe33986770a3e06fc0a448bd8ce619dc0358520909f1b6c57941db83aa139c42741d58a4e2c0442786050c26185430781070cea19cc34486c30d1e22f44e788bf15862b1c084894b155e07540ed932b0cca4cb686685f4a65719543264aaf8d8a1b1c5574b01909e041c34586c70d121a34347932b0a5e11e430d89e1160204244ab81dd07f2422425d843d16454cae29381070d8a1a2c363868d0d1e1d140ee8aaf834623668448148909f1a2c344868d109e2b8430e8aae909f1a2434686130c2a2ac2416c68d0d1e23644168109109d4ca6143828d044944be350912ea64f4bb443a8664a64b42f491c4ecb86321a8411783811d96178c3fa8766a64703ec0f253218a2a451298fd2110061457e00c915ea63b0144055531b864a0d3298cc6410436477a8d5c57b086a13e21c6c38d00610d86117831f06c13c7e61891ab18f130c6618824f04923ba2618ced104b63c7a388c05f0e21264618189908e2301840328c30859f017c06c82cf0e2100860178027004200641e18fd0a62f07bc386531589a21abc290410d81e606a40864a4d87ae0f4c5268dcd13e94c4e36486cd058d037602480dca62345242ba8537261f016427c43a387b20c7c1d1526f8b6649ba986c651083d4c2e36386c5033928fe5538a3f07b2283a95dc6a1045e4aea76ed30d1dba4c2c7bb82451e593b7676e825d04963c5276ecedd04a23b22986d30d04ce098412a8ec6a61b4c2c12382591e3d4c2e7748ed1049a3bc27c7c57b0a013c0e21185c09c7303b42d24d1b8a861ae259acd1b16f605ec59a4d1b82f205d459b4d0d9a1a05e40ba8d1a9a1b34340bd8e389b17362c67a4d879b0e33a2707ce0f0cb1366680f801b2025365667c8d8f02ee36726c5cd9902ee362a6c3cd8702ee36526cfc46709ce251a6c8cd9f19fa05dc6c84e95802e404a720c17b02f239024d5c209041627824b8ce95135608244b84e95841e082c4b141d383a634ca724cac70c2a2c02721cebb1d8a119c75f4da181d239220e9ce951b523bf4781848f01a605ec2558f8f03a501760698da11c86069c02e5169a2d20332984c03900e14c1e0148440a60b00d4047530398f211bc77f46dd8dae1b744af530181ee04b297fc657051218a297ec1fd051d4bee2a5816a881b103422052f98a8a169297bc1fb25354bd607784c2a5e7142c29852f1806a01c2882c0bf09853e5e00b8f96874b0c7c1d24d0980fa01ec6844f97805a11026d6c1a9220a425a1adc35b1e4a0d7c7cb435b86ba0d6c7984da39b5a368c1258dca9d17013411382211c8b19042e7471b879218dc90942eb9d163bdc72281a701ea3e3438d8741039e034c8448d2883ef07dc175823aa5df103c23252c78c664b1a267d0910dd2133c92c4785890e1e12976c2f304814bae0849150a5d314e435c4de7a07a0d343658de6a5cf0c9c0188113069d4b861df8352a4f30e4c190927925c14b96342867f0a3d49d634792748fbb16240ac907f0fb94b8e2d985f49bcf379c35d52e18726493296fc5e10bba3eaa96ec1bb0106193296dc1bb02d14b6620080470dd54a3e01b80f502ea035c0ac928f00e14b5e0fc8465219e00bc1b7823ea5ab06dc2849258a5a712d48ce506b8e4241ac08752d181d2019c0e280cca59f021417580cca59b12bc202845283ff0a3c0ff8626a59706b44804719806e1c62964c0e30932029400d848aa58f16b431447a18f7a1e827cdc35f1f3517fe10785fea58b16cc40e52c38f36409409652c187860eda95fc6011d014af62868f2a8ddf0c6c3774e7f9cfe179295dc31f079e0d823f1c3c10fc54ae614388c6a56f20741438e66903b18dc40e52b58bde48aa959c227044a4ac61e28321255f0e4c1a740bd807a02f2937c63124dd4836050920c86ab0f1c1aa51678afa459a607c643181d35c631f8d708c2f071430b419b8782066a46fc0d511bd) (ReplayFast.packedGroup 6 0x8a404591b31db2262c4c686052415022e43687fd11ba3c7a02ec67b10ca130416e88790c62199431186a90d4a3fcc8b888530cf6219482181c3038a166c2ce84c110aa216c0a488d920ae426470e80bd02ae0bac2408d0b011601740e9846d14c6181453242eb83320d7c175805d1d1a3a3c6cf8d9280bb0fdc02e42eb9b460bac779405d9dca3b84692848f00b90d7e0e989330c1624fa0abcdfb0f8e3b9c7498ef71d9e392c06d9010817b13042cd86c122e2214c33d8865208621e42ce8149202600cc31890571c3a070c46c819921320e6435486a51fe616440e281a510aa1a9c42d85810d120d7c38087c704fa0a4443380bd02ae247c76284691d71055e6b384691af102f67c38fc31c4e39e475e8d6b01b6055c05e470183321b34380827d0522077c43388bb117e139c2398927125e24dc1e78fc6917f3f541258f3a9177367c2368e43123e35a2433c86712991c060cc84811a1a119c2738745041e272a1afc1990d9a1a243598da30e023aac13e8d7d1b0e0d7c4b8470183320f2c14888bb117e1c044788a4d0a5227da478c199242a28fc2948939141208bc6c347018e0223061eb89f0917f21fc45b85291582083c4e848bb99f21f1c48f8d9c916f286c52783cf150521fe5288a1f079e2a3a43cc6a90d4a3fcc2cd86c1116e18c442d859b0d820d1c33286230d521a947f984bb10aa04e4918843d044621b48d987fd10f231c4239930290f3088c7f9887e90b718c468d885b0a8645c4429867b10ca410c2c886a50d5219f4366863109f24004313862d0cc23fcc36684fb0d8221e445bc2ab0272056e43f815a912f00fc441c177123d21fe78f825d04c6092c63e415b9e3e1c540ad48798d9a13e427d8059068e21e243dc9d10db626da43ccff32002415c86d923110da21ec78f88790c2a21f636d8a9a90f721e457f86151e3d21e63058f1e90db21e436d8ac510da2b0243cca6514c621b63028f1e90cf1b6c49948658c6249ac329866490b71a24738470194d6280c52e8a33126629841ec831f23e2055481f415781ee1c14380870721221cac3a1908321ea055a42acec308c6146c35c45579bda10f224dc49b0aae1cca011c37d0046230436d91ca90a746e4011884386fa3a0a006d121001920fe2688e32834304941e3857d034120261c98d728f6318fc3d847c78f8e36523d8c57b086a4a623d7c015004e089a3d6c081010a4492379c081004a00540418129026a067a006c00d005244dc0f6901e8ad308ec2fa4495810e02148cd445b811a1252098c081010a448a00ed0f90c550036006801d226d01de040808500ee0b1a045cd171c6a05e46c940778102005404280270c82089c160401d9b9a007406180bb018a45a400a802707de01dc6238c690616088438a407780ee116c0458c8e80ef021c04180770ada15a203bc01d018602ec062916904ae1eb41f78087010a020c03b8e4d1e223c3c2a68879112e0f3c4324077803a030c05d80c522d2095c3d6808307de06e402f8087010201dc0988e551ca6341c6f28e51096211c4068850d05b21bcc9664131818a030c1f78257003a02ec8b4808702623ccc798854d08e222da3d6c0c501860fbc04280831e263cdc0988e588e2b095c13482631d8d163682b8e8a8903343c6c543bd91760ef45fa829317f50ef614a829718d500369aa800c82bb339c2df8cf28117021c041867d0ada15aa006cda10116003406280c302ba0ef447d88ff10fa0fb445083d30d52031400a8027230a08f41138c81049631ba1dec15d001a219c2ef8605018a030c01388f910f60fb444d83d3047a32020aec08b001a219c0628015010a009c0418c4706521184114815d0bbe181441f8853047a319a0aec015004e311c04280830652118411480c5017623c442a8843042208f4185815ba35e319a045c00d10ce022c2ef88ff0db62282045c0c5004e090c0618085010631ec61e808b0d060fbc64083bd02630e7c436888310b5022e0628087010a4592006c0c50186003404586ad07dd022e2d985f9001a21fc35d88be801b219c0328087010201dc0148015010a020c45f8c2d1b6a06e40988c1f17de309c61b8c330a9a12d4202800d090212342478441185d003616c854d073e1ebc3d687b121c6423438a815d02b6022c006827688b7030c0f68594826336bc8b68c2d036a17640328087010201dc0428083026233546028c4d192a12bc1cf82d908b61e5c3ce907f213e3e64069817918c604d460d445b810e335420284af0052005422d84550a1611a47ef8cc70a8e110a098c6a50bb2021c0148015096a1434098858d08b60ffc6618d1b088516360418087189203dc3cd902503d504c62ec8081010620243cb907f026231045f8839f01ee0572098c8090f361f84812850d096a06d40428083187e03dc2a6813117f20f642c64c418bb220243ce84b5036a0194062807701060b64646909f01aa31048b585f70cc2383a616c5d9010e020c65c8c451b6a30b46468cbc9b6b1a94647c59b0d7132360d780f70a1a4b0c40448bf91ea185445f4c69810a020c8954c47810a020c1df8db497f302140418c3f184e3254404910702b922ee5fc8c690532323243fc0c501860dac1f7486790ce22ec06280c321de1b2c43f83ed10fe020c061808507760ca48ca487f8106311c0428c8f003a00a400a8cb71f12))) (q (q (ReplayFast.packedGroup 6 0x2d82405d0eb0dee1be438f8703025e2d1c2a78b328e8f140c0d28ba7173e1d1c0fb835716ce04bc83790ea8e8f19d43144559811e19843458689060e1564872823d174e2ea401790211742176c43345598222023c33083070ab2430c15288bf204221b45ed88d517d62ed45dd8bdf06ae0ffc25b880b0bc21d1a436c68b0d1221b4433cac30c262aea2accba704ae2e62088c68b0d1a044421e43018d161b1c34783090c7a1e6488080810f5e0b22088c08f0c7a0a4424684a30ab20a948698b38820b1a2c344868f0612005c078800b10ce041407d88f1073604d4088835706022d9c5be8b8b035e420c06b90250dfa023c5d392f121ce2ce45cf84a301490c0601680170d161a3422188670d1e23c408281350d16002c47f830104c62f6a47fc0d711fd0c06347868911e20e6c1ab810501f6219c1808263124d0c06347868911e20e6c1ab8105027a03ec4338b87011e2dcc1809308924f11d498486f70e3e23ee5bb9083171123c647d8307005619cc33c868f0d1223c44d68377047a0d5c433868b001603c40168017004a19d434686610be620040d2844304be2d9c5d390e7173d23fe3d38b8a91f719cc33c868f0d1223c44d6837510ce1a2c005801f004a035c075825f171523c6478868f0d16002c5cd886700560c1c47d81c5179a219c00f8025060e00ac082868f0d16002c5cd80fb170223ec0758b8f01ae2dac0d780f1005a249c37b86fd0e3e23fc0f5812d02ee2f242818b3d08ca0aa49374927811e4c2247fc1af21d923ee339867906ea08ec327c24917550416433806d0d1e1a2c00580f10cf21a2433b88f1034a04140dd814707360d5c3278b4d16ce2e2c01b909701ae23e681286fd011e01c2327c307005623c433c8677020a0704339868f0d12219c03681bb028e0e6c1bd823d0bb20d5c0e180f10cc2023c32786f72612035c3d3c263172d193e0d2871f0f4e425c5bc8b6d0c9e2dd2478c01f004a1e6245dc6890d1e0e6c4d68bca90cf0c2474a886690f32f740868b5890db21b42ee85df17c121b65db85db1759219e0478b2d0d1e1a2c0058b17002e00b4344868d08862c8c2df8a630dbe2afa0eac6890d1e0e6c4d68b1e812719cc33c837a811f024c04781d50cea19cc33c86c70c7a19842f9881b17b62f54236847117b22c8c0a2908909020dda40dc68b0d1a15a625d843c8ab31a2c363868d059222fc7064481a1d2439416441d58d121a3c1cd89ad11aa2f245e3847120ae2c7a047c0930cea19cc344868f060e1984047839b135a2f1c9859007003215a2047c86d03aa024c04782b509022e7c1318b22811f0c1c436800d100219840ea80930c7a023c591930b0eb201644338aae811f0c1c436800d10020d5c049808f0eb2451480f8b3f17ae21e440d88be811f21b423c81a506ae024c18382910a061564047812e90f321b423c8307001a2004049829103821564047887921062e0a40dc2a510da11e41838661012618f4148881b10ce2f9a40dc03501a2017c0068801034a1a2c34684b311e2206c246843d117523c6170886717a121b6049868b0cea1a3431e8bdb087a198424b8626812719d431e829111f201b423a847717ca23543308357012604f40a1886d16c22e5c2cc88f11689024e47c8477179e024c15a88fa812723e423b868f179e23541ab846b17be1a2c36383070c7a23fc16488bf0f5e407c049880091ff0a9447dc25f174d23e633a86730cf21b1c31e88f9165a23543309143211207542f982c917be43a42338be5028a0dda47cc6890d1e11a447c839b135a2f240ea8b1e91f311cc23486750ce619e4363863d11f22c945ee8661028a450c84485f306ee43a416448f986ae003433a83070c7a198440088f90126215247cc67511e30aa431448d58d121a3c1cd89ad179d22fe017801b122121e60d284072616407c02d80590a0649641318b4c8ab319d43398b7316de1984803930b090217d400c8059047615645a3408f88f20a440478879056a120445dc263173d023e23c87210e061a2c344868d0d1e034401a808f02e609ac30a861d04c62784570895711a921e631e8b430cc2219a049c1a50a060754436812f01262d1423b8b0c90db2c4423b8b76812701040ea868b0d121a3414887210e06024c21084231a0a2b82049c0930ffe034c0ec8b1490cf14fc42dc67510ab4514313455986ae14fc3ac8b3f16de076442d41d58cea19cc36383090c7a0a448a190892026012c164801b009e156442a8b3f16ae198481085f503aa2dbc0fb8bd906ae050442dc5991725215614883070612404c025863d0d8e42248a182c90036156423990130036005402590890cea19cc33088012042407c2fa81f706ae21545a18b5d26562dcc2cc8b9490ab404c429c01b0e0314fc80f4559a11219d43398b4516c2198481085f516ee07dc086835717ca16640a08b9689030154985435f8d4a194497142eb801e114a16ec2dd1de23cb41248cb285bb0b7412b824b18d90b76764826318fd090e1218ed104d6319a121c25f04c2322a114c46103820ed20e9c1d90b49055e8438c5724450176318868900ba402a05ec1c30ab205b2045c14502b50176647885b10a618c433d86a50d5245c44328855098212ec2ce859b20861b042c8805d0c5218b43308733091637b4017802d0036090c4678bfd068e04a40b9871b0272) (ReplayFast.packedGroup 6 0x25bc4ba83d9131105864b68973079e25da095c9ff14b104461e08228820b2a044a18109138d02569178d54812715cc0b0408f87e6485a021d02525b1004e0098043011e2c54049813502862c3c0868b288127023c0098043162a0754339867906ee0dd40348094811f010c344868f01260e6c4d68b8f011e050445d408f8d1e1a2404989ad0736023c0824093811e010c049813f028a2d2c0868b948127010c0498b8f022205045e54111811e024c082c10d16a5024e049808f00ce19cc33c814b06ea02560de830081270d5c0478043020a19cc33c863d02822d941bb8375012642245c58b4b0d8a1b1c16481a321662dec59a908322b20b5a047c3090ea1010e009830900860d5c0ea875100860d5c3478689135a0e6c0e486c50d8e2d4c04a81a3011e1d1446a409580860d5c00981108127013404a4043811e198422c809300d2004c34586730cf20c24183829100860c04061812b0902214c80b930b03aa2cb45978b1716422c8c1ba85bf027a2b0458786d50e8a075c5954481a132430c04a8b11161a015c2cc8b0e825704ac42980948257004c429901703aa2cb458b836b04c22c7a021c08f0cc211640498069002619d433986790d8e19dc18483070c7a17cc872848121d208f412080810032078c02183750f0614948098b2d165e2c445928b2b0bb6143455a4043828a04f45888b250e222c5c58d8b0f008601f4079812b0e421b9c1ff84051646153c593445983920c2422c85f90de71d440a545f98392053a22cc0930392004c08286c50d161b1c344868d0d1e0e6c1b584591622052459086f3262e2c5c2fc868d0d1e0a441548855163606240f38803162517e633086750ce61b1c183863d090217cc400933910b5116604986750ce61b1c183863d027211643308b61001a422424085f310024ce416f445982720a4408690890e8d0b7e80f801b202d0256345868f03de089a049c0130522024c58c809502722d3c5b4859921122cea04ac6730cf21a243478bab06ee26b2049c2910126116404a82df028a202c2cc813b0bf1202e33986790d121a3c1bb89ad16d517e633986790d121a3c0a28377135a2d4a16fc6730cf21a24347814506ee26b459e409588b2024c148809505bd11860d4850b025d0b7e339867911761d1c09c8376812b023c22c90570cc219cc2308067012619e418483070602030c3a885f906f64b440e08879012a04340698b30812b04345b18b5716be2d2416f80948bf319cc33a85f910da235222cc4610126004c3398679052207545888b25161a0ddc0d48599161e04f4594850b025e1ca43cf8661011e116459744618126004c36286730cf21b1c344868d0d1e0c1c148846107360dec4058b11161a166458786f3027a4cd4400480b8ce619d418486610bea1f9e80987a7803640823a3cb4316e616645ae4461802619cc33c86890d1e0c241488377135a075459e8b6b0b321d445a94111a1120752049c2b50026024c844824b1659024e8448b168027118406b80930d1e1a241cd874706d60d5c0098111020a023c98486f70e3e0924346868f16d204ac8418b4f16fe062442a446181261a3c344839b0e8e0dac230811104922e323a3c46102221e9c3a3811104c62dda3a3c11101261f9c09e874701ae0444347868901260e6c1ab803911f204aa3f3c013055204443f3826317751f9e009806d0d1e1a24049846102220e6c0a4868d020a21540c483570522079c3f38b9116ca200c5bd47e782221f9c1318bd29007193c84147e78356004c036868f0d12024c23081490d1a041442a818902e60e6c1ab811112021d04131909111f51186347868901260e6c00982a90102044408286730cf20c241838291026a050c0ec81dd0fce200c2309075219a0dea401c6790d8e4b6c1da836b248e01ac416824916d22eb42858bb08fcf19e43638b51168e200c5a492db0fce0ed2401c1e706ae420c39090a704ee2d543f3c36b04922d3a327c721214e09da049c0930222098c5e7409384be0442009c08f0c7a1b1c088820305920414346868f06120a44049864f10ce04a4009880b01a2200c97886f70fce42cc45f81770f4d22fe1318b888fcf034403c805f0cc2098c5cb8beb17a605dc17081ab22022e243f381c309722fa2433c1731006202e1318b448c9f04d432781dd0d1a1a3c09480132305193e33986790d121a3c1ba89ad03ee193a049c11101261d1e1318b608127023c31e86c70222080c16486c50d121a3c148825f0e8e0e6c1ab809303461d145cb8b450b322dda049c68f0d120e6c33080850cea19cc3638309060e18f40a19331012620042f9848110da04345f240938cc219d433986c70c7a06f404984810c4e45142f94747967a2f3c40181730e89044608882a50e8d0446405811100be1b1c184863d05922ce403c80d1006a023c03886f70cc216745d48ba509722d9c0db87e705c20b7c5ce8b99037a01a47bc485580a204a23a2c68b0d1a1a3c4a586130e89153e02a868b0d1a153a405c2a90e8f19d431e86610c510446183811101ae03445c590c3166d156602c81288a9f102499e41118cea18f4330811117160a9431441118222023c33086750ce60c1c31e85590bea17cc03483010cea21540d282910a061d1c86181ef20c611441ab803300ae01c437b86f90e3e1c0c2a7812f10162dba2a7cb450a9e)) (q (ReplayFast.packedGroup 6 0x4840184b67834e2d9a0d2c0ed03492e4e0d3928e83b700ec0ed483f8d1a20fa5c8c38525751c5638a8c30859f01f416740038362000a4a4c24f12912e3625791d2967719d459d47cb80ce1f2a154c2a91f511206073848084330f1410c4b8b81de3d322dbc5b725fd2e2606892f0970f14ec98a4b8385ce41d25c0c50725a52dfe03492ce9317060c4c54b7d8c6638725bdc63126192de603c8d0896eb13449884b738aea462a5b7c06725552db6196837696d718c49194a238af24a1a4a4c2f71291277627992588e5f088c11381f126250e1e1c38a2313b9157e2af872f11ed144e22391450a26040c7d84b6980ae41325b3c0d31b712d960d7930096c70a549824b5f83823de2414c67d10512cee33d8683219d090617882408c0316a4300852b16752c4e091913e8a7314e45894b598a8e239c8b34b578d4e4ba2351c6150d46113c2d4822f0bc90d86350836096772cec8184b55967630525a8c11d02a12d3e2a29276968f15145a34b4b8c86077a5a4c5a9225d2d1e26890091cd92cfe3468e70967744743e04b398c1608bc7a34afb9c72130a0bec10902f91f9e82b81488e132bec0aa896087070e0c94b42df81d2019c172901705be1f9c24080150d5603ac38488030a3d2cde1c992e7023e413a59ad1010b3a3a9a599ca8302122512598c62d0c4e0bbc32c4b2f8af613e2593c5ab1c652c86754833e85b70dd41bb82f105b52c6e31c85d0962713446ba84f900b211042038520956b0c848424aaf8c6a465a531c6330bad21e682c8879245e49ea52cc74904dd295618f880694a711242904a5184221fac828934b0b85293e1cb90f2949b02b42c1424783da0e6a121c243048d291e0d481ce8cbf197c36746718b521a7c3384a3f8636334247ec60111f927ee0b4816f038615924fcc3c724251f36015802f1fb234bc22142fd80b20bf23e5c0e5230502ce29887cb0f9a1e543a08453016a02cc0e749f1896a141c22989d1a68e14c2391c3cf07b229aa0edc475259642bc0ed471981ea1c620f4c1e90e4609da07fc0ff18c9272e19092751ced263607d816a931703ec0dd816a92ef014405249758c262b0216ec9f71411090e16e82550485091e16e824304a6091c63c42ff805e0a3c17782fe92e7083c47c833e92db00ac00b822492af478c2e1494d8c6e0a1c1e082c88c7718ec7fc494b8c624c3493790290c4924de32892c4925f194c0664927878a0c9c1a94901884e170247fc3210726047c1a848fb86420e4c6aa48f9a2ae1712436c53f10b608dc11c88f110da136c22e852091e30c841c98d550a7e2d6c81183ed117f1b3499b486d872621b443cc057009a0532436c03102264aca433c5d10d962d6a42dc32107264872429d02320bd20b6043806905e60332405c087214500260048d511a660a4c6a448038cfa1a141ba48018d1647123f0c63d0c86130a206c631108a1034313474789a246aa388c29b22520ce2387c68f254917ae1e38d008b1b03dc8a9458b8a56330228bc637050e18b2259c4870455086610c812706a5069617a90ac801300247ad82971dd1002614c82951db500060048bed0002069222ac32325c10576060823a800303bc000800902ba2fb2000cced000233f21b7c49709850b8617191a8800300340048bed0002095c8668ce885b707ec11e426185ca463a125c57709850696676815d84d233f2081c5ed0be21a1a004c71119d233f4006800101d2426486685168003000467480bf0012092c5f6400999fa000412b8ce88003040c00480008207032c11d8019017e404c0004009801208dc67e815d19da099c12e8cef19ce013495983930b561632004c0bf01963b5a000ccfd17da02fc065826304d609a46738cef19da20ec868836b19c20004672903906260a9493740078a0e4b4c2c587e10f3500065f680d719e2069406580c701862cc40048cff0206098c1358ce719de07bc41d90e5269e0dbc1b483570bb217ac67a868708e2000467d81c319c63d7484190e70e524094679879f0dfa15cc03884e1000e11542578f608207040c5f6400997da0024081c26919d900265f680d705b6338c0e18cfb0972098467881a50196031c061805f1662098c1358ce719de07bc41d800121ca0d5c1b7836919ea17b434381030ae633cc87590e700121bda000c0d7034a02fc06584710a1a12d400082e105a60b6467f8ced19d61984152830e85b709845f684b319ea12dc38782da89672fb4259870f83de1d1a259c0f704c22fb416d84b319ee1d1c20781a50196031c0068bed166220ec1ab90e719e6016c803925b245e17b491a901e85b703dc03d81a501961c3a130cbed05b60b8416a8ceb19e233b4130874784c6339a130d06307ca424a0aec0e705ca08f480982e519fa01a4130836b06d233f40278cf3028a33e42398cf1009a174c0ae80e706260c2c531866119fe2b0436a83d319f6291c88c919e84c30134673826119dd1d161e2904e8e2303a4125d09919ce092c67e46e78176404a2fcc067221d17ce03e82d9213d16fe03a901e8ae7429479e454f87860fe2292c0c10cb1145e673825d19d912066ec901288b3400c00d900487e70ad48994099879202640d14301947e29541e78a2c85af28ac55083cf14a508a61148a0d07b228f2114c3d707a627e20ebca3f07ae0f4c4fd41d58a2e144c343416182c2) (ReplayFast.packedGroup 6 0x5b4000801f00863992023c4b1213d010e1e28246803f0df46c483c507822f741e4816d135a3992008c53f117d00060d880110a7e1b3400081d31f96169471c85030522148c80d8089003e0a9c15c82b305620af41668307008e010c82b82bb15f5011e1cf8fc88087054c0dc81d107a2079c0218b651c5e340c61a80d1008d010e3908729214e1f9413b80431f990af629f852320363f2c0668029062645a433091fd20410ac60a981b925ca140c35789a906f604d4866800d1fd637847188fe70a9a12c44ee41b1802214fc366800103a63f2c2d28e390a060f04291901b01122e0c00fcf911f1606c470840118a7e1b3400081d31f96169471c81530782007c291901b056202248c183ed05e20042158cfcb23061b2c80d847f0c5907467b68e0b036306cc1d0401f8a7e1b3400085a517ba140c1e483c50522007c96482b1057a07440d8839f07a20e1c7b683a11c150f467828dfb0743153425884f316c90e1e28181e704ee1d4c848825b16ca30d4717813f0a9a36244d483871c290e7e7b48f011c56079c3278b6483a33f347e481b30a9a12c42c487df21222d9470f401f8a7e1b3400081d31f9638e4281801f1f9a06cc70f852320362d9404487291f921f94021c54d0962162200fc53f0d9a00040e985a51c722f7428183c5003e03540218d89135207441cf82d307a212c44d68fb4873f3854717854d070d074602180d505a614fc6c486cd0002074c7e58e3917ba140c1e28523203602247d78e2b07060e1c1e885871fc9022636581d08087035416981b105ee14fc366800103a63f2c2d28e3917ba140c3658135027e148c80d80430112011c7a481d1a12a103c14086290cae4082044ccd9049e3d42021c0d505a606c417b8b7f058207bc95a8f730086011c6ef8f6d02f2000a023c07b0a9a12c409b83d100be30d2021ce2b07420f4200fc2d30a0635dc00f813f1a06300c06c83d1096212e41278d6f1af620b469f401f9b1226a44d68d56800307a429f85030b26167404480011b12007c0d380431aae011c6a783fb01b607443a0909116ca340a023c3c507820a441538d4720f635841fa839f13620e3c80c40438a7e16740009089029d007e03d8bdd0a060f241e28d2125920ac415e933b1d823a8c7498eb903ce011c200814b10aa03c46f8806108062d92000c0890b3a14fc000801f1a420af415c8e9304b63a9a00fc53f0b260224000850307820a440d380d7003e340c5b287212122429c3a081d10086353c15382b31a8e34c40f3824904ee34fc6b082e507d9010e12d83f71a62358486b824f1a7d007e2ce800100da14fc2c9814900be07a45ee850307920f1404092c905620af415c88552676038c00f80f1019a010c28d875505e21c523aac05f00f6387c7e48f631dee3efc5b2840103ce00e4201404380f63d647738f8b1f0238440f3804316c9146e06b81a707ee074412d87411bf60cce8488b64812b2f541998944800302242ce853f0a0600043aa8095204a2d9428d47558a7e0224281874121222d9461a90891a05025629f859d0112000404a851b9be2069c0ba81cf01b6340c15c8e10812b1d5408380890b3a164c29f81af02920254844815307820a4469087c7039e036c6a782a71a8e09dc83d8d60812b06bc0838153012a34843e381cf01b6353c15382b31a8e079c6984095820e2362000cbdd0a06146c5b29091204a1d0404a80010272300c15882bd1926079c63b400180020ac415e8db703ce369a04ac0950a3606bc07b806100f6210409c8d9d0ffe036c0e748418792300c96482bd2676334c63b92d919891ffe03d815307921f1c96482bd2676376c6d392d91ba1025604a813900020ae46dd409598060ae465140898b3a164c0f4853f17ba140c1e483c507820a4404a808902ee069c5b3891f0e8200f401a909116ca146e6c18139186902262ce85930a7e140c28d8a4f07d23ad43ff80890b3a054c3e38df102922d94420806701d2426c390839f1d261c0c751911b16691ffe09c8df118c22d9439090250e061bf43ff451b8a0614fc6f88b650e42409438186fd0a3604e463087ff8ffe2e2424688831d72123c2358ec120523af2441d02f0ab1146e04481530f8e337204ac50307920f141e08d890296053c033804b01d204a4012802d01fa033404a851b16ca42443a0888316ce3ab2441c3c5135902563579081012907a61e483c507820a4429f8be1168e16748a4905703d1146e1f48e1f1c2a37c41c183f502ee24b4199c3d9124907a699d84d10d8e053c5f68bcd09a2140c035851b200e101c0f485b30d0d07a60a7811517620ccc5cc81fb03fa07a2199c027010a0ccc1b481e99106340c6b08d4703d234fa441cbe717de30d46f8803511052fbe5b290910e822d9c75a8ea303d23a725f6c14f089613445f6851b080e01ac5f7800d1d0d2fbe08a86c717322da497b4bed89a22f365e68b8707352f9e0d881af1c3d241671f8deb1cfa39844828e8897c313447364bdd8a7e163c0cb84d90a3e148c3558446975314dc5d4914897af0f3c1d24bd587a60f3c4954bd18d962f4216dc68305b52f4e16090e902b52f463cc8664976f163c5db4bcd8d4e14825dbc4d90a392ec61b383e8975b401c8da42d78b5a1b2c2e88ded11e508a611482d69753396c2c78cac974b27ec2b54b9d8d2e1a4450f4b99822a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17522f9c20f067a19c22f4c3970d521af2254c4a90e610a1631b85bb050a18a22e2c3c1050e44922ccc6650b1303bc8654587810a1ee228dc50916c9025606084c2803f007c04a8930866716a4107833289e71a348a5415d82ba404a23dc06700964c7a22cc20b2321112e02784448807136428f43df959614a457943d192c21b644ae43a7807a035414a80f502f23a921d2cb8d22064b321d0c2f90416255a05ec005089602f427d439f8a0e142470d4387841e0c143028ea8870714a481987a108f50dee30185a91e050dae2df85fc86770f2466643338c0a1712182c38b23a10bce293814a85bf134429d84f885b3304c8248bd685a749ac62942bb89a214ec27c9007170d0a9e268913f0a762e1c5cc840709f109864608a488113039484c40479c82348c0ba8d14807f0054983400187920f1401f81ed00021b7c083914919221b6c574810912c10006000803f01120f3c18f81ed17ba0f241e2826123f20dfc19d87670ef2011c1d242618dbe00fa044c3c103da0222000c03f000207b40dcc6db0dbe28c20dac6e112bd06c636d86df121505f62c98dc280030a9c15d82610976000429391470d5e00fc0be84d116ea45245f091bd036244e45c341b1836207420bec1b50002149c36685a5039209848a38bdd078a06e401f83c91f3e1b7c3848ae912c205f44f641b58002149c15d8261228e0b641e08593036a0b4a16cc8c511ca14bc48742d3a08619545e842d182aa3372130c2bb0d5e000429383c105a2148c29085930d0a09841bd83ed018a032417a8bd084c30aec000852705a2148c2c984c104c22dfc03482d3018a0bcc5e842d380d2410c868808105810b461e480010a4e1abc16883c50b3a149c8038be12042074c22c814885a3487c28f42bd858a0b0215dca4f20cd06e652781b8854f1b6c01f41d3805a006c09441b987820226610803f811206e415380010a4e00fc0e980890d6a00020e9c1ed17c22dd445588a703a63f4a044c3c1007e0a9c0dc82bd07922f74000852703da45240838be116ea1b2c148833b0ece1de404482d112862a5c45582ba85a30cec3b387790dae251454c8155074e09cc800862c857b0c5c18c831b11ae27ba15dcaad114e055485c89ff03a7235c0e9922e837306e415d803e83d340848da41b9807e07b483381b90002149c33d91bd09a207a215dc0010a4e2eb45f042a7878a07b45c241e98a3e46d42c985e917a1074e2038b8683a31b1c7fd85ab086648445b4403f8002149c363803f03a21a9c29192e500ea451c81041d1994207b40e8417da17640dc0be41d180220f041e283c917ba000401f81e90a4e1b342d281c91f9638e414882a703a2370c0e990191156271c08280cd20aa04bc39b837d0ed642ea0e9c52f146626dc0aa8109071e4a840be41d1854e074c2978a33136e280c0e88a6a8567195c20f41d383a62ab20f4c5270d9a169449d89bf03d22a5c2978a6083d3042451d85270d4e43cc527837d026a04fc1f48a0b153242ec28f83d90ede131460887c314c211d4276403f800200fc52781e924350ac62978a6a83d300fc5278bdd195200fc52781e9099232820f4c03f149e32840f4803f149e16041e483c519ba1b5c8338155020a12ec2a88a6914ea1f542108c16854f250c297893283d300fc52782a6807f2f741e085810002149c1e483c503d207b41e482a719ba2fcc01f8ca8854f0a4436b901884ef0ccc3a0403f899205542a887db0f0242d401f41e9942a251452289c915322a0c59984c902aa15443ea876b22a20df46c4838283a740644a189c7152e2a0450981d182aa05f439a90b48373447c45541b58d5e01a403580c90a420fb4342818683631b7c487412f90060bc44144089a0321b5c52240478db61c22021ca15007f1b5c509401f812a248a000c3c117ba0f24008816d0a7e0f1436381e90002007c01f8d891cca26b429f8043029e052c83d804b1aaa0cb4094403f803e0a9c1e08bdd079200440b680010a7e39741598291007e0d5c0448b83008d022629f8deb1c96079c2818e3f20f606a4737812f05b21c848538278807f0f045ee83c9002205b4000853f003e0ae468982b31c9600fc077829107d239bc0238e3f0356247c3e38139253601a41729168808f000429f83c117ba0f24008816d003e0a9c72e8e6f05b20ae45bc8d1301de140c2ce8135027e3f2c7428d8f1bd6148c80d81b9189622f4030808901a242440238e7c808716747e5852325ca406c4d4921d244203ac16f80150252053200fc00103d20f045ee83c9002205b429f8e61003e010c1be83c9078a06c462582592136392a0d8c06d04b6053c0a68e4b0b3a206426e8dc280870f045ee83c9002205b429f8001003e37ac1ab8e610a060a4473281d10086074c62580d9036206d409787270f121bc418283de836306c473241d3827e04e471f8d8f01b603cc6d641d185a60b44737836b1cad010e1e08bdd079200440b6853f0002007c6f583570a061b341488043189604fc09c85a51c7e49246c785991cde344c96486171209010e1e08bdd079200440b6853f0002007c73080d9008606c6737836b049e395a021c3c117ba0f24008816d0a7e000400f8deb00c21abc1ab8503079a06d4924812f03c216748488fcb1d0a148c972901b06f602245bf8e7d1cba12c42f9401f8a7e0f045ee83c90022) (ReplayFast.packedGroup 6 0x15ec26a889d135210dc28049758c3a25d255fc01321ed11065ba8440957b4c3c27d4abb96ea14dc220c44117c12ad60ee8b5090270f1419092b10726204c1a64ab187824ada526c4db0b69292651491e6947714dc5f0494b8d56252a514c6d70dbe29aa511c12322ed23060fb920890bb15dc42e47238cae0332130c261140609843918a3284c309841e788c1142d089e16381f500a6089a50ec31911f927fe3048aba93bb0f0c4ee47d38fa6154a404c123101127a618982c093bb04742be81dd0a8a068c899806693a715f4092851500ce1ea402d91888ddb0f24376436b8d021a141b545878afa288c5a7811d0a8a077403385a500aa128c00281988047008c2c34073804601ca270c02309c1137e01184de871b008c1c644fd804613f2153c023054d272e0118b689353008c5cc41d18046074243cc02310f1069601181a49343008c5af499180462cda4aec023149921b6011886c924f008c493480b8046202a3e6c0230f9903fe01180fe883b008c20e45b5804616d24abc023139524be011892e9277008c84a4573804615ca499c02321fd24c60119356925b008c91449238046347a490c023189d243e0118fd08c9b008c326490b80464b72484c02324b524160118ab4864f008c19348b9804622e2481c023245d0cbe011832e91cb008c69748d98046460a462c023220122fe0118f7881d7008c075479980461e6245ec023208522b601190fc8f07008c3c148138046204a453c0231ffd033601180cc8063008c018489d80463fd2185c68f061522462bc83c31bf1221682987e890bb190c3874805898e1a7c2d4880490631a3c1e38df88f4336c48fa47858b664a723abcdcd14051bb632180a105911b9e23f8c3a8be300ac88545718dc2297225fc3bf1bf10ec601187850ae2121c31883b10c5612fc87e45eb850e399c28b44b389660ec43c244b38c6a121c259862b0b6645522e9cab123de2afa2ccc687015b008c056451d884e297228cc42f165d05b61d8816c8a2b04942f5868509f5125631b8628890310942d48b5485470234151447b8c0a46fa20fc605238d0fde34287a886b715b46fc4341849237f20d8cd1b0a8619f43d4419d8a96122a0ccc19d119e0662034c3c90585008e011806881931e8471040c78792028432182ca80d33a0c0d8806880d718f4387406980d21b5c456406986820324063806b00d2229c8e5888521e622441fb86a50d520fbc44e885d089e0d6c70d83591c050fde1a086bb114d0ece12d8c88874f1e8470f434186fa472a185c3bf0c750a7634383b325f908b6211808d22fd07ee0fd8afd0c2a2b0a0fdc60b0c0a2afa0aec63f086a15ec11640678afa1402019c0e50282072c280401181d21d4480f80e90be217bc0ae8011004e005406281fa8023004480f815d028216740748067006608e485689a8806700cc0fb926e83f7019c0a084950062033426e8b0080e7020c5ff400382ee000a019c0330472019c03981fb01ca06f480980150199092e2b6857509c507ee0ae81e5809640120aec0110e02052a039d01f00e617c42f68011006608dc6aa867902ba14fc0a5415d80961b9c23d40738022050435f9066806717bc2409089213607dc0fd85d30022407c03983b700120b042f688d5222a057411d80330096032c17881e50206092c7bb8d5b1b8a3e7414e81410a2a38647588fb9036e0fdc3ab429d9b8a3e946c68fb709ce26444bd424b80120b047e989ad08aa0d5414e81611eca39cc6e58f7d074e358a0f2c4d9106101ce2a086be8023426c09c813f028a401403981e50d0a004480f85190616092c2d2430b8bde451c1cd834106a500460f28685200a00648478073002e0054844813f027217bc0338239072e00448338341076a407c26c8519019a071c1fc816e8023401403985ef06161b2c20f914500222dfa1a0c6cb0b32000480f430b872e08e40f29005003201cc84485f121360d04364830b0596444c80f84d90976252a185c5ef0d920c2c5634341a11e42240a2813f02720d021dbc3b70c261bb430e8abc876f392430786ec868319dc36783410c6e18321a0c1a30d0a0edc15b85a483cb05140f283410a3a07dc1b48102868317c435c810306d20d041cd451d83ca04e40a290050032422409f85ed0be217bc28e86c902061ae40d183690476032c1cd901f053a396c418451d8bda17bc31441e58bda17bc361862921121b1c09f81390d8a068c33c86c3200a00648478017028a17bc45e860d076e107c0f2851d228922f636386c321360b2c009911283f7101c801804f2136019c20388ab0be217bc985901f09a214ec45e811503f6125401848bd915635d48ee86c923be1102455c443087e18fc8ef484180f201fc688482d8aba495a3ffc7ff0db2242448147ff9212243a061c0c3188e0fb23f2c9a305f22aaa3efc3c107691f565468aad0b0a2a5a3e3c2f90606268234ac69517391ee61ec8a40871b41e41c647a18f4214342848fc28f433f142858fcc8f131e241c2838915191e2650e839114111d56356873689fb2e6427e473786420e4c1ba4735951e1b64545442b89ce011421544e18d0e137e27084df00611c9e3938a2907222832393c389070a2a7a38ac41524e91c2649086f18716250a35aceb313d119c64e98a748c9f1b6c57842b38b5a0acc598461789e240722fec8190ab2)) (q (ReplayFast.packedGroup 6 0x339e11f883d263521fe213887e99cb2a7c540898714262a945468a43063e1a842d48de31165338e2278b3899c34a7c34085d09987113c5464c0998121752643c67b0cfa330c6434cd9a3de32822e9cacd0ba53356314862b0b72122a669cc2700a22532604d0a51811334636b86df2401333649786288833137c20c494f884210944a74cc58052110c94c42ff815a0bfc01848ada4a222b41b94c87990e4a2c2b34cc385ea0bb43144cc1884e41a265ec6b30c22292262eca3b19412cc672f8b3093fb0f4c1eb89fc9203109c62e890099731b2436584fb0d0a0d4a609c3b507de0ed40e083ba96d744cc80683f8946b28d460949f7805e27da51aca35196a11c47de4a3588ee11a465b448184c208a40eb8b6b116e120416e49f393e60f641eb8a3493e727cc1e98a0485ff0bfc11549f78b7214da43fc4c720d10b7643f82dd07b227dc51c4caf954a1b6c5844cad8dae479220cc48908312b860de814e95a34d441614acd959a2b445704c9596d23892649ccdd0db6261c0468a74991f1b8455043f78a8a0fda45bc8b713eb48541e983d713e90fde09183f695a310842128ad0959b108c2128acc95931b8436d8ac898cb1b6450843f787ee0d3a5b5c1d70c0608a229bc63116d6189a206c90916d61032242c28f18f908ae242822a80eb01d429044418a6e28ec2038440819f12140674c5781de3b3426143eba3e60faa46ec05b18c91ff68d987fd11ba315a646c5b3149b310c5268030991703cc8359258989f00b422148c189f21b242ea47858ca22dec460926e8bbf19443c242499df23ce41248cbe8bbb313c7db45db8bb617742ef8fac8bb73c942ed8f2e98fb19643144c7b8c5218ac04380ac87670ecc8e08c77049e3b9a1d9cf1d07663b3a633c05908850d76903824d86ba09341298ca286bb32241328f1c86b3319c1ac8f9b1c290d661ae83591c3d319e7038f34894b3dc47b7846b19310b1e25282c698cb4694221437986f2093c79f846b1e89318e24f843c98af1ff48f44c4fa3b632ca626c6d915b531166228fa098971fd43dd4c499f5a3cbc2ef8fba988b32bc2358fa6988310948628c14870710841c14067823a019a61fcef5083a24b2597c085010202ec0628313058d2b0e33584ec8593021404082c892a714ec2688b2e92a314bc3d0451d884614724a3c5010d9a0d4a3d8c95112a6113c4a346178f6235c456191aa8a5714ac6c241518aea151428086170066054261ec6d7180914ae2958a8e924f084c49346178a8a05322d7c5af114e185a61dc5610386165261bcc3701370f0c2c3406783ba15e41e481a301363a6c5a785452312019a61bc57903ba04742a2806708763d3c5fe4c35841e3752334c3390cd21ada193c327069920fe2d5883e932b0be44ca4c3385f625f2618c22f138530be2b6806a985b083c105896497c31b5c53b4ba988d632ca5b1c68f24a52ad6232841109f107a62d581e893ff151455a41fb93fe07ea472c56d175121060688b628f9b009c3e646178b5e239228ac1a10a2905b60e0816c8bd70f042f5440b8816185a2d7c5af17c1133e03d884081f303e42674513881e144a436c6ab10d914e6353853892af1a3c4ab4931810224c23eec1b30fb91f3600c87cc800f12d4003408b81163b72613c63726a5307e3199230921f3e144874c1b8dae2bf21b5c67d06d5305e31e8b3e98273f1c65f846b1f812e36852805908892b767fd906695671a1c85284f12545030e06280c28a5b14b455b852b156514b6296852f15b90c560919148856b0ad418a415d8c7e0572180c63f17190a963cc82a50221075e0eb8300949728641e7ca77079e292a608c1c50a4530161c883891429300e36f8bff8dae28525fdcfe909252e765ce82c289df04242774bf98246115228ac57d024a49c428a84fb09ae229a5fac15303012cc65988dc889ff4a544ba44f38c8613ca071c0e32676029427f813d165d2fce7d38471195d187630e8a2897e30f0431e811105860b1c33c81cd1a392fbe36d8a9c97db0f244004be781ba068a5f0c43126b12f56029805703452eb626e8bac8c330c8409192ae82fb18640be861d20e1054682b8150974b032c05f830e96ff0e4c4334afd8dbe38ec61c4975913a19564d4929e82fb25d45d28b7f098218e494a800d0d5a23ac7fd85ab00b61954066817d1d6e08dc57e417d89a214dc0be4ba592ea105c5ea84bb16fe25d431c8d81001a1ab44758ffb0b564c644418655174a101c8d1909b09820334777836903b2051a5eac97516fe1a2c00688eb1ff6016c5ea802d0816255c82c4bd58b5612ec5d24bd1a1d248ac3144bcd847a48ac74c4bb187ca0dca32ac6ad0caa08e42fa4bad8d5e4a425d2c639239242a42e84b9d9a3a0b1a5ccc00d0bae174421d892283e71a0c0f94b8d886a38b48d541f383e61742044c14d0112052a0aec00d252a10d40ae85cf0b6226a23a3c53b0e8d07a62d781e896ff1b5c30e924096f315d4346811d03ba15142c3806707863aac89981a296d31b7c5d94b5f8dae2a9a5aac10702952d462b686ce968f00bc00d82248c13184c3048afe966f00bc14749ff8c2618744ff41ff83fe18aa59ac14b03ca053a598c4d30ade2e9407d856a92eb1b5c4ba4b018d1a134c3434afd8d1a22744964afb8d6649fa563c6cb0cc910be2bd8ac309f613e421789a89587) (ReplayFast.packedGroup 6 0xfb4401411983f6031e2d98784814312ec31a80e10afe16f408c83c901421eb406384bd0c26426446a900d1d36067c5ea80fb015a0b4c8bd81f103ee055a08cc1190a4e18d407081430d1a04747c7809b16d5050e08c90770a5e29fa08cc0e10232050c45d8ffc8287038408c83c90c6a050c3098bcf0465046637680e103ba1acc25e86131f6e0e6c1e3811b02322ff2376c0e103ba0c3431a848d02e61acc2de86130b361e941cd82231d623ddc7dc8ef101b606b40e7873f0e06096c46f8cb32112356a063c6ed018e0a046294143828604f474d41f1a2f6031c0f8870c8233046404e42b1805e31d2070c2b12069027e1e08287033625341158081013e0cbc070890e8caf0a1c60942b189760ac21d8c4870a2e17ac34083b0856316f41584345850e4b1432b8c12824f109409342b194c632f435990670c6224dc08b82b1167e0d141a581508563300c34b86d7180a1b7c3598ca105621e8249bca630dbe184c7eb86d7022e080c4e682230d66300c8338951063224dc47e8aa69163066c458801306b522c65258c270d06006c511411790662da4458811707222f8208bc6d71162045c585880916012c2e36f86d711620df408b817d0d662c045ad88f119422a3c1e284270b164aa44c44b018d663e7a478c8fb11e20bc442d4ab388822e1a458c8b114c71b7c5f04a4b929a1f8c070819a948b02348bc48b19162045c36f86d707260c9447f83c50156306c4c4820b1a4d22c608b8a4502fa1acc36b8a4b0d1a325c36f9067187215d4755898915fa22c47d191cd22b6041c3f882730f6e4a7c69d868108fe160a525c11702fa1b5c3598c970dbe32845998427041e385a522c6df148924b62d9892c948b045c0be86d71392083c4a8c6d7148a22c451f4117987a1b7c5f086df17fe184c08b820f12621db43f785c91163108c51441178d661b5c4a28bff0d2e27248338a6b0c62184c2118117078a2cfc4a88a82822f22c441986b31c76045c4c4845517f2082c98e843d1a5528d607484c2860f16a418349d38c0a2d22493c019124d24c61c08c348fcf0dfc61a45b9805a2eb2159c633056508ae2dc822a8a33135428c41d183a223aa07cc06101f11da605f8bf08a2b1a3408144b38a2a274a1d8c3b1096519c63f38670806704cc01940e181c224c218dc31b0ed20d82511c48b0a2d0ebe1d788b8943b455c8e649dd98da11ac77649a5884e17224a7c20f1439251e120815a918327742c3482d871e270a3f3c39124f91ec61c8838f1095177e29d85de89fb134429d84fc857715d415d464d8b5a18cc399862c8c571b7c1c789c48c4f20b4313462185163332304c3e10f8e31ca16dc68105b5177e2688b87204207a421988c08b77415c0a345378a7e07a2296c10922764baa295c41b08b5138e16e8261089e075a26bc6cd05950d4e0ec81e1125d0d1e0e580e502950a0e1418ad0864b0e4c5ad431585ce0c4a150c41720cd049e29780b6822f045c41986df0dae2da466e8c031836419c53b89890c3a18c410583151506109c8b787e90fe21fcc3fa87b70ec634ec150847f04e618ac5bd864516922a9a08bc353064a045c0938346890318c42ef43478a6e324c36d848119b22a7a08bc35302560fa419281170d06419c31c8ffb0baa45d48a78c930db632b46578cc31ab90c961a981170d0a258456d89a5011a0c945828347254e2ba4213848187d204ac69491751de50c961a98117064a1a0c4b08adb134a023451883e902562ab43708b0b0c723fec2ea823f161245d41178d3686a730f408b86831066049c1a986d709021e141db44818d2a292429686b710222da48c08ca086a71b5c34a8609180a2da465086df0a561202093c1170d0a4a9a08bc127002e02ac08b83e90256135c1a94117822e16cc2714117822e049c26b81130b760d4226bc127022e40bc5314117824e045c8be84d70d9a489a1a9c3530a6e324c694435392c22b6c4d28347011a34a2093c353024e047c20e84e38f0a419a1a9c12709c60d4a29bc3470db633ac4c34347868e2c12271d0670ca216cc56388651a7112063d08a76868f082c4d241278d1e14dc3588481024e18845c6906709c633941a3838523f50d1e09583e90d1e0d6c1a385d31f29138e61e83e9263a138c3268c1b1aa51936347834706b5188635885370d1e16b45598a62824f049c0568b008a6f12041a88a2310660fa4310812b087a14da310c48106a2288c41985bb87d210f427185378d621a3c8678a4903f628d47e38fc1028a119c7e744e3845222dc27186d7084e292a271c22903ae0b7430088b689031204358868f0a6e419c08f80ad09c514de091848186a20d4c29b8c090b760fa40b786b10d1e18842dc8465149207ec21e8481146a39cc7e38fc1214204fc68c894f0f611886365868724ba18b22ddc53720ce0d4c365929f0a8a251c3408c850fce0784666453786a61ac434790670c9a16ec271c68709c617c46ac85368b7716ec3109267158d19361a98545128e32143f381e10c9a24bc1718ac6990b07643f3464d8c9a1f9a604c3530d961ac43478ce10c6616b460447ad8176031418987ac93d3021404080bb018a27a23e3c3e121923212176c7c715521f1c1764ceb84162a7a674c421089e359215ac05305690c1e350822f0c0a39fc45942ed85f6261a163c63d01820c1c17682c71739))) (q (q (ReplayFast.packedGroup 6 0x3caa045c1d9011637349aa889b072223d20ecc22d040207641be824b0b562414433422d8402076493c88f084030804356824b0b560764190868f05763fec475805b042e13841be8eef0ae6102c5b6837524c2426c116424b811607648c6824a85770df410086ad0d76419a150c2f9133108060ec878b06fa076415082ff083210546cb841d057605f410086d70dbe118c1c142019b2e453c36b86df04010aee0ec837d05420aec20a841d08320b5c17f84631b2e0d4c65042d78542076420c82170b9a0df417f82bb05ae087c20a841d0226248c8338bcd0aae10345d88845098224ba20ec2d70246076220cc2d706fa0764150841516b61b2c404811f252510560ec82a105ae044c2d7434781120d4216bc2a103b20c841be8351042e087c1a79261068e12ec16b420184022a9a1c1ca83154e2a3c4a28a6b1c7633a453b42d783c20b5a1a9c77707060d4c5654383995a0d4e3918ccb19ba32bc227808d084235921a3c2bb20cd0bfe1e2821b16b50aee8c681d88497092c71242a18116373464a424b87222eca0eccdcd03b2022c150828e83b3022c6e6828f049616ac0ec864106a63fec4758215043a12ec0f0855716f5092e0ec808b1b9a0a3c320837d049614fc29b82bb0b7217f41a384148497373420e82ff0c160d4c6e682ff0872092c218841d089e12ec1c1867086a7373420c86d91f3d092e0458dcd051e0764320824b244a13fa147c28f06a510e691e89da886348ec4ea441d8dda279455244198c561ad220ac0890ba90ed6874924b07690b6e27c8433135108d67ec82348497190410e843b0bad08d632085b1042a17520a1c681181a2272097c12f0285084e3578b6c83b32bec0ec42018dbe28a457e8a8f089e35b20f0c5750a8a25d444e843309f107660ec84151b9a0a820ecc41506fa37340f081d90a7e21e456e41e1882a1a2c1be81d90d5e14fc43c824b05b6084c31c823483b337344ed870904020df40ec906705fe12ec33881e113aa10848168fe908b507862a28b3483b310546e6906703c2076406686390d1640341e586390b5a188220ac08b1b9a0d4a1fac575054d0e3e6268ad686a727841c58a9e85ff4a044e7838b14d10a5e2d68c7c851f0e441c789c0851308dc26f424b8bbe14ec43c42358b7217542fe834684031e144b441ff852e3d5207fcb3b229e173a04cc4310872240a045c08b01fe373489b408b813216f42c58099011607fc4098613042507fe04580991b9a07fc2de896d168e1ab4190868f0b661a1c1259067097e12020ffc09906fa022c190868f16b6408c6b988ff0d96044c9428c3f083a00c420a8dd30c1a18b2045c08b040602646e680ff0402048c0ff420181320df40458dcd01fe080c2bf867d253e07fe3008ca0811702641be8d7302262d6c1e286cd0d9623fc8118dcd01fe16f42ae82350402022c643837281171b34147802f05120bfc25d81ff06a622b404541ff8d96122c0ff42ff861a3b72147c2ff24ce0a3c1778ac7012908061be85bd01fe373404c855d046a23fc6b98113015a2d6c1e286cd0d96408c1908c7b0c5a0804977890900620bfc20c88ad07ea030432984c287eb12141a9808b8b4a34e40454235813223fc1be8d73022602b45ad83c50d9620243c58dcd01fe16f4874837117a231ec01782350cb20d4c0fd8c6709764c742e987ad1ece35a475d8fc1052e0fd44c3455d9ae6044c5ad83c511fe20243c583210d1e16641bb80ad0d9643a45e88c7b0c5a00bc2f882350cb2121c2ae8563088a0d4c312931d0ba61eb469c8fdb1cea35a475d8009035a225a116c239251102666e68c911b9a3e7c416822d1b9a3e7c07f821316f22754378857903ba37341be8cad084a083c2e48c410cde48fc083853f01321bca378c0ff1b9a08b41098b7913aa07747cf820f0f0a37341be8cad084a31048b7923f0cde14fc5aa422d9b9a3e7c4168dcd01fe3e7c36d8cad041e1ec46e680ff1f3e1b6c1078cad045a084c31e86f10b7a1a342ba854503be290c25d867115662cc4211923f233217242c28155099a2212116cdcd1f3e08b4416c615195908b610980ff1b9a1e14107822d0de11ec66508105084a19bc2e4422d9b9a3e7c65684bb045a19c23d6c5d30f4b10f477e462583f61ab4937862516f51e161c589868c4b45143124325864a1aa46d7857f864215fc39b47458666316c60a47158fd643ea300ccaf0e461c543008cac8e47213c546471595962bcc58486018c0631022dac3290fc512b68a287590959089656d842715d1084e6e69066833f24bc33240ff8426005401380ff0b7a08943d8878b064a202408b86cb0d9a067a109c5bd04262bec2c5c8fb10b60bc4478886d21a1084e35991d9042514063488cce89032dec8a2848087ef1c8c7b5421382fa1acc1098afb0f16045c10186d70dbe328453b8a8f084e43142c5421381fe16f42a285750426202409191b70a01084e07f85bd06fa0fdc109857503ba04745f389fe87ef03fc2de809b0427088c08b40ffa24203fc0f8c4bb206903fe57d837d0e8a0f145ad821301fe204c1fb86b3206a184c36b86df145232845478aa703e218021fbcafb078a0df41fb40ff8226015c190868f24f203fc2da46f38de6053a1a3c34702991bb61c8882c8c271c545bd457fa0c20dda169c0bf1d3d07c6212842314d9067e00a8cc48287) (ReplayFast.packedGroup 6 0x3c472740419bfe024479384af0bfa00d44bb8d35001e3c8c247804107fe018c79484670a16437c1d287970f36152c3c890250f9e10a45b285351c9e038407d898d176205ba048c5fd006a25dc69a844900c63ca46ff850b012207642ce8e9701e24c8c72740f184ee2d9a048c5fd006a25dc69a80631e52003c79184670a16437c3cd879f0f9e1bfc29a8b89022e426c63f400f812215b40788f250306003c8008f268307060c078c0910aee13dc20392a2801f00d42fe8091095234d42b680631e5212bc20280f118fe37fc099850b1d2e114c0d480d3001e1e6c8f08177204a1d0c727846111d226341ea81c11e4103c601a85fd012212a469a80631e52194c28385971e5502460318f29006a0244792933b1a6a03c479386710312024479280f11e4e12bc01a933b1a6a018c79481331bfe3a5c28580d3001e12040bb81970a46164c31041898122060e79280631e5211bc0c140f181223c940318f2920ae31fc237905718fe102424b8035267634d40488f2517121bf43e780f109ca4a8a096c8a7025103c60318f2925e637fa048c09100c600d43ac90f30ab213c407884bb23561c22078c091006a156427890070eb21aac02c85fd2272130c77d86ed03a1024601a8091267634d2048c4071bfe03ec72781af01e2018c79486e5025a424481287410dfa2d9c74b813318fe18045c44063806a2eac031809103123c8c02c84f5080e156489892a301fa15dc31f84ad204216ac6214189827631fc0488d3501a2166c79581891e4e12c4200848f03161cb43d5418b89063c9a0c4c06301ef14fc8a240918bfa00d409d8c7f17563abc4bb864301223b2411982b904b63c52048c5fd006a25dc2bb8eaf17564272031cf25027631fc2cd8f2b0a7e1bcc6ff403580c63c8c01a8d35031e3a5c0c48e4f034e05cc0488c7f01ae12dc0e74091806a34d40c48e4f032a01440b985fd175604ec7948dff0122029c0e684c2812303dc5d58499094e3c9c8058f2b0a9a142425887dc80c700d469a818f1d2e062472781a7032a01440b985fd094602440318183a0ae31fa031cf251756035c0e787410e861bec0c18ec92612096c2378f151e52018c1194183a266128c5d583f3055a0afc78a8f0d03b20b3a01ac1eb1c9e062c0ee8e970b1a31fc0c18f2300b22eac01a8f2909ea08cc250843d0b9a090a01ac08301a205cc2fe803501223c942378b890df21bf43818743039e4b2c0d58f2b1e4226843c18f0d10823c52048d139082e130a01ac03501a22eac24684a10122402c3838f2b0e864b2a0f5c1dd1d2e163463f803501a2060c791817316ce1d0439f86fb21221c0c5c48091091a07ac3008f2883d713d42cd92a31e56101c6ff8f2501ee07aa007c1a9148e142c007873c8b1b060c3788f228307060c06880d30c5631fa0c1c1831e5237fc09d817318fe168c74b8a47096f1cb43a041839bfe060c281850b1e4a01040b984b701221c1c3a18a4703ba3a5a25bc48f0db9060e020817303061e6c38384b701223c94246848f1e4e40a42a586231c9e06bc2c64623a05217f45d5818b06b6130a0c1c173204a1d0c5b28a471c9e060c74b44b787fe119c0208b8108a64b3479580b5096e3c9c2ce8f2f1d2e247c1488b8b1e2a0a543118f0c8e3f2a243028a86801f1e5438f8453001e04b23c2c13318fd1cb637d8725a1d63cb21a1c34310311c261db8f2c8de73cb4286847109011bc602c85fd2025156637680592262101c21f85af0ab11bb60068f2c8dcb140c80f46dda28a3c9a35ac50d1bfd1a1e9a385328ca711bc329467198fe37fc237850b0ca744245c4462b82663a5a177c2ef1e1918864c68e4e8c2705ec37292ac8c1b11c4796460188f23cb2175cf2b05d637fa2fec0e918fe03bc4a48f148be32d8436743dd87ba22ca2efc223061a3ba2287c5290a1d033e46580ce8bab49ac5ce43a78f862b0a1a9c32306a50b5e16b83b2819303241d345b18ac2122a034c63d00d1166603e87248b17162c4d5820f12d1162e4d5899a868b2b241a243b1838a22fa1a2ca670db229aa067c5ad181e1a2c1e083b1050e2074067890f065e45546a28111068a3fdc496457f845e15761bf8e2905f24c9229bc21b106513fe47f901289c3181c17d822f264a38a226fc3d906c112fe352831089032adc36d8a5e862b47dc18a42a185421202242ca2f0dc22852240ca9d05f6260210ec21d042a00c2226c08b135910c612a826b190110766538f2104ae3e7220cc6390b5a2df420c87330ada13042ab8865089a24ec0dd92f8883316b4043841910ca22f220ccb7d0b221cca20ad22d082a09a412b8f16882b326c1288c8087c330b44e0820913010ce619c8c9087a340843fe439f8db6284a1a0c2110e59026e08e809b24090afe02988cf1bde0afc80542eb8e3e1e5428684b505d607aa16bc2d706820e7c12287c70a1630921cfcc730a16308a1a0c3e104b6093c8e1431381960c4a16bc2d70a1637dc1a08c2881930e7c0644313817e0c4a131c2631df23df412d8cbe84c70f4464d82631dbd103648d83031229102e2df87fc85770aec6198a8a87a309741348c6e872307dc60982f1118d0e0e18680ef0fc10dd6117891886a7304c17388c685ff005c62742d78f8e3b8a15dc3031329092e4708c44819b03340de8802845b277477542018dba0f420eccf25096a)) (q (ReplayFast.packedGroup 6 0xde00780370392052a031d34121b100de2cd8f2a806b422463f402381aa34d2003c023000e00dc9908f2a800f00d474b802300c6001a01bc0351d2e06b401b8d35001e36ac06991450a06184c6ff404180c237fa01bc499006a3a5c01180f7000d00d62d18023801e008c69a8037009200d40208f23093a03c2020c04102e600d420780731c9e019479581b3001e36ac07a80231a6a3ca47c687170e5605642a58499091501060118d35006e01242fe880e806b008c69a8037009217f440780651e563ca47928037001e36ac0398e4f01ea05cc01a80da806f019479580731c9e008c69a8f2908fe31fc01b80d91e2a12640ba82b51e4a11bc0388173008101c6283800f1b564cec08b8f2309ce1a1c5c04065804634d424c800f1b5601cc72780f5004634d479485fd01663c8c03280a9014e03740b9801b18fe3e3438c848b0e2e02bc2a58d4c80cb003c6d580b31e4601140398e4f01ea01ec0118d351e5217f4148806500360124029848b18fe3b242a5805f08ea2e4c74b880b059a0a0478681e704f21d4c37d86e900e20ffc0ba8f2480cb008c69a85fd014a019474b819307922eac90740b3804634d42fe8bab21aa126c39880938792483a039c0231a6a11fc2fe8bab093202d4795807302e60b144118c7f006e036406b8f151d2e18dc15c900c80e703442b18bab0bfa008c69a80b51e5612647948073012606ec162933b1d2e31fc0ed8f2280e703442ad800f1b9217f40118d3509323ca46d5893b00e60294411933b1a3a005c791811702d2139c4aa83c10c6e4572039c0d1175617f40118d35016a3cac24c8f29010e11fc0c281631d2e06b4059807318fe035c01b4073859a012406e803105220a040f182851e1a09e490180728167003c6d583fd0812103c7918f2509ce119c28380b281a32eac2fe80231a6a02d479584991e52003c6d58fb32052122c7918f2507fa139c23389f0816b12642b085b12592006c0c680a70c6e402a011c0231d2e01960688f288047008c01ec00f0299008e794800f1b5617f45d58023081e00f479184e7203e400c0bd81830a0637fc0328e4f11ee45645b240658b66021c0dd890b00ca0fdc145817080cb111c8a280870056005c0808c8c807b17f40e54023801e036c7928f291bfe119c7968f2507fe003c6d584e700ca00f403c85fd01e6142c0c48f2b037e062c8ce8457016a176c92c8c8b0996008c3908729063a3c343c887d103ce10ac47e85328317139c4e84189a5aa409c5c04183801e36ac794817b092e3c8c273840f08be4514201854b001e36ac2b08dff1c9e06bc2af417b881e45145db902882eb05d474b8bab093240a48a293450c622d448588001104505d606b80d318fe04de8448d34806f3c9c794800f1b5631fc01b84971f1e12ec791847509ce15c4533403798fe003c2fe80372002372409b836e806f3ca40078dab006e3c8c23a84e700e21bdc37e87950f9e2e042988f250a06451209bc6310aae10f42e5824281f7127c2ba843c81e3102440a902881ab37fc04881a9001e36ac0e480d51e46123c48b40d58a0637fc007875902963c942cd92bc812306a40078dab01a6184a031c00f1b5603c4382909100c602448a240638b36018a048c503255a37fa031cf25001e36ac79581ad0121001e79285fd1756018c06a8c7f0b36130c79580071a6a012405381cd058903560318f25001e36ac03680d701aa1bdc37e874301f605cc0bd8d3525924cec2b0917305d503ee2cd81cf035a3caa06ac0d7001e36ac01b8f250c1a01c2031cf250392003c6d58e4f01ea05d40d3806318fe00dc06b80fb0e821cfc37d907f00e2056406a917281f70724792806318fe035c0078dab1c9e069c0ba81ce80c7393c00785fd0b363cac2cf80631a6a01240cc80a481b7036c79140f1801e36ac2468499095634d2039c2e905ea3c540398f2081b71024027882081ab152c80040d18392003c179407381b64432003c5fd01e23a5c2d181bb00e60b3400381b71bfd001e7948079010e003c2fe80fb01a2035463f8f15126623140758f2f1e421b540038f230812400424b8dc9258e112a07dc507096a019484f81370f3a152c5c090011e4503c60078dab035a034c0bd81cf0e824244048cdff0a1a4962031c00f1b5600f403c84b500ca03d40d9817900823ca42d18e9701a62d9c48f90730e7e0a44166907f02b244d42a5839d04ea122c59b8f0c8083003c6d580f5096a141c3ee854b20023c8c01acb8120da3e32007cdff006a003c01680411e4a407c8798a48801f003c79180631e5211cc7964035801e3c8c0318f290bfa00d423a875118fd00d607880350b3a3caa01ac0fb1c9e018c79485090a361ca481287d10dfa14c42728785006a17f45c48d351d5e02444bb40fb80c2018c79480fb1e5614240db80f1006a064400780631316384c0998c7f073a152c2fe8bab00e60b340c18129077e449c8068d3500f22e2406886f7218e04dc79384b90c3e3cba0c1c2cd00a2015c69a8ec900f22e2406886f7026e1d3c25c8f1b05de3cba078c0630bfa03c207dc0630bfa1674078c751029d01060208dfe8123217442a404180c63ca40078f2308ce142c2408063008217f401a80911a6a3abc32184491756148c000900a8123018c794800f1e46119c22480351bfe142c24085230b1e164c2ce898d1d2e) (ReplayFast.packedGroup 6 0x1df43e481c71126221c446850f228e227a0e3c38b116a1df43b59236836f43cc1be81b7038320e40dfc6db108d06de03d807d183a06dc435418d878621bc43b807b00f2227c231844f1ad6063473c41b78db62202075c491242503166af88b481330efc04c8caf072a0c9204cc6df16be3734657407786460e4203ac17d01161adc334866722c100760428087018a007202ad0670002305a027c227058500c600084f3100214e200bd0e10595002e00b809900ee000430c8031170e117435784d10d1a07d43d7800b0ae613f2018cb870d1a468481040178062005c29d904b00ee1abc00084d10d1a363427c81210d920b24568807503fa26a2018c017170e14ec04c8077000213448af8f97007e101c15389a900624084364851500aa013c0c382cb01d6052200bc53b09a2190c4a9914d086e000416480770d5e134427a8521080e4084268868d002e30fa04cc07711ae14ec0f4407786560c8400083f50176031403b8231167d009626e832d0206084a00bc02d004a00ac4d4902f05fe005c0df84dd065a00ac0db4017802e00940158098837f04f40168017115616e20dbc0a92499026634580990b960e320d9cb530d9d06ae6638f41049e3e0a0d4ca1d21b9069e302870a83333fcc0fc82410fbd064e36c8090806f064c01b89d88327083c0c941978d421fd46eb85e5098a294a026c2cb009a1cba07ac38101e9065636d8a88832708244c94191a652424a0c7c22f0305062e04583e8831316b424a82970a4a175207ac319103d031e07a80c6830b16a4498820f0c0a45820c1c60505f2082c1ee400799ce001a0bdc10902eb083c19f8973074e1dba0b8c57917d904b6096832682df19dc1b5416d870213820b4c6630705058e045878881fb03f41a140af8d2602ba0acc57d24a9053e0458c048297009c493413781163f4a028c0511c1101d626d80748267152459a411982320eda087c41d086232fc1298f3882031b6c50140f18202073475583c101e20b1c3f14101850e19e493980f081ef37cc56040f58d5a2dec32885b30d120d7c8a38c510d760da428940f18782195a06fc3990d79036e107871481ab0a2441440d380ca130a068cbdf08d62f6a05acc1518b60dea059c577169502c61908d54815f1a6434f8af280cb12ec31c85ad00ca499440640658c7213042d685cf106602c42bc85750b3e1684032909902920d244414065815e18e42d685cf016215d47ec902f1b0215b432687330b3e15e4432916300ca1a2c36080b302de05b428b829d0d622f441b940b38c7202bc26080b10b3e165c2d0866526aa24bc16981c6816318e42d688330d1637e420c862d11e63154155808f044102be20c86611089019631c8065015e13040588c59091502c62d693550c721a2c1ad8e5b02ce0eb466640af80ca02c42d68517183d01962d686390b9e16b431c85d10b5a02bc2c788e509b20192057c5ad10ca02bc31c90070d16193481582332016148a058c0b1101a086c20c9244816318e42d685d1042e1a2c9aa83230b5a087c52689050c720efc2e780b1200e20947118233182102c631c808f0ada2d8c2d68575077e1a2c2e7902f200e05ac0e182330a4502be934916280073e747348eb11ebe3ddc0018d5a80a70144029845481531a2c59340238046001a053c3e10db6024622c899d0412278a047c68f235901ce08d8355078e07742bc8bd501bd01c6045839f146101962b685650c72472424b8dec80c71b6c4f54061a64e055a01ac03500820df403281e5049a01840318359142a046c089811f18ca21840388a1301c202b4318872724d614dc81c407186fa1b02030c1e503920182032c03500820df4032835d0266023a032d01500820194644826b1ea5019612a825319b5018e74e825318c100d6020837d23ee0fa401a9023008a42641ae404994620e145564045877e0b841a94035808a47dc3a8837d029601148fb87cb037a0fbc1739013009201341608ed900c60e2c01a406392ca0e044b7404580820114173824c80c30df40a7404586fa2b841f7404186fa01144d6804120c642fc1728019004e00bc19383c51a7101060fb837d008a26b402088c700c2018c12c826700ca426c66d4065935a0df403288330e4d01961aa8ef701c204aa031c1f706fa26b402088c719463dec84d812b06aa20cc070872680c309941358f92808b0df4031806104ca097c0228ee680c71afc43a406180c2018c88a823e80c70df435f406186fa328c12c8c77008b1afc41e404187d24194811403da64e3b4201bc20b12cd00d6045838512c5008e96f8c48801f0304174932c800f008c74b85a3007a008c74b814120ae37fc7948f230bfa42647648137001e36ac079806109ce001c7938401008a01fc2478035085a00dc375871d041e043a01bc0071e4e1004247800f1b56139c0228035040e10b201ac00f1b5603cc03084e7000e3c9c200804500fe1e3c3c986e30e3a0814087402380e2019479180071e4e00dc25881ad00fe010469a8035004631fc02f872d213d00d606b8034808301c40328f23000e3c9c01b84b1035a01fc0078dab01a6123c02080628047001c7939089004501c62fe80710a0601cc63f80911b323c92048c6b5006d01ce036800f11a101c66ff800f1b564ab40388c7f012204da038d0250dfa02c403287251e4501960e4800f0b75)))) (q (q (q (ReplayFast.packedGroup 6 0xddc17880c30d1e417c83a8079028e048c02c82fd022642942d7843e80e700ac00c8c47077e0e4c3c5904724c204b42214025804a104c208801b005a00a401783210d1e0e3461f8462804b0e4c3c683210d1e407c81080250162030c039905f10a649844e580570d0224840f7837680e701cc810901f0162030c34783210bda08e408181d5019a2cd2039d01f06424872030c0e900f101260a182db09f501063dc8aaa806b210c8338189006a048c1be8150806b019401a8389070a010454f8a6903121a3c540806100924a0c1ad804102c6019401a8389070a2a7c212811b0faa02dc0c687bb195e40ec5bd847f066d01260c4804100ca00d41c48385153e29a454080610c2a1a3c045804900e60c8c078407395022a7c534842507d204ac31d843d1f8101260c4804100ca00d41c48385153e29a45408061130e473c3f487f10ef21ce401a838500820e244c38189155a01941be807312860124521832324c2408c1858107023e144453a83bb011a2fd2024c0490069018630a803507120e1455683c7078a0efc4a189871486082c8e78c410fd22a343bc8049a16a054c0aa8e5b023501060c4837d1b7e19fc36080410276426c1a8404186fa45b46df86a708c6062406f8041011601240ab80610d96339a024c18900ca00d41c2808b06fa21d41218101036e0124087819104c106de1f491f70089064604588750312019401a837d0092043c16e81d7031a27d2020c06501ee00d4032838506fa45b454d822f1b7e1a9c543818901be29ec045844f0a52152402084631e8906363518c4b1829062601a818900ca0e241c2808b06fa27044e389b713921a248b690f30d3a270c4de822f0b52113c35183070fee1fec4b287eb0f7a1bd431e837b137230544dd85470af6077c23183e913620c7c1ec8a5506ca14147e1410194d62a9c6718a8e80e31b6c5174035806a022c0808a168093408c0c888c6806b00d442186d700e100d6045837d031a053c02490f30d76152406f8a1f0cfe286c2948035068d06360458189135d037e2a380df024619f433f84fb0d9a3a420c4c843026d046e045811b0307282c0bfc6db000d046e1c28007152a0e14530817f070226fc1c48a9706fa45b40c1811b0cfe19ec353834d16362a141e28a91089e0c1c4bf417f87120e1454b837d02fe1aea0c1c389070a2a5c1c08311137d05fe1c28389152e022c35386a5150a20f408d8a61089e118c59c411b81162a4c1c28a20819f422402640b584322272003cab9194a15248a380071b9a2892003c0cf15ea2bdc00389df01b61fdc05a400795ee08bc0678af5000e2a644cb83850305001e57b822f06ae0e641e28a99070a001a07fc22f0c16036c1078a58816b1a8c05a8aea819f2bdc0678af90c7237340f69327144a2bac07f8ce2819f1b8454c40b5953202d45ab8ade816b32a408d91d70416033c4cb8ab910ba2b3c0bf8aeb097e02d457b417f873243ca08dcca91572475c06784250c2a046c8628c150a822baa08dd1471d422bdc512822f070a060c4cb80eb878a0e6400340cf93be32a455c8425019e28946d78a4f15ee1d1457540cf92621db43f780c706662bda062c29505323b52055c2af0a2101fe340858280fb18146644079a13213fa029c053015500c601886df00f101ee14380cf031101e601886d7115d00c60e3807b1092046c42f8031107201e403e8e29041244b203dc031037e01e403e82f900f605fc14f407b836e01ec10481c9041607440c6885080f70be408d807f01d601ec03c807d05361d743b0876b0e7205fc0e481cb17720e2c062833f10c6041c8bb81c082ff01fc3b0873900f601e40bf41cb838e1b6c42c41c7836e06061cc8e82823737340db40c586fe0c6403c807d05f20824388407f81d6209c36d8834806303140db80eb00f601fc03c811b11de20d401888e30f0e1f6c39d8bb90302216408383c5073240f47484031836e046c0758835018a23bc03d807f00f215d401888ed099a154c3e987db03921cec0c081070381046e08d80650db62324451411b818a073c0e381d90db601ec03f80791132046c0e541d9836e1a2403d807f00f215543eb87b503b2483c2ba86db1132366c44641d980f601fc2aa87db0f020f141e086db109222d443541c78c6e06dc03d807f0db6222462f83c10002071c449877f0fb215520e5c1b7111a072c44941cf8db622520e5c575006103160e580c510b230bc4648906818b03140e5888107820cd40db84911afd03160e580eb106a072c45781b70d12073c2b78e05020e031442c83c5241d031603d80c505b2022c43441cf839606dc03d807911c6073c3bf8739177205fc42c81c903a30e6409941cf836e072c457807b17ae373443441cb8c6e06dc34480eb00f601e436d88270ada077c387886b109222d43bf8739177222347318e04838f21ac44488b510ba21220e0c5750a8a2dcc94f933b2002169415b84ce81d703ac0dbc8a90db6243208dc787084e373a075c71b01d627e431a854901d627e425981b70382046c06e9343228e1ff43d3924e823703ac08d83c72409070621e85cd0732379a08dc11b01d506de44386db118503ae2a480eb1092213441b8079031a21448a3889f0b52180c1d0418d80ca1b8442b40eb8a9203ac1e18587036e07040e3887310de21dc29491470319071e4698581116a) (ReplayFast.packedGroup 6 0x1b43328bdf049e096c5da934f174d01b60078bc280c3017c0078bbd0d161a3c12d8b9f05621c0202fc0d100ed016e237807680b311d403b40138d8a19cc344868f0cee2cac58880131652147c284810d161e169409a8439163d004e00980590d1a30ac34484bb0d1610f459185d30b462c5403b85270892016c030837d0d2a187402f86b68027004c085406182fa002c02fc5fb08f9016e58f8077001e2c7434586890d1a1a3c0e483fb028e01bc147842500f62c8a009c00f18561b0c3328b2d00b617bc0098b1880b72cb4345868903f50166615868b0d1a12ec03b843d010a2cb201cc6db00dd00b623984771651005e07688d8802b1b1436386c300ee036c9858059021a17c2009c00f04ae094458e401180b6003c34586c70d1a1b0c34782230562114422284a3002d003e0078015019a24ca007c00f00ee032c34586890d1e00440fd8b2d17d6039c13d901317b6006400d80b908ca2ed45ef85e108ce32bc5f28afb028a2f3a008c00f0d1619d433986890d1e17d46fa8011165a0edc30e80130446162c58b401181ce404c00d8010801f01b406586750ce603bc231800f0986004c33085890be9003e065806d08c603bc00a86750ce612ec016830f174a003a016c68f0d1601b4065901f05621a248a2868d00ee1d6406d803b09760edc5d386c50d8612b41548bbb03ce168c5cb80d70b362fa40d68be3096200e41fe801b005a017c363920d025217c45dd86c316ee03cc03080730b320b3487c8bea80db01b403b86c50d161b1c34686c301a210f42518035091a02040788bdf179e11bc5f2859b0b4604f45f48b97267e17c2078c68b0d120edc0fd86611be90346036808501a1036e23c847517b500ee5ec847717c900e601d8039173d021604287a3164902162348471164502065a28b4108e22c3200ac081002a0214013891124d9035636b814e81a7109403b40cb8196034c0098c2a81a70334347868907361134345822317360f844b88f5701220f5c5e240cd957e0c4a065c67901960b9c1728186819730ac0098d3881871a24347844c80f70164898407780f6030c03b80ca818701dc562807b94921a948f68a4880ef01dc032834480ef03dc03d8003006a01dc2bb80cd0db6280c06184df0eea21743f588b312f1033603d800301ee00d42ec80cd149101de07b807b006a000c2ec8a4900ee03365358a17031e08bc075898e80ef03dc03d8605006a000c2ec86db14b6280c11780cd1d02069c3f487f300da1dcc3fa874d09be274c1368a3301861b4417b83bf00ee15d421e851d0b2e06aa066c0350006292410580eb12f101ee07b8a4910f601ec36d81850ead01ee43d80f7149206146e68a16803b00741e088cb00f5030e061808f1465032e36d8a6480ef000c03b40c3818629ac3188ac881871b643188a6681771b8403740b18976045a055c20b160902660ca8aee80df30640328a7b00de2a0404c820f015626ea04cc06f150202c4503800b10221fac0328a7b01324afc53e40b180de2a0401a80b10c7a019453d809914fa0d5c0708b63129e26ea037ca5d00ca29ec04c80b1006a373453e8a07045e03ac4dd820f0d42181414885a90cb6222c07f80db150601bc3a487750fee09b4044912f05aa0f6c32480248163019453d897b016226ec6c28a81013229f445987f30ee238a46e68a06816301946c28a8112f629ec04c8a7d150600d4302820b11661fa43f987730fea1d3452e8003140e08bc26f86a3060e21c41368a3714f2112423782f7077e0c8c18583910a7a10f41bc40ab8c62000c5b180e0813337745fb4089806a411203ccc31134d01d62c282ba801705f4045800b0dbe140466886b6801740d436f86d700ea48640328aa102fa022c0058575229228ec4c4810708363e8c58989c880eb1b7c36b903500ca2a8435980031922083c03a4031806203e2039c03120f9018601886e8804b00c438940238fca0bec18189888007463400191e71452000e1c9800301160094030824b0b46051c001808b004a01841258dcd00f21a3c1a58057046601cc032863d0cba008c88b85f703f501ce3c58dcd00f20d2c02b81130006022c0128061013201cc3aa80c301120edc01140998d1e022c0308003004a092c1198079064202ec05f807312ae0354097816b077618cc055407380c2000c012808b00e6008a03cc06100060c841a686cb1b9a175c001802501160c841a683c5045a408c01181fb0eaa417c6e0825d0949008e7d28ba91f55000e190868f0726008c00180c320be01e41a786190226022421e80fb09421b3a044c5af01a501e6011800320be01e41c980b10d5a1aa433d83c524c602641a581470b46022204cc39301162dfc0fd8cb31de2096c7bb4003a0ae026436680b10d5a0e4c1b990e900461aa433d867d0f16022c99d80cb0b46051c091805902260d2c3e68b7f121208f40fd89fb05ca000a065c6cb07260534091834b0f9a2f4204cc39306e6008c05886ad0d521e2c190868f069a0d3c30c90d121ca03040658e3d2676026480687e10b9a237204cc39306e643a4045800300e705f43058cae804702c4356839306420efc0398023076a0dca011c0b10d5a0e4c04c802501160dc401183e507c60efc19088b90cb101ce017807281630e4c190868f0e6e0ddc06180b1077e408c85281ef132102c639b83930642)) (q (ReplayFast.packedGroup 6 0x18f407684bb0b46236403b8b9d00022b1c06b803f0349002e1e48131034a05cc075863d001606f4845917b19a9005e01480e50976005c84c82c100d20b12014c065037a18f406580eb031612ec03a85a3002e168403b83c5000200a41f682f10096092c21e88db19a9012e2318759203e05bc27c81d3029900a603b81a5009600a480f40eb8c7a0f0403a404d858a0132005c00b01d502ae00580aa82c7002c657415980160e3a0abc00b250505460058224829f002c3bb414b80161c8a0a3c00b1995051600583de8287002c566414180160bb2095c00b025504160058104827b002c521413b80162aa2097c00b14e904b600589b2824f002c4c3411f80162ab208dc00b15b5045e0058af28227002c518410f801627b2086c00b12850386005896081ab180c03b409389a6001a010c1f7047e0904010406187a201da005c00b00ca40d2005cb6900c2038406a81f10016045c2be809300c1002e086817d001620443f582030022172206ac06101aa038600780e081ab40d43598ca102fa002c40887eb01aa080c4d2810d8dbe07c45f040d5801620443de807701aa043400340d580c207c408b83c901a904360938d8480cf1594003406180ce4174030878b021a0184045817d14a2325a030c5bd00c104362de881100160182033c10d00ce084482e406780ce325a086c06701c2002c40890510fd605f404586b30b8619b419c410b86ae27cc1e741039536040636d8afe81ff108403b40fb8af2020483340f98db63e7a07bc52900ed03ce017814a81e346c400340eb8676035631e80d481cf01dc30a820f0846039c77e905718f1039e073820f00ee1854211848d0b7a3bf42a2843c81cf01dc073846f041e185478340e780ee083c30a842301ce3bfc3ac8efc81cf083c03b8615084616f407880770c2a083c2118efd041e01dc30a8423091a16f482b843d01d6039c02a40f1891a3bf4220843c81d7083c03b86150846123419a85bd044601dc77e93031e0e14ec21e40e796ae1e9206fc96b135e27240c789e681b3084419f408f811e0be417d8940811f0dd448940538d92135a012c03501ce00945048053000603c44de405381f200946d78a08804b03e401289bd00a612fc04c4053804a26f4547805301be2a2c0738a8701b225f407b87750616023a06cc22f0bb200944de835701d603e2012c0df01ce2a1c44789310eda1d9c3f7874b0ff21dcc54780f3013222cc34e820f0c0a08bc4e9808904de09b416a864907b60364012408f89be28e2029ca6f01f2037c54580e7150e03ec4de8003097e2a3c5048099045e03fc4be80f70eea1fdc26f89d30c6227e451c86d11272023c19183bf0722014c04685971a8103fe07c80fb137a000c50484bf013208bc07540fb81ce03cc07840f9a69a2a3207bc7eb116603cc04c40678006019a079c735151e031c36b8a8c81e32a1c1078035013203c454688fd0632282400588110fd601f2078c71f01322a1c107803501e2001c0798035020e38140378109127207746e691b114120b7418d8a3881e3026454380f100de150c07b81070f52131423d85e9141103de543871f041e00d4079cb21013103c604c84c908f6373450440e780ca1cd206fc6d9151d003e0078f4a81b7003c96b404f801e013a049c00f0125035e007840a81ab003c8d340d1801e315a066c00f1121032e00781cc8187003c5a540b9801e16fa05ac00f0c7502ce0078df88163003c32f40a1801e3ff204dc00f16dd021600792428103003c755407b801e08ca03ac00f201901ce00781de80db01d401140678dae018403288cc80c31b7c5b480e100c2497c06a807716d201bc29780670c2202843d08be080cf1a4434b8a1480c301dc5b48611000e0184037852f024e1f0c40b86d7029e285434b86b680c32da4070809b02b2019c899405f8d0a02d2025c5dd17e611b423c8caa80770194833402d801e2aba008c42300ed001e0bf8011000e26fc54b8dcd0a92282c8ea8065228e2a440c28a92802b003c05940138c2a01da003cca901be001c01c807700260e6400380150db643cc542818d22da2a4a00ac0030305004e00a8013000d005603291d480271b6c54840118dae001a007cc2b0026004409c802d002a149c03d86c70026004409c800f0d864224362813f034600b4165868b0d121a3c058858a8027030c03b80150022004c5e4846720ae2f1a009c07700262f1c00a8473179d005600880e92136004400786c50d161b1c361868f2112404c165804b00be051409f801517462d0c01d8b9480bf1a24347844d0d86003c36382cb00221b14345868f17962e6c0d98b3d02822e3c01dc1a3269100560088145002900b68a18010802b04e45ae401380221a2c346932e8023004c008802c8027004c03b802d08f20052016c0770026149c01d8b23005a2cb201dc81b1855004e01d8013165100ee007868b0d1a004401d8013178201b45ec40138b36004a01dc07708ee004c2cd8be48023017c01d800f177e096c0088ba0807701dc238800f1786096c0088ba6802730ac345868d002601dc030803b0ad220ba01dc06100ee004c03980db007501ce03980130d161a34036c4071c1a01b203dcba3021a2d32039c06100ee004c0078bc108f22f0a030cc2b0d161a342b4806080db09a412d8ba680c3004c615806100ee11dc235800f0d86) (ReplayFast.packedGroup 6 0x15d400583bf0165002e648804301f2325400580cd23b233740a3808d002201fc139801322b5002e005814e8087419c00b80430aea18f43878035170a47640978c950022010c00580a50279010e04f8127021a025c64a91d9025e047c36c813b0022082c02f809b02c60c1c0018042812f32548ec812f024e04340468b8520ce004404b827310561d743b087ed0f6e0d040898492812f47640978127170a0434046844d00ff325483380170022084493781630b5206346d2810708fe01fc94f4075838a05fa02fc05f00ea0cd401a8c9523b202aa03ac097019a01d202fcc910152053c04b801703420494079805f169d02a604b8291013f230400b4097806a027c8338097078a305c00b409f812e002c8ec8c951922027c09780a90279027e64891d9192a027c055c1470153004464a80a58052004c51f409f812e002c6104097a3b2419c04b80e120b6046c64a80110416023408f809b02c616a417c913c813702345bd926f08fe09cc5d78d3a812f419c8ec8c95002e00040a7814b19ba082c0a3809708fe2dec02a8162812f004469d87b30fda20b42e440698256000c0878b8507a604b2033cb79002d015e0b9809300cd011699981a6802f419c00b806900ae324465086db013601947cf87c5192a1dc40228c21001603340a7819101b1011603283051929005e034805700de047c5c28045027a005c0a584c70d36019464a809b0f761f143bc86ef0ee216a40b1926f04e6450404b812a8137005c0a580f72061025e0328c95008a04f402b8b8501164742022c06f001602a401284c7024e015c5c2806900ca32540668211020a19bc02284ec80d3328403280d31929015e02b800b194212ec0a380970db630840328c95002e0f1400580b300d2003c0578cdd16f605540a286e6812f015c65084bb028e019464a8017078a002c09e80b300d2003c0578cdd16f605540ab86e680af12ec04b8065192a026c01c809f025e049c08680170296131c0468427014a058c20f87f10f6e015a052cb7b08fe2fec0d6409f8db6026e04b905b01c2046c0468c9f023e0be40328c9501560544522913d0eba19ac00b814b0f7e03dc27440978af220c2034c137016500ee08481a4800f04dc0b28006803704dc040400ba0ce002c634803b01f60f0403482870b6a17ac55887e307721a1433f8331014a006c04b81bb02ce027c115809b1e31027e158819c812f2ac4634892f0f32025c2e2401b850e0f04878809f129a0c24058801b02d50296833800b0fc603ec1e080a5013e334a052cc1701f9006e052801b0339025e14387df06620f041dc85eb017e025c97d816f065d02a68338017802e068a02bc42708b500065ab8001229206cc2ba8b57022a0b7c219806500ae1ffc10e40578366015c80281b30aea0b7c2e6812309a22d5c8258747086601940f98d970a7602a40b1818b02b2301c6bc805b204235b20d9c1b30a7607a458d41b396ae419a01fced9077a016c01f4001a0ce000464a41ad80de055c07f84e88227058c23f8b7a815f15e40b18075026e06cc0d68427099216a43668605083e24043f48cdd002e052c083903b02aa02bc2a88cc10b0a0c5c18f834f0726044a0d9c577028d06b62ba8ca08357021c0be41a782fe1692066c0cd20cd039e11180e6834b131c276415982b208020d1c065192905661f5808d02b1065607b80d310090646087810901c1061e36d895a801b003408181418d4a346a006c195001a10ec1db400d801a0644219814112ea1514091802b042e32e45cc4141820606442d58433001a11340a0839b12ea1ab44818237107e3ada0a0c191032a10d497a9057086600342a28975244a05047ba81871931019e0a18066805300a464a419580ca06460098c94831f024c0a184fa831b03648ab83408207040c0c58183160e1b6c551410380ca062c009810280ef11ac03b418b8c1601da0c4c46700ed061e23c80768307186c03b417f8a961652003c567000d05f62b5800682e7121c003416782ce001a0b7c489000d05ae2ad800682cb1644003414d82ca001a0a1c56f000d04de2b68006803b18cc00e4131806a48e2044c6a10111046601a836081d700d413640e5806a09c206bc0350419031631283b680a3014441140b5806a17fa03dc545085d00fe01f807b1a860a4c6a5407b818a07fa034c00b25710156227807680971a04313403f9daa34b414a8ee2802f419c000c01717ba000200bc0770836109462e4001800201dc00b8ca1007e12ec034403f8fe61d8c25d8055029e18c459f8b75147616f40a3900115763e5c01f89f712ba0efc0428273192220ac66e4017800e18c40008077002e3244025810919ba04dc25d808500d21fcc3b890b700eb308409e4069a1f6252c0b1404b8cde4a34022c5c70f8a19b419e401789ca18c42de8003023201140b19327097610f47a1822f002d01163288b7b0b6649bc0fb8cb1097640a2000c0770b7a080c833820b029e000402a800f016a050c21e88b1041e3244001811902560fa47e04029841e324200bc1b90085002e00580170c7a02141e08081058e00541d78cd6802f002c00a82870ed1002e31e83c10016005c1f28029073601ec59a4029802e0f94184863d0782021400a80451161005e31e83c1010a020416383ef065222e2005c0eb170603ac1f4801706ce0db4005813f00ca))) (q (q (ReplayFast.packedGroup 6 0x46089802710fa0154021804f004e191436d89c31142027c498820f00261db43f785c9050a034c008806f085e29c202ac027009e010c36d89c3130624c43b687ef00d2004425d8a70809f009c08986db141d009e36d80268083088c4b8806a807f01547f040278bb2009c0588462804f009c0c580b100de009402a80f7013e3f82013c0270c8e022c01ec07f1421009e02186db004e191c4e2864500ca270406a863110960d5c2ec8079007a2594142804f047e0fa40468f38807b035403283570bb20a441058223007900c647c8092804f08bc36d802706320d5c018806f032a009419a80708063009c06a85a906321a642ec8001004a01542f287f70ff6201c37a803f0a0a118c0558fe0804f0cd4323803105221b6c0138a9d0c620d5c2ec822307c208bc0c5803c804f1b6c32380650c8a18cc01892c704e638a43b387790746290401385ad05220cd486088328063191c32586450db617640188065130a4b1c00e8273008229048a08e37011100c619a8357045e0c6434c85d9153a226c4c08285047e013c51e8229023203d43ba90510ef6024c06b80ad074642e4102827304f206bc24a87530b4e00c4403404f8c6220741e0828701521a04341867b054a013a056c98106ae024c10180a907d208a470040a983362ac440e82871eae1a0c0884035806a06a2053c03501bd005e06d8016814b066400b40a3806a05ea04dc0350a59025e0718016812700d46ea4083806a13ba03dc03525d501c6123801680bf00d451f40578e1a005a028c13f002d012e01a833e807f00d41b1402b826a005a014c0651801002e00586db00de24d449e8029022624fa014c3190d3a181403e85a9045e21fc3f4802501b203e40cb400b80862472003c6db0015001600b8007015615d404984f9015e010c0c7811d000a048408a813901920004028803f098600ac0f09193005100fe00b80ab000e063c09c803f06021b640544007802e00fc0558043021a043c0038139019a088c04d8103032601aa01fc11700be012c01f801302ba2a72025c0170086012c8ff80c900be2844714876d0f6a2504539852b010500fe00b80350086012c8ff80c900be2844714876720762aac4528001004a0824055830d00f6015c28c84bd0032028c809807104462fbc0d48185083618d480f811f154616dc01f40718156025c052405f802e032403891ff05f2010c0258209015638a436d876d12be1d7c1518ad900be0574059405f9c521db43a582f904121b6c7f78113160d005e04f801680670e1c500402b81d200ca013c02b004e0064056828d0c5100ce05c80c1014e019432c802f00c2010c02f8fd90aea38e408b803280bf029c00c802b00be010c07683010c7e02140948148814f02e401780a700c1017e05c802f00c2017c91280a7897a457a02fc043020a017c05c8043005e40841118103014e01aa02fc0b900ca030432c802f00be15d471c84bd186e00ca02fc065017e03041f3802f0172408407784bd046a3f6402c88b702c2042c07f805f0235042e08589f31431047e30483b300b60624638403f83ee20ec01f411b993a3dfc02d8f80818f034c07f86db15a5000e0638002822f2d6400141139bba000a087d1ed000504360d88002820f346c0014105a30e000a07ec8d3000503ee6f4800281f3150400140f38d72000a070c6a9000503663538002819b1a9400140c9872e000a062c60f15fd02c60f680028093000c2a385750782190430b8b2f0092006410a80b08177060c0c58b06800f000c00085430aea06c43608301026a001a05cd147000502ce001818b0026451c57f40b187820a0a057c0010eb101ae7838c7900b63bfa014c06b005102a60218223012202ac0a1809309f200043ac84bb00460c340548c6b00b63b8a055c547000502a6111809100460c3477340a58006451c03288450566196204fc5490005026e2ba8001229e2ad202bc5810b0a015a04bc47f1fe205ca025c08b180100ce00180330a86012c0d88e4700c1012e001857526aa18cc963915d00961954142828d079500ce00185750a8600040198007026604e40c740959fc63fb402d8cde811b1b6c5b8405d80ba000a045c00300ba000c2ba85430b4a022c94f81351d05022e4738002810f050400140838006151c2ba800116e639b409a8007012501de001807f0072286c02189d701762b9c0328ddd00ee2b8a03fcdcd000501de0c28ae480db00d40698174808f011c6c8406b812a08ea034c01322dd019e0a692c080b3019c0348cb700b23f0a034c18900ee32ea033cfbf196a016c7de405f85f60be488840438302000a01bc30d1dd201b4784402984460c3430483b305ae0aec01b8ee51a4a194c63540178d82000a005c20f1279001e88281a6800b020c0d54003a0ce019400580050256022c0348003002e010c8ec8c9500020314014805f07a642dc08d876d002247aa002d06700ce005c833800b00060014049844d0aea00a4648805f2156054c003817d016618c404383cb0f3213040cf405f9842010a002c44d008600a46488c2105a242aa001c005002e002c00183e900020cd403480430a8a4a9c36d867d0d0a045c05c80c8800b476483380170aea002c00183e900d6027c000833500d2010c02f807f09aa001480f8e6b0246208c36d8dc71aba05e4070407fa54e005a005d067002e) (ReplayFast.packedGroup 6 0x4104000800d00fe002403280770006062c00e8699004e007c17c8a0d127a08bc7148ecb02121db43b7866b0ff21f0c04d84eb0312179a00fc18b00fe01940048003003e28341178e29217a04c200fc003001201fc0c586db003b0194550857f1455003603f8007001a00240018065133a2a84515822f03161572006c6db001a0074032807f18c90076004800d003301fc506400d804e00242ec800306ae08bc36d800d07b2005c4c08223147a0f840b68021153a3b4c32e8084802f0194003400d8db61b64044877520a238a44c0806513090026002807f00060064084800d001224ac36d8924801300340018009142a005c0168032802f00340048017000616f450c80cb01cd002600080170006083c302800d0b7a009c00e8009084e1b6c02f89ef010a10f432e8fdc801300740068008803b12ec00bc00d002e003436c84848033000c03e8003041e1fcc3b8804a801b000c06980d50b52083c01840098db62812001c003181600240328062801334f4600807f00020064006863d0012275c069811313ce004c2de8003135e08bc00e87e90fe61dcc3a68b9101ca26d417b83c1010202940678c631905007600080090226279c2d489d701a6004c2e040198002044c00489e70b52275c06980130b820004089800913ce01fc4d786a1045e00342d489d701a6004c00187e90fe21dcc3fa87c3172217944da805b010202dc09b400d8012044c03f80a680131b6c001c0291392270460080031386009c00c89c10006270c30285a9003a00343e087f900110076000806f01e603640128463007d0066000806f084e12ec4dc400d800201bc293903101f20092004d12f00fe269a003c0230db2010c6008001004600e4011800d000e002401186db0162043c01280cd098e11ec5514007800e010c1118633000201fc00380430446044c41e810f0cf6005c18680230b9e106c015801900ee131c36d800100ee271404d8940803301fc042905707d2007c20a4017801a008a004c0230012003636d803c8013044c004800d153a01fc003820301261d9c3b9800d1546022400e801e800f001c011800d0db2062c0898aa2801b1b6c01140078086001c600400980863002003c009004601fc00386d9003d001e00483cd1066043c33f80cd016201fc00380150782467c3ef80a504fe005c006801918a6056a00cc09f00a20b143b280530b4900360e1810f019a02c404f807f02fe04dc0688a350019005e07e806702be05fa003c0091066043c066809f00fe0c3400b800d00a2079406e854f000d0036000815b047e0064017844500c1001e4198009021e033403f81e5000e4bb401d400780020c3408780cd000e003403b401780020c34021810f019a027c011807f002e01440f284bd2026010401b807680830f0c04e40178162056c00b804100d60f5c1f04037861a043c066807f03ca12f48098019047e001c006c1091b6636a41228dbc800f008c03f8043000e00340478ed0801320cc08780cd013e01fc01b8577008a0fa48fb83150186012402885a521120ec400491fe808b043c33d80cd00463be402a80a1008e00140038249021207946e540379066043c33d80cd006e27a40228ef9008e092479c82451efa0c4c80785f905c61252023c07f03ee4bb424a40458086043c06680b1013e01fc1f491f7062a0f04024805103ca011c2d28045076203c415e40478d9215e40264037821e19ec06680b1004601fc186804900a2079406e8055009e015c8aa83f90d9204dc314807507e200dc023800680af01fc1f48051021e19ec33f80cd0162027c2d280e922aa07141d88e23187618ba02ac30d1df23df410782a0809f0c3403f804307d20eac1d483c3008e0024206800c8093251c131403b804647fc36982091e15008e0218c010076012402180b1021e0334027830d0046088c0488ee900aa015c02c816d0189013e007804e80b32bc45838b03098e11ea027c001021e0334058803b00920c6403b804f00f604243b687ef00b201a45788b070be62c0a034c0cd0632323c37080b5154d016633584c715da1d6c578404f92b2257c05a895a80770004024809f009e1904058810f022603ec33d820302e2391403b841b01261db43b7874b0f860164034806d045e03ac181802500762512036c0990076256a02cc76f0f860164370806995e200ec4af40599556181c553405780022b9c3038ae480ab268c303899e809f044c05d81130092013c37091ff02da2a9a027caab160e15fc4d1404980fe121201fc0f7007d00ae058802b0049007e00f9110805702c4327401f93fa295a008c01300d9003613e85de800b01dc000c0870aea00ac021810d01560124736801f0002088c02b801522bd0006027810d03ca041c070800101560124736800d0eb201ac002809525da056a002c575009202ac55e8117012e00ac08681e50086041c070801f00222f4c002401181020042027c575005604340f2804301560124736800d00021d6408380e1003e05a4039800504462e2c03580950023004404840498cfa041a015c01f00ca00145f68048803f01fc02a802b000202ac2ba85a5009e03cc33e80cd1cda2af4271800d1d7e045c04b801f017a35b40bb8e7a805700ac086405587d202ac086804f00aa07940068cbf1f9e016c7e3405583ca0162027c0ab00021d6480f84d51cd9)) (q (ReplayFast.packedGroup 3 0x3400480030632003c041400b80fe24a44ac80010015003e29380b90201001e25d8006801b001c006800f00ba03f2007c113000201bc0698009000624fc00980a2801b00240898a9a8013003400780170002002400a8003003201bc49e810900f61db43fc876f0f8600040378aa1004e08bc350818b0035006600a800900320054032807f007a1b6450a4015803e005400e86db00ca06d200fc00d02e2007636d8015001a00240078958802b0054003401b8bc6179c33584eb031213b200ac00100ee000c084800d0012019436d807f14561a84117807b01ea1dbc11487c3002a006c56980ff25190036003800900ca) (ReplayFast.packedGroup 2 0x86005c089800d0012000c36d800080070014001800d001201fc0038aff145a034c3f3820f00261db401a87ef133e26940508ad4800f1b6c00640058006003400380050226002c004818680030004572400b82120042003c00100ee001c006807f00160054063800e802b00240898a26801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29245 : (runProg 6 (evenMask 217) (s29245,get4 s29245 0) p29245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h75 h76 h84 h96 h100 h103 h104 h112 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29245 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z5430 u127 127),Z859,Z859⟩,⟨(R u1 Z1666 1),Z6725,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,(R Z7218 u75 75),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4419 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5615 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1893,Z6809,Z1893,Z1893⟩,⟨(R u121 Z2961 121),(R Z7386 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4722,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u20 Z1199 20),Z5860,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2188,(R Z6911 u75 75),Z2188,Z2188⟩,⟨Z3372,Z7553,Z3372,Z3372⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5241 u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u20 Z1396 20),Z6254,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2401,(R Z7047 u75 75),Z2401,Z2401⟩,⟨Z3596,Z7708,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z911 u84 84),Z5483,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1723,(R Z6749 u75 75),Z1723,Z1723⟩,⟨(R u117 Z2758 117),(R Z7262 u75 75),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z293,(R Z4452 u96 96),Z293,Z293⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5642 u96 96) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1962 104),Z6833,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3033 57),Z7428,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4950,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),Z5994,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2239 u75 75),Z6942,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3424,Z7588,Z3424,Z3424⟩⟩,⟨⟨Z703,Z5310,Z703,Z703⟩,⟨Z1464,Z6374,Z1464,Z1464⟩,⟨(R u112 (R u104 Z2495 104) 112),Z7084,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3653,Z7744,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4234,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R Z5518 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1761 u100 100),Z6768,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2816 126),(R Z7305 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4510 u100 100) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1123,(R (R Z5697 u100 100) u127 127),Z1123,Z1123⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6856,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7475,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4988 u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1315,Z6074,Z1315,Z1315⟩,⟨(R u76 Z2278 76),Z6968,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3471,Z7609,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),(R Z5346 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1535 126),Z6518,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7131,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3712,(R Z7774 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4320 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z985 20),(R (R Z5590 u96 96) u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6789,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u104 Z2914 104),Z7349,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4586 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z5777,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z6884 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7514,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z629,(R Z5056 u127 127),Z629,Z629⟩,⟨Z1363,(R Z6162 u116 116),Z1363,Z1363⟩,⟨Z2336,Z7005,Z2336,Z2336⟩,⟨Z3533,Z7654,Z3533,Z3533⟩⟩,⟨⟨(R u112 (R u76 Z802 76) 112),Z5406,(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1579,Z6650,Z1579,Z1579⟩,⟨Z2632,(R Z7168 u116 116),Z2632,Z2632⟩,⟨Z3754,(R Z7828 u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3840,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z875 20),(R Z5434 u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u65 Z1692 65),(R Z6731 u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2675 20),(R Z7232 u75 75),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z247,(R Z4427 u96 96),Z247,Z247⟩,⟨(R u117 Z1062 117),(R Z5620 u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),Z6814,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7394,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z459,(R Z4728 u127 127),Z459,Z459⟩,⟨Z1224,(R Z5868 u127 127),Z1224,Z1224⟩,⟨Z2196,Z6920,Z2196,Z2196⟩,⟨Z3378,(R Z7564 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z683,(R (R Z5246 u96 96) u127 127),Z683,Z683⟩,⟨(R u20 Z1403 20),(R Z6286 u116 116),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2423 u48 48),Z7059,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3611,(R Z7716 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4078,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,Z5497,Z915,Z915⟩,⟨Z1735,(R Z6753 u75 75),Z1735,Z1735⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7276 u75 75) u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z297,(R Z4463 u96 96),Z297,Z297⟩,⟨Z1105,(R Z5650 u96 96),Z1105,Z1105⟩,⟨Z1968,Z6840,Z1968,Z1968⟩,⟨(R u121 Z3048 121),(R Z7442 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z491,Z4960,Z491,Z491⟩,⟨(R u121 Z1274 121),Z6014,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2244,Z6950,Z2244,Z2244⟩,⟨Z3430,Z7593,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),Z5319,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1475,Z6398,Z1475,Z1475⟩,⟨(R u57 Z2509 57),(R Z7093 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z7751,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4263 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z973 20),(R (R Z5531 u100 100) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1765,Z6773,Z1765,Z1765⟩,⟨Z2842,Z7314,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z328 71),Z4515,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1127,(R (R Z5706 u100 100) u127 127),Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R Z6861 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z7491,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z4996 u100 100),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨Z1328,Z6106,Z1328,Z1328⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z6980 u116 116),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,⟨Z3509,Z7619,Z3509,Z3509⟩⟩,⟨⟨Z758,(R (R Z5351 u96 96) u127 127),Z758,Z758⟩,⟨(R u126 Z1546 126),Z6542,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7139,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3719,Z7783,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4367 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z989 20),(R (R Z5596 u96 96) u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1821,Z6794,Z1821,Z1821⟩,⟨(R u57 Z2941 57),(R Z7360 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4610,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1165 71),(R Z5788 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6888,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3321,(R Z7520 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z646,Z5206,Z646,Z646⟩,⟨Z1369,(R Z6182 u75 75),Z1369,Z1369⟩,⟨(R Z2345 u125 125),(R Z7014 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3564,Z7674,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),Z5415,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6702 u116 116),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2651,(R Z7182 u75 75),Z2651,Z2651⟩,⟨Z3775,Z7839,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R Z5440 u96 96),Z882,Z882⟩,⟨(R u65 Z1700 65),Z6739,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,(R Z7244 u75 75),Z2680,Z2680⟩⟩,⟨⟨Z269,(R Z4434 u96 96),Z269,Z269⟩,⟨Z1076,(R Z5626 u96 96),Z1076,Z1076⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6823,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3019 57),Z7405,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4921,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1232 u96 96),(R Z5962 u75 75),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2213,Z6926,Z2213,Z2213⟩,⟨Z3386,Z7572,Z3386,Z3386⟩⟩,⟨⟨Z692,Z5274,Z692,Z692⟩,⟨(R u20 Z1412 20),Z6314,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u112 Z2431 112),(R Z7066 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3633,Z7727,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4110,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z928,(R Z5508 u127 127),Z928,Z928⟩,⟨Z1744,(R Z6757 u75 75),Z1744,Z1744⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z7288 u75 75) u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4468 u96 96) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1110,(R Z5670 u100 100),Z1110,Z1110⟩,⟨(R u7 Z1992 7),Z6845,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3069 u127 127),(R Z7451 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z519,(R Z4978 u127 127),Z519,Z519⟩,⟨(R u121 Z1280 121),Z6030,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6955,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3446,Z7598,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R Z5327 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,Z6434,Z1487,Z1487⟩,⟨(R u121 Z2542 121),Z7101,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,Z7756,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4291,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z977 20),(R Z5558 u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1777,Z6779,Z1777,Z1777⟩,⟨(R u117 Z2852 117),Z7323,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4534,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5741,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z6868,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z3219 64),(R Z7499 u116 116),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u76 Z598 76),Z5012,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1338,Z6122,Z1338,Z1338⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6990 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z7627,Z3519,Z3519⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5362 u100 100) u127 127),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1555,Z6586,Z1555,Z1555⟩,⟨(R Z2608 u116 116),Z7148,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3732,Z7799,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4382,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z995 20),(R Z5603 u96 96),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1828,Z6798,Z1828,Z1828⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7367,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,Z4676,Z387,Z387⟩,⟨(R u71 Z1172 71),(R Z5815 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z6892,Z2171,Z2171⟩,⟨Z3326,(R Z7529 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z651,Z5216,Z651,Z651⟩,⟨Z1385,(R Z6210 u75 75),Z1385,Z1385⟩,⟨(R u126 Z2382 126),Z7024,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3570,Z7690,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),(R Z5419 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1605 u127 127),Z6715,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2659,(R Z7198 u75 75),Z2659,Z2659⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,(R Z5463 u127 127),Z907,Z907⟩,⟨Z1706,Z6744,Z1706,Z1706⟩,⟨(R u20 Z2684 20),(R (R Z7255 u75 75) u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z287,(R Z4447 u96 96),Z287,Z287⟩,⟨Z1088,(R (R Z5631 u96 96) u127 127),Z1088,Z1088⟩,⟨(R u104 Z1954 104),Z6829,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3029 57),Z7416,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4932,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),Z5978,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2226,Z6937,Z2226,Z2226⟩,⟨Z3413,Z7581,Z3413,Z3413⟩⟩,⟨⟨Z699,Z5300,Z699,Z699⟩,⟨(R u76 Z1436 76),Z6350,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u112 Z2484 112),Z7075,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3645,Z7735,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4203 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R Z5512 u96 96),Z961,Z961⟩,⟨Z1757,(R (R Z6762 u75 75) u116 116),Z1757,Z1757⟩,⟨(R u126 Z2809 126),Z7299,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4490 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,(R (R Z5686 u100 100) u127 127),Z1116,Z1116⟩,⟨(R u7 Z1997 7),Z6850,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7464,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4982 u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6046,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2271,Z6963,Z2271,Z2271⟩,⟨Z3456,(R Z7603 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z725 7),(R Z5341 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1497 u125 125),Z6470,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7122,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3679,(R Z7766 u116 116),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4311 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z981 20),(R Z5586 u127 127),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1790,Z6784,Z1790,Z1790⟩,⟨(R (R Z2876 u103 103) u127 127),Z7329,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4554,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R Z5751 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z6878,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7508,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z621,(R Z5046 u127 127),Z621,Z621⟩,⟨Z1346,Z6142,Z1346,Z1346⟩,⟨Z2325,Z6998,Z2325,Z2325⟩,⟨Z3525,Z7639,Z3525,Z3525⟩⟩,⟨⟨(R u112 (R u76 Z791 76) 112),Z5384,(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨Z1566,Z6614,Z1566,Z1566⟩,⟨Z2613,(R Z7156 u116 116),Z2613,Z2613⟩,⟨Z3739,(R Z7813 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4392,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5608 u96 96),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1838,(R Z6804 u116 116),Z1838,Z1838⟩,⟨(R u121 Z2953 121),Z7379,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4692 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u20 Z1193 20),(R Z5836 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2183,Z6897,Z2183,Z2183⟩,⟨Z3352,(R Z7537 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z657,(R (R Z5235 u96 96) u100 100),Z657,Z657⟩,⟨(R Z1392 u75 75),(R Z6230 u75 75),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7032 u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3589,Z7699,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),Z5425,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u64 Z1616 64),Z6719,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2663 u116 116),(R Z7209 u75 75),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5431 u96 96) u100 100),Z864,Z864⟩,⟨(R u1 Z1669 1),Z6727,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2669,(R Z7220 u75 75),Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4420 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R (R Z5616 u96 96) u127 127),Z1054,Z1054⟩,⟨(R Z1894 u53 53),Z6810,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2962 121),Z7387,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4724,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u20 Z1200 20),(R Z5861 u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2189,(R Z6913 u75 75),Z2189,Z2189⟩,⟨Z3373,(R Z7555 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z679,(R Z5242 u96 96),Z679,Z679⟩,⟨Z1398,Z6262,Z1398,Z1398⟩,⟨Z2412,(R Z7049 u75 75),Z2412,Z2412⟩,⟨Z3608,Z7709,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z912 u84 84),Z5486,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1724,(R Z6750 u75 75),Z1724,Z1724⟩,⟨(R u117 Z2761 117),(R Z7266 u75 75),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z294,(R Z4459 u96 96),Z294,Z294⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5644 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z1963 104),Z6835,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3034 57),Z7430,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z482 76),Z4952,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1268 121),Z5998,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2240 u75 75),(R Z6944 u116 116),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3425,Z7589,Z3425,Z3425⟩⟩,⟨⟨Z704,(R Z5311 u127 127),Z704,Z704⟩,⟨(R (R Z1469 u30 30) u61 61),Z6386,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u112 (R u104 Z2498 104) 112),Z7086,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3656,Z7745,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4236,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z5519 u96 96),Z969,Z969⟩,⟨(R Z1762 u100 100),Z6769,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2818 126),Z7309,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4511 u100 100) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1124,(R Z5700 u100 100),Z1124,Z1124⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6857,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u126 Z3204 126),(R Z7477 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4989 u96 96),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1322,Z6086,Z1322,Z1322⟩,⟨(R u112 Z2280 112),Z6975,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3472,(R Z7610 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z746 71),(R Z5347 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1536 126),(R Z6526 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7133,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3713,Z7778,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z986 20),(R (R Z5592 u96 96) u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6790,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u104 Z2920 104),Z7356,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4587 u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1158 71),(R Z5778 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,Z6885,Z2131,Z2131⟩,⟨Z3317,Z7515,Z3317,Z3317⟩⟩,⟨⟨Z632,Z5193,Z632,Z632⟩,⟨Z1365,Z6166,Z1365,Z1365⟩,⟨Z2339,(R Z7007 u116 116),Z2339,Z2339⟩,⟨Z3534,Z7656,Z3534,Z3534⟩⟩,⟨⟨Z811,(R Z5407 u127 127),Z811,Z811⟩,⟨Z1590,(R Z6666 u116 116),Z1590,Z1590⟩,⟨Z2635,(R Z7170 u116 116),Z2635,Z2635⟩,⟨Z3756,(R Z7832 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3841,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z877 20),(R Z5435 u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u65 Z1694 65),Z6733,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2676 20),(R Z7234 u75 75),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z261,(R Z4429 u96 96),Z261,Z261⟩,⟨(R u117 Z1064 117),(R Z5622 u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1919 u103 103),(R Z6816 u116 116),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7402,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4730 u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5872 u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2198,Z6923,Z2198,Z2198⟩,⟨Z3382,(R Z7566 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z684,(R Z5252 u100 100),Z684,Z684⟩,⟨(R u20 Z1405 20),Z6294,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2426 u48 48),Z7061,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3613,Z7719,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4082,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z916 u84 84),(R Z5498 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1736,(R Z6754 u75 75),Z1736,Z1736⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7279 u75 75),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z298,(R Z4464 u96 96),Z298,Z298⟩,⟨Z1107,(R (R Z5651 u96 96) u127 127),Z1107,Z1107⟩,⟨Z1969,Z6841,Z1969,Z1969⟩,⟨(R u121 Z3058 121),Z7447,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4965 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),Z6018,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6951,Z2245,Z2245⟩,⟨Z3441,Z7594,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),Z5321,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1476,Z6410,Z1476,Z1476⟩,⟨(R u121 Z2535 121),Z7097,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R Z7752 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4264 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z974 20),(R Z5541 u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1767,Z6775,Z1767,Z1767⟩,⟨Z2843,Z7316,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z330 71),Z4523,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R (R Z5707 u100 100) u127 127),Z1128,Z1128⟩,⟨(R u57 Z2091 57),Z6865,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3208 126),Z7494,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R Z5000 u100 100),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨Z1331,Z6110,Z1331,Z1331⟩,⟨Z2295,Z6985,Z2295,Z2295⟩,⟨Z3512,Z7620,Z3512,Z3512⟩⟩,⟨⟨Z772,(R Z5353 u100 100),Z772,Z772⟩,⟨(R Z1547 u96 96),Z6554,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2596,(R Z7143 u116 116),Z2596,Z2596⟩,⟨Z3725,(R Z7785 u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4371 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z990 20),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1822,Z6795,Z1822,Z1822⟩,⟨(R u57 Z2945 57),Z7363,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4614,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z5795 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6889,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3323,Z7523,Z3323,Z3323⟩⟩,⟨⟨Z647,(R Z5207 u127 127),Z647,Z647⟩,⟨Z1372,(R Z6194 u75 75),Z1372,Z1372⟩,⟨(R Z2346 u125 125),Z7018,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3566,(R Z7676 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z825 1),(R Z5416 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6710 u116 116),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2652,(R Z7184 u75 75),Z2652,Z2652⟩,⟨Z3776,(R Z7849 u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,(R Z5441 u96 96),Z895,Z895⟩,⟨(R u65 Z1701 65),Z6740,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u20 Z2681 20),(R Z7251 u75 75),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z270,(R Z4435 u96 96),Z270,Z270⟩,⟨Z1077,(R Z5627 u96 96),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),Z6825,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),Z7407,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z469 76),Z4922,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5966,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2217,Z6928,Z2217,Z2217⟩,⟨Z3388,Z7575,Z3388,Z3388⟩⟩,⟨⟨Z693,Z5279,Z693,Z693⟩,⟨(R u76 Z1423 76),Z6318,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u112 Z2434 112),Z7068,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3637,(R Z7728 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z35,Z4114,Z35,Z35⟩,⟨Z943,(R (R Z5509 u96 96) u100 100),Z943,Z943⟩,⟨Z1746,(R Z6758 u75 75),Z1746,Z1746⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7290 u75 75) u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4470 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1113,(R (R Z5671 u100 100) u127 127),Z1113,Z1113⟩,⟨(R u7 Z1993 7),(R Z6846 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z7455,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4979 u96 96) u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1282,(R Z6034 u75 75),Z1282,Z1282⟩,⟨(R Z2266 u12 12),(R Z6957 u116 116),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3447,Z7599,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z720 7),Z5338,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1490,Z6438,Z1490,Z1490⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7105 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3674,(R Z7757 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4292,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z978 20),(R Z5576 u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1787,Z6780,Z1787,Z1787⟩,⟨(R u117 Z2855 117),Z7325,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4543,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5742 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6870,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z3220 64),Z7500,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z599,Z5016,Z599,Z599⟩,⟨Z1339,Z6130,Z1339,Z1339⟩,⟨(R (R Z2320 u46 46) u61 61),Z6992,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,(R Z7628 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z5371,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1557,(R Z6594 u116 116),Z1557,Z1557⟩,⟨(R Z2610 u116 116),(R Z7150 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3733,Z7800,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4383,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1023,(R Z5605 u96 96),Z1023,Z1023⟩,⟨Z1832,Z6799,Z1832,Z1832⟩,⟨(R u121 Z2949 121),(R Z7368 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4683,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5816 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2173,Z6893,Z2173,Z2173⟩,⟨Z3328,Z7531,Z3328,Z3328⟩⟩,⟨⟨Z652,(R Z5221 u127 127),Z652,Z652⟩,⟨(R Z1388 u75 75),(R Z6218 u75 75),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u126 Z2384 126),(R Z7025 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3572,Z7691,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),Z5420,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1611,Z6716,Z1611,Z1611⟩,⟨(R Z2660 u116 116),(R (R Z7200 u75 75) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R Z5472 u127 127),Z908,Z908⟩,⟨Z1712,Z6745,Z1712,Z1712⟩,⟨(R u20 Z2685 20),(R Z7258 u75 75),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z290,(R Z4448 u96 96),Z290,Z290⟩,⟨(R Z1097 u30 30),(R Z5638 u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1955,Z6830,Z1955,Z1955⟩,⟨(R u57 Z3030 57),Z7417,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z478 76),Z4934,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1242 57),Z5982,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,Z6938,Z2232,Z2232⟩,⟨Z3415,Z7582,Z3415,Z3415⟩⟩,⟨⟨Z700,Z5301,Z700,Z700⟩,⟨(R (R Z1442 u84 84) u96 96),Z6362,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z7076,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3647,Z7737,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4211,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z5513 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1758,Z6764,Z1758,Z1758⟩,⟨(R u126 Z2812 126),Z7300,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4496 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R Z5693 u100 100),Z1118,Z1118⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6852,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7466 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4983 u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6050,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u76 Z2272 76),Z6964,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3458,Z7605,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z733 71),(R Z5342 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1498 u125 125),(R Z6486 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7124,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3707,(R Z7768 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4316,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z982 20),(R (R Z5587 u96 96) u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1791,Z6785,Z1791,Z1791⟩,⟨Z2878,Z7337,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z342 7),Z4558,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5752 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R Z6879 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7510 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z623,(R Z5050 u127 127),Z623,Z623⟩,⟨Z1347,Z6146,Z1347,Z1347⟩,⟨Z2330,(R Z6999 u116 116),Z2330,Z2330⟩,⟨Z3527,(R Z7641 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z795 76),Z5388,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1572,(R Z6622 u116 116),Z1572,Z1572⟩,⟨Z2619,Z7159,Z2619,Z2619⟩,⟨Z3741,(R Z7815 u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4400,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1047 u53 53),(R Z5611 u96 96),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1839 u40 40),Z6806,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u121 Z2955 121),(R Z7381 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4704,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1195 20),(R Z5837 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2185,Z6898,Z2185,Z2185⟩,⟨Z3353,Z7542,Z3353,Z3353⟩⟩,⟨⟨Z663,(R Z5237 u96 96),Z663,Z663⟩,⟨(R Z1393 u75 75),Z6234,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u126 Z2391 126),Z7033,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3591,Z7701,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),Z5426,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1623,Z6720,Z1623,Z1623⟩,⟨(R Z2664 u116 116),(R Z7211 u75 75),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z866 20),(R Z5432 u96 96),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u1 Z1672 1),Z6728,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2670 20),(R Z7221 u75 75),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4422 u96 96) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5617 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),Z6811,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2963 121),Z7392,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4726 u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1206,(R Z5862 u127 127),Z1206,Z1206⟩,⟨Z2193,(R (R Z6915 u75 75) u116 116),Z2193,Z2193⟩,⟨Z3375,Z7561,Z3375,Z3375⟩⟩,⟨⟨Z680,(R Z5244 u96 96),Z680,Z680⟩,⟨(R u20 Z1399 20),Z6266,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2413,(R (R Z7051 u75 75) u116 116),Z2413,Z2413⟩,⟨Z3609,Z7712,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3935,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R Z5487 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1726,(R Z6751 u75 75),Z1726,Z1726⟩,⟨(R u117 Z2764 117),(R (R Z7270 u75 75) u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z295,(R Z4460 u96 96),Z295,Z295⟩,⟨Z1103,(R Z5645 u96 96),Z1103,Z1103⟩,⟨(R u104 Z1965 104),(R Z6837 u116 116),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z3046 121),Z7438,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z485,(R Z4953 u96 96),Z485,Z485⟩,⟨(R u121 Z1270 121),Z6002,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2241 u75 75),Z6948,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3427,Z7590,Z3427,Z3427⟩⟩,⟨⟨Z705,(R Z5312 u127 127),Z705,Z705⟩,⟨(R (R Z1470 u30 30) u61 61),Z6390,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R u112 Z2503 112) u128 128),Z7089,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3658,(R Z7746 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4243,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z971 20),(R (R Z5520 u96 96) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1763,Z6770,Z1763,Z1763⟩,⟨Z2825,Z7311,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4512 u100 100) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1125,(R (R Z5701 u100 100) u127 127),Z1125,Z1125⟩,⟨Z2083,Z6859,Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R Z7484 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4990 u96 96) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1325,(R Z6094 u116 116),Z1325,Z1325⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6976,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,⟨Z3501,Z7614,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R Z5349 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1544 126),Z6534,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2584 u58 58),(R Z7135 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3715,Z7779,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4340,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z987 20),(R (R Z5593 u96 96) u100 100),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R Z1817 u103 103),(R Z6791 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7358,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4588 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),(R Z5782 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6886,Z2136,Z2136⟩,⟨Z3318,Z7516,Z3318,Z3318⟩⟩,⟨⟨Z635,(R Z5195 u96 96),Z635,Z635⟩,⟨Z1367,(R Z6174 u75 75),Z1367,Z1367⟩,⟨(R Z2342 u125 125),Z7009,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3550,(R Z7658 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),Z5410,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1591,(R Z6694 u116 116),Z1591,Z1591⟩,⟨Z2637,(R Z7175 u75 75),Z2637,Z2637⟩,⟨Z3757,Z7837,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z878 20),(R Z5437 u96 96),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u65 Z1695 65),Z6735,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2678,(R Z7240 u75 75),Z2678,Z2678⟩⟩,⟨⟨Z267,(R Z4431 u96 96),Z267,Z267⟩,⟨(R u117 Z1067 117),(R Z5623 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z6818,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7403,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4731 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5954,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2207,Z6924,Z2207,Z2207⟩,⟨Z3384,Z7568,Z3384,Z3384⟩⟩,⟨⟨Z686,(R Z5253 u100 100),Z686,Z686⟩,⟨Z1407,Z6298,Z1407,Z1407⟩,⟨Z2427,Z7062,Z2427,Z2427⟩,⟨Z3620,Z7720,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z922 20),(R Z5502 u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1737,(R Z6755 u75 75),Z1737,Z1737⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7281 u75 75) u116 116),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4466 u96 96) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1108,(R (R Z5652 u96 96) u127 127),Z1108,Z1108⟩,⟨Z1975,Z6842,Z1975,Z1975⟩,⟨(R u121 Z3059 121),Z7449,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4966 u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),(R Z6022 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,Z6952,Z2250,Z2250⟩,⟨Z3443,(R Z7595 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),Z5325,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1481,Z6422,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7098,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3666,Z7753,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4267 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z975 20),Z5549,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1770,Z6776,Z1770,Z1770⟩,⟨(R Z2848 u53 53),Z7320,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4530,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1129,Z5715,Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6866,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),Z7495,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R (R Z5001 u100 100) u127 127),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1336,Z6114,Z1336,Z1336⟩,⟨Z2310,Z6986,Z2310,Z2310⟩,⟨Z3515,(R Z7621 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R Z779 u12 12),(R Z5357 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1553,Z6558,Z1553,Z1553⟩,⟨Z2605,Z7145,Z2605,Z2605⟩,⟨Z3727,Z7791,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z141,(R Z4372 u96 96),Z141,Z141⟩,⟨(R u20 Z992 20),(R Z5598 u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1826,Z6796,Z1826,Z1826⟩,⟨(R u57 Z2946 57),Z7364,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4619 u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1169 71),(R Z5806 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6890,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3324,Z7524,Z3324,Z3324⟩⟩,⟨⟨Z649,Z5208,Z649,Z649⟩,⟨Z1374,(R Z6198 u75 75),Z1374,Z1374⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7020 u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3568,Z7682,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z827 1),(R Z5417 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6713,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2655,(R Z7185 u75 75),Z2655,Z2655⟩,⟨Z3778,(R Z7851 u116 116),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R (R Z5442 u96 96) u127 127),Z897,Z897⟩,⟨(R u65 Z1703 65),Z6741,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2682 20),(R Z7253 u75 75),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z272,(R Z4439 u96 96),Z272,Z272⟩,⟨Z1079,(R Z5629 u96 96),Z1079,Z1079⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6826,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3021 57),(R Z7409 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4924 u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5970,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2220,(R Z6930 u116 116),Z2220,Z2220⟩,⟨Z3390,Z7578,Z3390,Z3390⟩⟩,⟨⟨Z695,Z5282,Z695,Z695⟩,⟨Z1424,Z6334,Z1424,Z1424⟩,⟨(R (R Z2453 u103 103) u127 127),Z7069,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3642,Z7733,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4119 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R Z5510 u96 96),Z954,Z954⟩,⟨Z1755,(R Z6760 u75 75),Z1755,Z1755⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7293,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4471 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R Z5675 u100 100),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6848,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z3090 64),Z7457,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4980 u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1288,Z6038,Z1288,Z1288⟩,⟨(R (R Z2267 u12 12) u48 48),Z6961,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3451,Z7601,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z722 7),(R Z5339 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1495 u125 125),(R Z6442 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2547 121),Z7112,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,Z7763,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4296,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z979 20),(R Z5580 u127 127),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1788,Z6781,Z1788,Z1788⟩,⟨Z2858,Z7326,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),Z4546,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z5746 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6871,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,Z7505,Z3231,Z3231⟩⟩,⟨⟨Z609,Z5019,Z609,Z609⟩,⟨Z1340,Z6134,Z1340,Z1340⟩,⟨(R Z2321 u61 61),Z6995,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3522,Z7636,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z785 76),Z5380,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1558,Z6602,Z1558,Z1558⟩,⟨Z2611,Z7154,Z2611,Z2611⟩,⟨Z3737,(R Z7801 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4386,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1025,(R Z5606 u96 96),Z1025,Z1025⟩,⟨Z1833,Z6800,Z1833,Z1833⟩,⟨(R u121 Z2951 121),(R Z7375 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4688,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R Z5827 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z6894,Z2177,Z2177⟩,⟨Z3339,Z7533,Z3339,Z3339⟩⟩,⟨⟨Z653,(R Z5222 u96 96),Z653,Z653⟩,⟨(R Z1390 u75 75),(R Z6222 u75 75),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7026,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3574,Z7693,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z847 65),Z5421,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1612,Z6717,Z1612,Z1612⟩,⟨(R Z2661 u116 116),(R Z7202 u75 75),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,Z5479,Z909,Z909⟩,⟨Z1714,(R Z6746 u116 116),Z1714,Z1714⟩,⟨(R u20 Z2686 20),(R Z7259 u75 75),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z291,(R Z4450 u96 96),Z291,Z291⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5640 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1957,Z6831,Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z7419,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4939 u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1244 57),Z5986,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2237 u75 75),Z6939,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3417,Z7584,Z3417,Z3417⟩⟩,⟨⟨Z701,(R Z5302 u127 127),Z701,Z701⟩,⟨Z1447,Z6366,Z1447,Z1447⟩,⟨(R u112 (R u104 Z2489 104) 112),Z7078,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨Z3649,(R Z7739 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4218,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5515 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1759 u100 100),Z6766,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2813 126),Z7301,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4506 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,(R Z5695 u100 100),Z1119,Z1119⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6853,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R Z3120 u128 128),Z7470,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4985 u96 96),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6062,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u112 Z2274 112),Z6965,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3469,Z7606,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),(R Z5343 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),Z6502,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2560,(R Z7126 u116 116),Z2560,Z2560⟩,⟨Z3708,Z7769,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,(R Z4318 u96 96),Z88,Z88⟩,⟨(R u20 Z983 20),(R (R Z5588 u96 96) u100 100),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1805,Z6786,Z1805,Z1805⟩,⟨(R u104 Z2907 104),Z7339,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z361 71),Z4566,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),(R Z5760 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),(R Z6881 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7512,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z625,Z5054,Z625,Z625⟩,⟨Z1349,Z6154,Z1349,Z1349⟩,⟨Z2332,Z7002,Z2332,Z2332⟩,⟨Z3530,Z7646,Z3530,Z3530⟩⟩,⟨⟨(R u112 (R u76 Z797 76) 112),Z5395,(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨Z1574,Z6638,Z1574,Z1574⟩,⟨Z2620,(R Z7161 u116 116),Z2620,Z2620⟩,⟨Z3752,(R Z7817 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4404,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5612 u96 96),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1843 u40 40),Z6807,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u121 Z2956 121),Z7384,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4707 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,Z5855,Z1196,Z1196⟩,⟨Z2186,(R Z6899 u116 116),Z2186,Z2186⟩,⟨Z3355,(R Z7544 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5238 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1394,Z6238,Z1394,Z1394⟩,⟨(R u126 Z2393 126),(R Z7037 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3593,(R Z7703 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),Z5428,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z6723,Z1659,Z1659⟩,⟨Z2665,(R Z7216 u75 75),Z2665,Z2665⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z868 20),(R Z5433 u96 96),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u65 Z1689 65),(R Z6729 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u20 Z2673 20),(R Z7223 u75 75),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4423 u96 96) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5619 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),Z6812,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7393 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z440,(R Z4727 u127 127),Z440,Z440⟩,⟨Z1212,(R Z5867 u127 127),Z1212,Z1212⟩,⟨Z2194,Z6919,Z2194,Z2194⟩,⟨Z3376,(R Z7562 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z681,(R Z5245 u96 96),Z681,Z681⟩,⟨Z1401,Z6278,Z1401,Z1401⟩,⟨Z2415,Z7055,Z2415,Z2415⟩,⟨Z3610,Z7714,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4071 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z914 u84 84),Z5494,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1729,(R Z6752 u75 75),Z1729,Z1729⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7274 u75 75),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z296,(R Z4462 u96 96),Z296,Z296⟩,⟨Z1104,(R (R Z5646 u96 96) u127 127),Z1104,Z1104⟩,⟨(R u104 Z1966 104),Z6839,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3047 121),Z7440,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z486,Z4956,Z486,Z486⟩,⟨(R u121 Z1271 121),Z6006,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6949,Z2242,Z2242⟩,⟨Z3428,Z7591,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),(R Z5314 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6394 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,Z7091,Z2507,Z2507⟩,⟨Z3661,Z7750,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4251 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z972 20),(R Z5526 u100 100),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1764 u100 100),Z6772,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2830,Z7313,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z327 71),Z4514,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1126,(R Z5705 u100 100),Z1126,Z1126⟩,⟨(R u57 Z2086 57),Z6860,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),Z7490,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R Z4992 u100 100),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1326,(R Z6102 u75 75),Z1326,Z1326⟩,⟨(R u76 Z2284 76),Z6978,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3505,(R Z7616 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z754 u75 75),(R Z5350 u96 96),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u126 Z1545 126),Z6538,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7138,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3716,(R Z7780 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4348,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z988 20),(R (R Z5595 u96 96) u100 100),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1820,Z6793,Z1820,Z1820⟩,⟨(R u57 Z2939 57),Z7359,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4590,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),(R Z5787 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6887,Z2151,Z2151⟩,⟨Z3319,Z7518,Z3319,Z3319⟩⟩,⟨⟨Z641,Z5199,Z641,Z641⟩,⟨Z1368,(R Z6178 u75 75),Z1368,Z1368⟩,⟨(R Z2344 u125 125),Z7012,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3563,(R Z7665 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z817 1),(R Z5411 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1600 u96 96),Z6698,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2638,(R Z7179 u75 75),Z2638,Z2638⟩,⟨Z3763,(R Z7838 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z879 20),(R Z5438 u96 96),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u65 Z1698 65),Z6738,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u20 Z2679 20),(R Z7242 u75 75),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z268,(R Z4433 u96 96),Z268,Z268⟩,⟨Z1070,(R (R Z5624 u96 96) u127 127),Z1070,Z1070⟩,⟨Z1931,Z6822,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7404,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4732 u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1231 u84 84),Z5958,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2210,Z6925,Z2210,Z2210⟩,⟨Z3385,Z7569,Z3385,Z3385⟩⟩,⟨⟨Z689,(R (R Z5257 u100 100) u127 127),Z689,Z689⟩,⟨(R u20 Z1409 20),Z6310,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u112 Z2428 112),Z7064,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3632,(R Z7721 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4102,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z926 20),(R Z5507 u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1743,(R Z6756 u75 75),Z1743,Z1743⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7287 u75 75),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4467 u96 96) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1109,(R Z5666 u100 100),Z1109,Z1109⟩,⟨(R u7 Z1990 7),Z6844,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3060 121),Z7450,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4969,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1279 121),Z6026,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,Z6953,Z2256,Z2256⟩,⟨Z3445,Z7596,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),(R Z5326 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,Z6426,Z1484,Z1484⟩,⟨(R u121 Z2541 121),Z7100,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3668,Z7755,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4278,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z976 20),(R Z5550 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1773,(R Z6777 u116 116),Z1773,Z1773⟩,⟨Z2850,Z7322,Z2850,Z2850⟩⟩,⟨⟨Z334,Z4531,Z334,Z334⟩,⟨(R u7 Z1132 7),(R Z5731 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),(R Z6867 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7497,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),Z5006,(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1337,Z6118,Z1337,Z1337⟩,⟨(R (R Z2316 u46 46) u61 61),Z6988,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z7622,Z3517,Z3517⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5361 u100 100),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1554,(R Z6562 u116 116),Z1554,Z1554⟩,⟨(R Z2607 u116 116),Z7146,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3729,(R Z7792 u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4375 u100 100),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z994 20),(R Z5599 u96 96),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1827,Z6797,Z1827,Z1827⟩,⟨(R u57 Z2947 57),Z7366,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4647 u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1171 71),(R Z5810 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6891,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3325,Z7525,Z3325,Z3325⟩⟩,⟨⟨Z650,(R Z5209 u96 96),Z650,Z650⟩,⟨Z1376,(R Z6202 u75 75),Z1376,Z1376⟩,⟨(R u126 Z2380 126),Z7023,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3569,Z7689,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z840 65),(R Z5418 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6714 u75 75),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2658,(R Z7196 u75 75),Z2658,Z2658⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R (R Z5453 u100 100) u127 127),Z899,Z899⟩,⟨(R u65 Z1704 65),Z6742,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2683,(R Z7254 u75 75),Z2683,Z2683⟩⟩,⟨⟨Z285,(R Z4440 u96 96),Z285,Z285⟩,⟨Z1082,(R Z5630 u96 96),Z1082,Z1082⟩,⟨(R u104 Z1951 104),(R Z6827 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3022 57),Z7413,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z476,Z4931,Z476,Z476⟩,⟨Z1235,Z5974,Z1235,Z1235⟩,⟨Z2223,Z6932,Z2223,Z2223⟩,⟨Z3412,Z7579,Z3412,Z3412⟩⟩,⟨⟨Z696,(R Z5291 u127 127),Z696,Z696⟩,⟨(R u76 Z1430 76),(R Z6342 u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z7073,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3644,Z7734,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4191,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z5511 u96 96),Z958,Z958⟩,⟨Z1756,(R Z6761 u75 75),Z1756,Z1756⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7298,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4484 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1115,(R (R Z5679 u100 100) u127 127),Z1115,Z1115⟩,⟨(R u7 Z1996 7),Z6849,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3095 u58 58),Z7462,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4981 u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1302,Z6042,Z1302,Z1302⟩,⟨(R u112 Z2269 112),Z6962,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3454,Z7602,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5340 u96 96) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1496 u125 125),Z6446,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 Z2548 121),Z7114,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R Z7764 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4303,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z980 20),(R Z5585 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1789,Z6782,Z1789,Z1789⟩,⟨(R u117 Z2864 117),Z7328,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4547,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5750,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z6872 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7506,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z620,Z5045,Z620,Z620⟩,⟨Z1341,Z6138,Z1341,Z1341⟩,⟨Z2323,Z6997,Z2323,Z2323⟩,⟨Z3524,Z7637,Z3524,Z3524⟩⟩,⟨⟨(R u112 Z788 112),(R Z5381 u127 127),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1560,Z6606,Z1560,Z1560⟩,⟨(R Z2612 u116 116),Z7155,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3738,Z7812,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,Z4387,Z194,Z194⟩,⟨Z1044,(R (R Z5607 u96 96) u127 127),Z1044,Z1044⟩,⟨Z1834,Z6802,Z1834,Z1834⟩,⟨(R u121 Z2952 121),Z7377,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4691 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5831 u127 127),Z1182,Z1182⟩,⟨Z2180,Z6895,Z2180,Z2180⟩,⟨Z3351,Z7535,Z3351,Z3351⟩⟩,⟨⟨Z654,(R Z5234 u127 127),Z654,Z654⟩,⟨(R Z1391 u75 75),(R (R Z6226 u75 75) u116 116),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z7031,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3579,(R Z7695 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),Z5422,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1614,Z6718,Z1614,Z1614⟩,⟨(R Z2662 u116 116),(R Z7204 u75 75),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z910,(R Z5480 u127 127),Z910,Z910⟩,⟨Z1717,(R Z6748 u75 75),Z1717,Z1717⟩,⟨(R u117 Z2748 117),(R Z7261 u75 75),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z292,(R Z4451 u96 96),Z292,Z292⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5641 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z1961 104),Z6832,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3032 57),(R Z7421 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z480 76),Z4946,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1248 57),Z5990,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2238 u75 75),Z6940,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3422,(R Z7586 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z702,(R Z5306 u127 127),Z702,Z702⟩,⟨Z1461,Z6370,Z1461,Z1461⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z7080 u116 116),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3651,Z7741,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4232,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R Z5516 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1760 u100 100),Z6767,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2815 126),Z7303,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4508 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R Z5696 u100 100),Z1121,Z1121⟩,⟨(R u104 Z2072 104),(R Z6854 u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z3121 u116 116),(R Z7472 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4986 u96 96),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6070,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6967,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,⟨Z3470,Z7608,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),(R Z5344 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1533 126),Z6506,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2576,Z7130,Z2576,Z2576⟩,⟨Z3710,Z7772,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4319 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z984 20),(R (R Z5589 u96 96) u100 100),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6787,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2908,Z7347,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z362 71),Z4582,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),(R Z5767 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z6883 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7513,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z628,(R Z5055 u127 127),Z628,Z628⟩,⟨Z1358,Z6158,Z1358,Z1358⟩,⟨Z2334,Z7003,Z2334,Z2334⟩,⟨Z3531,(R Z7650 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u112 Z799 112),(R Z5396 u127 127),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1578,(R Z6646 u116 116),Z1578,Z1578⟩,⟨Z2623,Z7167,Z2623,Z2623⟩,⟨Z3753,Z7827,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4416,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R Z5614 u96 96),Z1051,Z1051⟩,⟨Z1871,Z6808,Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z7385,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4708 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,(R Z5856 u127 127),Z1197,Z1197⟩,⟨Z2187,Z6900,Z2187,Z2187⟩,⟨Z3359,(R Z7550 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5239 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1395,Z6242,Z1395,Z1395⟩,⟨(R u126 Z2394 126),(R Z7038 u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3595,Z7705,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z856 65),Z5429,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z6724,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R Z7217 u75 75),Z2667,Z2667⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29245 ok29245)
