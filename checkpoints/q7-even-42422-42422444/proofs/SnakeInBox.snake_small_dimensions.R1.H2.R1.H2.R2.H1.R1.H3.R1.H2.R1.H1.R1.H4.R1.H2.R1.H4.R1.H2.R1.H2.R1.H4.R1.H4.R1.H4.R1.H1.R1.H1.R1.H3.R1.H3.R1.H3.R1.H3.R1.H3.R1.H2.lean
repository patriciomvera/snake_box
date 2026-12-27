import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s14882 : Store4 := (node (node (node (node (node (lf 90117) (lf 3691421747) (lf 1630363545429098538) (lf 8043555121041219354652)) (node (lf 5436088337) (lf 175926223028256) (lf 7986667575) (lf 126455917625396)) (node (lf 1946378261) (lf 5436448843) (lf 3162391) (lf 128656283091016)) (node (lf 15503646887) (lf 745501) (lf 3408231) (lf 936849886690279432))) (node (node (lf 106663500726404) (lf 99517816152213) (lf 1080994218402152620) (lf 1116978477548535836)) (node (lf 29139004465171) (lf 14161584323) (lf 1941693) (lf 128655075131446)) (node (lf 1564823) (lf 62127843418185) (lf 3211559) (lf 1053962166686400588)) (node (lf 828759099600830600) (lf 1827031) (lf 3408249) (lf 6272568601973985820684))) (node (node (lf 73735) (lf 9076653869361651826838) (lf 202317723713616) (lf 94563100737580)) (node (lf 10256777027746147745798) (lf 56630687948871) (lf 17248952545) (lf 131948912148538)) (node (lf 123708011454621) (lf 1761367) (lf 3522869) (lf 126458870415456)) (node (lf 1351106279510458404) (lf 15504007363) (lf 14362001415) (lf 7010483405318030360596))) (node (node (lf 81000833945388945089052676) (lf 12953559221) (lf 2023651) (lf 131952938975276)) (node (lf 10805780629) (lf 13490512069) (lf 3227913) (lf 1008911876090331200)) (node (lf 11611185315) (lf 123159665246360) (lf 3260743) (lf 9150639022727563657306)) (node (lf 7449468971) (lf 16040911047) (lf 119856968712216) (lf 828750302701420570)))) (node (node (node (lf 155659) (lf 3959873587) (lf 131407411765419) (lf 8264952078723155656732)) (node (lf 5570207763) (lf 9445602264933595545776) (lf 2023607) (lf 12214288438)) (node (lf 103914654638221) (lf 5436465223) (lf 3490073) (lf 9150566955237920948296)) (node (lf 12416589991) (lf 1567305452923486236) (lf 3457387) (lf 6051198665889813790732))) (node (node (lf 1409392645) (lf 9002839869819446395028) (lf 62129856929839) (lf 125354795368476)) (node (lf 10182728842672787832836) (lf 15235375299) (lf 140753999085790) (lf 8486484158687564480566)) (node (lf 35736342732825) (lf 16107839688) (lf 3162411) (lf 1117015860944044108)) (node (lf 58827831861283) (lf 15101321425) (lf 3506553) (lf 7231817308207136849932))) (node (node (lf 1122313) (lf 12953526455) (lf 132507192107217) (lf 105564659515436)) (node (lf 963870386017198226) (lf 118210990497987) (lf 3195139) (lf 15301640250)) (node (lf 2886000675) (lf 14967038151) (lf 3391803) (lf 126459138850916)) (node (lf 130304007577741) (lf 8634112179769926238370) (lf 702645109854011416) (lf 6494019607249497178132))) (node (node (lf 11543879812) (lf 12685058205) (lf 1859763) (lf 8634103141776224976940)) (node (lf 6789122479188201341064) (lf 1646791) (lf 3260685) (lf 125357211287616)) (node (lf 15369347237) (lf 1794139) (lf 3342675) (lf 134703329247300)) (node (lf 1450033) (lf 1974503) (lf 131951596797976) (lf 936849887898239002)))) (node (node (node (lf 548899) (lf 12282388643) (lf 1062978719843958954) (lf 10469457948)) (node (lf 10134659219) (lf 9445602263833815416992) (lf 2039929) (lf 109963377180726)) (node (lf 846764701413179532) (lf 6375989323) (lf 3277083) (lf 15301640268)) (node (lf 11879620745) (lf 15101321435) (lf 3408241) (lf 7010429357724455305228))) (node (node (lf 10000343173) (lf 34638307581975) (lf 61030076833839) (lf 136349911810076)) (node (lf 99516339658901) (lf 55530505183301) (lf 135255903944894) (lf 12885426234)) (node (lf 10625756967207516209168) (lf 5839151123) (lf 3309867) (lf 131955757547606)) (node (lf 11544125602) (lf 6913040483) (lf 3416479) (lf 7231844329804901122060))) (node (node (lf 9740205143287027277830) (lf 12416622745) (lf 9445818464107209818288) (lf 981879282807177260)) (node (lf 18143619768329) (lf 126457260597442) (lf 3318163) (lf 1008926169741606970)) (node (lf 12013887651) (lf 15101255881) (lf 3408193) (lf 131957099724906)) (node (lf 8707655931444491223180) (lf 15906676901) (lf 98966247473176) (lf 855785094202769428))) (node (node (lf 9961593105863934033926) (lf 35738356244535) (lf 2007269) (lf 105565196386356)) (node (lf 10404368996933625331722) (lf 1712329) (lf 3244303) (lf 136352327729216)) (node (lf 125906229436549) (lf 52232909840411) (lf 3318163) (lf 5682263782215928414216)) (node (lf 11215908654132681342992) (lf 2040037) (lf 8634103130781108699160) (lf 936849888569327652)))) (node (node (node (lf 1597573) (lf 169328347856916) (lf 15906726061) (lf 109961632350236)) (node (lf 12013723795) (lf 5570601027) (lf 3080313) (lf 119858981978166)) (node (lf 1826977) (lf 7449862223) (lf 3277089) (lf 16643981388)) (node (lf 12416589961) (lf 1843423) (lf 3359091) (lf 7674512144379207122956))) (node (node (lf 11074117765) (lf 7010591510958326464662) (lf 16040943847) (lf 9150593952646429409308)) (node (lf 810731505810817156) (lf 1026930679425286276) (lf 2105537) (lf 1080973869248479290)) (node (lf 15100813465) (lf 14430134419) (lf 3375413) (lf 128657491050586)) (node (lf 26941055131685) (lf 7181459523) (lf 1053936877918584843) (lf 7010456383720266088468))) (node (node (lf 352267) (lf 34638576050203) (lf 679987) (lf 119858310889516)) (node (lf 1261025489527685128) (lf 40136939708425) (lf 3514795) (lf 109964048269376)) (node (lf 55528894275619) (lf 16711950537) (lf 3178821) (lf 8486511200076538052698)) (node (lf 3288719399) (lf 13208400242012121219142) (lf 1026904284635545624) (lf 6493992586751244533782))) (node (node (lf 2214731785) (lf 1581247) (lf 8121147479) (lf 117659824472116)) (node (lf 18143888236565) (lf 129207314768067) (lf 3178773) (lf 119860189937736)) (node (lf 10846928735012479320070) (lf 122060489179290) (lf 3457381) (lf 5903651732698609958920)) (node (lf 132504104607917) (lf 2040009) (lf 774704901707366428) (lf 936853188446388286))))) (node (node (node (node (lf 155653) (lf 3959857203) (lf 1630361895557480490) (lf 8633850931400998748188)) (node (lf 5436219409) (lf 175926222913568) (lf 2040055) (lf 128654940913716)) (node (lf 18143888187405) (lf 5167996997) (lf 3227927) (lf 131954818023496)) (node (lf 126456052375714) (lf 794701) (lf 3457383) (lf 5534689831825006821388))) (node (node (lf 1409359877) (lf 103915996881045) (lf 1957999) (lf 117658213859356)) (node (lf 29139004497941) (lf 15235326147) (lf 140753864851644) (lf 131953610063926)) (node (lf 1826967) (lf 62128917192781) (lf 3227943) (lf 1117012562409111628)) (node (lf 1400875) (lf 1843297) (lf 3424633) (lf 6493929530858903093260))) (node (node (lf 188423) (lf 106115288719541) (lf 202317723713584) (lf 11543199788)) (node (lf 10256777044238822162438) (lf 98530627489893313900199942) (lf 17248952513) (lf 136347495530554)) (node (lf 123708011454617) (lf 52232641372183) (lf 3359031) (lf 128657893703776)) (node (lf 1351106279510458380) (lf 15504007331) (lf 14362001419) (lf 7231844334202947633172))) (node (node (lf 95118293049477) (lf 12953559213) (lf 2023635) (lf 8265123224305089069100)) (node (lf 10268876937) (lf 13490512069) (lf 3260681) (lf 117660629778496)) (node (lf 12148056227) (lf 136354475983000) (lf 3490121) (lf 134702523547656)) (node (lf 4228243495) (lf 15503777959) (lf 125354526933016) (lf 7010483408616565243930)))) (node (node (node (lf 286731) (lf 12282405043) (lf 1071986469458690250) (lf 819740899189112860)) (node (lf 1812127763) (lf 9445602264933595545760) (lf 16577781975) (lf 864791189114060854)) (node (lf 846764701413228692) (lf 6376005711) (lf 3162395) (lf 14362001484)) (node (lf 1450151) (lf 53332690034775) (lf 3285391) (lf 6124985642184786214924))) (node (node (lf 2483200005) (lf 9002857884217955877012) (lf 62129856897103) (lf 126454307012636)) (node (lf 10182836931262867980292) (lf 8338874188302428700867) (lf 140753999085758) (lf 8634058111277509328950)) (node (lf 35736342700049) (lf 131956429430984) (lf 3195179) (lf 125358687682646)) (node (lf 90067113590792198824411146) (lf 15101321377) (lf 3539321) (lf 7305604284502109274124))) (node (node (lf 9739988966106397196292) (lf 12953526453) (lf 16175194321) (lf 109962706092076)) (node (lf 1253401) (lf 127008023060679) (lf 3227907) (lf 15435874362)) (node (lf 11476967587) (lf 14967038103) (lf 3440955) (lf 128658162139236)) (node (lf 103915460010125) (lf 1876069) (lf 85772107743256) (lf 7674611227969055965204))) (node (node (lf 11544002701) (lf 12684992669) (lf 1728691) (lf 100067638165556)) (node (lf 1269787) (lf 13490512009) (lf 3293453) (lf 126456722931776)) (node (lf 12148056197) (lf 6107586635) (lf 3359063) (lf 5460866824533992112136)) (node (lf 62126769446959) (lf 2040039) (lf 136349643374616) (lf 7231916398394055458848)))) (node (node (node (lf 77978150488493595035746308) (lf 819754100241744018) (lf 1071985919098699946) (lf 864776895462899740)) (node (lf 10403094675) (lf 1597507) (lf 25233924214) (lf 12214435894)) (node (lf 1319067) (lf 7449731147) (lf 3293467) (lf 15435874380)) (node (lf 1450149) (lf 15101321435) (lf 3441009) (lf 7231790286609372577804))) (node (node (lf 11074084997) (lf 11437512784544503578662) (lf 13503521126143398363182) (lf 8043744272225569259548)) (node (lf 99516071190661) (lf 11953832472922519257092) (lf 2105593) (lf 109956263641146)) (node (lf 10625756967207516176400) (lf 12470404365078690807826) (lf 3391789) (lf 123159932829786)) (node (lf 15704883371) (lf 7181475939) (lf 3383707) (lf 7305631306099873546252))) (node (node (lf 109961364447364) (lf 16711622837) (lf 974947) (lf 1008900880974053420)) (node (lf 18143619751945) (lf 126458200129735) (lf 3326211) (lf 1117012562409111610)) (node (lf 15235113123) (lf 16711950551) (lf 3440961) (lf 8486484176279750525014)) (node (lf 8707709974640019669132) (lf 9003074083391570215076) (lf 100065759117336) (lf 936849887495585812))) (node (node (lf 1140957193) (lf 35738356244527) (lf 2007221) (lf 109963242962996)) (node (lf 14698127515) (lf 1646729) (lf 3260687) (lf 8043744292016778559552)) (node (lf 1368103) (lf 122610245001371) (lf 3514795) (lf 5903624711100845686792)) (node (lf 11216124835161333678096) (lf 1876169) (lf 8855464059666025971736) (lf 936849888703545382)))) (node (node (node (lf 1335443) (lf 101716973740181) (lf 16175177957) (lf 10469605404)) (node (lf 7748434236364146507923) (lf 5033746499) (lf 2039993) (lf 123157516910646)) (node (lf 1269911) (lf 1712209) (lf 3227941) (lf 981902372551442508)) (node (lf 1515697) (lf 14967070935) (lf 3391859) (lf 8191020978444014092300))) (node (node (lf 13221601413) (lf 9076653869361651925158) (lf 131957436268774) (lf 810742496027377708)) (node (lf 810733705035423876) (lf 125357547602052) (lf 17249018097) (lf 622650)) (node (lf 15101075617) (lf 14698569923) (lf 3391797) (lf 131956025983066)) (node (lf 26941055131661) (lf 15504023779) (lf 12214255627) (lf 7231817312605183361044))) (node (node (lf 614411) (lf 1414164371814629418) (lf 1666396739890462770) (lf 123156845821996)) (node (lf 10268893333) (lf 44535120453641) (lf 3547567) (lf 8043681241621995257920)) (node (lf 55528894341157) (lf 15101141145) (lf 3227973) (lf 8855446081551400173658)) (node (lf 4228259887) (lf 13208400242012121219110) (lf 105563317338136) (lf 6494019608349008805910))) (node (node (lf 3288473609) (lf 1564855) (lf 8121147447) (lf 119858847760436)) (node (lf 18143888236557) (lf 14631395522) (lf 3195157) (lf 123158724870216)) (node (lf 10847144907794593103878) (lf 120410617757850) (lf 3506533) (lf 828750301493461000)) (node (lf 16174817457) (lf 1117024664420122824) (lf 7084324429206577840156) (lf 891820490707484740))))) (node (node (node (node (lf 286725) (lf 3557187619) (lf 130307900137643) (lf 810733699934355484)) (node (lf 1543675923) (lf 106115691323553) (lf 2023655) (lf 131953475846196)) (node (lf 2214830101) (lf 5436448837) (lf 3277079) (lf 136352864600136)) (node (lf 11879637157) (lf 794653) (lf 3391851) (lf 5682263784414951669772))) (node (node (lf 2483101701) (lf 9002857885867424759972) (lf 62129856929895) (lf 119857237147676)) (node (lf 29138736029701) (lf 13624729795) (lf 17249001711) (lf 8043744286519220420662)) (node (lf 1827007) (lf 62128917192777) (lf 3260711) (lf 1026943867054456908)) (node (lf 58827831877675) (lf 53332689952801) (lf 3449251) (lf 828747003226963980))) (node (node (lf 319495) (lf 12416639157) (lf 202317723467824) (lf 1053936877918699564)) (node (lf 14429659287) (lf 98531217785703672605851654) (lf 17248821441) (lf 14630469690)) (node (lf 2617548835) (lf 12618104422856248672278) (lf 3522871) (lf 131956428636256)) (node (lf 97318390292645) (lf 15772442819) (lf 15435874315) (lf 7305631310497920057364))) (node (node (lf 94568470126724) (lf 12953559197) (lf 2023603) (lf 9150566939844758159404)) (node (lf 12416393365) (lf 14027399367) (lf 3293449) (lf 119859653066816)) (node (lf 125906229436579) (lf 136353804779672) (lf 3244363) (lf 134702523662358)) (node (lf 7449468967) (lf 9076870067985174806694) (lf 126454038577176) (lf 7231844337501482516506)))) (node (node (node (lf 286739) (lf 12148170915) (lf 1071986469458690218) (lf 100066027552796)) (node (lf 5570224147) (lf 9445602264933595480224) (lf 16577781943) (lf 105565330604086)) (node (lf 846764701413228684) (lf 7449747535) (lf 3195163) (lf 14630469708)) (node (lf 1515687) (lf 1576312652513886286) (lf 3342703) (lf 6493920523659648335884))) (node (node (lf 4630814725) (lf 9002857885867424645268) (lf 62129856897071) (lf 128653330300956)) (node (lf 99516071190675) (lf 55530236715075) (lf 140753998954686) (lf 9150566945342316298294)) (node (lf 53330676293657) (lf 6107619411) (lf 3244331) (lf 126458199326806)) (node (lf 90068884478223274941366282) (lf 15101206689) (lf 3187075) (lf 828750301761896460))) (node (node (lf 79791760533807327459983364) (lf 106115288703129) (lf 132507057660081) (lf 8043681230626878980140)) (node (lf 18143619768341) (lf 127008023044291) (lf 3260675) (lf 15704342586)) (node (lf 12013838499) (lf 14430036119) (lf 3350935) (lf 131956697071716)) (node (lf 6936768500368374268044) (lf 195719848542276) (lf 94568200896536) (lf 8781415872393642328084))) (node (node (lf 139275) (lf 864795044384964764) (lf 1108019663920054450) (lf 98961147248692)) (node (lf 50031738724379) (lf 14027399365) (lf 3162383) (lf 128655746220096)) (node (lf 15369412773) (lf 6107586587) (lf 3178845) (lf 5682227753418909384712)) (node (lf 62126769446957) (lf 1892553) (lf 8412679151501408124952) (lf 855785095008075808)))) (node (node (node (lf 1204357) (lf 1482805) (lf 16175177963) (lf 105563585773596)) (node (lf 12013707411) (lf 4765294659) (lf 25233924214) (lf 1116992771199696950)) (node (lf 1319063) (lf 6375989319) (lf 3178785) (lf 15704342604)) (node (lf 1515685) (lf 15101321431) (lf 3457393) (lf 7305577262904345001996))) (node (node (lf 13221568645) (lf 11437512784544503578646) (lf 16175194347) (lf 8412697168098940895260)) (node (lf 99516339626117) (lf 125357748953282) (lf 2105585) (lf 13422362682)) (node (lf 12953329821) (lf 14698602707) (lf 3440941) (lf 125358956118106)) (node (lf 15704875170) (lf 6778806339) (lf 10469212167) (lf 936849886958714892))) (node (node (lf 106507) (lf 12953526425) (lf 974899) (lf 1026915279751970860)) (node (lf 1261025489527685140) (lf 1646665) (lf 3449251) (lf 1053967664244621370)) (node (lf 8338730055520019054755) (lf 15101255833) (lf 3522881) (lf 8634058128869695373398)) (node (lf 8707709976289488437388) (lf 1892455) (lf 83567984459800) (lf 828750302432985110))) (node (node (lf 2214731789) (lf 35738356211759) (lf 2023543) (lf 12080218164)) (node (lf 120407060603027) (lf 1663051) (lf 3293455) (lf 13422395464)) (node (lf 56628540137507) (lf 122060489244874) (lf 3391845) (lf 828743704423596040)) (node (lf 12953460909) (lf 2040049) (lf 8634112137980363456536) (lf 936849888971980842)))) (node (node (node (lf 1597587) (lf 103915996995749) (lf 16175177901) (lf 1026906483658948636)) (node (lf 1220629) (lf 13356277955) (lf 2105581) (lf 125356540198966)) (node (lf 1564827) (lf 62127843434569) (lf 3260709) (lf 1117010363385823308)) (node (lf 1450121) (lf 14967070935) (lf 3252619) (lf 8781316788803793485836))) (node (node (lf 11074183301) (lf 9076653869361651925142) (lf 1974385) (lf 98967589650476)) (node (lf 47832447000599) (lf 125357748953220) (lf 17249018081) (lf 119852807847994)) (node (lf 106113677893785) (lf 14698569875) (lf 3424565) (lf 136354072559706)) (node (lf 24741897609229) (lf 15772459235) (lf 622599) (lf 7305604288900155785236))) (node (node (lf 1155085) (lf 1414164371814629402) (lf 2023669) (lf 125355869110316)) (node (lf 10268893321) (lf 44535120437257) (lf 3178761) (lf 12885524544)) (node (lf 55528894275589) (lf 16711950489) (lf 3162439) (lf 9150593986731289870426)) (node (lf 3154468903) (lf 13208400238163494748198) (lf 10201169944) (lf 855785094336987158))) (node (node (lf 5435957257) (lf 35738356162593) (lf 7986798679) (lf 123157382692916)) (node (lf 2214830107) (lf 15705137346) (lf 3227925) (lf 125357748158536)) (node (lf 88859811120685952352403462) (lf 794715) (lf 3539301) (lf 882806691161735176)) (node (lf 131954281685164) (lf 1925227) (lf 774704902915325980) (lf 936856486981271620))))) (node (node (node (node (lf 548869) (lf 3557187603) (lf 131407411962059) (lf 98966515908636)) (node (lf 1812111379) (lf 7121298999747529801888) (lf 2023639) (lf 136351522422836)) (node (lf 88521223397525) (lf 5436465227) (lf 3293463) (lf 8634058121173113978952)) (node (lf 1368229) (lf 630813) (lf 3441003) (lf 5903624713299868942348))) (node (node (lf 4630585349) (lf 9002857885867424759956) (lf 62129856929871) (lf 123155772080156)) (node (lf 83417800140907063963435012) (lf 14161633475) (lf 16040845503) (lf 8486466144289054965814)) (node (lf 1318945) (lf 132506252353737) (lf 3309863) (lf 1053965465221333068)) (node (lf 58827831894059) (lf 6510223393) (lf 3473785) (lf 7010456379322219577356))) (node (node (lf 581639) (lf 101717107974297) (lf 16175194349) (lf 864785691555921964)) (node (lf 118209782161559) (lf 98531217821735768159698950) (lf 3162371) (lf 15033172026)) (node (lf 2885984291) (lf 12618104419007622332438) (lf 3359035) (lf 136354475212896)) (node (lf 97318390243469) (lf 15772442787) (lf 16107044875) (lf 6493992585651732906004))) (node (node (lf 10470137988) (lf 12685058221) (lf 1859795) (lf 8412724198492798189612)) (node (lf 12416393353) (lf 14027399367) (lf 3244301) (lf 123158187999296)) (node (lf 12148121765) (lf 136354475868312) (lf 3277139) (lf 134702523744288)) (node (lf 7449600047) (lf 1892581) (lf 128653061865496) (lf 7305631313796454940698)))) (node (node (node (lf 548883) (lf 12148170899) (lf 1071986469458493610) (lf 85767007715356)) (node (lf 5570256915) (lf 9445602264933327044768) (lf 16577650871) (lf 7896071254737473241142)) (node (lf 846763051944411276) (lf 5302214727) (lf 3244315) (lf 15033172044)) (node (lf 1368201) (lf 123710025195735) (lf 3375473) (lf 828743704692031500))) (node (node (lf 9463472261) (lf 1499191) (lf 61030076833871) (lf 131951865233436)) (node (lf 99516339626131) (lf 55530505150531) (lf 140753462083774) (lf 105558217064506)) (node (lf 10625756950164750401552) (lf 5839151171) (lf 3260715) (lf 128657222615126)) (node (lf 129204227498147) (lf 1153045214564843680) (lf 3219847) (lf 7010483400919983849484))) (node (node (lf 9740205138888510980100) (lf 136902151184565) (lf 141303419117745) (lf 11543347244)) (node (lf 13745439023113) (lf 117661167575234) (lf 3293443) (lf 16107044922)) (node (lf 11476983971) (lf 9076798001593970114710) (lf 3375425) (lf 136354877866086)) (node (lf 8707709976289488486564) (lf 195719848542244) (lf 8412490000317058220056) (lf 828759098391920660))) (node (node (lf 385035) (lf 1564735) (lf 2040053) (lf 12080070708)) (node (lf 10404224881745549475850) (lf 1646789) (lf 3211535) (lf 131954281152576)) (node (lf 125906229502117) (lf 6107521051) (lf 3277151) (lf 5903588682303826657288)) (node (lf 62126769446929) (lf 1974501) (lf 8486529178191163850776) (lf 936849888300892192)))) (node (node (node (lf 1335429) (lf 169328347856932) (lf 15906726117) (lf 8265006121918684200988)) (node (lf 14161191059) (lf 5033730115) (lf 25233924214) (lf 117659958689846)) (node (lf 1564833) (lf 7449731143) (lf 3244321) (lf 16107044940)) (node (lf 1351817) (lf 15101321431) (lf 3482023) (lf 7453151215494289850380))) (node (node (lf 10000375941) (lf 11437512780695877238806) (lf 16175194343) (lf 8412724189696705167388)) (node (lf 702645114753925252) (lf 109964384813188) (lf 2105569) (lf 981894675969933370)) (node (lf 15100813469) (lf 14430134467) (lf 3178801) (lf 126458467762266)) (node (lf 1417261) (lf 7181492323) (lf 10469212171) (lf 828744804740546580))) (node (node (lf 221195) (lf 9150449853405433594008) (lf 811059) (lf 117659287601196)) (node (lf 1261021641035644936) (lf 44535120453701) (lf 3482023) (lf 1053968763756265530)) (node (lf 1351717) (lf 14430052505) (lf 3547567) (lf 8412724223781565628506)) (node (lf 3288719403) (lf 61029808136231) (lf 10201022488) (lf 6272631657866327261206))) (node (node (lf 3288473613) (lf 12953575607) (lf 8121147495) (lf 1008905279020564532)) (node (lf 1286173) (lf 99739700883462732043010058) (lf 3326223) (lf 981894675969966152)) (node (lf 56628540203047) (lf 122060489244826) (lf 3424613) (lf 828744803935240200)) (node (lf 16174686381) (lf 1974473) (lf 6715389547731715719196) (lf 936849889374634032)))) (node (node (node (lf 1597603) (lf 103915996995733) (lf 15906676909) (lf 1035913683047907356)) (node (lf 29138736029715) (lf 13624713411) (lf 2105533) (lf 126456051843126)) (node (lf 1826971) (lf 53331750395977) (lf 3162407) (lf 1026940568519524428)) (node (lf 1515657) (lf 1827035) (lf 3375481) (lf 6051207673089068548108))) (node (node (lf 13221666949) (lf 9076626847213796245654) (lf 62129856716849) (lf 100067101294636)) (node (lf 10256632912558071889926) (lf 56630687899719) (lf 17249018049) (lf 123151745384506)) (node (lf 123705863938201) (lf 981902380672499858) (lf 3473717) (lf 125359358771296)) (node (lf 26941055082509) (lf 15772475619) (lf 622603) (lf 828750302298767380))) (node (node (lf 80999653353768227677749252) (lf 1414162721943142426) (lf 2007251) (lf 126455380754476)) (node (lf 88520954912905) (lf 1477224663142137864) (lf 3211529) (lf 963875879145537600)) (node (lf 10773348923200854310916) (lf 136354475983048) (lf 3227975) (lf 9150612001129799385178)) (node (lf 4228243499) (lf 15504007367) (lf 117657945423896) (lf 936849887629803542))) (node (node (lf 3288604689) (lf 175926223028272) (lf 7986798647) (lf 125356405981236)) (node (lf 15944730714125) (lf 44535388921925) (lf 3277077) (lf 126457259802696)) (node (lf 12282290339) (lf 745549) (lf 3359079) (lf 891813890416492552)) (node (lf 1466419) (lf 1630363545429098570) (lf 94568469331996) (lf 936857586492899398))))))
set_option maxRecDepth 524288 in
private def p14882 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x120432a48b3897212b23f1c4d708811ebe1d983ce8f4f1ebc3d347c188f6136a3d7c8b30f8203fc3d747a78f4e1f8a26dc235092e136c2d5488588e622123dcc149098d1e9e3dc81030f4d22ce07c80fb0f2105460a8815308d922c602c81d709e90b8e14e82e2915f022c41e48ad816608b20e2c1c50297052c0d840338066014a455c3b31019202e405849491530dfc38a48a78886229626b85a6914721e4404455d8aba0b0a275c1bb00be13ac42d48a180f6012a44fc08501161e1226fc4c909bd20f6021883c913b12dc254489b841609a41134899875e0d6c194489787620f3a44ac0b1044d224e0b3822491230cd41bb488f882a128a25dc2a505a10af625d84a2856b0ad400c82bc911b00ec14f82b68387150410b405580aa01640e1488b82de08aa444c26102da08b2443c4c10945221613084a29107082c1144881877a102a43fc1410515130e26181fb052121f626184a288ab086422a849690f704dc1d7487990ae0a0243bc127075d070e0f681c290eb095414848738406097a438c05b00b2100a2c3c5a30b0d0a260fa828888070ecc20142e1853a0b8416740678076019a434c3bf081515762ae804c90c70cd41ba40bf846202fa41fc335071e0dd22ccc4170b3120e6178832a905f0f1c43445b384d208922cac231010a165428280be8b630a8c15b438b839201a2097c38b025d147e0a285710a3e05e22d7c20b04490b8e17182d08b5b121c25b83950959103e20a8435081d113e227844d0945071e0e380688b4b0964077451b828e06b428d815e817702dc05d80950449167614a82c28b330ef4208459780be029c27e84e689c31384097406180c20e0c097458d8aae20e20e8c0a909fe13320e6c4870951072e0e884a10399042601c81cb02120192151c2a3054211b22c5c4b7090e0e54254451b8a3614b22c4c34d0b070ba4169424181a221ba11cc23908ca09022bfc045105d06ae02c81aa83e7076c0f9457783c6218a295c1dd0a55013e020804e80970104025404d80820132077c05701dd05e60228178835b01640d640f180ae03c2162c0470589017e02a805e8587011c16142c7808e0b1a0bec04502f9030e02180c28183010c06042f780b60bda030c05500c115ce2d285768a6716c429944cb8b3a132a28dc59d0a3513f62ce84fc8aaf16b441f44c78b5a131a2aac5570aa915062ab85408ac715cc2b145798b2e16222b7c5970b0515b62cb857888b716cc22d454d8b6615fa199c54d066515a62a6858c89a7162c26945678b1615ba28cc58b0a3113262d784c888b7166422d43898ada0e22199c5690665134e2b383328027134c00944cf899e004a266c4cd0025132e26580128993132400944c7898e004a2cac0450b2921be04580bf808602fa114c473045108ae239822a87a711c41e9422788e6089a116c47304590896239822490db0a94167486b896e128a434c3c50041219e017806690cb112c297c3ad0655144621a850b896a12ba147c52f0a210a1e147849f050d13ce2d6850a82f701140bd407189e601c227fc58b09fd15762ae84dc8b2b07742ca44ed808201c427685ad09ba013c002882e907b01c441e80c090c7015c43144e584621392431c08b0462212a27bc4f700e1218603884ed0b5a1374027485f80820344060483f89da01c2417c82f02f5166e2d8859b08b515c60208570906f0a741674051808201422b8c0250095149e068807903b213920f9c27d03e5139602084e50ae2149c0bc800d000a20da272c04109ca141c41f44ef802601c427784c88a6315c4298423b824208ea2adc59d0ab5217642b8282835709640d5485b80b206aa2a4c5b10a9114be2c5852e89d714c42b884ea90b3071c42048578b46154a42ac531002615c426745a38b4a168a27ac4f500e1214e1018218904f209c10b485182820a32427c203042d213608d823c89f713ec2d784de8a5316b429445238b3a148a270c5170b3a1382425c04300e220f406145398a720972424c8270929037e01880de908300e4032452b80b201140a48841035a14842d7852a908f05041484845808a2102421c02f00c913c627880708abf16742af4841829205ea41fc04b000602fa41dc83b00e1140e2ce8502907b140c2ce84f0907713cc40a80be8a8f012c038854709b920d62c585108a3f20d428f450d8b5e14322aec5ad0ab913be2d784ee9073145409745058a0a162c2924837817e012c280c501106b16b426e4833805e01a2268c4d10a4d20c60a083ae8b0b16c42c2482f8a4e01c426884f48b2b05240bc41f183e201c429b85478b5a13b22a2c10d021600dc03444d789ae165226dc4db0a8914e629c8546905b11dc2494825904a151a415c2031053125c10c88278b4214ee2d8853a89ab168c26a855304fd153e2a785438b66150a29cc5b30a71199e10082188cab02f411a45098cce0e0c32a44d989b21422412c5b30b3d15ae2d9856a8a7b169429e4823803600741e4482183de04ac141481f8566004c2ac85ad098d207600a801d056d206e15282fa903312e440bc2630945037e06f8052902b162c282433f812e0cfa048c091016d204e14f82fa90230a74168416582e20594010480f84ca128a0a7c14f0361203624a83cf101716842bac5b10ae9202623d8496900f07b42224805841209c412d4803829e060a400c1ed0381) (q (ReplayFast.packedGroup 6 0x90a4b4c2f906e9090e12185ae90c70e6c4314861808221820a9c1b30362054c2054967877a10324a8c435081922960bb83da9077080c12e48318a92096a2aec8a50929137e101845a809f137c0274233841209c4119452584d22542007c4c51061001e021883a800b1494271804b000a05ea001c0d1000e0b6c40a885f001e000c2ae48af80ae22ba3bdc4b70ef5259601f881d016d224e133889292c7108c220496184ce128a15bc03f056d257e1cc83ae92bb080c05188288ef70e441d741db80ee076a3bac17f02a914161328141022105c61ba811f06f505960b88164838306940e0438f871e224227dc4fb0ef614143ba46d1837209fa35ec6bd0da20dfc35f46bd86fa0e0c35e433989160ce24a6c3830db903d607a894c918b0cd4462495b853e00824acc08501810a9e15382fa82cb09a40b2495781e60dda0b2c16512a602bc1134955815e00824a9c20d041e00823eac0450fa908ee11d823e92a302c41164239824a048c11c494f81e60dea04ac095012e11b23fec49b0ff9253619e837692970cec17e4949876623024a3c11b021525161d983fe910b108444248eb82b620f647584571079250e32c88a986fe193a33dc37f0cf50a5e21282968e7322a439c4941830e08fa49fc24f0515246648c873c87870e0c34943c1891611b41e083c2907b20f41e7493d82c605ac01044c384aa130a41ec56d107922c60eb88b08f5711ec3d542f786260bda49ac4b312690a0e0f6828292770df432c4939876610022bec20102b615f2388c3830e2124de483864e926b0fd449849338d3a178c05e872a9263108425146398c721d0a497c33711f1225612888948b1f07b4221454d8a9a163a496c3830ce91c663a383830e3124ae1c18714850704b4141492980d2043a493c017003e0ada37dc6f507061bea492c1ed09a9242e23d84770d3d1f8e1db842508011d7608b810a8e4b125c347c47b08f21a3a391c49d09551c862d383210fc5198e331837f0ca519de259890a8c730e0c1be87208c4318841bf837d0e5118863ae83830e45185e30b8621070618e230bc387070a1ca2304c60907060e1430e46138c261b841c386168c270e0c1c286128c131c941c386368c0b181433b83870c1118161c183850c09248e1bf861a8e671a4c1bf86988c4f1ccc1be83810c4d1cce39983850c49135626a849492431b941bf86dc923f1cdc1bf8712923b1cd41bf87109237202c1ab491986fe1c6248ac91506fe0df438749178e260e0c3a049158e1a0e0c39949138cf60dfc33a47ab84021eaa488c675070e181a486c2bf121a125a487c54d0b3d24362d3856f07b120361d884771019209e41388089217120c2544909870e1c42483c15b120b080410b48d5854e2352481c9010c360e0c3134901870a0e1c38748ff8c620e1c38c48fd8dba0e1c30a48fb83d2073a154c2a90791209e100882691f3121c23648f784e2228a0f9c4b303e521ce07588728173007400c80b891eb11bc25e84a290bb217424b48f3896e231a478c31b088123be1db84770f5523b624283e491cb11dc472859291d7209c24c48578b461262289c85705050cfe19f846c86730ce423642bd88de0af2260c4c1075d13a622e84a2852f0afc1ec41f3890612b20edc1db09d1001e03e800683bf0a5c28941ab83be06aa03fc07f03e5225613488949113092c44444eb897213aa440c4171101091e0588246919312d446448e980ae016443948e786920b82275c27709d523962c3849691c7034427248e1888a237e4528498809b140402648dd8736224246dc4b7095905e60a281e302f10f0e1e1802091b30f8416847b384d613043d948a180462282465c4770762232c24a48b190b614c445848d78686030242bc857093121260f68282908b12cc25144e180f21382293c2310a4d138606884e1009520f62d384988ff705140bc47e7834a20123eac07b03b2155c41e84dd0006012a3dbc1dd10891ece20e84a28813212433341b5881206d23d5c49308b6167a272c1e309c91de616c87fc8ee71dcc3f380ff0f651dce08180f90f5515fe0a2857e8ee30b541af427384e6096a3b7c3b107991db63b687730ed603ec3b8476d8eda1dbc07f87788edb040c07c876c8eff1dfc3bbc2db05ba1fea2b0c41f0945070e0e188968a0b03343bb44fb89f6034406987b689f71efc06787d4818705f428280c2858713ec025400789c6158416d82c3000e01322bfc1d90afd153e2a782808ab7119c2358154805f00bc0294513860e0bfc17b82b30ab61592275c489095513a612c81bb09d203bc001800d09d513a628988350a6213a40d5800500bd13ae0eb84ea89eb010c27a48d5855211b215dc03f0575234e096887990f21262467c73b119e11d419a83951122162c41f835102360d3c46182a508720bf2203c40711a30aa417e473b8e760dfc38b48cf88f21cc2466c67f0c52028c2f148cb8b4215d41e648c9886e231e24284a8918b123c2364817898a205a1abc3b30799031e063848f06ae230a123c247113522ce24482771165230e19a837509760d3a460c2b107992146250849d10a1151625085448b2710941db83fe8ae715cc2c9457d87660f3c0e1c1c30af922fe0b3822c917b09bc25548bb84c2089245cc32108810a6e14d84ee916f0fe41b048b582860a4232ac15b109d14f629e884e8903) (ReplayFast.packedGroup 6 0xa32002c03b12b5000e1de83d2800305f400082d5000a1e6400680030f2a1c7c3c582dd0f260b8c17088e707aa0f841a0834d0f361e743c1807f0022079400588af0f2204743c24001800a1e64006800106161e6c00382410ed5001e002879900020c1c3cb830b0f36000c3ca82eb06910006000876b01ce00043b580030f2a0bac0028799001a001c004871f0f1600cc3c4857f033100260028799001a000c3ca871f0f16016c02b806f0f2e1e14152811b023a1e0c3c8800b06820b3a000c0150f0e00143cc800d0e3e1e2c0218057000200243c2811b023a1e0c3c880d1009a02fa021c0150f0e00143cc800d000e1c7c3c5824109da1e6c0f187910242047414a87830f0a227c02884e301fa030200ac0050f320034003871f0f16067c08981170ed61e143c8805703c613b2006c07d02f9001e0be83d500061e5400a800d05a212ec14e87970f26016c00340158e3e1e2c0f181770f220a541628042801b000c1748794800f009c4304003800a1e640018783022a1e1c040830902361e1402b871f0f160114090879103c6048c3cd83a5000e1dac16d80710ace0e341b483710f2e218440980270f25001e38f878b008a00143cc80030f0604543c380810612046c3c2805702421e440f184f10a46157c17980dd001a014c1178035002a1e4c1a082d70b39000e002879906121c7c3c5804501861e1c040800306861e6c092811f0f221e1444f81e30462015c27880070a46032c068876b05e6003638f878b00660032001c0050f32030c3c383090102000c0be40c3800a1e64184871f0f16067c0898119022e1dac3c2879b0f2201f41a1857680ff0c5403f8794801b05e43c4400582fa1c7c3c58045000a1e4408b8121023a049414a87870f061e1444f879b00f2015c00680c30f2a01fc097881510be1e3c1a0819b106e1e343c981d9004e151a097c0050f2204943cd829502421e0c08e889f022e1e1c03c800d01861e5403f878500ae1c7c3c5804509c615c43c4812f00e101fe18c83110f3a01fc3cb412f8e3e1e2c0ec82c6818700143c8811d0f0a015c08b878700f204943cd81210f06227c14a871f0f160c541a188d70faa20543c684e30ae20c4a006c2d505da0b9c3c98795004e013446b4005800a003203fc2a511b1001606181310f0604543c3807902361e1402b81230f3609f40028133074620e438f878b03c6011421e844b00fe1e740978536800b030c0988783022a1e1c03c811b0f0a015c091879b0e3e1e2c0f180450a2a14642ab8005062a0f540f38794818704c43c181150f0e01e408d878500ae048c3cd871f0f16078c02280cb00221e74178878f08960cac24d83a3062e1e5418a80710a32066c3c6827d018504c6098801101a21e7417888650f0d04c638f878b0462078c18681310f0e01e4293851f05c90c4e0c98788861b141c268871f0f1608c4272817900f60b963c482c783261e32162c50100a10a5608b81210f0e03443c142418e3e1e2c091812502321e0c3c888e30f0d079e188879705ca12ea0bec19f0ed504c608a81130f0621bc3c24043822e048408e878700861e0a061c0fd02610046120804100221e1c08a81130232045c3c187850f361e4438f878f0f1605f40cd80c3061900463c78011031a1e2a008c0cb048203443c1878f09360c5c3ca8079008204843c881e702361e1402b84f10a46157c189801106820d9416a82ef052a0b12008c011058d0c5e174834d06c90c4e1ea83d70b121e52186c1e700ae13dc2bb856906820d0c219879507aa160a120c31706320c3418987950f361e643cb82e5069105f621e819b0f1a10fc3cc82f10a5d030e03d878c808709043c2400d8f1a066c3c7400b808608c400584f11096148c006817c8017002400580c2852b0a543c941998f1a06643c740e781ce1e3a38fc18d0f1d067e0cf878e8c3b0eac1a745cb8c3a0e0438f43dd905a243c1ee44fb89f6172a1eec3b107b91e7e3cf81bd03721e8a3cfc79f03761f623d2c7a70f9e1e943df47cf84fa1e943e7451d89fe1472097c3190aad030640a88350a32030409780f08f8f0e1c38947ad90122094402430f837a06ec3e3429b861e0a6a3b9c7730f59263e00f801d042526360b38524857b107415e45598c220e1436342198d8a0e04308420784ce059c0e741cd87360732050c20701420862263c3e507f5115e22b821685670a6426380130ab20ccc1bf82b293170ccc0094011802205ea4c4c1830341130e0a184c2930f1c4439f49858406069412f498384e2201413f88fb834623ea167c2eb059d0d261a4886c851312e413182770511096e137825a917b09fc21188bc930301ec2b8497f887213aa4bec49106cd25ee24383a109591f9619a82a6840b081410c47e1894204323d2c7e50fc21e924bcc2450b5d1f9608187a48f6312e413c84ac8f531ea407f80f90f611ea63d481030fc91eb63d687948f7b1eec07d87c28f5b1f1407d87bc8f4b1eb407c87a48fc303fc3f049778aba1112286c50d01e118061bf860092eb0994086415182a206c24b9c20904b907c602c81d7037207c2017c3f9005d25c608a810a802b032400a805292cf105c4b3496f8086011411b4959805e0682281c50309960cbc4ac496d87220dda4b5c13d04ca130a468c11b069d0dee23388d106f515ce19082b1088215cc1e6424384c2))) (q (ReplayFast.packedGroup 6 0x1be2181c0b306cd0bfe03b896900410b861c8889c810f058c49e83c5010d0b0e1e282fa801b068c006429786ca121c17042958872231a149c419094509661df8439081a1274463421d822604420edc0b512a907163908492837b0edc14b41bb849a09842628143051505be0b781d483571314132884682ef03ac176414d884a163a0a4c1eb00f504261b6898a820709c4368880480f711dc212829480f301e403d885c81ff107400a40f984f205da077c187098d034e0a884108193032435983230d71032618f83250d8102fe091812103e5029e213831d0881017e212805f0881026e3f2886c81330cb4372408788da01de19e8076810b04fc05f40778676008203ac3870e2d01ce24a85a10b0a0a540dc840080db15d42c283570606164a035c14903ba06b2032c267117d018619e809a80bf0bfc1ff4057905a161c3f14051870e1862014c0290f921f3421f87ca80530c3c00040238fa60854028811b0fd2021c011826700be220c03687b5005203fc02b81150fde034c0cb878080bf008c1338051042a1f4c0308099045201b43da812102361fa407f8029010e017c28784fd0155017e08d80650fd1015e05384f909e6017c3fb81c500ad017e014807700d606ec02f406180a2046c3f487d300c203e41a140618046127c028807301960182039c0c9024225ea030c02304ce1f4c028811b0fd2021c10a8061045201b43da8029014e13e4279812100cb052c07787f904b21fd2030c02304ce1f4c028811b0fd2021c10a821d041a1fc401580a709f213cc0d8805780ca1fd2011c7d30046014408d87e9045a089c10780610fee21640e281850f6a1fd43f9802901fe05240228057052624f202bc08700ae132c28780658b4a0192035c08701fe165a030c05100c2019609087f880c308b43e9805102361fa445f806d0f6a03fc0ed805f82961fd2028c05f00a208b40b3806c80a301ac3fb805f00c21f7c01182670212210c3f8878100a2044c3f4806513021374294807b09ca1fcc0a787f5028e06e40d5406b80be01843ef80230fa62164116822904ce083442181b100a21fd408b87f90b2a062c3f9405f80c2008c3e987b500be1fc411682291106099c130820d02261fa407f81b10fea06f42fb85f90bf609c4032c1170ff1017e0b387d300c21f7c02f87f7038a06143fa87f300ca045c2ca87f880cb0644028405f82961ed43e98061042a1fd402f80ff02261fa202fc1bb00ee1f4c01487df010a017c27384fd014e032c02882f3006501863e987df010a08543f780cd00ca01843da406580ca099c011806a80db008c42040658fa61f7c3f78023042a08b403687b50072059c032406d819a0214030c029020601d405384fd09ce145c030404b87f20d8a011c34b04d2089c107822d01ee1f4c10a87810082008c03987df00a2021405384f909fe138c02588a100da1fdc0e281850fea1fcc1a6893c80e7046c3e983490fa61fa40438057004601041348227041e08b40a680f7042a029c27c82c300e601ec3da87f7007206140e280210fe61fd41a6c2930f710b0e3e98215004603dc3f480870586029a1a5c269032e08b21a4c0d3068704543f7432b848a226a18cc157109d0c5e1d888c0862306bc1e38774861b18dc1c08756861310e443442e3822e25ea076c0ed05c609ac31342418706187a076c35506120d4c1718267093e0c3412080ed04de16b2076c3110bc217ac2eb80ed1076215c2a543118252028c188831387021cf2188c2810aa2154c29d85a308a9090634385d1090e0e54256812904810c3613582e30617248c312430985c609ac13382630c2a127c33886e50bb61ac40518487072a12b410180ed10a609bc29c430788ee0f72176c27112e50b8e24f82e285d71f443f680cd0fb90b9e43381a085cb075c28d42e387362374243811d09590b8646182dd8696046c44841cd886a073216dc25113190a261248288857310544a8403b80760a7c15c42cf8efe1ffa163c1eb085a110a162c27105350af6124817680ff02f403f4177897205da14ec26b05790a6e1048480852b229c24a41e785ae079a146c13f075d09f62388560848309bc43c41e787620f620f2c39d12ad0766244823a80bb01743cf87a082ef05dc25641bf84de12c2001c4170005067e104859a818f0e6c063419982b615d429d8457079d05f638182b10e2d05e625f8261127d05de25c8119051504ce13488f480bb01743cf87d7037e1f6a00dc017003602da098c485095904be08680370215016e02d829a81cf06943f140dd8726255a068c2510a4901be0378914819f04a443c406f80de11d425b80c1873212a205fc26b021501fe24c80d509b216a203ec267111501c6133816712f101be03880bf086e01bc48a847908f601f43aa807f0d5501f623d80c100fa1a641ca88b3124101f6060847908f61a943798277019e010c03e40cf88f211ec12486a48183108c06080c38636237c22040c1884603041ca847908a612642d085a70b0a135c1ff844106021c6a060c4b708ea236c1d7826f018102fe23b80bf0eb103060938878817f11dc23d86a908f21d4c03fc27b0b5901f631983870e3501c623b84390e6d01be467875a80a31f7c3e980cf0f0101360c5828680871314132887e802b11cc4b04011884a1102006c42312cd002e4a380e88013099443e400784ca) (q (ReplayFast.packedGroup 6 0x7bc022817511610aee16286ce81071244041836483e31bac37781bd0db1020e0e286e307ee1a3c1f986eb0dde1ba424985a70ade0edc21283db008a135c008807b0106015c0f181f1115508c623984d0825710942c983010881035e1c2866880ff02f403f80d7025621820f1c3b7085e0b041ec41cf876e10c445241cb8b4214ec2cf890503c6199a06cc1cf03aa200c4ac40cf8252033c11880d882e70edc02b842500f6068c1ed81e9039605cc4ac41e7884a079c008427b896e139a0e6c4650575023625a81cc80b712dc13d404f811a140a020c041009d011e023805a837b11f40de416582ca147a1dac9490ce90e1608186d486fb1f9c33641e38056150c100896f03c50ab615683b507990b361908806814f029c166825111260b6c232890305760c2a1b8c2b10d26177405e870a8587122c23482c312a50b361f683e9059a0712165c2cb12290aee235851112d90a8e15182ba85c30ac42ee42cd89220d9c25b82e3056f0ca427340a787ce029a0eec2a3056d029e1f480a6838f0ac435d40a783ba029a0bdc02d02f5029e0e380a704771bbc35187510cc2140436741dd841612340ee4181830208ea161c2cd07c908661b880d0814f1214053820b03bb0604122823a814f029c0e3c4b91109030e1be83850c69029e061848507da01440e382c3014e1a840ee839105c2143446d84230636047422083790b220bd42a48585128a11da0eec1dd0d320e0430640a788f6124c2d384d7014e0b84226850c814f12dc1d180cb014e077613480b1027e10cc08540a788f6124c2d0854908ee086410480a70dda124c2d083b30132166a053c20908f6124c2d585550b3e150c2d384d70b4215243d688f704e20bb4077896f0466016413f80fd0c0607740f780a70b190b0e06183ed0939071e06181c587da12aa077c5ab0aaa169c26b81ed117a163a061c0c304a203bc13081c681df030c1aa83ed01860944242805107aa12441dc889501a211a428c82cd078611ec07784930846169c0e284d708820c9437086c70e4e140432940c387da25f425b82e30b16108c1ca84b701860eba12fc2090fce069412f82c30dc914a634d85d30d1a0a0c31f44f189e218e40d286bc8597121416583350a51026604c86e28a1b0e443bd8507822e236a1dcc5070c4e184c2ac847b06d209c41048495114616842cf85490a862014176850d0465078e04f817b8a8602f42408237028a078c0bd852109920ee4197845a81e703cc187452f92561d0a0e3c48701f100e601c81c68a530e6c468889086170c2c1c383810e1911b631683870e29098e13181f508d910ee21d858a8a1b1edc11a80fd01161434290452782460484256451583ca245223bc6c90d3a1d2c32e87e70dd1106e23b85148013106c23880088a4724b433e43c387861a6a28cc51f02d6058c28c451f84d216cc11680b512a5146613481db12a6089a28bc693070e183228ac47908f61a9a288c3910a2113964158497013a1684085854909c9144608e88da8a1f05b4068407580ea18ba283c69b070a1832280c1a50f5913f621d82e089f30dfc32c44f784d609f2279c833022113c649d866289db01a43f04039807200f408844e7872a0eba272c0eb1309138e262880e89bb05b44bc416f883e05ba268c269110d09061208740812b208c04a427b891209ec1cc84ac898f242431444bb8f8e18aa120c385048112c609a826501e604be097806912e9079619a81e4895712441b2449d89220d7a1e0c74507061c5a19bc3370781126e00381e912ed11b612a845488af199c3414007898a05040034455898a22d2200c40110d1054621a841502a10dbe0d2893885870dbc201415182a20b0a229c43b0955113618d8962888b12dc21fc329075d10f62428439096110de1cc843b095d10ce08e839911b5087610e810e854f0994153442d823a25ea096c271025a153c14d400b832e002a203c11b12e10ffe08e875c87c312d444743cf82ae225a1cec5850b010d3630c83870de90cf61e2892e861f0e444b6894b06f103761cd834c80a30cf41fa833d0d6a0c3c37a805107c21bd402887050db20e7438086fb0722037446483cf0f661bfc348864b041209c441681a507fd100643683e487ff20c42d043e18df609941c8800f01ba21ac226827910a10f7621a84b50a2212a423183d7823a0dda1e7c48904f6236a06ec45f01b90e9619a80dc873b0e3437d439388e609a4447438d886a0e44170851108c60e2608e896c86e3055c3d7434d84f207ca19ec33d09660c3c37d83910dea0d24028434b84160af42d74349865221ea153c489054d06fe21181be8687082417682710f820a0404580fd01e213cc1c4433d8df61c1438186f5067a12e4187839111661a4423d84930b4e135c02882650282003c18e831b052e11140f48874867b1bf435a830f0db21bec38186f50e0a01441c8833d0ce623ac24c864b0b42169c135857509ae0c7437f806d0ede1c041828419088221ac211845d05c10cf61c8870504d20cf434882711012228c2d085a7024e152426b82ed063a03ac14b80b102150cf623984890416091c1708365107e101c462433b890a1ec2196c31b10ed0c8e234820d063f06c415c40ff896a03fa15ec18703b10a9e13b82bc82a3054c15381508587103c16182b8863b12dc479842311e221ea187c6f506fe) (ReplayFast.packedGroup 6 0x21c4067857d02b21eac1c380a107020414051832f068621e426582750a5a159442d893905ee100a012c1270cfe049c084801306b611ec24a85a10aea0092093c013021211ec04f84950b4214ec333809d019603dc067801308f6027c24a85a10a92049c04281770d91049e23d84950b42152423b410982121814084809f0026032c3048901019d04264c380f7013e004c0658523019f11ec455891b005a12542d0858510e20ecc2cf85430a9214ec100866702b21eac4b780cf065e0cc40e840d98d921404284409f81aa004c04f86e308f60d6c1f784930b4e15bc1f381f0813f004c06a847b06b6202c04f86e8812b143c009407f88f6124c2d085750431017e1c8831c808b118c46d401380be1a84009809500fe01141f3843a80ff017c03f8095093216ac2aa85290d4502561f7804480ff004c076807f008a11c4041c41f10d5011603f801300be1a7424c85a10aea0d44022805080ff0f0c02fc07f00be11b203fc05f0026079439c4073812a02da02fc07300be004c03f83e700ea10ec120862701062392039c07308f601fc24985a709ae004c06c81090b5a162c1378423074a21e4093827b0636110439d410989220b2c1b340d9821201cc23d807f092616842a480130876036411d88e500ae0bd443184f08213017c009849101da107c1f9810880e711ec03f84930b42017c03980a70252161432486ef0dd6039c35841298922107c1f98269021311c4435836681570c940084073815611ec03f84930b4e135c2d0853b002603542c583950c921bbc33884230402085c039831d076e1baa06ac94d0dcd02ae248825708f601fc24985a70ade017c0b483e707e61bbc0b986ea80ff0fbc02f407987ee01e202fc05f101216842a484770026017c03f88090b5615542d0858508f6124445580ab01aa0d9c2d6858b04de108c13f8281127206e42ff81290b9902ae23d88ab123600b440485a10b0a21c41d985750682042402882ad0156071a084c3510a29036632f87e70d9501fe374847b092616842c285490c921ac40d284030106097a02fc07f014e017c40485a7098e0354028847b1236135c2b780d903ce12ea06cc0ff02f9035600983511205027e36c89490db9017e03f80a70026017c04f805101aa178c06c873f074a247206ac8090b5615542d384d70ade16842a4857502ce099c23d891b12921c4c0f38717083a260c0e3409f80fe029c02f801301aa178c04f80d991a609c436440d585aa20242d384d7014e11ec00988ab123600b41fb8351122a245c1e0836911ca077c008405f88f61ba437583b3092616842d385750b0a135c1ab86dd12921b641fb805f0ddd02ae404859f0a8616842a4847b04120bb43d681a9033e25bc047810880ff11ec00984930b4214ec2a4807f015611dc23d84930b3e150c2d085850a9214ec2ba834106ae1ebc067863d0fce19ba067c907014502ae3748649120e19c2052c37d0c75020e17a886280ff11ec24985a10a76004c03f8083014a19fc33388cd03ca2472052c34108f6124c2d085750f5e0d5c0db859f0a8616142a4853b004a028e0168871076611ec100866702b21eac4b782990112133c266853109a60dac1b6894508060bb40f0885a8107020c388809f86a21cfa041c2d508f6124c2cf85430b42161429d857506820ecc43883570f5e020c1a88522810700b423d82010cce05643d5896f01120aca03fc47b092616842ba86e90dba252436c835107061b9a03cc1f7083a0362023c3f306c9004e00986a1002612642cf85430dda179c39782c50d9901164a4869280271244009836480830edc0a684250c96243432b4025876a19ca009c025014e004c34f83b70836124c2d384d70b4216141fb86a307e61a74349805f12350096009869708f20fdc04184990b5615542d484d90b4e135c2b785a10a76004c35185d30cd616ec4108025038a183434f80a312ba04a40f18149029a015c102885b01aa14c427a402580261a4c1e1837f01e61a62009c0250bbe020c40485a10aea16142d384d7004a004c05383f70e621cb41db814d00ae01ec32b81a303d2081c385841f00be0d5c3954013804a20242d0853b0cf2241433380a5013e004c1f9872a8027170c2e0847b0766246c0ac87ab0532004c385837f0665009604188090b4e135c2d085850aea011c053802507ee17942f483b7029a015c03d85cd034607a410385dd083e017c1ab85e2804b020c02380a705aa0fdc1f988090b4e135c2cf8543058a01140128040808b099c32186cf029a1b2a020c8090b3e150c16286cb08f602f4404859f0ad60d141a383150b5213642d3856f039e011447785c70e9a07fc455891b02ae00b4115809d00fd009610a88090b3e150c23d8459066225bc01285c50e9222ac0bd891a804b11ec05e88090b3e150c22c8237065e0cc42d484d9008a05d405585c70e9a033c455802500f20102055c0450e9a11ec05e88090b3e150c22c823702ea169c2b781e3090209d44b7832f066216a426c85a10b0a22ac48d8871005a01fc26684ff0155011e0e280831012169c2b785a10b0a14ec23d83f7039617942f485d1076e073c212859300f6241433387ab07b60f640f7814500560cc402341cb9012167c2a1847b057601142e281cb0d010116404859f0a860b142d384d70ade11ec1db81e3029a015c212807b07b6)))) (q (q (ReplayFast.packedGroup 6 0x24e0b588ac809f000c20b895b01a5010e2f6804f0be500e60fe8988801f00e4050835b001d00e600783f704c2092c0508473007222240328043098a24c2021c24b00720984050822d02d611cc113804312a611ac185803d85f205c201cc03902ce092c0508473007a00e40b580a1016e025c04982610496029426283ab024a0a2a052c3770615010e0d581f5007b010c0a0803d09c5028601c8167120612c448a4053878a104a01ec11d0a8900e612582611176119407c402185d20d3a007c021001e00e4130824b06aa00ce0198053006208b2010c24b1206003c1308021027a02c416d84f28043146400c8053001f008401c803d0496010c0d584c504c211cc00780a0807b00841258039007a04f405880c501d100f601e802106ce04d4067403d832600f2040c2b10c9d00f612580210072147c01e82a510c6245201ec24b004216cc23280390a4a0d9c235813502f20484092834e804300841218039091e092c1058903007a25041308455014900f60108903049600e41aa848f0416090c1308081030a08fa010c2610496240c01084c5007900860fd8903098a092c1308021007b04ec14840218326240c1258039007a22ec232846b04c208b4262829101960454010861c807b240c01e8039050a131415b403d8496098448184c502760a2a010c47301b200f4110816307be008206cc3e30341029e06d834e81230c0c161400f889e0e5c00740838ee61db416c87a90002020c07d87ba80430ce419b802081071f0c16c87c48073098401c824b01060244053819d019d029e01980a68107092c01c808306be06ac0c8852506c9028609283488073020c06c824f014203940d5814104c208b401c850481cb020c05a80d90142093c02181ab028204cc1c580e3823a1f82050c08301b212fc050836081b3020c1af84c506ca028609e80b1014102f605e805c81af000c4ad859881a320bc20640cf84c2093c25f8290814f037c1164083814e020c1fa83648143093413080a10515032e45d820d1311029e041826107ea130c1af4091849a0242041c0830922029c1b2401d803a006405b40bb817608b2053c0a70286240a053c083093a06ec262812511310296105808081430484074409184c2065c071822c810b0b3c04887790f01020e042808306c9013e02785cf0bde17641ce80e68107093c0414085810a027e1ae88fe812b0c4c3184085810a185a048c77705ae1df2042c24d0107120c13080f881030894113803d012101fe03f83870c0101fe2fe83810ca1013e2f981bd0bdd00960d382728027004c28b8013004a03cc399404182ae20f2012c3c30027010403f802508f6004c37684950b421524236813f016209a4366817702150106012868300820f2c37686cd08f612542d0853b120a16ac2aa85490206020a020c02508da01fc027847b008212542d08549004a004c09f80b104d2042c07582ed0daa010423d84950b4215240278013016201fc09f8269021603ac1768575004a029c06883cf0dad013e00980cb004a02040208683104e11ec24a85ab0aaa16842a480d708f612542d085490b3e150c1008829104e00ac4b788eb02b216e43228271100a08cc26a823503ae06b4295852d0762013c26f408388f612542d585550b4215244138201105200ac138880505ca09fa040c081004a11b2040c04108f612542d0801300fe009429d8081010a11ec24a85a10a9203ac17680250d99020604e80b108ad01fe012852e80831bb4012c041004a0d5400940419206020406a80130082143c03f40418026009404080f701aa20242d08549019601041e584710106029448a833507de0f04093891710c60eec17e898f11f1020e291838301421b1a040c90300260b6c291802501da02041f7882702ae107c0824081802603dc06a80cb0083148c0678986804b020c0128081012a11ec04f801300ea0d6c020408387de020404a83a308f6027c24a85ab0aaa16842a485750026131c185891b06d20d6c02889490686071a012c095004a11cc1338083004a099c0408095004a11ec00984c7061622ac0e68157045603941124081804a09a404a8013027e02c4085811b02220204419825101d1025648180d9012a009206cc025013e004c084890300ff01fc06c41098102240a064c11d095d020600982db00490156077863c804b01544888055021202040124041869a0c2c1c884b7092a169c26b80410976121447980ef084622e43274081813e0c2c1b483a30796004c065847b092a16ac2aa85a10a9202041c383430d750206050861080ab0424012847b013e12542d384d7002601541f780810d0a0d6c33a8673059a18f2040c025028a042202ac109002603dc1d180250796027c06583ef028a08ec064847b092a167c2a1820112de16ac2aa85a709ae168429980551092163c40380810852109c2c640c981ee03220a2c4710253107c135886a82131244084835e820b0f9c1e08917020a23ec02b412788f612542d384d7029a0322084c3f30049041648b807b07810326050864281530e0c35d40a38d7e1b0432080c9100d0286413847b092a168429d8667005608042cf85430a92140413882ed0f5a08d4045814702be14740544025813e004c08480251222032c1d184c708f612542d0853b0cce209c015859f0a8608044b785ab0aaa16142a483b31236) (q (ReplayFast.packedGroup 6 0x106400283bf090a10e424883ed006e062c200858b012100de00f8167001e01c40098419000a0f9c1f483ed00a2099c010822500ca10e418483bf090a0754194803b006e254c15283e5031e0212010c01f001e01c40098419000a0c241df848508720fb40c6840111da206c04d839b07ae10f2002c01f00e2099c010803f00f201f400f807108e6003c009841904ce00fc435849102ce008411284690a3e019405a820d000a0fec16482ef012d01f600f807108e6003c009841904ce00fc435849102ce008429283628043007c07f803f003e003c038801302ce11cc03e8021043602d4057833d105e076c47c81af0ab60624068402180fa00fc00f816704ce08ac0028491074211ac24383fb080e008203ec01f00e211cc00780130832099c435849104a20d8a033c39f12ad00fe481801f001e01c4009841904ce00f6239886a806b0e6c16e8020800b007c0b3800f00e2004c1f980a110220fbc1338005007e019c112846b08ca0834107818301ae256c0d18881084600f4287807d03d200d41d080a6806b106c24985a709ae110c01a407d84ce059c173816e807b003c00f8071002602841338167000a019c112820d007e083c4ad846b083211cc01e80ba80cf003c00f8071002602841f9826708e6066c10d816f03ba223444084a504f9001600f800f00e2004c1f984190142099c239806500fa066c493881d08d605bc0028067007b21ac4a78914806b0394377401f803e0f9c00f816d006a091406984dd0942021c1e9846108ce082c2d9830b06f600f44264087803e05b401a82451106082c2d98473010e02b41f9803f0b62249c231895b01cd021e00f816d006a0914441820b010d034e00f803502da091444180a1007e0fcc06980ad124e013a069c20b02da091444180a1010f0fcc2d98964806b007c007801307e602842488473006a094404380b3924e0ef40d885990fca204c47c81cd06cd021e00f803507e61244030c25106c9014e1de841708e605942d9829f054211940694035803e05b4007801307e60284493881d006a08a401f804f8362035a01ac00f0026007c0b683f30142249c40e83ef077a11cc2358465009e00d401c401f80a60fa400f402d8462111c2c5401f80c2007c105802d0579018600f802d1106082c2d9805308e61224151808707ee0144481858b072a112c13d806101b2037c0424087805a014c00f820b110625e424883f706ca122404380db047d021e1fb808706bd02961e4833e810f122424f80db047a021c22583a90951021e2508061094e021a04bc91500ee025a043c49f03161142030c0e1098100f608e812506ed007e007801300a6007c0b18473011e12d4239803d0446223a01ec323086a10540b583dd007a048c030837302a6103a00fc01f00a6003c009802d08e60c8c11485b30026023400d80130922021c047c15108c20c7a043c38d06c5007e00f8053001e004c239808c803f007c029800f00261244239808702a211840a582b8810f0e341fb835e803f014c0078013005a124420a8435010e007c1e3840b07ee0d7c1c682fa810f105421a8087045202cc05680a4810f11a418f403d82c601dc01e893c80a7014c105802d01e2021c029820b005a023c2d98157123e203448e408780a61224105802d011e16cc0b1832b016a02bc123849108e6021c07988c50552218a079c48909fa0d8a043c5b308e6021a078c48d0301023e029805980b6240a029c053001e00b402c800b011d03b61c880f50a32007c00c82fe801709a4005408b88720e644794059801e0162029c02d001e004c481808b090a10e41df80ed0a320f9400f82a50362014a045c00f005a240c07b801307fa24541e083c3130e245c1b48499101a16842cf85ab01aa055c2a485430aaa022c29280f281db0efc21c8485029e096420681250e4500b60078245005a03b4078408d890e02340a840f1802612d41c9890281db003c1228013005a10541c68231061500b6122800f04a200b4047c08f0d92131c48e83a512661a74374820904e21f02047c059011e1a2423d86cf092e169c2d584d70aaa1ac425b86bb0c860dfc40388490d8a0e44196408f896e004c04789210d1a0e441d282950e4a169c2cf84d70a861bbc37186dd0bb61bac14d88cb04de0c144b184ae811f004c1fe808f119e1cec24b83a50b3e150c3518731058a17a2047c0f7093216842d3859f0a92135c2a1808f0e6618fc349805f100e03b434f408f88f609c404589251151022e23d82090f5a09c417682330f822494035c08b01e20a3c035405991fa01d428b84990b42152402c8611070e1aea02cc47b11ee09c4176892501fa17fa016c3c1130e09141e1847b092e16ac2aa859f0a86003c00983fd04a2035401680f30f5a09c411989250a5500b623d84970b5615542cf85430b421524007824500260ff41d888cb101a00b407d81030f5a0bb4104819f046601ac02c8147011e25bc14c885481f70944079c0f301f30e0c36340f38c821afc14185d481db0c1446540e9877a055406b406784ce019c0b740e782e20c2a072c6a30f5a1b3a06cc01d05a1034620c82068087010c2f840cf86ae1dbc2fa40a381461aba065c3ad09d901a6034821c801702c4292813f001503160be874c814b06c4068407987d2059c16d8078814305b4001404b80960d8204bc2f90555) (ReplayFast.packedGroup 6 0x14ec1fe800107960fcc1f385230812241401583c1006e035448b8023100900de2d384d701f2028a01ac417002a11c413284b9094500b648a8017802a11c40948015002e004c0168035006e0504132847b12861394362837f0d7500e627c8650806f005c0168738806b0004489802d802e00542588012802f000c01682ef002d00b600a800305de11ec24985a709ae0fbc2488021082e005423884e3072212dc23d84930b4215241f786cf07e6020c231896d01d60bb4377402382060b1c28d4021882e11c4002839110d612dc1b28087051a118c18d89630041005648180150046107c2388816802b0fbc481802d00460c2c00c801480670ca43bd40318372194a016c00107e600b4001881d124e0ef423880170426002a016c3ef07e61244011802d120612e41b2839102862262017c279050d00b61f9801680470fcc2388013077a0c2c001892700022074109800b092200b415c80230b32223420b81d3093e240c1cf836502722262016c3ef0026000c493830b1206105c238886b096e0e44043846302e206d401040238046240a014c2ef06bd008e0008013082e11c4136886a802f105c00183bd124e207400b804e803f0e0c327401d88f6082426d401b8116004a00cc3910675005625c8279086d003e061830c800b16b408e838e800300041f5804700020014045848508660c3c48c400b866a23e2000c00f000209a400c800b00e2059c44982db003e1194106801b07f212cc0198183034200540e48453022e038a00dc0190016224c002802d0e31002e007800104d211cc00583f11269002e0238473000209a443584b7001e0064002800b003605b40b58421003a008c2c58395089221ea011c365064e246401d877a803b09a4113892908ca10ca00dc00500320004134802d0449003e0078001003211cc00d801f0119006e00e8419003600c200ec00f00460004134801908e600bc01883f910720ad4028801d041600d44bc401d80320004017803107f2014415a80231072007400784730052088401ac197067a0b440424029801e00c42598001003a10b400c80b504d211cc112820d03060b8c2518029021900c600280230e31007600c801d000100be0b680530141008e0008019001e0d4c00280ed1231007e134807100f1003e0118001000a003c017807105b60d841fc801e805f000400c802f04d2024c058826900d100be0258023800209a400c834b00020064076847304d221ac20c801d016a105c25b8023044a11941068433030600a404d810c805320cc1c581a080470064000800b08e609a4435800500460fe448c4023856a01441b2848305a6065c21980cb01090076134822d02d601a200dc4b3002900064818001000a0d4c47f400192060004002809e800300dc313801b003211cc01c80910906000410581d902fe061c00e8228800312dc0488483003200e41fc8051056a006c1fa82d308e6026c01a800100e600c4042400180320244032803907f2014400d83f50046010c17080cf0af6158c24184b7013600d403e82b505a60214024802f05be000405383210b91008e25b801b0122120c00c80650366003c1fa83f9013600d405f807d0072014415a82d3010a00bc0cb819d0106029c04784a70052008c01e8321007d00a6014807e807b008c19085cb00fe01740f680cd06e21faa00ec01d014900e600283f11231006e00d8061043e00e420c8473007a21141b1403d8036018401c821f083200f201cc01b00c20064007820b0442083410780b700620c8c01c4061803601840e6804a80c3018445b809080c3006c23284b700320194191800512320fe403040a78c5e0314000408f811e1ba401f82b106421ff2047c2eb0f4a023c1908022811f182c138860e8037006c01bc03707ea0fe4259848306c2021e1c880838136111201ac3a90889006e2398035000a0064449801b011e246424184b307f20d84030c09b0732111201fc6470dbe02f434540358032224c114884102da089c0cb809107ea0fe424182d3056a0d84028849f007e00d404d808309f500063d487bd0001007e2f586f10e8e0e0c00f4047800a1c6201dc391096e041c01d8096805b073448c401f8e521b0c34a812d0e39006600c825301fe00b4002801f014d00b600282530e320014129802d07f60bc448c877b0226021c01dc46312d900b61298251008d0066129800500c2006401d802d0e31006600c8060814f10ec38c409b8756025a030c01f04a2094c0028473007609a40308718812f045c256406190d610ec0238420807f127c0918115087d00d624f8113023e10fa00fc19b04a2094c239801f04ce106406881af006a21ac01f821b03b60cf41b1403f84a6065400f800504ce08ac23580350832019c239886b0c4100d6239801f04ce10644358253000a185a00fc0350436025c01f818d032a094c0028473007602d4057801f07c20fec03080870e31018638c846308c221ac1c8837505fe10140aa4035832a00fc115832308ca11ac04b825104a6073403083fb006a0d8a030c3f30142094412984730166018204bc2530123001448c401f81420fcc0748927036100661fb801e802f006400b81b105f61042043c2f10a1901f608e811f095900fe134803b84a600de00288fe8043127c0648376803f094c0304005803e0084032826702ce089400780710026))) (q (q (ReplayFast.packedGroup 6 0x1c001847100620c2c13283d110d50016018800f000a2472007c2a7005a00c4002800f002e06540c9813b005d006e00380111241002600486d900361bac346847f092a16842ba86dd062e008c374401b87d6006c378400980420024378402180421a34011c00302ae000441386708043002437886e90d1a11ec24a859f000e000400883510ce20264100845b0762006c375401f920a1a2200ec0111231002e005873b07ee0fbc028400b8016007401b800b003a007c01a8051000e1cd4014805b04d612dc009841909d20bc4010401f80460a240028734803b00cc48c400b803a00cc01a800b003e0fcc332875f0da6056c101803a803f00d400583f3007223ac48e400b806600d438480510c9a1b6c35b81ed007a055c0058707003e00fc037403d80661c240018050803b00d4019801d0e121adc10180510dee000c0ab82170a820e0c2d5806f092900761f98735003a001435682010cca056c01dc1c307da1d3a00ec4eb084600ec33286d302b6080c42781c30a7e1d3c2bc897f003900ee4758658806b0004489401b8036001a019c3f90df100c60088006804312dc1cc8097004100ae1358292804b000412b401f892a16842d3853309ae0036400800d0b1d00461c88011096e04c400f811d06f1007e0088391096e0a54242801f08be11ac018401f80220e4425b8389026100461c8801103e6007c08e8024803f004400f83590065004600f877b00560d6c194801f0ef60e34008402b803e1dec1c882f1052d00961c6830e803f0e440898117008a25b200ec36f0ec100461c8830f023a112c285400986b2001e0038009092200042918041007a23ac2d089870a760c640014009806a00241f88718801300244c3400b838214f429a40098e32001c0ad80090a7e15b444b83eb122d002601e8655000f00244818915003e002c06e8007116d002e38c802d000a00ea004c03d0016007c00e80410b42002429785850a9214ec48a871900021224291884f02ae000c4c3801111ba218c1cd80eb05ea20ec0df89448023002c00f801d00821684004853b0002148c427815710a615d429787190006261c1ab815901aa1524101802511d208bc021891700560fb4008402b803a002c38c8001003e01042d0853b0a46213c0ab8003001214bc429854911d2261c0ac857506ae0ecc015859f0b7a1c2c23c84df01120a643b8881e808715d40ab8003130e0d5c01588ef01120a6402185bd0e16207c26482bf0a421fec18340438aea0d5c008806d07ee0f02020c4990e31002620c8915120609ac29d85490002148c427885302ae0274004804103a6043c0d188728083018c03b8066803b24541b480d500161c6448180f700260f0c1fe847b092a16842cf85490a8600f4138801d100a0bb40358232807f23841d38512807700dc4c3400b803e245401d800a807b02a4363400b87d600f4481826b0966079429783c1122e09f421283b7130e0fe402885730e1e002c385403d920609ac23784b3052500ee00f829d120500de0b48002806b0004291403191aa0bf2016c2490059001e25f8006805b22cc13b8119005900261088008805b013411c400b815615340de400982c20c42002c0010009001e0fa8008800b006425c800503ea00240038019092224540f283628013099412a8008800b12642d0802d0332193c002802d093216840cc80190cc218fc00583830cb5002e100847b0332190c0a085490a760994429809d09f2042c3bd80eb0636002c12e402d803200b4291800783ea001a016c5230cea00640a08005093212e431e86850cd619bc23d85a709ae16842a48575041219ec1c8877b00be0c6c340844112ee225c21181b904b612ba00fc01f0cb5001e13c8006800b00640028491005a0fdc00c896b12f900b61f4896b03f209941fb80070f66117c22e812107fe049405c82d1069e0d92002c3f7003225ac24881fb06ce001c08e80048033000400c40298082005a00cc01702ae20f44884017803201644818029002e006c00b802d0002145c47e8911097611ec10084091196209c416815902ba0ec42d0859b0b7e186c2de854905320224080881f05da071a016c001002e00b41c380750a2e181c47e84bb0b6a16dc4858351040220f40ac815d119620b41d88623055e0c142d085a712ee166c26b81eb03de0cc4220842b09dd00b600180510562232c25d4029802e004c1c6830a802f005c48140198006131a00bc01700320c2a00bc01705e204ec3bd830a802f005c001849107f5005e18583e9002e0fdc131849107220a5a00bc3e9002d00461e58010804312dc4af401787ee000c0288001098e244425d88eb002b0204465401185620142005c26f0935000e1f383f30016000c248891506ce1244063835e8017016c0014009827a0a42002c14104ca04ba001c0030786000c3998015000a004c0a083ef00061a841c8877b063612642d384d70d460c74008869e800b000c1e180030e66005400183ef0d4612441f983e7000a008420d855c8007002400180230025000e016801709220ef4001800108e20fcc493881d0426002c0144023883e11c440c40098002005c011801507ce004c004847b092a16842d3853b0b0a135c2918905078214bc48b807b00ae00c40dc801e806301ec02b812b0061008e23d8035002e0fbc24a85ab0aaa169c26b85a10a92) (ReplayFast.packedGroup 3 0x624c8013096e001400086850012000402a801a801f12642d08011001d004e004805b096e002c21a80c0801f0004489891d0332250a006c0110615002e00280128013001c241801d0016000c0ab8489000a004c000800f07de002423a84950b42169c299853b09ae0034427801e801b18f40068684801f002c01b8483000e12dc00584f7001d002e0038011090624640038011123a12240028475092e16840098007096e0044242845d00020064005802b00a200540cc8912802b005432f400b800e12dc24480050026006422e802b0002004423a82d5001612542d0853b06fe244c49b8732801f004404a4005800a)) (q (ReplayFast.packedGroup 2 0xe1cc8003097a0ebc241850680070d641d4867708960ca2000c919000e016c0068001096e13dc00984910012002c04583fb096e002c015800501ee0e8c248835b004a149c3b281370ece0bbc3b482f30ec6009c27040018002003c24c85a10a76004c25b8011000a002400189210e76055c077884f0c85) (ReplayFast.packedGroup 0 0x1c00180110001)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14882 : (runProg 6 (evenMask 217) (s14882,get4 s14882 0) p14882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h79 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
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
  have good : Claims4 f s14882 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 Z1239 57),(R (R Z2741 u54 54) u61 61),Z4929⟩,⟨(R u7 Z343 7),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3034 57),(R (R Z5377 u42 42) u106 106)⟩,⟨(R u46 Z659 46),(R u46 Z1926 46),Z3422,(R (R Z5668 u42 42) u106 106)⟩,⟨(R u84 Z952 84),(R u62 (R u46 Z2358 46) 62),Z3786,(R Z6843 u28 28)⟩⟩,⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1322,(R Z2821 u102 102),(R Z5010 u102 102)⟩,⟨Z446,(R u65 Z1694 65),(R u126 Z3208 126),(R (R Z5469 u42 42) u106 106)⟩,⟨(R u79 (R u71 Z748 71) 79),Z2042,Z3500,(R Z5728 u102 102)⟩,⟨(R u84 Z1017 84),(R u127 (R u79 Z2446 79) 127),Z3859,Z6905⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1392,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5224 u93 93) u102 102)⟩,⟨(R Z515 u15 15),Z1782,(R u126 Z3304 126),(R (R Z5539 u93 93) u102 102)⟩,⟨Z800,Z2189,Z3570,(R (R Z5769 u42 42) u106 106)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u121 Z2547 121),(R (R Z4553 u42 42) u106 106),Z7073⟩⟩,⟨⟨Z269,(R u126 Z1539 126),(R u121 Z2955 121),(R (R Z5274 u42 42) u106 106)⟩,⟨(R u108 Z585 108),(R u108 Z1846 108),Z3353,(R Z5601 u102 102)⟩,⟨(R u84 Z891 84),(R u108 (R Z2290 u106 106) 108),Z3647,Z5833⟩,⟨(R u7 Z1145 7),(R u116 Z2645 116),(R (R Z4860 u42 42) u106 106),(R Z7297 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u57 Z1248 57),Z2761,Z4945⟩,⟨(R u1 Z396 1),Z1654,(R u127 (R u121 Z3057 121) 127),(R (R (R Z5421 u42 42) u93 93) u106 106)⟩,⟨Z692,(R u7 Z1984 7),Z3437,Z5685⟩,⟨(R u84 Z1001 84),(R u46 (R Z2370 u42 42) 46),Z3806,Z6887⟩⟩,⟨⟨(R u1 Z40 1),Z1338,Z2829,(R (R Z5015 u42 42) u106 106)⟩,⟨(R Z462 u42 42),(R u65 Z1704 65),(R u127 (R Z3258 u125 125) 127),Z5483⟩,⟨Z770,(R (R (R Z2079 u72 72) u102 102) u103 103),Z3517,(R Z5736 u102 102)⟩,⟨Z1041,(R u108 Z2485 108),Z3863,Z6924⟩⟩,⟨⟨Z141,(R u84 Z1425 84),Z2907,(R (R Z5237 u42 42) u106 106)⟩,⟨(R Z543 u67 67),Z1793,Z3319,(R (R (R Z5545 u42 42) u93 93) u106 106)⟩,⟨(R u1 Z823 1),(R u108 Z2220 108),Z3591,(R (R Z5774 u42 42) u106 106)⟩,⟨Z1118,Z2556,(R Z4740 u102 102),Z7107⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R u126 Z1545 126),(R u121 Z2962 121),Z5299⟩,⟨Z593,(R u116 (R u108 Z1852 108) 116),Z3376,(R (R Z5611 u42 42) u106 106)⟩,⟨(R u84 Z903 84),Z2295,Z3706,(R Z6538 u28 28)⟩,⟨Z1182,(R u116 (R u84 Z2699 84) 116),(R (R Z4865 u42 42) u106 106),(R Z7357 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u121 Z1276 121),(R Z2770 u125 125),(R (R (R Z4969 u42 42) u93 93) u106 106)⟩,⟨(R u65 Z415 65),Z1658,Z3071,(R (R Z5444 u42 42) u106 106)⟩,⟨(R Z704 u110 110),(R u7 Z1992 7),Z3446,(R (R (R Z5711 u42 42) u102 102) u106 106)⟩,⟨(R u84 Z1008 84),(R u127 Z2430 127),Z3827,Z6892⟩⟩,⟨⟨(R u65 Z63 65),Z1358,Z2838,(R (R Z5019 u42 42) u106 106)⟩,⟨Z478,Z1724,(R u127 (R Z3263 u125 125) 127),(R (R (R Z5511 u42 42) u93 93) u106 106)⟩,⟨(R Z782 u15 15),(R u57 Z2099 57),Z3524,(R (R Z5758 u42 42) u106 106)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R u57 Z2509 57),Z3875,Z6938⟩⟩,⟨⟨(R Z166 u20 20),(R u84 Z1434 84),Z2928,(R Z5260 u102 102)⟩,⟨Z551,(R (R Z1814 u67 67) u103 103),Z3326,(R Z5559 u93 93)⟩,⟨(R u65 Z854 65),(R u108 Z2273 108),Z3615,(R (R Z5783 u42 42) u106 106)⟩,⟨Z1125,(R u116 Z2599 116),(R (R Z4789 u42 42) u106 106),(R Z7128 u28 28)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z1554,(R u126 (R u121 Z2996 121) 126),(R (R Z5342 u42 42) u106 106)⟩,⟨(R Z621 u15 15),(R u116 (R u108 Z1861 108) 116),Z3385,(R (R Z5615 u42 42) u106 106)⟩,⟨Z910,Z2310,Z3756,Z6732⟩,⟨(R Z1203 u20 20),(R u116 (R u84 Z2707 84) 116),Z4890,(R Z7526 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u126 Z2807 126),(R (R Z4992 u42 42) u106 106)⟩,⟨(R u65 Z427 65),(R u1 Z1668 1),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z5465 u42 42) u106 106)⟩,⟨(R u79 (R u71 Z740 71) 79),(R u7 Z1997 7),Z3472,(R (R (R Z5715 u42 42) u102 102) u106 106)⟩,⟨(R u84 Z1013 84),(R u127 (R u79 Z2437 79) 127),Z3833,Z6896⟩⟩,⟨⟨(R u65 Z67 65),Z1388,(R u127 Z2862 127),Z5040⟩,⟨(R Z490 u106 106),(R Z1761 u102 102),(R u127 (R u126 Z3294 126) 127),(R Z5529 u93 93)⟩,⟨(R u79 Z791 79),(R u121 Z2125 121),Z3563,(R (R Z5764 u42 42) u106 106)⟩,⟨Z1077,(R u57 Z2524 57),Z4239,Z7059⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1461,(R u57 Z2947 57),(R (R Z5269 u42 42) u106 106)⟩,⟨(R (R Z571 u28 28) u44 44),Z1822,Z3337,(R (R Z5588 u42 42) u106 106)⟩,⟨Z873,(R u108 Z2285 108),Z3632,Z5818⟩,⟨(R u7 Z1135 7),(R Z2634 u52 52),(R Z4820 u93 93),Z7204⟩⟩,⟨⟨(R u7 Z339 7),(R u127 (R u79 Z1589 79) 127),(R u57 Z3021 57),(R (R Z5373 u42 42) u106 106)⟩,⟨Z653,Z1914,Z3412,(R (R Z5664 u42 42) u106 106)⟩,⟨(R Z938 u20 20),(R (R Z2345 u110 110) u125 125),Z3780,Z6764⟩,⟨Z1223,(R u116 (R u84 Z2712 84) 116),(R Z4923 u93 93),(R Z7736 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1242 57),(R (R Z2744 u54 54) u61 61),Z4933⟩,⟨(R u7 Z344 7),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u127 (R u121 Z3045 121) 127),(R (R Z5378 u42 42) u106 106)⟩,⟨Z663,(R u46 Z1929 46),Z3425,(R (R Z5669 u42 42) u106 106)⟩,⟨(R (R Z969 u67 67) u87 87),(R u62 (R u46 Z2362 46) 62),Z3789,Z6884⟩⟩,⟨⟨(R u1 Z37 1),Z1331,Z2825,(R (R Z5012 u42 42) u106 106)⟩,⟨Z452,(R u65 Z1695 65),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z5470 u42 42) u106 106)⟩,⟨(R u79 (R u71 Z749 71) 79),Z2044,Z3501,(R Z5730 u102 102)⟩,⟨Z1023,Z2454,Z3860,Z6906⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1421,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z5225 u42 42) u93 93) u106 106)⟩,⟨(R Z519 u15 15),Z1787,(R u126 Z3305 126),(R (R Z5540 u93 93) u102 102)⟩,⟨Z803,Z2207,Z3572,(R (R Z5770 u42 42) u106 106)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u121 Z2548 121),(R (R Z4555 u42 42) u106 106),Z7074⟩⟩,⟨⟨Z290,(R u126 Z1541 126),(R u121 Z2956 121),Z5285⟩,⟨(R u108 Z587 108),(R u116 Z1847 116),Z3355,(R (R Z5608 u42 42) u106 106)⟩,⟨(R u84 Z892 84),(R u108 (R Z2291 u106 106) 108),Z3658,(R Z5990 u28 28)⟩,⟨(R u7 Z1146 7),(R u116 Z2649 116),(R (R Z4862 u42 42) u106 106),Z7298⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),(R u121 Z1265 121),(R Z2766 u125 125),(R Z4955 u102 102)⟩,⟨(R u1 Z398 1),Z1655,(R u121 Z3058 121),(R Z5432 u102 102)⟩,⟨(R Z701 u110 110),(R u7 Z1986 7),Z3441,(R (R (R Z5708 u42 42) u102 102) u106 106)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2402,Z3823,Z6888⟩⟩,⟨⟨(R u1 Z43 1),Z1339,Z2831,(R (R Z5016 u42 42) u106 106)⟩,⟨(R Z465 u42 42),Z1706,(R u127 (R Z3259 u125 125) 127),Z5484⟩,⟨Z775,(R (R Z2081 u72 72) u103 103),Z3519,(R (R Z5755 u42 42) u106 106)⟩,⟨Z1044,(R u108 Z2487 108),Z3864,Z6925⟩⟩,⟨⟨(R Z162 u20 20),(R u84 Z1431 84),(R u116 Z2910 116),(R (R Z5248 u42 42) u106 106)⟩,⟨Z546,Z1799,Z3321,(R (R (R Z5546 u42 42) u93 93) u106 106)⟩,⟨(R u65 Z843 65),(R u108 Z2222 108),Z3593,(R (R Z5775 u42 42) u106 106)⟩,⟨Z1119,Z2560,(R (R Z4741 u42 42) u106 106),Z7113⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R u126 Z1546 126),(R u121 Z2963 121),(R (R Z5317 u42 42) u106 106)⟩,⟨Z599,(R u108 Z1853 108),Z3378,(R (R Z5612 u42 42) u106 106)⟩,⟨(R u84 Z904 84),(R u46 Z2300 46),Z3716,Z6713⟩,⟨Z1191,(R u116 (R u84 Z2701 84) 116),(R (R Z4866 u42 42) u106 106),Z7436⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R Z1282 u93 93),(R Z2771 u125 125),(R Z4980 u102 102)⟩,⟨(R u65 Z418 65),Z1659,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R Z5454 u42 42) u102 102) u106 106)⟩,⟨(R u79 (R u71 Z733 71) 79),(R u7 Z1993 7),Z3447,(R (R (R Z5712 u42 42) u102 102) u106 106)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u79 Z2431 79),Z3828,Z6893⟩⟩,⟨⟨(R u65 Z64 65),(R Z1363 u28 28),(R Z2850 u63 63),Z5021⟩,⟨Z480,(R Z1734 u42 42),(R u127 (R u126 Z3291 126) 127),(R (R Z5521 u93 93) u102 102)⟩,⟨(R Z783 u15 15),(R Z2105 u42 42),Z3528,(R (R Z5761 u42 42) u106 106)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R u57 Z2512 57),Z3881,Z6939⟩⟩,⟨⟨(R (R Z189 u67 67) u72 72),(R u84 Z1435 84),(R u57 Z2939 57),(R Z5261 u102 102)⟩,⟨Z557,(R (R Z1816 u67 67) u103 103),Z3327,(R Z5564 u93 93)⟩,⟨(R u65 Z856 65),(R u108 Z2274 108),Z3616,Z5791⟩,⟨Z1127,Z2611,(R (R Z4803 u42 42) u106 106),(R Z7132 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),Z1555,(R u126 (R u121 Z2998 121) 126),(R (R Z5353 u42 42) u106 106)⟩,⟨(R u79 Z629 79),(R u116 (R u108 Z1864 108) 116),Z3386,Z5617⟩,⟨Z917,Z2336,Z3763,Z6733⟩,⟨(R Z1207 u20 20),(R u116 (R u84 Z2708 84) 116),Z4891,(R Z7592 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1317,(R u126 Z2809 126),(R (R (R Z5002 u42 42) u102 102) u106 106)⟩,⟨Z436,(R u1 Z1672 1),(R u116 (R u108 Z3117 108) 116),(R (R Z5466 u42 42) u106 106)⟩,⟨(R u79 (R u71 Z742 71) 79),Z2030,Z3491,(R Z5717 u102 102)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R u127 Z2439 127),Z3835,Z6898⟩⟩,⟨⟨(R u65 Z68 65),Z1389,(R (R Z2874 u87 87) u103 103),(R Z5197 u102 102)⟩,⟨(R Z492 u106 106),(R (R Z1763 u102 102) u106 106),(R u126 Z3301 126),(R (R (R (R Z5532 u42 42) u93 93) u102 102) u106 106)⟩,⟨(R u79 Z794 79),(R u121 Z2126 121),Z3564,(R (R Z5765 u42 42) u106 106)⟩,⟨Z1079,(R u121 Z2535 121),(R (R Z4331 u42 42) u106 106),Z7060⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1469 u30 30) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5270 u42 42) u106 106)⟩,⟨(R u108 Z576 108),Z1825,Z3339,Z5590⟩,⟨Z882,(R u108 Z2286 108),Z3635,Z5820⟩,⟨(R u7 Z1137 7),(R Z2635 u52 52),(R (R Z4828 u42 42) u106 106),Z7227⟩⟩,⟨⟨(R u7 Z340 7),(R u127 (R u79 Z1598 79) 127),(R u57 Z3022 57),(R (R Z5374 u42 42) u106 106)⟩,⟨Z654,(R (R (R Z1919 u69 69) u102 102) u103 103),Z3413,(R (R Z5665 u42 42) u106 106)⟩,⟨(R Z940 u20 20),(R (R Z2346 u110 110) u125 125),Z3782,(R Z6783 u28 28)⟩,⟨(R u84 Z1226 84),(R u116 Z2713 116),Z4924,(R Z7741 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1244 57),Z2755,(R Z4941 u102 102)⟩,⟨(R u1 Z389 1),Z1640,(R u127 (R u121 Z3055 121) 127),(R (R Z5379 u42 42) u106 106)⟩,⟨(R u46 Z665 46),(R u46 Z1935 46),Z3427,(R (R Z5670 u42 42) u106 106)⟩,⟨(R u84 Z997 84),(R u62 (R u46 Z2364 46) 62),Z3803,Z6885⟩⟩,⟨⟨(R u1 Z38 1),Z1336,Z2826,(R (R Z5013 u42 42) u106 106)⟩,⟨Z454,(R u65 Z1698 65),(R u127 Z3242 127),Z5473⟩,⟨(R u79 (R u71 Z751 71) 79),Z2047,Z3503,(R Z5732 u102 102)⟩,⟨Z1032,Z2463,Z3861,(R Z6922 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u84 Z1422 84),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5231 u93 93)⟩,⟨(R u79 Z526 79),Z1788,(R u126 Z3306 126),(R (R (R Z5543 u42 42) u93 93) u106 106)⟩,⟨(R u1 Z814 1),(R Z2212 u44 44),Z3579,(R (R Z5771 u42 42) u106 106)⟩,⟨Z1103,(R u121 Z2550 121),(R (R Z4571 u42 42) u106 106),Z7075⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R u126 Z1542 126),(R u121 Z2957 121),Z5290⟩,⟨(R u108 Z588 108),(R u108 Z1849 108),Z3357,(R (R Z5609 u42 42) u106 106)⟩,⟨Z899,(R u108 (R Z2292 u106 106) 108),Z3665,(R Z6194 u28 28)⟩,⟨(R u7 Z1148 7),Z2665,(R (R Z4863 u42 42) u106 106),Z7299⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u121 Z1270 121),(R Z2767 u125 125),(R (R Z4956 u42 42) u106 106)⟩,⟨(R u1 Z402 1),Z1656,(R u121 Z3059 121),(R (R Z5433 u42 42) u106 106)⟩,⟨(R Z702 u110 110),(R u7 Z1987 7),Z3443,(R (R (R Z5709 u42 42) u102 102) u106 106)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z2425 u15 15) u63 63),Z3825,Z6890⟩⟩,⟨⟨(R u1 Z45 1),Z1340,Z2832,(R (R Z5017 u42 42) u106 106)⟩,⟨Z469,Z1715,(R u127 (R Z3260 u125 125) 127),Z5486⟩,⟨Z777,(R u57 Z2095 57),Z3521,(R (R Z5756 u42 42) u106 106)⟩,⟨Z1046,(R u108 Z2498 108),Z3866,(R Z6936 u28 28)⟩⟩,⟨⟨Z163,Z1432,Z2920,Z5250⟩,⟨Z547,Z1805,Z3323,(R (R (R Z5547 u42 42) u93 93) u106 106)⟩,⟨(R u65 Z845 65),(R u108 Z2224 108),Z3613,(R (R Z5776 u42 42) u106 106)⟩,⟨Z1123,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4774 u42 42) u106 106),Z7117⟩⟩,⟨⟨(R u7 Z302 7),(R Z1547 u93 93),(R (R u121 Z2964 121) u125 125),(R (R Z5329 u93 93) u102 102)⟩,⟨Z609,(R u116 Z1856 116),Z3382,(R (R Z5613 u42 42) u106 106)⟩,⟨(R u84 Z905 84),(R u46 Z2302 46),Z3742,Z6715⟩,⟨Z1197,(R u116 (R u84 Z2702 84) 116),Z4870,(R Z7444 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1288,(R u126 Z2800 126),(R (R Z4981 u42 42) u106 106)⟩,⟨(R u65 Z421 65),(R u1 Z1663 1),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5462 u102 102)⟩,⟨(R u79 (R u71 Z736 71) 79),(R u7 Z1995 7),Z3469,(R (R (R Z5713 u42 42) u102 102) u106 106)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u127 Z2433 127),Z3829,Z6894⟩⟩,⟨⟨(R u65 Z65 65),(R Z1364 u28 28),(R u127 Z2853 127),Z5030⟩,⟨Z483,(R (R Z1759 u102 102) u106 106),(R u127 (R u126 Z3292 126) 127),(R (R (R Z5522 u42 42) u93 93) u106 106)⟩,⟨(R u79 Z787 79),(R u121 Z2121 121),Z3530,(R (R Z5762 u42 42) u106 106)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R u57 Z2515 57),(R (R Z4081 u42 42) u106 106),(R Z6996 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u84 Z1437 84),(R u57 Z2941 57),(R Z5262 u102 102)⟩,⟨(R (R Z569 u28 28) u44 44),Z1818,Z3333,(R Z5573 u93 93)⟩,⟨Z859,(R u108 Z2275 108),Z3619,Z5792⟩,⟨Z1128,Z2613,(R (R Z4815 u93 93) u102 102),(R Z7192 u28 28)⟩⟩,⟨⟨(R u7 Z336 7),Z1558,Z3018,(R (R (R Z5363 u42 42) u102 102) u106 106)⟩,⟨Z632,Z1871,Z3388,(R (R (R Z5653 u42 42) u102 102) u106 106)⟩,⟨Z932,(R (R Z2342 u110 110) u125 125),Z3776,(R Z6738 u28 28)⟩,⟨(R u84 Z1219 84),(R u116 (R u84 Z2710 84) 116),Z4894,(R Z7647 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1319,(R u126 Z2813 126),(R Z5006 u102 102)⟩,⟨Z440,(R u65 Z1689 65),(R u126 Z3201 126),(R (R Z5467 u42 42) u106 106)⟩,⟨(R u79 (R u71 Z745 71) 79),Z2036,Z3493,(R Z5723 u102 102)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R u79 Z2440 79),Z3854,Z6900⟩⟩,⟨⟨(R u65 Z69 65),Z1390,Z2878,(R (R Z5198 u42 42) u106 106)⟩,⟨Z503,(R (R Z1764 u102 102) u106 106),(R u126 Z3302 126),(R (R Z5534 u93 93) u102 102)⟩,⟨Z796,(R u121 Z2128 121),Z3566,(R (R Z5766 u42 42) u106 106)⟩,⟨Z1082,(R u121 Z2538 121),(R (R (R Z4513 u42 42) u102 102) u106 106),Z7061⟩⟩,⟨⟨Z247,(R (R Z1470 u30 30) u61 61),(R u121 Z2949 121),(R (R Z5271 u42 42) u106 106)⟩,⟨(R u108 Z581 108),Z1831,Z3351,(R (R (R Z5598 u42 42) u102 102) u106 106)⟩,⟨Z884,(R u108 Z2287 108),Z3642,Z5821⟩,⟨(R u7 Z1141 7),(R Z2637 u52 52),(R (R (R Z4849 u42 42) u102 102) u106 106),(R Z7248 u28 28)⟩⟩,⟨⟨(R u7 Z341 7),Z1614,(R u57 Z3032 57),(R (R Z5375 u42 42) u106 106)⟩,⟨(R u46 Z656 46),(R (R (R Z1920 u69 69) u102 102) u103 103),Z3415,(R (R Z5666 u42 42) u106 106)⟩,⟨Z943,(R u62 (R u46 Z2351 46) 62),Z3783,(R Z6840 u28 28)⟩,⟨(R (R Z1232 u72 72) u87 87),Z2719,(R Z4926 u102 102),(R Z7743 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z1245 57),Z2757,(R (R Z4942 u42 42) u106 106)⟩,⟨(R u1 Z392 1),Z1653,(R u127 (R u121 Z3056 121) 127),(R (R Z5380 u42 42) u106 106)⟩,⟨Z679,(R u7 Z1981 7),Z3428,Z5683⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u62 (R u46 Z2368 46) 62),Z3805,Z6886⟩⟩,⟨⟨(R u1 Z39 1),Z1337,Z2828,(R (R Z5014 u42 42) u106 106)⟩,⟨Z461,(R u65 Z1703 65),(R u127 Z3257 127),Z5476⟩,⟨Z758,Z2073,Z3505,(R Z5734 u102 102)⟩,⟨Z1038,(R u46 Z2469 46),Z3862,Z6923⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1423,(R u116 Z2905 116),(R Z5236 u102 102)⟩,⟨Z529,Z1791,Z3317,(R (R (R Z5544 u42 42) u93 93) u106 106)⟩,⟨(R u1 Z817 1),(R Z2213 u44 44),Z3589,(R (R Z5772 u42 42) u106 106)⟩,⟨Z1114,(R u121 Z2551 121),(R (R Z4579 u42 42) u106 106),Z7084⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R u126 Z1544 126),(R u121 Z2961 121),Z5292⟩,⟨(R u108 Z592 108),(R u116 Z1850 116),Z3375,(R (R Z5610 u42 42) u106 106)⟩,⟨(R u84 Z901 84),(R u108 (R Z2294 u106 106) 108),Z3703,(R Z6310 u28 28)⟩,⟨(R u7 Z1149 7),(R u116 (R u84 Z2696 84) 116),(R (R Z4864 u42 42) u106 106),Z7300⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u121 Z1271 121),(R Z2769 u125 125),(R (R Z4968 u93 93) u102 102)⟩,⟨(R u1 Z405 1),Z1657,(R u121 Z3060 121),Z5434⟩,⟨(R Z703 u110 110),(R u7 Z1990 7),Z3445,(R (R (R Z5710 u42 42) u102 102) u106 106)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2428,Z3826,(R Z6891 u28 28)⟩⟩,⟨⟨(R u65 Z62 65),Z1341,Z2837,(R (R Z5018 u42 42) u106 106)⟩,⟨Z472,Z1718,(R u127 (R Z3261 u125 125) 127),(R (R Z5510 u93 93) u102 102)⟩,⟨(R Z780 u15 15),(R u57 Z2097 57),Z3522,(R (R Z5757 u42 42) u106 106)⟩,⟨Z1056,(R Z2504 u110 110),Z3868,Z6937⟩⟩,⟨⟨(R Z164 u20 20),Z1433,Z2924,(R (R (R Z5258 u42 42) u102 102) u106 106)⟩,⟨Z548,(R (R Z1813 u67 67) u103 103),Z3325,(R (R (R Z5548 u42 42) u93 93) u106 106)⟩,⟨(R u65 Z849 65),Z2241,Z3614,(R (R Z5781 u42 42) u106 106)⟩,⟨Z1124,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4778,(R Z7118 u28 28)⟩⟩,⟨⟨(R u7 Z309 7),Z1553,(R u126 (R u121 Z2992 121) 126),(R (R (R Z5330 u42 42) u93 93) u106 106)⟩,⟨(R Z620 u15 15),(R u116 (R u108 Z1858 108) 116),Z3384,(R (R Z5614 u42 42) u106 106)⟩,⟨Z908,(R u46 Z2304 46),Z3754,Z6716⟩,⟨Z1202,(R u116 (R u84 Z2705 84) 116),Z4889,(R Z7448 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u126 Z2803 126),Z4984⟩,⟨(R u65 Z422 65),(R u1 Z1666 1),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5464 u42 42) u106 106)⟩,⟨(R u79 (R u71 Z739 71) 79),(R u7 Z1996 7),Z3471,(R (R (R Z5714 u42 42) u102 102) u106 106)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u79 Z2434 79),Z3830,Z6895⟩⟩,⟨⟨(R u65 Z66 65),(R Z1365 u28 28),(R u127 Z2856 127),Z5036⟩,⟨(R Z488 u106 106),(R (R Z1760 u102 102) u106 106),(R u127 (R u126 Z3293 126) 127),(R Z5524 u93 93)⟩,⟨(R u79 Z788 79),(R u121 Z2123 121),Z3545,(R (R Z5763 u42 42) u106 106)⟩,⟨Z1076,(R u57 Z2518 57),(R (R Z4083 u42 42) u106 106),(R Z7043 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1443,(R u57 Z2946 57),(R (R Z5268 u42 42) u106 106)⟩,⟨(R (R Z570 u28 28) u44 44),Z1819,Z3335,(R Z5577 u93 93)⟩,⟨Z864,(R u108 Z2277 108),Z3620,Z5817⟩,⟨(R u7 Z1132 7),Z2632,(R (R (R Z4816 u42 42) u93 93) u106 106),Z7203⟩⟩,⟨⟨(R u7 Z337 7),(R u127 Z1586 127),(R u57 Z3020 57),(R Z5366 u102 102)⟩,⟨Z652,Z1893,Z3390,(R Z5655 u102 102)⟩,⟨Z935,(R (R Z2344 u110 110) u125 125),Z3778,(R Z6754 u28 28)⟩,⟨(R u84 Z1221 84),(R u116 (R u84 Z2711 84) 116),Z4922,(R Z7692 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1320,(R u126 Z2816 126),(R Z5007 u102 102)⟩,⟨Z443,(R u65 Z1692 65),(R u126 Z3203 126),(R (R Z5468 u42 42) u106 106)⟩,⟨(R u79 (R u71 Z746 71) 79),Z2041,Z3498,(R Z5726 u102 102)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R u127 (R u79 Z2443 79) 127),Z3858,Z6903⟩⟩,⟨⟨(R u65 Z70 65),Z1391,Z2888,(R (R Z5212 u42 42) u106 106)⟩,⟨(R Z514 u15 15),Z1773,(R u126 Z3303 126),(R (R Z5535 u93 93) u102 102)⟩,⟨Z797,(R Z2131 u106 106),Z3568,(R (R Z5768 u42 42) u106 106)⟩,⟨Z1088,(R u121 Z2544 121),(R (R (R Z4515 u42 42) u102 102) u106 106),(R Z7072 u28 28)⟩⟩,⟨⟨Z268,(R (R Z1472 u30 30) u61 61),(R u121 Z2952 121),(R (R Z5272 u42 42) u106 106)⟩,⟨Z583,(R (R Z1844 u44 44) u52 52),Z3352,(R Z5599 u102 102)⟩,⟨(R Z887 u20 20),(R u108 (R Z2289 u106 106) 108),Z3645,Z5826⟩,⟨(R u7 Z1143 7),(R u116 Z2642 116),(R (R Z4859 u42 42) u106 106),(R Z7252 u28 28)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3033 57),(R (R Z5376 u42 42) u106 106)⟩,⟨Z657,Z1925,Z3417,(R (R Z5667 u42 42) u106 106)⟩,⟨(R u84 Z945 84),(R u62 (R u46 Z2356 46) 62),Z3784,(R Z6841 u28 28)⟩,⟨Z1235,(R (R Z2740 u54 54) u61 61),(R (R Z4927 u42 42) u106 106),(R Z7749 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14882 ok14882)
