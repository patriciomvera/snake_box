import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s40258 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 7305766414088694906892) (lf 90117)) (node (lf 14966595743) (lf 85768350007324) (lf 7969885243834116915238) (lf 14966595743)) (node (lf 1026937276495052932) (lf 918836583665762362) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 1103472078994309146) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 85768349646859) (lf 7305793440084505690132) (lf 221195)) (node (lf 3288637449) (lf 8486322023603420708908) (lf 8191291228506517274698) (lf 3288637449)) (node (lf 114912724082829) (lf 1080983764853276736) (lf 114912724082829) (lf 114912724082829)) (node (lf 199018786078794) (lf 1103509465343000646) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 9731940489) (lf 119852807749643) (lf 7969714100451206758426) (lf 9731940489)) (node (lf 1433767) (lf 963870381587218484) (lf 1433767) (lf 1433767)) (node (lf 8043744303020015894674) (lf 1053954470105055308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1818814) (lf 7674566185375712411656) (lf 1818814) (lf 1818814))) (node (node (lf 1319049) (lf 1117018061242564708) (lf 7969885240535582031904) (lf 1319049)) (node (lf 103916399583387) (lf 1053968763756265524) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 9150639028225121796196) (lf 1794139) (lf 1794139)) (node (lf 3457321) (lf 6124985642184786214924) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204359) (lf 3514795) (lf 6051207677487115059220) (lf 1204359)) (node (lf 10625756967207516209168) (lf 954848889352650780) (lf 8560262121186212380714) (lf 10625756967207516209168)) (node (lf 1035945575395639430) (lf 9150539925943575281722) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1103492970118201376) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 100064886702132) (lf 6125012669280108625942) (lf 95118293082253)) (node (lf 129205167038635) (lf 1035922479140831276) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 1117024657037197376) (lf 6376005711) (lf 6376005711)) (node (lf 1974447) (lf 6493884492663606050824) (lf 1974447) (lf 1974447))) (node (node (lf 10403094675) (lf 117656804573256) (lf 6494019610548032061466) (lf 10403094675)) (node (lf 131953275011216) (lf 117653516058676) (lf 131953275011216) (lf 131953275011216)) (node (lf 121510599237781) (lf 8855419056655101018196) (lf 121510599237781) (lf 121510599237781)) (node (lf 3482023) (lf 7010510420318724866056) (lf 3482023) (lf 3482023))) (node (node (lf 120407194820755) (lf 8486276978811053899804) (lf 7010528450110397169700) (lf 120407194820755)) (node (lf 34638576148527) (lf 1035927976698970166) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253867210) (lf 1103496267042521096) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473717) (lf 7231799293808627335180) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483134469) (lf 3506539) (lf 8559982885914686996500) (lf 2483134469)) (node (lf 15235113123) (lf 1035913683048071196) (lf 8560226095687728234544) (lf 15235113123)) (node (lf 57730333745221) (lf 126450682888256) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 1103478676869480486) (lf 15503777959) (lf 15503777959))) (node (node (lf 647179) (lf 100064886784054) (lf 7674593214670058078230) (lf 647179)) (node (lf 1351104630041640972) (lf 8043735273822407524396) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750412361) (lf 1026938369496236104) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 7453151213295266594824) (lf 974947) (lf 974947))) (node (node (lf 14295408787) (lf 963886877818667092) (lf 8560226083593100328986) (lf 14295408787)) (node (lf 169328347742228) (lf 136347495497780) (lf 169328347742228) (lf 169328347742228)) (node (lf 119311441748167) (lf 9150566962934502342742) (lf 119311441748167) (lf 119311441748167)) (node (lf 3244303) (lf 7453277314084833198088) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305586188) (lf 819740898383806492) (lf 7969876235535350530084) (lf 1279039888305586188)) (node (lf 1597507) (lf 8486421108292781178934) (lf 1597507) (lf 1597507)) (node (lf 12913153249393488019486) (lf 1103500665357533196) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277119) (lf 8559982881516640485388) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 3449251) (lf 7969732111551181389844) (lf 73735)) (node (lf 3691372583) (lf 94562832252972) (lf 8560199085085080240196) (lf 3691372583)) (node (lf 8043708269824413548682) (lf 1026937269984591936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047258185) (lf 1103500667773452336) (lf 7047258185) (lf 7047258185))) (node (node (lf 1695879) (lf 102263910039610) (lf 8560172038198548529174) (lf 1695879)) (node (lf 846773498580074636) (lf 8634058105779951190060) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1080978823360118928) (lf 1080992560946430024) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007253) (lf 6125012661583527231496) (lf 2007253) (lf 2007253))) (node (node (lf 12282224791) (lf 1053962168901124186) (lf 7969741125347505913888) (lf 12282224791)) (node (lf 105015642841239) (lf 117654187327540) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603593) (lf 1080983764853325914) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293467) (lf 7674737322161552801800) (lf 3293467) (lf 3293467))) (node (node (lf 8117414157133615939724) (lf 7896044218846057807900) (lf 7010555472807673069606) (lf 8117414157133615939724)) (node (lf 46734143692867) (lf 9150548930943806783542) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332287299617) (lf 1103503964429336596) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440973) (lf 8560027917512914272268) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 7674728317161321299980) (lf 155659)) (node (lf 12819095703) (lf 1080949679992668188) (lf 7969930279830390702118) (lf 12819095703)) (node (lf 43435608825923) (lf 102261024358458) (lf 43435608825923) (lf 43435608825923)) (node (lf 13134550210374361710628) (lf 1103486372645683226) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1269899) (lf 1035913685531148316) (lf 8560172037099036901396) (lf 1269899)) (node (lf 1333122667527847972) (lf 837764093523214380) (lf 8560262142076933308496) (lf 1333122667527847972)) (node (lf 121510062301381) (lf 128649974775872) (lf 121510062301381) (lf 121510062301381)) (node (lf 1630361895557480490) (lf 1103500669920936016) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10805715081) (lf 9328918592) (lf 7305649328194964455450) (lf 10805715081)) (node (lf 4362477613) (lf 1035927976698888244) (lf 4362477613) (lf 4362477613)) (node (lf 46734814781461) (lf 8855464088253328293964) (lf 46734814781461) (lf 46734814781461)) (node (lf 925793) (lf 6125057697579801018376) (lf 925793) (lf 925793))) (node (node (lf 1269787) (lf 1080992562758418538) (lf 8560226086891635212320) (lf 1269787)) (node (lf 102816351084699) (lf 8043618185729653817398) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275482) (lf 1103463281693196296) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 7231790286609372577804) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3457381) (lf 7969669061156398088212) (lf 1335435)) (node (lf 1335331) (lf 9150539909450900865052) (lf 7305793455477668479024) (lf 1335331)) (node (lf 48933166964805) (lf 1026922976333529146) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214755541699262988326) (lf 1103473179177041956) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112710479093893) (lf 9328721972) (lf 7010483406417541988374) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 918828887084433452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 1026932871938015304) (lf 14027448523) (lf 14027448523)) (node (lf 1925295) (lf 7674476113383164837896) (lf 1925295) (lf 1925295))) (node (node (lf 12013723795) (lf 9328918600) (lf 8191120065332397817882) (lf 12013723795)) (node (lf 3557187603) (lf 126450682822708) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406036) (lf 1053958868151566420) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211529) (lf 7674593206973476683784) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 819740897712701468) (lf 8560054952304818077732) (lf 8043492070650799079562)) (node (lf 11732412989545260630046) (lf 918834384642572342) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999919527894007962) (lf 1103463281961631756) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408183) (lf 7969669056758351577100) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3441009) (lf 7010483405318030360596) (lf 4630814725)) (node (lf 6778363941) (lf 8486529180390187106332) (lf 7969876249829001691198) (lf 6778363941)) (node (lf 48933703852041) (lf 954875276826345536) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500755045) (lf 1103496269055787046) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647215) (lf 954863182198259723) (lf 7231916392896497319958) (lf 647215)) (node (lf 97318390292621) (lf 8634031084182186917932) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 1117012562409111624) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 6051207670890045292552) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 1035944471588290644) (lf 6493992592248802672672) (lf 14295408773)) (node (lf 30239992635415) (lf 1035940071326974004) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 1080981565830070358) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195157) (lf 7231979435594699227144) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186389) (lf 7896026204447548293148) (lf 7969885242734605287460) (lf 103914386186389)) (node (lf 13356277955) (lf 8043735279319965663286) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 1103466581033435156) (lf 14967070927) (lf 14967070927)) (node (lf 3195205) (lf 7010483400919983849484) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 3219847) (lf 7010510426915794632724) (lf 1122439)) (node (lf 127005875298467) (lf 94564442865708) (lf 8191327254005001420868) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 1117009263874179136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404901) (lf 1103496270666399806) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7600842271574581133446) (lf 102263910301754) (lf 7969930271034297679894) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 1080958476085887020) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 954875277631717452) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7305604282303086018568) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 126452897726560) (lf 7305703374689027883040) (lf 118209782145171)) (node (lf 2039991) (lf 119853210615860) (lf 2039991) (lf 2039991)) (node (lf 66526426882121) (lf 1035953265466703968) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490077) (lf 7674755336560062316552) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 9150422815860589019164) (lf 7969786164642314584102) (lf 2214846491)) (node (lf 55531042086981) (lf 1026920777310273590) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 1103472078725873686) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 7674593209172499939340) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 7969885229540465754124) (lf 548883)) (node (lf 35736342749213) (lf 918820092333621276) (lf 8560289140584953397286) (lf 35736342749213)) (node (lf 56630687948871) (lf 1116994970222854202) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474425509) (lf 1103500666297057306) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 42334217805837) (lf 94562295316491) (lf 7674755343157132083220) (lf 42334217805837)) (node (lf 58827831877675) (lf 9150422824656682041388) (lf 58827831877675) (lf 58827831877675)) (node (lf 990906280989769924) (lf 1053967664244621376) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 129207851638955) (lf 1103509466953613406) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027071633) (lf 128649974513675) (lf 6272640667264605274138) (lf 14027071633)) (node (lf 91882494649641645491191824) (lf 102259413696564) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531270608053633044) (lf 9150639015030982262860) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3187075) (lf 7305649318299359805448) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957988797898440714) (lf 6715389547731715719196) (lf 7231871364596804927524) (lf 85232590957988797898440714)) (node (lf 846779546229620890) (lf 8855274924974350483510) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350219) (lf 1103472077786349576) (lf 122610379350219) (lf 122610379350219)) (node (lf 3457325) (lf 7969660049559096819724) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3408231) (lf 6125012668180596998164) (lf 1597603)) (node (lf 11208532131) (lf 8486466129995403804700) (lf 8191237171017337569328) (lf 11208532131)) (node (lf 57729796874311) (lf 1116994970223116346) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643271) (lf 1103489671851704356) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7526974222789667537028) (lf 119856096297012) (lf 6125057705276382412822) (lf 7526974222789667537028)) (node (lf 1417261) (lf 1053936877918814252) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 963886874261880904) (lf 13893198023) (lf 13893198023)) (node (lf 1974385) (lf 5682263782215928414216) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 126453166161992) (lf 8560081968405024210970) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 112155286896692) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 8634103163766457532500) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 6494019600652427411464) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 963856087936040988) (lf 7453277329477995986980) (lf 1286173)) (node (lf 12819325103) (lf 1035927976699035702) (lf 12819325103) (lf 12819325103)) (node (lf 14832804045) (lf 1103472078054785036) (lf 14832804045) (lf 14832804045)) (node (lf 3391803) (lf 6125012663782550487052) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 7674566191972782178324) (lf 13221568645)) (node (lf 125905692565637) (lf 8634112140179386712092) (lf 8560181067388035842110) (lf 125905692565637)) (node (lf 1663051) (lf 1026932871938015296) (lf 1663051) (lf 1663051)) (node (lf 7584161895) (lf 1103490771766001706) (lf 7584161895) (lf 7584161895))) (node (node (lf 1302673) (lf 100062001020935) (lf 8560081966206000955414) (lf 1302673)) (node (lf 103915728511141) (lf 963864884700430380) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553901350691461298487312) (lf 131948912312392) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007251) (lf 7231799291609604079624) (lf 2007251) (lf 2007251))) (node (node (lf 10256632915856606773254) (lf 117654187327499) (lf 7969732118148251156512) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 963886874261880884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976533143) (lf 9150611998930776129622) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227927) (lf 8560145008904202862600) (lf 3227927) (lf 3227927))) (node (node (lf 88521223348365) (lf 8486322014807327686684) (lf 8191291207615796346916) (lf 88521223348365)) (node (lf 13624729795) (lf 8634031089679745056822) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 1103475377126588436) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260743) (lf 7674566187574735667212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 774704907143184412) (lf 8560036929110215540756) (lf 1122313)) (node (lf 1035927981531652230) (lf 819749694476828716) (lf 7969903275824812474438) (lf 1035927981531652230)) (node (lf 42336231399437) (lf 1035945568885194816) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 1103496271069052996) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3288473613) (lf 1116994971498381370) (lf 6051252716781923729434) (lf 3288473613)) (node (lf 11879702699) (lf 9150611975841031946284) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 9150539935839179931724) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264484952) (lf 8559982879317617229832) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1319063) (lf 131948912312331) (lf 7305766425083811184672) (lf 1319063)) (node (lf 1414164371814629418) (lf 125351037239348) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769417) (lf 1053968763756265568) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 8191291192222633558024) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 981870486714056732) (lf 7969849215037097885734) (lf 2080595991)) (node (lf 125908377182403) (lf 1116992771199860790) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 1103486372377247766) (lf 15369789635) (lf 15369789635)) (node (lf 3375445) (lf 7674611223571009454092) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 8560226075896518934540) (lf 1204357)) (node (lf 53330676293661) (lf 8855355975473992138780) (lf 8560081977201117233194) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 1053944574500208698) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099005867797004452) (lf 1103478676466827296) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 81000834017453136196747268) (lf 1035922481624170540) (lf 8560226080294565445652) (lf 81000834017453136196747268)) (node (lf 96218878664867) (lf 963864884029161516) (lf 96218878664867) (lf 96218878664867)) (node (lf 990906280989720716) (lf 1080990361923141696) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974503) (lf 5903588682303826657288) (lf 1974503) (lf 1974503))) (node (node (lf 1543675923) (lf 136347495432203) (lf 7453232287984164061210) (lf 1543675923)) (node (lf 131953275027628) (lf 1116994970222805044) (lf 131953275027628) (lf 131953275027628)) (node (lf 121510330785989) (lf 9150548947436481200212) (lf 121510330785989) (lf 121510330785989)) (node (lf 3285391) (lf 8191093033839028895752) (lf 3285391) (lf 3285391))) (node (node (lf 102814874558611) (lf 7822194192156302082076) (lf 7969741127546529169444) (lf 102814874558611)) (node (lf 12684992669) (lf 963870381587300406) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 1103486371437723656) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309873) (lf 6051207673089068548108) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 7305604288900155785236) (lf 1409359877)) (node (lf 11476983971) (lf 981870487116922908) (lf 8560181059691454447664) (lf 11476983971)) (node (lf 57729259986953) (lf 117653516124224) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608413863) (lf 1103500666968145956) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 139275) (lf 128651921014836) (lf 6494001593950499291158) (lf 139275)) (node (lf 26941055082509) (lf 8486421102795223040044) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 1053958868151468104) (lf 1695943) (lf 1695943)) (node (lf 16175145137) (lf 6272559592575707807752) (lf 16175145137) (lf 16175145137))) (node (node (lf 46732801187861) (lf 136348770959432) (lf 7674737332057157451802) (lf 46732801187861)) (node (lf 169328347856932) (lf 125351037042740) (lf 169328347856932) (lf 169328347856932)) (node (lf 47834326425623) (lf 9150639019429028773972) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 8560054936911655288840) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 1053928081825628188) (lf 8560081973902582349860) (lf 18143888187405)) (node (lf 860289795624386718) (lf 7822338321638029361206) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826911) (lf 1103489670241091596) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 7305604284502109274124) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3539315) (lf 6272631656766815633428) (lf 11074183301)) (node (lf 125355399856260) (lf 9150638988642703196188) (lf 7969885260326791331908) (lf 125355399856260)) (node (lf 120410416455883) (lf 1117004865827602496) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642341) (lf 1103489672657010736) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433739) (lf 1026920779659116598) (lf 7305793441184017317910) (lf 1433739)) (node (lf 846773498580123812) (lf 8855401020266358947884) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 132505178579089) (lf 1117018059967332424) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 7969669054559328321544) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 1035945571368353878) (lf 6494001599448057430048) (lf 84023517546408279781031942)) (node (lf 12282388631) (lf 1053958868151468084) (lf 12282388631) (lf 12282388631)) (node (lf 999917878962077846) (lf 9150666042126304673878) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3162395) (lf 7969876220142187741192) (lf 3162395) (lf 3162395))) (node (node (lf 121506572181645) (lf 837755296893321244) (lf 7231889380094826070054) (lf 121506572181645)) (node (lf 15235375299) (lf 963870382258569270) (lf 15235375299) (lf 15235375299)) (node (lf 6510338129) (lf 1103490770289606676) (lf 6510338129) (lf 6510338129)) (node (lf 3162443) (lf 7305649320498383061004) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9731907717) (lf 837755301926486044) (lf 7969786154746709934100) (lf 9731907717)) (node (lf 7046750245) (lf 7896026213243641315372) (lf 8560226107782356140102) (lf 7046750245)) (node (lf 1495237412451287052) (lf 119853210615872) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136355549880550) (lf 1103492972668338246) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5435957257) (lf 116553870213131) (lf 7231844337501482516506) (lf 5435957257)) (node (lf 11745452199) (lf 100059853537332) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 8486484170782192386124) (lf 14430134467) (lf 14430134467)) (node (lf 2007229) (lf 6493974564656153624584) (lf 2007229) (lf 2007229))) (node (node (lf 1319061) (lf 136348770959456) (lf 7674728328156437577760) (lf 1319061)) (node (lf 105016045559979) (lf 136347495694388) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384981) (lf 1117021358502264928) (lf 14564384981) (lf 14564384981)) (node (lf 3260711) (lf 5534689831825006821388) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 1053928081825726492) (lf 7969876236634862157862) (lf 6375596055)) (node (lf 125908377182341) (lf 8855473083357955145782) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 1103500666028621846) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 7453277316283856453644) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 7674701295563557027852) (lf 155653)) (node (lf 10671579287) (lf 1026906483658915868) (lf 8560181054193896308774) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 954865381221597242) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 1103473178505953306) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 352267) (lf 85771235885084) (lf 7453367392674450538516) (lf 352267)) (node (lf 7046832165) (lf 8633895976193365557292) (lf 8560226109981379395658) (lf 7046832165)) (node (lf 121509793849541) (lf 1117012562409111616) (lf 121509793849541) (lf 121509793849541)) (node (lf 199018786078762) (lf 1103496271471706186) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 10805715085) (lf 119856096297024) (lf 8560009910810986151962) (lf 10805715085)) (node (lf 1564847) (lf 981884780365135924) (lf 1564847) (lf 1564847)) (node (lf 1744981) (lf 1080976068271931468) (lf 1744981) (lf 1744981)) (node (lf 991345) (lf 7969714090555602108424) (lf 991345) (lf 991345))) (node (node (lf 1777825) (lf 1053968765970890854) (lf 8560181050895361425440) (lf 1777825)) (node (lf 105015911276715) (lf 1080990361923141684) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 9150666049822886068324) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522857) (lf 6272559594774731063308) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335431) (lf 3375461) (lf 6124994653782087483412) (lf 1335431)) (node (lf 10805829789) (lf 8412670146501176623132) (lf 7231979457584931782704) (lf 10805829789)) (node (lf 1035945575865442438) (lf 963872581281824826) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 57731273252903) (lf 1103496268653133856) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112710479126669) (lf 102263909990452) (lf 7010456384819777716246) (lf 112710479126669)) (node (lf 102816082649251) (lf 1053936877918748716) (lf 102816082649251) (lf 102816082649251)) (node (lf 5302214727) (lf 954875276826345544) (lf 5302214727) (lf 5302214727)) (node (lf 1925351) (lf 7010393326728413020168) (lf 1925351) (lf 1925351))) (node (node (lf 12013707411) (lf 117657073008712) (lf 7010528444612839030810) (lf 12013707411)) (node (lf 1466419) (lf 119852807749684) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 9150566961834990714964) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 7231871349203642138632) (lf 3547567) (lf 3547567))) (node (node (lf 120409073901723) (lf 8633850931400998748188) (lf 7453250307880231714852) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 1053942375476887606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867162) (lf 1103500665089097736) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506485) (lf 7305586270103599759372) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3539307) (lf 6051252713483388846100) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 1053928081825988636) (lf 8560262124484747264048) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 128649974579264) (lf 48933166948361) (lf 48933166948361)) (node (lf 1044962122311188646) (lf 1103489671985922086) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 385031) (lf 100064618414134) (lf 8560036930209727168534) (lf 385031)) (node (lf 1351106279510409228) (lf 954857685445673004) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192783) (lf 1117010363385823304) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 7674512142180183867400) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 981901273039798283) (lf 8560262112390119358490) (lf 117108525670547)) (node (lf 1499191) (lf 981896874993221684) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 1026938369496318038) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260687) (lf 7674638242969750470664) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 819740898920677404) (lf 8560172045895129923620) (lf 88521223397517)) (node (lf 4765294659) (lf 8855355989767643299894) (lf 4765294659) (lf 4765294659)) (node (lf 12913148743045081579550) (lf 1103503963892465676) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309887) (lf 6051252709085342334988) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 3506553) (lf 8560027921910960783380) (lf 188423)) (node (lf 6912598055) (lf 918828887084269612) (lf 7969930296323065118788) (lf 6912598055)) (node (lf 8634004080183119200394) (lf 1035944469373550656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121098345) (lf 1103503966308384816) (lf 8121098345) (lf 8121098345))) (node (node (lf 1433759) (lf 102263910105146) (lf 7674737329858134196246) (lf 1433759)) (node (lf 1433647) (lf 1026915279752134700) (lf 1433647) (lf 1433647)) (node (lf 131955422773392) (lf 1117021358502264904) (lf 131955422773392) (lf 131955422773392)) (node (lf 8121147495) (lf 6272586614173472079880) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429708439) (lf 1117012563684425818) (lf 8191102054232423186464) (lf 14429708439)) (node (lf 100617327796375) (lf 1035945568885194804) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 1117012562409160794) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326235) (lf 7969885227341442498568) (lf 3326235) (lf 3326235))) (node (node (lf 8117414155484147122316) (lf 8043618171436002656284) (lf 7231916401692590342182) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 981884780768084022) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510288929) (lf 1103509461987557396) (lf 6510288929) (lf 6510288929)) (node (lf 3457357) (lf 6272640659568023879692) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 7969876222341210996748) (lf 286731)) (node (lf 14966579351) (lf 1116978477548503068) (lf 8191291208715307974694) (lf 14966579351)) (node (lf 47834058006599) (lf 1035930175722225722) (lf 47834058006599) (lf 47834058006599)) (node (lf 1603336999258325028) (lf 1103489671180615706) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1400971) (lf 1053928083772227612) (lf 7674737328758622568468) (lf 1400971)) (node (lf 1333122666856742920) (lf 7527109346167288709164) (lf 8560289163674697580624) (lf 1333122666856742920)) (node (lf 114912724033677) (lf 131948912312384) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772442827) (lf 1103509466014089296) (lf 15772442827) (lf 15772442827))) (node (node (lf 11879456905) (lf 125351036977163) (lf 7453223280784909303834) (lf 11879456905)) (node (lf 7583703085) (lf 1053942375476805684) (lf 7583703085) (lf 7583703085)) (node (lf 48933972254741) (lf 9150611993433217990732) (lf 48933972254741) (lf 48933972254741)) (node (lf 925761) (lf 6272631650169745866760) (lf 925761) (lf 925761))) (node (node (lf 50031738724379) (lf 1117021359777448042) (lf 8560262115688654241824) (lf 50031738724379)) (node (lf 855787295844221098) (lf 837769592691966006) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558297154224209946) (lf 1103464381204840456) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309867) (lf 7305577262904345001996) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3506533) (lf 8559964871516177481748) (lf 1597579)) (node (lf 2617548835) (lf 8043744272225569259548) (lf 7453367408067613327408) (lf 2617548835)) (node (lf 57729259987013) (lf 1035930175722487866) (lf 57729259987013) (lf 57729259987013)) (node (lf 13208400238713586106406) (lf 1103475378200330276) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 112711552835717) (lf 116553870114827) (lf 7674566193072293806102) (lf 112711552835717)) (node (lf 8633913991695816810634) (lf 954857684640268332) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 1035940071326974024) (lf 14027448519) (lf 14027448519)) (node (lf 1892559) (lf 7969624018563054534664) (lf 1892559) (lf 1892559))) (node (node (lf 14161207443) (lf 125353386082376) (lf 8560054946807259938842) (lf 14161207443)) (node (lf 3959873587) (lf 128649974513716) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 1080980466318442580) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227913) (lf 7969741112153366380552) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539944263818) (lf 85766202359836) (lf 7010555471708161441828) (lf 8043618172539944263818)) (node (lf 105015911309487) (lf 954863182198407222) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853205) (lf 1103464381473275916) (lf 14832853205) (lf 14832853205)) (node (lf 3473719) (lf 8559964867118130970636) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 7231844334202947633172) (lf 9463472261)) (node (lf 6778429477) (lf 8634103132980131954716) (lf 8560172060188781084734) (lf 6778429477)) (node (lf 57729796874249) (lf 963882476215304256) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273498697) (lf 1103500667102363686) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044590002182) (lf 963870384875814966) (lf 7453277321781414592534) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 8855392013067104190508) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192777) (lf 125351037239368) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 6124994647185017716744) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 1080980466318344203) (lf 7305649331493499338784) (lf 117108525670533)) (node (lf 34638307581975) (lf 1053954470104891444) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631495) (lf 1117010363385905238) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227925) (lf 7305766411889671651336) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230805) (lf 8043600157037493141532) (lf 8191246171619522560036) (lf 121506572230805)) (node (lf 13624713411) (lf 954863183003811894) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 1103469879568367636) (lf 14967070879) (lf 14967070879)) (node (lf 3162439) (lf 7231844329804901122060) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3416479) (lf 7305658332095684329492) (lf 1237127)) (node (lf 819750800901554310) (lf 1053936877918650412) (lf 8560262135479863541828) (lf 819750800901554310)) (node (lf 1679437) (lf 981902372551442496) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 1103500668712976446) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187857) (lf 1026922978950807610) (lf 8560226081394077073430) (lf 1187857)) (node (lf 3154468903) (lf 1116987273641721900) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 8486457149184428113996) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7453178234893030866952) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026205551422750854) (lf 126453166162016) (lf 7674638256163890004000) (lf 7896026205551422750854)) (node (lf 2031798) (lf 1026940568519524404) (lf 2031798) (lf 2031798)) (node (lf 53332287332425) (lf 1053967664244621408) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522845) (lf 7969903241739952013320) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 85766739329052) (lf 8560081975002093977638) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 1035927976699232310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 1103473178237517846) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 7969741114352389636108) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 8560181039900245147660) (lf 77978150488493595035746308)) (node (lf 53328528793629) (lf 8412634117704157593628) (lf 7231916403891613597738) (lf 53328528793629)) (node (lf 98530627489893313900199942) (lf 954865381221662778) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909316706469) (lf 1103472079396962336) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 94564442800139) (lf 8560199058696801173524) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 94562832351276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 1080989262411497536) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 129207784521898) (lf 5460866824533992112136) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14027202705) (lf 131950455947328) (lf 6494001596149522546714) (lf 14027202705)) (node (lf 132503030849709) (lf 963872580610506804) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522401300) (lf 9150666036628746534988) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195139) (lf 7453223270889304653832) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897410068490) (lf 774704902110019612) (lf 7305658340891777351716) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 100060390490166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350171) (lf 1103473177297993736) (lf 122610379350171) (lf 122610379350171)) (node (lf 3506477) (lf 8191020978444014092300) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 6272586620770541846548) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 8634040082585348653084) (lf 8560172052492199690288) (lf 11476967587)) (node (lf 44535120453641) (lf 8634112156672061128762) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643239) (lf 1103490771363348516) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7527046280383705464964) (lf 9060483124) (lf 6272631657866327261206) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 1116987273641525292) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 116554675683400) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 5903624711100845686792) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 131950455947336) (lf 7453340374375221149722) (lf 1220629)) (node (lf 12550824099) (lf 116553870278708) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 9150611997831264501844) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 7305676339897124077576) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 85768349843484) (lf 7674638258362913259556) (lf 18143888236565)) (node (lf 12819325087) (lf 1053942375476953142) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 1103473177566429196) (lf 14832803997) (lf 14832803997)) (node (lf 3440955) (lf 6272586616372495335436) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 7969714097152671875092) (lf 10000375941)) (node (lf 94569074278532) (lf 8855473069064303984668) (lf 7969930293024530235454) (lf 94569074278532)) (node (lf 58829979623499) (lf 1035940071326974016) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755017) (lf 1103496269324222506) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 100064618610742) (lf 7674701301061115166742) (lf 1433745)) (node (lf 97318390243469) (lf 8412679162496524402732) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298454544) (lf 136347495694408) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 7305586267904576503816) (lf 2007219) (lf 2007219))) (node (node (lf 10256777031044682629126) (lf 117657073090646) (lf 8191093047033168429088) (lf 10256777031044682629126)) (node (lf 11437512780695877238806) (lf 116554675683380) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999917878962176198) (lf 8634112172065223917654) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3277079) (lf 7305793433487435923464) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638221) (lf 8633895967397272535068) (lf 8560226089090658467876) (lf 103914654638221)) (node (lf 14161600707) (lf 8855392018564662329398) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 1103478675661520916) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 7969714092754625363980) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899020805) (lf 85765396856843) (lf 6494019607249497178132) (lf 4899020805)) (node (lf 8486322024707295297670) (lf 819749695013699628) (lf 8191264204709729747014) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 1053959967663112256) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465828) (lf 1103500669115629636) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5435957261) (lf 9060286528) (lf 6125039693076896153626) (lf 5435957261)) (node (lf 11879702695) (lf 8634112148975479734316) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 963882476886474828) (lf 14295916739) (lf 14295916739)) (node (lf 16712016089) (lf 6051252706886319079432) (lf 16712016089) (lf 16712016089))) (node (node (lf 1237129) (lf 131950724382816) (lf 7674701306558673305632) (lf 1237129)) (node (lf 1414164371814629402) (lf 126450683084852) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12691792317210438565960) (lf 1080990361923141728) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3277089) (lf 8560226073697495678984) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 85768349941788) (lf 8560145025396877279270) (lf 4228112411)) (node (lf 125908377247941) (lf 8486529194683838267446) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 1103489670912180246) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 7969759128750899150860) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 8560262104693537964044) (lf 1335429)) (node (lf 10625612834976808796176) (lf 9150503880653881835548) (lf 8560172049193664806954) (lf 10625612834976808796176)) (node (lf 127008023044291) (lf 1116994970222919738) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 1103486373048336416) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 86321394720901) (lf 1080958477897957420) (lf 8560262109091584475156) (lf 86321394720901)) (node (lf 102816082665643) (lf 981879282807078956) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 1117019159478976576) (lf 1695823) (lf 1695823)) (node (lf 16175128783) (lf 6051162634893771505672) (lf 16175128783) (lf 16175128783))) (node (node (lf 1812111379) (lf 136348770959424) (lf 7674593216869081333786) (lf 1812111379)) (node (lf 1080961229026328720) (lf 4832362548) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510330785941) (lf 981901273442500692) (lf 121510330785941) (lf 121510330785941)) (node (lf 3318163) (lf 8560027915313891016712) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 7895981168451274506268) (lf 8191102056431446442020) (lf 120407060603027)) (node (lf 103916332482716) (lf 981884780365217846) (lf 103916332482716) (lf 103916332482716)) (node (lf 122610245066955) (lf 1103489669972656136) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 6124994649384040972300) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3391851) (lf 7453178241490100633620) (lf 2483101701)) (node (lf 12013854883) (lf 8486484144393913319452) (lf 7969903263730184568880) (lf 12013854883)) (node (lf 48933703852101) (lf 119852807815232) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007367) (lf 1103503965503078436) (lf 15504007367) (lf 15504007367))) (node (node (lf 385041) (lf 136348770959412) (lf 7231871356900223533078) (lf 385041)) (node (lf 11068262641749675245580) (lf 8855355984270085161004) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1827023) (lf 1080980466318344264) (lf 1827023) (lf 1827023)) (node (lf 16174948529) (lf 6493920521460625080328) (lf 16174948529) (lf 16174948529))) (node (node (lf 10182836931262867980292) (lf 1080976070084001868) (lf 7969885237237047148570) (lf 10182836931262867980292)) (node (lf 169328347856916) (lf 126450682888244) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 9150666041026793046100) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 7010555456314998652936) (lf 3326221) (lf 3326221))) (node (node (lf 1279039888305635348) (lf 1080949679992504348) (lf 7305793448880598712356) (lf 1279039888305635348)) (node (lf 35738356162593) (lf 8043699250522946633782) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034775) (lf 1103490769752735756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162431) (lf 7453178237092054122508) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 6493992585651732906004) (lf 13221666949)) (node (lf 1026915284114751620) (lf 9150666010240467468316) (lf 8191246189211708604484) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 963886874261880896) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584161893) (lf 1103490772168654896) (lf 7584161893) (lf 7584161893))) (node (node (lf 1695883) (lf 1080963975187660854) (lf 7453367393773962166294) (lf 1695883)) (node (lf 792728653582860428) (lf 9150548925446248644652) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131955422773452) (lf 1053968763756265544) (lf 131955422773452) (lf 131955422773452)) (node (lf 134155586912434) (lf 8559964864919107715080) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10671546515) (lf 1117010364661170262) (lf 7010510433512864399392) (lf 10671546515)) (node (lf 12819292327) (lf 1080980466318344244) (lf 12819292327) (lf 12819292327)) (node (lf 999917328870719638) (lf 1026940568519573594) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195163) (lf 8191237149027105013768) (lf 3195163) (lf 3195163))) (node (node (lf 6936696433977169445004) (lf 837755297430192156) (lf 7453250308979743342630) (lf 6936696433977169445004)) (node (lf 8338874188302428700867) (lf 8412679167994082541622) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 1103492969312894996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 7453223273088327909388) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79174032212100) (lf 85766202163211) (lf 8560081965106489327636) (lf 79174032212100)) (node (lf 3288653833) (lf 8043600165833586163756) (lf 8191327255104513048646) (lf 3288653833)) (node (lf 1495239061920055308) (lf 1026940568519524416) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 136355549880548) (lf 1103496271203270726) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 3288604689) (lf 116557561364544) (lf 7305631313796454940698) (lf 3288604689)) (node (lf 12819226795) (lf 100060390408244) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 8855419052257054507084) (lf 14430134419) (lf 14430134419)) (node (lf 1810621) (lf 7231844327605877866504) (lf 1810621) (lf 1810621))) (node (node (lf 1220745) (lf 1035953267681312868) (lf 7969876233336327274528) (lf 1220745)) (node (lf 105016045559963) (lf 1053967664244621364) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711885015) (lf 1117024657037197408) (lf 16711885015) (lf 16711885015)) (node (lf 3309863) (lf 5682263784414951669772) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 1080949679992602652) (lf 8191237165519779430438) (lf 10805829787)) (node (lf 1026937276964839618) (lf 9150620988537844842550) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772442819) (lf 1103503964563554326) (lf 15772442819) (lf 15772442819)) (node (lf 3539285) (lf 7674638245168773726220) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 7969849200743446724620) (lf 286725)) (node (lf 12819095707) (lf 1035913683047874588) (lf 7969903258232626429990) (lf 12819095707)) (node (lf 1026937276964839556) (lf 963872580610555962) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1603338648727339076) (lf 1103475377529241626) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 614411) (lf 1026906483658555403) (lf 7674728321559367811092) (lf 614411)) (node (lf 7046733833) (lf 8855256905078282829868) (lf 8560262138778398425162) (lf 7046733833)) (node (lf 112713566560397) (lf 125351037239360) (lf 112713566560397) (lf 112713566560397)) (node (lf 199018785882154) (lf 1103500669518282826) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 11879456909) (lf 9060483136) (lf 6125057707475405668378) (lf 11879456909)) (node (lf 1450033) (lf 100062001020980) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 1117004865827766348) (lf 48933972369477) (lf 48933972369477)) (node (lf 991329) (lf 8191075019440519381000) (lf 991329) (lf 991329))) (node (node (lf 1777801) (lf 1080990363466727526) (lf 8560199065293870940192) (lf 1777801)) (node (lf 105015911276699) (lf 1117021358502264884) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 9150666050922397696102) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162411) (lf 6493920523659648335884) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3391845) (lf 7305586274501646270484) (lf 1597575)) (node (lf 10805813393) (lf 8486457122796149047324) (lf 7969849220534656024624) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 8634040099078023069754) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400238713586335814) (lf 1103500666699710496) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 112711552868493) (lf 4295393291) (lf 8559982887014198624278) (lf 112711552868493)) (node (lf 129205167022243) (lf 1080958476085624876) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989323) (lf 981896874993221704) (lf 6375989323) (lf 6375989323)) (node (lf 15772475599) (lf 7231754255613330292744) (lf 15772475599) (lf 15772475599))) (node (node (lf 14161191059) (lf 9060483144) (lf 7453250302382673575962) (lf 14161191059)) (node (lf 3691421747) (lf 6442975284) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1026937269984690260) (lf 121510330671253) (lf 121510330671253)) (node (lf 3383707) (lf 7305658325498614562824) (lf 3383707) (lf 3383707))) (node (node (lf 120409073868947) (lf 8855211860285916020764) (lf 7674611236765148987428) (lf 120409073868947)) (node (lf 11732417495893935505438) (lf 1080963973643763766) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 999920078253801626) (lf 1103503963624030216) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522869) (lf 7453160222693544607756) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 6125039689778361270292) (lf 2483200005)) (node (lf 1351717) (lf 1080949679992864796) (lf 7305793463174249873470) (lf 1351717)) (node (lf 57729259970569) (lf 131948912115776) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1103490771497566246) (lf 1908841) (lf 1908841))) (node (node (lf 385055) (lf 100064886849590) (lf 6494019608349008805910) (lf 385055)) (node (lf 97318390292645) (lf 8412670155297269645356) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 119853210615880) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 8559955857719852957704) (lf 974899) (lf 974899))) (node (node (lf 10537312389) (lf 116557293027412) (lf 8560289133987883630618) (lf 10537312389)) (node (lf 34638307680295) (lf 112156629106740) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610110881991) (lf 1035945568885276758) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 7969786148149640167432) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682651) (lf 7527091322972686172188) (lf 7453376408669798318116) (lf 121506840682651)) (node (lf 5033730115) (lf 9150503894947532996662) (lf 5033730115) (lf 5033730115)) (node (lf 14967070935) (lf 1103509461450686476) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 6125039685380314759180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3539321) (lf 6272640663966070390804) (lf 319495)) (node (lf 6912663591) (lf 954857684640104492) (lf 8191291225207982391364) (lf 6912663591)) (node (lf 8634058124478226456714) (lf 1053958868151468096) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7584161865) (lf 1103509463866605616) (lf 7584161865) (lf 7584161865))) (node (node (lf 1695903) (lf 954865381221548043) (lf 7969885235038023893014) (lf 1695903)) (node (lf 3288719403) (lf 1035922479141093420) (lf 3288719403) (lf 3288719403)) (node (lf 131955422757008) (lf 1117024657037197384) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121147479) (lf 6493947543058389352456) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 125353386082400) (lf 8560036935707285307424) (lf 14429905047)) (node (lf 105015642742935) (lf 1053959967663112244) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 8634103167064992415834) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375389) (lf 8191246156226359771144) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615890572) (lf 837755299040804892) (lf 7305703377987562766374) (lf 8117414157133615890572)) (node (lf 55530505183301) (lf 8486484158687564480566) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 1103466581167652886) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 6494001588452941152268) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 7453376395475658784780) (lf 548875)) (node (lf 14966841503) (lf 7822338307344378200092) (lf 8560226090190170095654) (lf 14966841503)) (node (lf 56630151028807) (lf 1053944574500143162) (lf 56630151028807) (lf 56630151028807)) (node (lf 1603338648727093284) (lf 1103490770692259866) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1663115) (lf 1116978478823964700) (lf 7969885233938512265236) (lf 1663115)) (node (lf 1333122667527831560) (lf 7896044227642150830124) (lf 8560289168072744091736) (lf 1333122667527831560)) (node (lf 121510062301325) (lf 136347495694400) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772442795) (lf 1103503968992739416) (lf 15772442795) (lf 15772442795))) (node (node (lf 14026940553) (lf 126452897726528) (lf 7969732114849716273178) (lf 14026940553)) (node (lf 62126769446957) (lf 1080963973643681844) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522516036) (lf 8855473095452583051340) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 794689) (lf 6493992579054663139336) (lf 794689) (lf 794689))) (node (node (lf 85231410240267290920763402) (lf 1117024658312331376) (lf 8560289137286418513952) (lf 85231410240267290920763402)) (node (lf 855787295844221082) (lf 8486340043499488362550) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558295504352788506) (lf 1103466580228128776) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375405) (lf 7453151215494289850380) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3539301) (lf 5903651739295679725588) (lf 1335443)) (node (lf 2885984291) (lf 963856088607408156) (lf 7674728336952530599984) (lf 2885984291)) (node (lf 40136939708425) (lf 1053944574500405306) (lf 40136939708425) (lf 40136939708425)) (node (lf 13208400238163494748198) (lf 1103478676735262756) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112711552966797) (lf 117653515960331) (lf 7969714098252183502870) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 94564443029548) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 1080976068271767624) (lf 14966989007) (lf 14966989007)) (node (lf 1892527) (lf 8559919828922833928200) (lf 1892527) (lf 1892527))) (node (node (lf 12013756563) (lf 125353654517832) (lf 7231916395095520575514) (lf 12013756563)) (node (lf 12550856883) (lf 131948912050228) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 1117009263874277460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 8191102041038283653128) (lf 3260681) (lf 3260681))) (node (node (lf 8043618171440365453450) (lf 85766739230748) (lf 7231916400593078714404) (lf 8043618171440365453450)) (node (lf 105015911309471) (lf 100062001168438) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853197) (lf 1103466580496564236) (lf 14832853197) (lf 14832853197)) (node (lf 3522871) (lf 5903651734897633214476) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 7305631310497920057364) (lf 10000343173)) (node (lf 55528894341157) (lf 8855464061865049227292) (lf 7674737351848366751806) (lf 55528894341157)) (node (lf 57730333745161) (lf 981896874993221696) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274597) (lf 1103503965637296166) (lf 7047274597) (lf 7047274597))) (node (node (lf 1187979) (lf 981884780365135883) (lf 7674638250666331865110) (lf 1187979)) (node (lf 95119232770189) (lf 9150539918246993887276) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 126450683084872) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1666396739890462770) (lf 6272568599774962565128) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954848892909928580) (lf 1117009265149542484) (lf 7453223284083444187168) (lf 954848892909928580)) (node (lf 65425170161703) (lf 1080976068271767604) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631447) (lf 8634103164865969160278) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162391) (lf 7674701293364533772296) (lf 3162391) (lf 3162391))) (node (node (lf 103914386186381) (lf 819740900531290140) (lf 8560181053094384680996) (lf 103914386186381)) (node (lf 14161584323) (lf 8412670160794827784246) (lf 14161584323) (lf 14161584323)) (node (lf 14967038159) (lf 1103472078591655956) (lf 14967038159) (lf 14967038159)) (node (lf 3211591) (lf 7305631306099873546252) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3383707) (lf 7674593213570546450452) (lf 1368199)) (node (lf 1035923583015338118) (lf 1080958476085526572) (lf 8560289157077627813956) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 117654187327552) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803303) (lf 1103509464806129726) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1140957193) (lf 1053944576715079738) (lf 8560262110191096102934) (lf 1140957193)) (node (lf 4228243499) (lf 8486529189186280128556) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 8634031101774372962380) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 7674539163777948139528) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237141) (lf 128652189450336) (lf 7969786161343779700768) (lf 1237141)) (node (lf 1531963) (lf 1035947767908483124) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 1080989262411497568) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 8560199052099731406856) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 918820090991345692) (lf 7231979452087373643814) (lf 4228128799)) (node (lf 117111747289283) (lf 1053942375477149750) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 1103475377260806166) (lf 15504023779) (lf 15504023779)) (node (lf 3260753) (lf 8560036924712169029644) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 8191264172823892541452) (lf 1106053)) (node (lf 53330676293663) (lf 8486421093999130017820) (lf 7305703380186586021930) (lf 53330676293663)) (node (lf 98531217785703672605851654) (lf 102261024423994) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 1103473178908606496) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000833945388945089052676) (lf 94567328907308) (lf 7969930269934786052116) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 918828887084367916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990906280989769868) (lf 1117018059967332416) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175161575) (lf 5534653800828964536328) (lf 16175161575) (lf 16175161575))) (node (node (lf 7674638256168252833928) (lf 131948912050187) (lf 7231871359099246788634) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 102261024309300) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530437) (lf 963886874932985940) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227907) (lf 7674584199774221926408) (lf 3227907) (lf 3227907))) (node (node (lf 102815008792731) (lf 774704902646890524) (lf 7453232293481722200100) (lf 102815008792731)) (node (lf 12685107373) (lf 918834384642506806) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439179) (lf 1103475376321282056) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522861) (lf 8559955859918876213260) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3457383) (lf 7010456383720266088468) (lf 1089541)) (node (lf 12013838499) (lf 8855401011470265925660) (lf 7674737344151785357360) (lf 12013838499)) (node (lf 57730333745223) (lf 112155286896704) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 1103492970386636836) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980976582794) (lf 9328918580) (lf 6493992586751244533782) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 918828888426643500) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 1026937269984591944) (lf 1695947) (lf 1695947)) (node (lf 1657386792259289136) (lf 6051198663690790535176) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 29139004465171) (lf 131950724382792) (lf 8560172040397571784730) (lf 29139004465171)) (node (lf 12550824083) (lf 117653516124212) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 8634112170965712289876) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 7674611221371986198536) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 1026906483658752028) (lf 7969786163542802956324) (lf 18143888236557)) (node (lf 12819292335) (lf 1080963973643829302) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 1103475376589717516) (lf 14832738461) (lf 14832738461)) (node (lf 3473723) (lf 7010456379322219577356) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3473779) (lf 8560009907512451268628) (lf 11074117765)) (node (lf 125355869642914) (lf 9150620974244193681436) (lf 8560226103384309628990) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 1053954470104891456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032807) (lf 1103500667370799146) (lf 8121032807) (lf 8121032807))) (node (node (lf 1695889) (lf 100062001020939) (lf 7969849206241004863510) (lf 1695889)) (node (lf 103915728511117) (lf 8486466138791496826924) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553901350691461164236816) (lf 1035953265466703944) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859795) (lf 7453160220494521352200) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044238822162438) (lf 1026938372113596502) (lf 8560027928508030550048) (lf 10256777044238822162438)) (node (lf 12819292339) (lf 1026937269984591924) (lf 12819292339) (lf 12819292339)) (node (lf 999917878962176150) (lf 9150621006130030886998) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3293463) (lf 7453367386077380771848) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682637) (lf 8855256896282189807644) (lf 8560262117887677497380) (lf 121506840682637)) (node (lf 15235342531) (lf 9150539923744552026166) (lf 15235342531) (lf 15235342531)) (node (lf 6510338137) (lf 1103486372243030036) (lf 6510338137) (lf 6510338137)) (node (lf 3408201) (lf 8560009903114404757516) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4899086345) (lf 85771235524636) (lf 7305703368091958116372) (lf 4899086345)) (node (lf 3288653861) (lf 7527091331768779194412) (lf 7969930297422576746566) (lf 3288653861)) (node (lf 1495239061920104516) (lf 1080981565829988416) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131957033582820) (lf 1103503967650562116) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2214731785) (lf 112155286831115) (lf 6272613645666841002010) (lf 2214731785)) (node (lf 12819243183) (lf 8855473077860397006892) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 9150548943038434689100) (lf 14295916691) (lf 14295916691)) (node (lf 136905574121688) (lf 6125039683181291503624) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14563860617) (lf 136348502524000) (lf 7969849211738563002400) (lf 14563860617)) (node (lf 1414162721943142426) (lf 128649974775860) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691900407449987498056) (lf 1117019159478976608) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326241) (lf 8560262102494514708488) (lf 3326241) (lf 3326241))) (node (node (lf 6375596059) (lf 1026906483658850332) (lf 7305793449980110340134) (lf 6375596059)) (node (lf 117111747289221) (lf 8855464076158700388406) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 1103490770423824406) (lf 15772475619) (lf 15772475619)) (node (lf 3424597) (lf 8560054939110678544396) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8560289126291302236172) (lf 1597573)) (node (lf 10625756950164884652048) (lf 7896161312436369653788) (lf 7969903260431649685546) (lf 10625756950164884652048)) (node (lf 963883583311200390) (lf 8043735281518988918842) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1099004218327990436) (lf 1103489671583268896) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95117487743109) (lf 1116987274916986924) (lf 8560289130689348747284) (lf 95117487743109)) (node (lf 102815948431523) (lf 94564442964012) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 1080992560946430016) (lf 5436465227) (lf 5436465227)) (node (lf 16175128751) (lf 6124949611188743929864) (lf 16175128751) (lf 16175128751))) (node (node (lf 1812127763) (lf 112155286896647) (lf 7969741122048971030554) (lf 1812127763)) (node (lf 1080961229026328720) (lf 112155286831156) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 117112149942421) (lf 8486484175180238897236) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326211) (lf 6272640657369000624136) (lf 3326211) (lf 3326211))) (node (node (lf 120409073885339) (lf 774704904257503260) (lf 8560036937906308562980) (lf 120409073885339)) (node (lf 1564735) (lf 100062001102902) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 1103490769484300296) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 6272568601973985820684) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 7674539170375017906196) (lf 4630585349)) (node (lf 15235080355) (lf 9150566931048665137180) (lf 7969930285327948841008) (lf 15235080355)) (node (lf 57729796874309) (lf 6443040832) (lf 57729796874309) (lf 57729796874309)) (node (lf 15504007335) (lf 1103509463061299236) (lf 15504007335) (lf 15504007335))) (node (node (lf 253963) (lf 100064618348598) (lf 7305658333195195957270) (lf 253963)) (node (lf 1351106279510458404) (lf 9150503889449974857772) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 1117009263874179144) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 7231790284410349322248) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981046450943836164) (lf 1117004867103031372) (lf 7674755346455666966554) (lf 10182981046450943836164)) (node (lf 1387137825643986964) (lf 128649974579252) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 981902372954128470) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162383) (lf 7231916385199915925512) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635340) (lf 1116978477548339228) (lf 7453367401470543560740) (lf 1279039888305635340)) (node (lf 4362592289) (lf 918834385984782390) (lf 4362592289) (lf 4362592289)) (node (lf 105784551419033653416149022) (lf 1103492968776024076) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211583) (lf 7674539165976971395084) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 7305649324896429572116) (lf 13221798021)) (node (lf 125355869642884) (lf 819749693805723692) (lf 8560181070686570725444) (lf 125355869642884)) (node (lf 129206375243971) (lf 981901273039798336) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738633) (lf 1103492971191943216) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302663) (lf 1116992772475125814) (lf 7674728322658879438870) (lf 1302663)) (node (lf 846773498580123788) (lf 981879283209945132) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912791199888) (lf 1080990361923141704) (lf 114912791199888) (lf 114912791199888)) (node (lf 2040053) (lf 5903651732698609958920) (lf 2040053) (lf 2040053))) (node (node (lf 12282159251) (lf 119853210615819) (lf 7305658338692754096160) (lf 12282159251)) (node (lf 12819292311) (lf 1117009263874179124) (lf 12819292311) (lf 12819292311)) (node (lf 1777753) (lf 1035947767908532314) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 8560172030501967134728) (lf 3244315) (lf 3244315))) (node (node (lf 8117288054694580748428) (lf 7527109337371195686940) (lf 7674611237864660615206) (lf 8117288054694580748428)) (node (lf 1613893) (lf 8486466144289054965814) (lf 1613893) (lf 1613893)) (node (lf 6510338081) (lf 1103496267847827476) (lf 6510338081) (lf 6510338081)) (node (lf 3342667) (lf 7674584201973245181964) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138699) (lf 85771235622940) (lf 7305766418486741418004) (lf 1138699)) (node (lf 7046832167) (lf 819749696624312364) (lf 8560262136579375169606) (lf 7046832167)) (node (lf 114912724082885) (lf 1035947767908483136) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 1103500669249847366) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 117656804573248) (lf 7453205266386399789082) (lf 5436088337)) (node (lf 1433771) (lf 918834384642424884) (lf 1433771) (lf 1433771)) (node (lf 14698569923) (lf 1026932871938179148) (lf 14698569923) (lf 14698569923)) (node (lf 16376365244) (lf 7305631303900850290696) (lf 16376365244) (lf 16376365244))) (node (node (lf 14563844233) (lf 1035953267949748324) (lf 8560172043696106668064) (lf 14563844233)) (node (lf 103916399648939) (lf 1080989262411497524) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885013) (lf 8855473108646722584676) (lf 16711885013) (lf 16711885013)) (node (lf 3408169) (lf 5903624713299868942348) (lf 3408169) (lf 3408169))) (node (node (lf 10805829783) (lf 1116978477548437532) (lf 8560172046994641551398) (lf 10805829783)) (node (lf 954875284410613892) (lf 9150639002936354357302) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442787) (lf 1103509462121775126) (lf 15772442787) (lf 15772442787)) (node (lf 3359063) (lf 7969786150348663422988) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548869) (lf 3342681) (lf 8560145011103226118156) (lf 548869)) (node (lf 14966579355) (lf 1053928081825792028) (lf 8560199068592405823526) (lf 14966579355)) (node (lf 1630279) (lf 981886979388473402) (lf 1630279) (lf 1630279)) (node (lf 1603338648727339044) (lf 1103478676064174106) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1155211) (lf 1026906486276390940) (lf 7969876226739257507860) (lf 1155211)) (node (lf 7046832137) (lf 837764092986343468) (lf 8191327260602071187536) (lf 7046832137)) (node (lf 121509793849485) (lf 126450683084864) (lf 121509793849485) (lf 121509793849485)) (node (lf 1630361895557480490) (lf 1103509465611436106) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940557) (lf 6442975243) (lf 6493992588950267789338) (lf 14026940557)) (node (lf 35737416622125) (lf 1026920777309929524) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972369429) (lf 8486529206778466173004) (lf 48933972369429) (lf 48933972369429)) (node (lf 991297) (lf 8560009900915381501960) (lf 991297) (lf 991297))) (node (node (lf 972865490509791368) (lf 1117019160754192486) (lf 7969930276531855818784) (lf 972865490509791368)) (node (lf 105015911211163) (lf 837769590544482358) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 1103458883646619656) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 7010429357724455305228) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3424613) (lf 7674521155976508391444) (lf 1204363)) (node (lf 88521290514576) (lf 8634031075386093895708) (lf 8560145030894435418160) (lf 88521290514576)) (node (lf 44535120453701) (lf 981886979791339578) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238713586335782) (lf 1103509462792863776) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 95118293049477) (lf 9060286516) (lf 6125039690877872898070) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 1116987273641459756) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 112156629106760) (lf 6375989319) (lf 6375989319)) (node (lf 1925327) (lf 7305541231908302716936) (lf 1925327) (lf 1925327))) (node (node (lf 10403111059) (lf 6443040779) (lf 7674611231267590848538) (lf 10403111059)) (node (lf 3959857203) (lf 125351036977204) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 1035944469373648980) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178761) (lf 7453232278088559411208) (lf 3178761) (lf 3178761))) (node (node (lf 6862900449933387776138) (lf 9150359765465805717532) (lf 7969759141945038684196) (lf 6862900449933387776138)) (node (lf 11732417495893667069982) (lf 1116992771199598646) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 990912328639266970) (lf 1103509461182251016) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3359031) (lf 7674521151578461880332) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 6272613642368306118676) (lf 4630683653)) (node (lf 3557138469) (lf 1116978477548699676) (lf 7674728344649111994430) (lf 3557138469)) (node (lf 57730333810761) (lf 136347495497792) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129454243941) (lf 1103492970520854566) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647199) (lf 954863185621057590) (lf 8560054944608236683286) (lf 647199)) (node (lf 103915728511147) (lf 8486457131592242069548) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843418185) (lf 1080983764853276744) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 5903633718300100444168) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 116557561462868) (lf 6125057710773940551712) (lf 14295474325)) (node (lf 34638307680279) (lf 1026932871938015284) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610110881943) (lf 1053959967663194198) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326223) (lf 8560081958509419560968) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 7822239228152575868956) (lf 7674737337554715590692) (lf 86322065875085)) (node (lf 5033746499) (lf 7896161326730020814902) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099679) (lf 1103464382010146836) (lf 122610245099679) (lf 122610245099679)) (node (lf 3547567) (lf 6272613637970259607564) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3187075) (lf 6494001592850987663380) (lf 581639)) (node (lf 88859811120685952352403462) (lf 981879282806980652) (lf 8560226106682844512324) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 1080980466318344256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121032777) (lf 1103490773108179006) (lf 8121032777) (lf 8121032777))) (node (node (lf 1695919) (lf 954865384912748602) (lf 7674755344256643710998) (lf 1695919)) (node (lf 3288719399) (lf 1053936877919010860) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8043735291414593568844) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7231817306008113594376) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615985488019) (lf 125351037239307) (lf 8560054950105794822176) (lf 100615985488019)) (node (lf 855784546461073558) (lf 1117010363385823284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769431) (lf 8634112174264247173210) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440925) (lf 8560181037701221892104) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 8486340029205837201436) (lf 7674638259462424887334) (lf 1302559)) (node (lf 55531042054213) (lf 9150566945342316298294) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1103469879702585366) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 7010510422517748121612) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 7674737324360576057356) (lf 286739)) (node (lf 1318945) (lf 7896125283639350624284) (lf 8560262118987189125158) (lf 1318945)) (node (lf 56630687899719) (lf 1080966172667019322) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474425541) (lf 1103496268250480666) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1155085) (lf 94562295316487) (lf 8560181044298291658772) (lf 1155085)) (node (lf 1400875) (lf 837764095133827116) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1035953265466703936) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 1103509466550960216) (lf 15772246187) (lf 15772246187))) (node (node (lf 11879587985) (lf 126453166161984) (lf 8560027925209495666714) (lf 11879587985)) (node (lf 7583834161) (lf 102258876825652) (lf 7583834161) (lf 7583834161)) (node (lf 1531272257522515988) (lf 9150621000632472748108) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162371) (lf 7231862342004387381256) (lf 3162371) (lf 3162371))) (node (node (lf 85232590831888008332066826) (lf 774704901304713244) (lf 6494001601647080685604) (lf 85232590831888008332066826)) (node (lf 855787295844155546) (lf 8633913996089433210934) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350227) (lf 1103469878763061256) (lf 122610379350227) (lf 122610379350227)) (node (lf 3440941) (lf 7674512144379207122956) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3359079) (lf 6051225691885624573972) (lf 1597587)) (node (lf 2886000675) (lf 8412679153700431380508) (lf 7969876242132420296752) (lf 2886000675)) (node (lf 48933703852103) (lf 1080966172667281466) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257891) (lf 1103486373316771876) (lf 15638257891) (lf 15638257891))) (node (node (lf 6346382602072256233604) (lf 119852807651339) (lf 8560009908611962896406) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 1035922479140896812) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712335) (lf 1117004865827602504) (lf 1712335) (lf 1712335)) (node (lf 1080992568866095278) (lf 5534689829625983565832) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 14161240211) (lf 126452897726536) (lf 7453277323980437848090) (lf 14161240211)) (node (lf 12282388643) (lf 136347495432244) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834291348) (lf 8486529211176512684116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326217) (lf 8560036922513145774088) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539877081226) (lf 954848888547082268) (lf 7305703376888051138596) (lf 8043618172539877081226)) (node (lf 12819325111) (lf 1026920777310076982) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 1103469879031496716) (lf 14832853149) (lf 14832853149)) (node (lf 3359035) (lf 6051225687487578062860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 7453205263087864905748) (lf 11074084997)) (node (lf 125905692565667) (lf 9150611967044938924060) (lf 7969885257028256448574) (lf 125905692565667)) (node (lf 99135754527527676485877828) (lf 112156629106752) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243913) (lf 1103509463195516966) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187975) (lf 981884783653765174) (lf 7969786155846221561878) (lf 1187975)) (node (lf 103915460059277) (lf 8043744281021662281772) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553901283135817486237712) (lf 128649974775880) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 6493929528659879837704) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 117656804655190) (lf 7674584212968361459744) (lf 1237015)) (node (lf 11437512784544503578662) (lf 1117004865827602484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118211661586583) (lf 8855464093750886432854) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 7969849198544423469064) (lf 3211543) (lf 3211543))) (node (node (lf 121506572230797) (lf 8412535038512355262492) (lf 7969930278730879074340) (lf 121506572230797)) (node (lf 15235326147) (lf 8486457137089800208438) (lf 15235326147) (lf 15235326147)) (node (lf 14967038111) (lf 1103473178103300116) (lf 14967038111) (lf 14967038111)) (node (lf 3227975) (lf 7453205258689818394636) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 774704900767711243) (lf 7969741118750436147220) (lf 1630343)) (node (lf 1035927981061849222) (lf 1116987273641361452) (lf 7674755370644922777670) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 1026938369496236096) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803301) (lf 1103490773510832196) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731789) (lf 1080966174479351866) (lf 8560289131788860375062) (lf 2214731789)) (node (lf 4228243495) (lf 8855464070661142249516) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 8855392030659290234956) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 7969687068957837836296) (lf 2039929) (lf 2039929))) (node (node (lf 14563860629) (lf 131950455947360) (lf 8560081971703559094304) (lf 14563860629)) (node (lf 34638576050203) (lf 1117012562409111604) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 1117018059967332448) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211553) (lf 7969930263337716285448) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 963856087936139292) (lf 7305766428382346068006) (lf 6375612447)) (node (lf 125907840311491) (lf 1080963973644025910) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772459235) (lf 1103478675795738646) (lf 15772459235) (lf 15772459235)) (node (lf 3342673) (lf 7453250294686092181516) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 7969930265536739541004) (lf 1138821)) (node (lf 53328528777233) (lf 8633995046589074866204) (lf 7969786166841337839658) (lf 53328528777233)) (node (lf 98531217821735768226848774) (lf 1035930175722291258) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099005867797004484) (lf 1103475377931894816) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 81000834017446539126980612) (lf 1026915282369413164) (lf 8191291198819703324692) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 954857684640202796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990904631520952460) (lf 1053968763756265536) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974507) (lf 5682227753418909384712) (lf 1974507) (lf 1974507))) (node (node (lf 1204243) (lf 136348502523968) (lf 7305658335394219212826) (lf 1204243)) (node (lf 97318457409680) (lf 1035930175722176564) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307530389) (lf 8412679184486756958292) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260675) (lf 7969732104954111623176) (lf 3260675) (lf 3260675))) (node (node (lf 120407194837147) (lf 7527046286976412385308) (lf 7674593222366639472676) (lf 120407194837147)) (node (lf 12685107357) (lf 954863182198341686) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 1103478674856214536) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178801) (lf 5682272791614206427148) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3539303) (lf 7231817312605183361044) (lf 872488965)) (node (lf 15235063971) (lf 9150548916650155622428) (lf 7969885249331675054128) (lf 15235063971)) (node (lf 48933166964745) (lf 116553870278720) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 1103496268921569316) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 126452897726516) (lf 6272640665065582018582) (lf 7527046286980775231620)) (node (lf 24741897609229) (lf 8412634126500250615852) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1035944469373550664) (lf 14966972615) (lf 14966972615)) (node (lf 16175145169) (lf 6124985639985762959368) (lf 16175145169) (lf 16175145169))) (node (node (lf 29139004465157) (lf 136348502523976) (lf 7453376403172240179226) (lf 29139004465157)) (node (lf 837769598262853778) (lf 6443040820) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106488855) (lf 8855473099850629562452) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 8191120055436793167880) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 1035913683047710748) (lf 8191147092427720228900) (lf 15944730714125)) (node (lf 12819292319) (lf 1116992771199664182) (lf 12819292319) (lf 12819292319)) (node (lf 995415378645057692) (lf 1103478675124649996) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3506491) (lf 7231817308207136849932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 6125057704176870785044) (lf 13221601413)) (node (lf 1026915284114751620) (lf 8855491083462813499420) (lf 7674737355146901635140) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1080976068271767616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7047274569) (lf 1103509463463952426) (lf 7047274569) (lf 7047274569))) (node (node (lf 1302667) (lf 100064887046198) (lf 8560145016600784257046) (lf 1302667)) (node (lf 103915460010125) (lf 8634040091381441675308) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178595533) (lf 1080989262411497544) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 7674521149379438624776) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044239291965446) (lf 1035945571099918422) (lf 6272640670563140157472) (lf 10256777044239291965446)) (node (lf 12282388647) (lf 1035944469373550644) (lf 12282388647) (lf 12282388647)) (node (lf 972895731106496662) (lf 9150639020528540401750) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326231) (lf 7674728314962298044424) (lf 3326231) (lf 3326231))) (node (node (lf 103914386137229) (lf 9150404801462079504412) (lf 8560289139485441769508) (lf 103914386137229)) (node (lf 14161633475) (lf 8043744286519220420662) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018337) (lf 1103489670777962516) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490121) (lf 6125057699778824273932) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740205138888510980100) (lf 819740903416971292) (lf 7674638249566820237332) (lf 9740205138888510980100)) (node (lf 2617548809) (lf 7822239236948668891180) (lf 8191291226307494019142) (lf 2617548809)) (node (lf 1495239061920104460) (lf 1117010363385823296) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136355080093924) (lf 1103509465208782916) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473609) (lf 116557292929088) (lf 7010483408616565243930) (lf 3288473609)) (node (lf 1450159) (lf 9150638997438796218412) (lf 1450159) (lf 1450159)) (node (lf 14698602707) (lf 981896875395989580) (lf 14698602707) (lf 14698602707)) (node (lf 2007261) (lf 6272613635771236352008) (lf 2007261) (lf 2007261))) (node (node (lf 1777815) (lf 136347495694347) (lf 7305793446681575456800) (lf 1777815)) (node (lf 105016045559987) (lf 131948912312372) (lf 105016045559987) (lf 105016045559987)) (node (lf 136903762043093) (lf 1080992560946430048) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227943) (lf 8560289124092278980616) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 1035913683047809052) (lf 7674728331454972461094) (lf 4228112407)) (node (lf 125907840311429) (lf 8634112154473037873206) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 1103496267982045206) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 7305703363693911605260) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3342687) (lf 5682272796012252938260) (lf 1138823)) (node (lf 10625756967207516225552) (lf 8043735265026314502172) (lf 7969930282029413957674) (lf 10625756967207516225552)) (node (lf 1035941177349128326) (lf 954865382027067450) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1099005867796758692) (lf 1103490771094913056) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 112709673787525) (lf 100064618266676) (lf 5903651740395191353366) (lf 112709673787525)) (node (lf 129204227498147) (lf 1026915279751872556) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 1117021358502264896) (lf 5436465223) (lf 5436465223)) (node (lf 1974479) (lf 6272523563778688778248) (lf 1974479) (lf 1974479))) (node (node (lf 10134659219) (lf 116557292929096) (lf 8560036932408750424090) (lf 10134659219)) (node (lf 131953275027600) (lf 116553870213172) (lf 131953275027600) (lf 131953275027600)) (node (lf 121510599237829) (lf 8634058127770183745620) (lf 121510599237829) (lf 121510599237829)) (node (lf 3449251) (lf 6494001586253917896712) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776339) (lf 8412490002516081475612) (lf 6494019616045590200356) (lf 102815008776339)) (node (lf 35738356244535) (lf 1026920777310011446) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 1103492968507588616) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 6493929530858903093260) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 7969687075554907602964) (lf 1409392645)) (node (lf 12013887651) (lf 1026906483659112476) (lf 8191291214212866113584) (lf 12013887651)) (node (lf 44535120437257) (lf 125351037042752) (lf 44535120437257) (lf 44535120437257)) (node (lf 127008828350631) (lf 1103475378334548006) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385035) (lf 100059853537291) (lf 7453232285785140805654) (lf 385035)) (node (lf 1351106279510458380) (lf 7896161321232462676012) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535523156041) (lf 117654187327560) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506722107568) (lf 7305577260705321746440) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10537312403) (lf 963886874261880843) (lf 7969930273233320935450) (lf 10537312403)) (node (lf 1387137825643986964) (lf 131948912115764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511405016791359471638) (lf 8634058128869695373398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211535) (lf 7305703361494888349704) (lf 3211535) (lf 3211535))) (node (node (lf 1279038238836817932) (lf 6863008536317934354460) (lf 7674728330355460833316) (lf 1279038238836817932)) (node (lf 4362477601) (lf 8412634131997808754742) (lf 4362477601) (lf 4362477601)) (node (lf 12913153249393756454942) (lf 1103496267310956556) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244351) (lf 7969687071156861091852) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7674584206371291693076) (lf 7231862348606289805445)) (node (lf 1368103) (lf 94562295382060) (lf 7969903274725300846660) (lf 1368103)) (node (lf 129207314784459) (lf 116554675683392) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121032805) (lf 1103496269726875696) (lf 8121032805) (lf 8121032805))) (node (node (lf 1433735) (lf 102258876825611) (lf 7969876227838769135638) (lf 1433735)) (node (lf 846771849111306380) (lf 8486484153190006341676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1080978823360118928) (lf 1117019159478976584) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007269) (lf 6051225685288554807304) (lf 2007269) (lf 2007269))) (node (node (lf 14429642899) (lf 119856096346202) (lf 7674593220167616217120) (lf 14429642899)) (node (lf 12282290327) (lf 981902372551442484) (lf 12282290327) (lf 12282290327)) (node (lf 53332287348821) (lf 1053962166686449754) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 7453376393276635529224) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615939732) (lf 7822257242551085383708) (lf 8560054953404329705510) (lf 8117414157133615939732)) (node (lf 42336097181763) (lf 8634040096878999814198) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510288977) (lf 1103500665894404116) (lf 6510288977) (lf 6510288977)) (node (lf 3375437) (lf 7969732107153134878732) (lf 3375437) (lf 3375437)))) (node (node (node (lf 106507) (lf 85771235688476) (lf 7969849205141493235732) (lf 106507)) (node (lf 7046750217) (lf 8412535047308448284716) (lf 8560289158177139441734) (lf 7046750217)) (node (lf 121510062301387) (lf 1053962166686400576) (lf 121510062301387) (lf 121510062301387)) (node (lf 58830516477995) (lf 1103503967784779846) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5436219409) (lf 117653516058635) (lf 7674566195271317061658) (lf 5436219409)) (node (lf 12819226791) (lf 954863182198259764) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1035940071327137868) (lf 14698569875) (lf 14698569875)) (node (lf 1827007) (lf 7453205256490795139080) (lf 1827007) (lf 1827007))) (node (node (lf 1777813) (lf 1053967666459263076) (lf 7674737335355692335136) (lf 1777813)) (node (lf 103916399648923) (lf 1117018059967332404) (lf 103916399648923) (lf 103916399648923)) (node (lf 136354006221012) (lf 9150621013826612281444) (lf 136354006221012) (lf 136354006221012)) (node (lf 3424553) (lf 6051198665889813790732) (lf 3424553) (lf 3424553))) (node (node (lf 12819112095) (lf 954848888547246108) (lf 7674737338654227218470) (lf 12819112095)) (node (lf 1026932878448541828) (lf 102259413745722) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8634112179769926238370) (lf 1103469879971020826) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408215) (lf 8560081960708442816524) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p40258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1082211c06f08451076037841ca5b70f4496d53f1809e4b129f7c10d26b94a6e036929aa7db0b5c37e53eb86064dd29f4c5f107b54e26040811b03660632827c5fb00650b0616087918f420776426879083b7077437d81da9f9f3f3c0da81b31f193f3e7e781b7209d1d463c4885b0ea24e229f3c04b02024b0a9c4c1f300ca0d2c9c453e580aa094a212c06f08491efe9aa87bea6df0e541c7481d8222137a3e1c81d0f851f763e287dc8eb31cc439ec8670eb11c4607d808526de1784388873c82a304640a853e3805e100a9f0c70b043d4f7e0fe80e8a7bb057409852a982c6155a3c3c787052d1d0e04592a881971d0c06553db82e60d9a9b7c49d26dd4e8603293a0a7b3008c00d807aa7af044c25580e8a7ab044c9b3c4ad01d14d3e9b380968e83018406580610e82216c3a8934ea7a70eec10d53d181d2041408781e4a79f1f2c39347cd8eb61f329e6c6252797214441853c9a706087a9e3c11327891f6e43487daa78b022c17880e888cb023423253c3862a03a29e0c5d90b7d4efe03093bea6a7032c9a981528f9f032c39e874110ce216c39387cf277f01dc003841288d3023423453bd80da0bcc07453bb83e6020408e834b26e14ee606a831ea76f00dc04b53b3893a01841e393b2a76b01849d9c43308294ec63f384cea75f136407447478e8e032a9d6c06102a54eae1cf821aa723176c9c853a98e561faa435c73d0195214643588510d994e9e35e831ea74b018401e844500ed4e8e2ed84d28f8321143e053a1823a07c4041836f069606349c4939fa6aa1d729a4c01301964d24389478b903a1e2a9cec0e709c54e6e12c939984660b723e9c7c50fa54e5e35c831ea6674ccc9bb5367a6ce032a9cac055059a4e4e11982528e7f1cfc065534b86de032c9a5818ca57f032c95f84cca723032c26992bfa57e1cf29c7c105062d4d461189350a71b0184076809300ee4e2e3958734a71304740a8429386de0a4a9c3c4ed0b761622425c06d10954e1604182928f6321ac3d85383a6aa1dc239dc7ef0f8a1cea39cc78b103a1ce29c0c10505a60c5a9b5c087020a0b4c9b5537f85e609aa9bec7a10f0321343c0484b85e6212a405c86b10151d163a280ca8fe721ac3f9537b864e0cea9bcc32706e54dde1938338a6eb12bc074536582024d929b9c18b26db0c9c9b6478781964d243c3478590ce1e123bbc85b0eed1cae42d872aa6e3018c065935302b14dbe07f80caa6db0ce499283728f5f21b43d7473390d21cca96cc6cd25b2208a9b5c055015d4da64348786a6cf1cf44338730a6cb021c02580aea6c71d04065536190b61f3a9afc3c70a76106238cc0630e314d7602792c28f331e64065535b83f24d660318150a6af4d4c06547198e32032a9aac85b0ea14d4e3a8885b0e811c6638c87428f331d14188871b8e361e623a6c8670e994d0606593410e4d4d4617f875f80da0d6c1354753908a1d7a38cc7190ea605429a7c26b068605429a6c1f102a11d6e434875a8f97219c3e5534b8eb64d26434873e8e231c449a3c76d043906ae04481aaa68b034418b47798ea621143bc53438e9a219c393474990d21d2296cc86d109d20ee04692d88ef71c6c3bd425d90d620ea12ac255003609729a0c8670e794cfe03682ff109708c413547218e42212a99ec01d267700c412947ad80a24ada0d7c089035d1c8e39187aca64b4c943d75339847608f436d53378146126299ac18b03754cce42f879d90d61e72998c111044d4cbe374840f0a794cb611b8032a6570c3c57747a790da1e9a994c26524114c9e37084ef0af216cc0a38528a64b21b43cd532389d6143a990c5ad0df94c7e192931d84ca0d3a429c8530d991fd643087f49013202443687648e4b1c944048586a637204441087b6a6331fc498bc86d10114c5636e866d0de94c4e0878316a623114c0c591368e3f14f422988010b0e1c7c406530f8b124c36366880d10c2214a985c53d26131fc43fec86d0ff94c1e1c6838f06660aa2982d3010db54c0e3b3879f90c21e7a980c02d005e17fa97fc24105fa0aa297ec2fb054d4bee17c82a889cb16c41f9849089b7136c06a84e4a5f3158497bc4e90a194bd600c802f07f94bce11a823307214bc61c68391011608cc17d82a8a5df08cc16582a6a57b0f4495e52ed811a12c41e88468a5d74bac7b784311ec54bae9728f73086a3d82974c39507214b9e06880d50aae17423ddc4b7041615442e8479785d20c441d2879710ce1eea972c447085e3d9a971c7d125c321143a952df883e18c436d52dd81b603840194237846a08dc36d52db80de12c420e52d9896611a296bc6bf05ee4b5625d80e8a5a7049428052d18daa1552967c2010ba1134624e84d0902b219c40a52cd954e0e5460852cb895a138a964c31f258f038c11352c580d2042c03d52c380d201ea960c7cb257f219c3f352bd811a12c423052b5811a0f2c95a52bb89564ae603783c9083d4ade034810d00f54ad623e84a908c14ace255841ca5631b44957c5b5255b0e6437e52ab8b6a1bf2954c2fd05554a9e11c82a6904b21ac41252a588a61632951c64125354a8609781a8a53f1b54321830104d54a7627984f500654a6e11c82f904e54a662dd84ed0b0d4a5e2b284c5251d4a5694a85670ad230f294acc390ae231b2949cc77191a1594623529184ca0a22947c40f089d) (ReplayFast.packedGroup 6 0x1b6aa80c0a505b953fe07380d527b34f6413654fd8a8a53ee25b8422a9d712c4a75535783d64d5c0ab4321840a0e1c17d83b886330c840698318a9f316d405681e4a9ef179c30354f589d2157c28754f3903e208aa78c4f70b4553be09081a6a9db13c429352ef85fa4bbaa75c3d1083d53a63028405904220f21fdc3fb003a1012a73c1070165539602b848529c70f2c1fe54e18cde52aaa6fc32529bb1e9419c54db8cde185aa6cc80f0fc611e2a6bc5ab09e214a2a6ac6c90c09534e278852ca9a305942ad54cf89de14aaa66c6d50c32185c02e83cd07f9532e27785288f1b20bc3c654c987e61872a63d32526f553162d6845f0b41530e0b285790aa953060ce85a2a97f17cc01954bd87d61f243f454bb8be617c401954b989e216829e1c313278552de1ca86fca96b1a8407454b3828e14a2a58c139037d52be1bd86fca95b1ebc3b254ab8bde1862a54c7e3101d0dd61938374a94f0bf4a52c2330551528e042807f099211daa50c08100fe527e10c81bca93b17a4343549b89d61632a4cc087020603a2a4bc01904a5525637d8490a92716b42d35491879210729e5d3cb0c4d523e10d876f0125523602b80b0a9170dbc1d4548980b209629b3c20102224d9a0acc0630a7621ac9718158a90f00fc03180ef29060544a42c74d0e61520e0dc809287470ba41dd83a2a9031b7c12c547f85d20eec3a287c3074551f601e842d082a4f3e9e78076a8f751ec91b8443245151ee2168437245d51e602580b0a8ef0bdc35d84af0d5d51d627b85a0a8e7080c09381a6a8e31674950546f821651b602892c2a8d707dc1a59358a8d303cc0218473012d4a060d381ab025e1682939c0e709bd413e2fe904ea4df49cc25084a724dd49ce940849f24e5519e31d86daa8cb16cc37e546385aa1bf2a30c3d507a61b6a9a5c08305da4d2a3c3c08305da0dbc3c3545fa8160dc2a2ed35f07f9516e255841ea8b320cc4068586a74f044c9d35457896e1092a2ac7091319514e035820901d14d1e3a69346a8a3005c961544f8bde185aa26c20905ea512e1ae83b8874f1f0c1d353df80d64f7aa24c3c90c6a107aa23c0e709b9511635e84e2a8870dbc0f9818ca8830e6416f52d5841a4b52a1fc5f50d2550f62f084cca877047c0b5543980ba0ff29f5c20900d64faaa1bc21d012a1dbe399876ea86b4d7c20054338fc611d2a18c3610db54b5618192d4a85312dca14542f8bde1a4aa16c74b0e6950ae3a4813ca7534ea426654298aa2108aa13c4b7083950961938370a8471c3410d54218b6214a2a0fc3ff00620962a0ec5e104391de60a9877904cd1c5e0a992e10e2d506e25584dca8330d0c1b5541787920ff2a0ac03107fd504e36e86fca823175c29a821d2706054aa07c53b02b150363ec9346a7631f649d8540b8f721b32a04c4b72571501e9798252a80b054c9cf818ea8070f2421254018b621bf29ffc23704b54ff625c92b8a7f71c743cd53f986060ee29fbc3c308294f5e07383b89007200c42a53bb823a07a439a873126aa1cf49ac818d06864ede1b683b8a76b185412a53ad820e122c05953a38c2a4e361e48400a6bf0f3c1e686daa69f4d0c9a641d383a6075437e52eb8f4e1e6a972c11109b91ef69b487bc8e8301b43a052df80fe4d3a964c06f25bd0a4e0418292a52712849d1486d85de4eea435c4a526bd21a603f938c90cf19149754861821e4b2242dd295252505460f5815080f701bc03d485980de4f5a42bc1eb2759214e24f93b4909b01fc9db484580b2094a41fc44925c901de0308076831b02040c6409780fe025a04cc07f01310a560418294831f02040c741938102064a20ac0670829024e03f80928827019c209441980ce106220bc067082d099e032826682b3018c0ac415380c6054a0aac06302a9055e031815688ab021422a409580fe025214bc083052d115e0428456832302040c8483390c2214a413c8611065200643088008eff21843bf482190c2209a38ac85b0e291d2e42d874a8fb3219c435470f90ce1c3a3e3c8670fb11ee63e387b88f4b1f1c3d247958f8e1e523c1c7c70f051dae3e3876a9023208440848039042200a3fcc8210ff11f9641087e48faf20843eb476990421da241cc84d107d20d642688348fc721343f14829909a20a238ec86d0e3920be4368838903f21b441747c58f8a207a403c7c5100d1fbe3e287ee9037211440d4773908a1dca389c8690e251f2643487c88d9b2164366485590ae1b32427c8550d991c7642786cc80271c7400947178e2e004a38ac71500251c4e38980128e1f1c3c00953f586de07cc17683a2a69b0474031934ca71307a49c4537f80da4dfa97fc08b25fd4bee04592faa5fb022c97e52ef81164bba959c06f25654fce08892ca88c3023423040b7810e02da059c0870165186636f8618a54701b4951426b80da09aa231c08d08c5119e046846684e701b4139426f80da09ba136c06d04d909c60368270855f022c15742a781160a9a154c08b05510aae04582aaa54f022c95342ad81160ab237ac6dd0de914a63708528883f01bc20f416b80d605aa058c087016102be04380ae816b021c05a46178dbe185a30fc6df0c3d186e36f861a8c3b1b7c30e452f8dc214ba295c6e10a55149e37085268a5b1b8429652a181124a820d4c0890351069e04481a6835b02240d6442180de)) (q (ReplayFast.packedGroup 6 0x1bc03584ef0aad57ce33784e2abe30384067931509c5576646193152bb157be469826512d1255e21b85371241232e4ab8265119557b613a8f46a9f30e64a7c41df8b5e06740ef55eb9dea09f477c516384fe0a1c8ac4f05a2c63c1413f918cabd3174438055e78b5e1bf283dd07b1d7609fc83355e59f2e4dea984d3090a19578e8cb827f1e29578646195d984ca24baae7c57b01c2037c067806d00d21bcc1b495d92b9e1a64271831f1e52483414391e6ab9f573caf0894f0e1a23f2af0d5d12bbf01bc03686572bbb103c90155d9abb2573c13288d32bb71c3445e55d981c2037c0678069002a008caea869904b2138c18f95d923a646cc1438f14abb309e4aebc2771ee55756037806d2ba717b432155d1924a1c3447955cf92d21c3448648038dd2200c99755cd8cde0962ab9c0e1019e55caaadc6f92ab54efe39687d108664efa1d1c1ed0745572e36a86d90485572615782a9065a571e1ca838cab8b16cc29355c3a5ba107aae0c4b9083d56fe31c953aa2df45bc13d9164ab7b0f2c23055bb8b3a06baadcd33904d54aae1cb92aaab6f160c0c9473985ca1ce2adac4f92b670f6436d55b185d6099aad7c05b07fd50160f8811d03665012ad6c1c929dd56aead386daab5332643518c9cab4f12d434583d908c5569641c8680ab4720e44075061905e1e6a82ec7050e061c1c6455021a0ba418429b9020ab4301b4136802901d14c3e195818b261d567e2f485eb1a0d567640481bcab3713bc36d55998cea1bd2acbc3e72b2b17a4302559382ca5642361c6c30d8a40b2ac8c4f70b4253ac2ad558f83fe5442ac6c24b067a1e843d188290ff2181c363850ea5df4bbca17558b8c96179c30284752b131f9441554e38c32185c02e94e2a9ab1e7c41094d5067553a62f494e90d01561e2f495859046560e4178680a7c700649f1558186120b0aabfc057016d50fe046808b287d55f62f4957b8c0e55e6a6e882c8c7718ec2ad55778d4619d27d0d5771f4e11b47d0557788de11c486e5575878e4d22ab9c6b709c555c6014826a90ab2154ab7c7f90a1955b63fc8854aad716d424a5561aac21e8a450c8d71f920dbc45055698c0e559e41487a0aacb0c9419d5563a08606d47bf48a1810e02244508fc8aab34444890827b1dc5555e36f86fcaaa71e749bb50478bd2181a7e3c29111af022c46b8fc7036a06dc8234fc791ae021c0458f8303663f1aa26c65b0c0d41262f482910d0540ce229858691c3023404485ab11c140b6287901f86763e5e3d287fa91c313c42d348dd802e00a412948c1810e022c16f48a1aabe0d2c80f909f03723e5a44ac69928a9221e2c488718b721c021a8c8a1112a555c470802701ae05ac0a780d9019a021c04580290772230419581772092223419b887511ba0d443d4879d067209141258247110e21c416d831f1f5b19bc37a48dd8dba1bac44487010dea1534317c62f0db52306824887691432254aab88e1004e035c0b580d9019a00a4044839d289a40ccaa9818b044e556446e86dd0af61c0437a854d0aa205cc0b6956304d60cdc36d862f2abe0194ab288c1114208648168edd21f610dc7d65565873e0994487555f810e0224879903103723ec246ec8dd073e246aaadd48105bd1ed641c87b4a8ab51544bc555390ee0e7c43e544d804e035c4b6816aa067233c1cf890292e720a430248fb849253da46bc087011602247d990f5037240ca44ac8e1112a1c14aac4895aaae556c47088fb2092513444a869712e5225604386fb01160b7446b814f06561b9c44a87a906a125b604680892a9d22563d883710e0a2254148896ca09305b40b88fc9810e02247dacfc91f6923ee0bb88fa92e71c14381897291f7035c013816b271623ecaaf4fc9aaa641240db8fc8aa0f1ec43d448fb81ae009c0b5816d2996555c47088fb2ab6062c0b895629f6b3ed487b4fad811a021c03e808b011204dc09a95651f5a3eec7d88e971f663ee410b9506aacb023403e808b011206e487a90fd1dba43cc87d80ed2a0f01dc11783c72a0d558e0438089207e44040dc8fbeaac31fe4287555f8e0a257aaaec4e30929556e383887c92131c14484538b811a022427b85a6909b00dc03b938b1099235e38288d691f71c1c47d856d12115566484839f11ad555e043808902e205b40ed48e992361c344bc48e191c21c344745555837206cc7de503591e21c144744fb5a06a06e47da5553836606d47c35551836e3f4aaa7c4f70b8a16a2aa6c0d7019a089aaa5c2f9047209b29d2d3a52a934d0c9ac554785e654eaaa2c0570165550e0b284ef0a4e50262aa94090aad550611f82410db554fe36d8241072154f604182e50e8954ee118826caa73044c2705537823a4d4aa9ac46308d216b4a785533840a0e1c0d35531821e54be0ff80e8aa5b043c10080e8aa5712e4211552985e20b14a93c233054d549627b94c0aa4717a43055521aa2203a40448390aa3f11bc2368f88aa3b1fd441e53cfa79e104a009c7dd0025546e08881031f1d18ee1ea863b083d546601b846f0129545e21984168e730ad439c5515889210fc86f473981261ce49c2551383e204740c6551181160bec074550fa56a3e32a86c12d070a17140d7550b823204747bd41d583aa089aa84c12d035d541e3898728a6a7018c9a9539f83e206349cf8152aa0b017401955038bee) (q (ReplayFast.packedGroup 6 0x4e4501532fab9e4cbab25c6650cc63362addc12f2b7551e60809478ac930b1430a823304ad591e27885a2ac8b17e4019564387924acab20c3c508da1152b08c6352b814bee11c92faa89708141c382fb2895234e469827b2c2158fe0f89347269958f6b1e898f0496267ab1ec247049226d2b1dd63b18be158c646563b8abe159c6345639846209cab1bc6cf0daa58d699c963385e609b2b18c057015d4d26040811d03e24d22b0cc1b92c3158be2d8852cac5b1b442ad562b884e3dc2b14c4eb0a1950de01f9436ac4f16042e856258b3e06a2b10c55b0afd54f6129861ca70b4e143c5953cabc306e4a47c0ef291d50162c194049f7f140436d4917837206cc7df49058a765784b10489f922e227c48256238db20d9ab10c1f92c3f14ec0a9561d84f6480ab0dc61504b1586615c8092ac2f585c21f844524f1585e92b844b24b9583e168960eac2b111473749758b5a1252482c9751209584e7cb92f8802b01bc00a8023290238cab08c277235d583e00a802304a5583613a8f3eac1306e4b04560b810608bc389560981de0252a1bc1b9286d581e01f80ef11f9581630b96038daa14b2b00c6a30cf157fe77d8f01084e3bf2afac2e72be957de2138ed6a3cf10c48f355f585d63cc2af9c2b9012d57c62f68616abdf0e5c0d4426181ea0982af6c7fb0f4a0d02af0c7570f8a1702aefc48909b9098608e8260a487490c13d920eabb710d42208f52abb31aec27155d5abaa4964226925cabab110c222927caba310b421c843724d5573e21b843308724a22ab9d5670c1954de7b384291eb951f601280150dc2518e36f8400a85b45dc219917892eb1c1c4ba532fa65e1124225927ca65f49d42269278a613147c37e4261836a098242ec6f10e3a21723e8c7d126c24b849b1800902a5479e2158f56a32717b430c50fb8daa155a858d5ed1e5d3f362f6861c9f733ee413b828124121af48f44fb9a332473c13d86bd23693af63ce83409d6716c4a654e9983d643ca130c07f006e025439a873126aa1f64130935891fb06e447e4985930a43ec0db8fcc930b06e40d98fb892f7167c24281da92df123ca31496984c21f624b2c34b05de4d5a4abc0ad0931253e27885d0929313c42d5817f0a5925161e38454925f07c4a9b4917913e1c1438689169257092c9bb491392263acc74981b51d61244e4898e99036e3b72489c1b903663a5a486c24d0c1923f604a88b3a85a04f244fc89f0de622ca45ec4e926124cba459c89f116657442bd8369125e241445e88fd0996244c34c892b121924beae8889f0af60da42be80df019e009400a870d128a253c49795d50d3210044b2831f12de19841f38933861e48ca497c9692bde577a495c2652bbd24862f5880291e71e7c19c41df872e077a3e4c46b08050fae01e807707d61f2439448db8bce181246cc4e9265d230e219843f210122de75f84271d79229e21984311eed227e45b88b306d21bd4037806d002a008c453889f0866480446c827704b2472244fc0df019e01b4034801500463cac46c82591e2e09d47a2831f262a227a453c0df019e01b403480150046230c12c88a71e563c5c13a93971e89230e06f80cf00da2364337893311e60c7c18791e8914f01b400a802304b2230c8cc88a7049624aa461c0df019e09dc13d91b52bb20c7a45bc369116e22cc06f80cf00de01a400a802311b609644618921085e11247888275272e3cfa461c06f00da01a441f88a7118624ac1328325049624bc19c93150c861e8449985e51052513246dc06f00d2236441f88c304ca575449748d98cd619bc46c95ef0996236c1328984916f22dc45949258a6e42c245bc8b71243177c492491f878651f2469d1930502479245bc06f00da01a421784491e4922ce037806d00d2573c37a83692bee22dc45989211e5247fc21b88d32bea247a490d5730de9234e037806d00d601a479490c112ae47fa459c06f00d622cc2ab88d30abe15ac49048d3924a15844a748b392f61bd445b894923ce4c54aed88d3116625a2aedc97b23ce4c5437a88b7129215ac46188b3125d479e499856b12dd25ee37a88b701be033c358831f12f60c3c482856b11e525ee07080cf00da138c8f3494981be033c037806d00d257cc3378f2923fe0c7c21b91e712660c3c47948b389ce005401182590a0601b40128015080225242b588b312ca092c1f3919092931bac453892b064a092c2f388cba7f60ce245bc97b2bb622dcaf785650ad6232cafa8948916f4c5433588b6abb7188413295ef0aca15ac46595f5118d25ee46c95d9116f0054011825901be033c18f88b704ee09ec8d995f12bde25ec384898492f70994aed48d98cd6578245bc0cf01be0c7c03480150046096445b8f0d1e2a57c446c8265130a0c3c48648d9917a0c3c46d48b780d209d47a195f1113f227c12588d904ca25ea44fc89f04ca22daafbd5cf2bed57f613a82771e8957e6abc94f6abef1bd406f806d00d2005401195fd0cde0964afb8f2b241246649d3828123d157de00a80230dea57f4337825900d257dc13b95f91edd57de0348f17239e09ecafb55fd81c2037c067806d00d20c7c27195fb9ede482413d923cabf301b40348f2b01be005401193a72be63d1412c82751e2d57de06f801500464e9caf98259236957ce07080cf2be54b66192824b0bce53dc37592d8abeb) (ReplayFast.packedGroup 6 0x56ae25484628b2b1b74380941307061654ad556ed875e1c02b75c3e925ed5ba61969502adcb0f442588462ad37494c9278427249154062d7819d2d35037e06f96e501c2540438056e793ea0f9c4f55501872a02341d883b30d3e5402b72c0df0b5a52dc1ca86d3071659c40d18459011a0ec444f9501a786540407454ada96252b4b3742cb8596526ab71c5b108fa12a429384f309e211a2b70d29918ed5b7e23484a909314f760a093dcadbb00bc2345533879654cab60c83d10425652a99c57d0a4d037e06f95332d8134ee69d87090e0634b269dcd2b0e0a34eab6dd6772d2554ceb6d95331af75b7438587070e1a35eab6ed6dd0e0a1c0c64556dd99421c24646531982724c62b6dc3950536038434f870108d20e0c1d983d707b20f2c36d95210dee029426c8498adb3327c3868d78adab5b54b6bc7050e0e2c92b6acb790e1a2cba5c2cb850e0e2caab69c2f1055d5b4600e8258ad9f3e5c28640e1804a0382b66c22301d103860708468ad970f6423456c98ff220aab5fc4b505fa5afab63c4692d8b0f641e58616ad8709041198618ad831c0417d84b52d7f0abc0188468ad7b080c09381a8ad77217c3ce87f306765ae6365850ea6334a6498c94f4ad6f0444271551daa3a143aadad5b508d157b6af6850eabe319acaf856b582260c7aa99c6dd096a11a41eb83d92a6532c62b3857119612cd659a856116c15ace019833510cf13ec36d483f90ce20fab58c4eb29364c6428656a389f605a42ad569d93ea31ec5cf8c6f027255943429298aa671b6c1c18700a8c70ecc38046858f3e2032165c8092961037e16580ad0d0a0e6406f969d05c1037e046845b08b216b405686852a66065c06f839905e24f14157811300361264a3186fcad3b08cc95855338732078c0f085a309fe54cc170823300b25a8aa99c0df021e088c9e240df8046037c15752b185fa0aba1bac375264a4dda342c5ad033a4ac42d142cbaa660b2cb4e8451051e1c041ce8c0d0d0a5aba421c70d1a4d1a1634288430f72509460f870d18055abe58f870d16a53036694870d18c90b2ea9982cb181955b6193956cad5b08cc30e42cbad3a0b2c22885ad29e2168c273828f0e020e74342883d10861fd43dc94252d565ab438689e50272143c2b08c14ad5b30244ec813929e95aae602870d18450b2e22884590b5a53c42d184e70da21b54b4e82cb2d4d5aa61f392f8ad4f5a44b52c70b0e1a2ddab48cb25162f1c24596468996c21c3459042cb851e1a6437e870105960b3c1ce96910c3a18641ee866f0d12143458b963f16c12c5e97c855f166d1a263fb87f110721ebc34486c90bd60dc458b569185f60abc011828f0d0a20f441087f52d4a1c345b89691166d5a9642187b9107a1fd41ce828f164a2c3c59083710abe0cac2868af907ba0edc24c84d92a213036a99969d0b5a168ca788c0cad470abcb50c0df00653036b4f84ff0daa1b4427385ad08b2116c14786fd0e020b2c1ce82fb055e006c0a68c0d28bf517c386870b1aed517e64487091939303634c8425181a1864337857f2d42517c38687071af15a86639870d1a8d517e4fc8c9710b6310c09c840f21193036606870d1a8e30b46b8945f1ad530366068c731922325ca2fc3270dd2179ca2f569f96561c345ba569d8b5a5a6e2d186d1296d5a663d29564ad2f094430e5695906620f2b49cd2d0e0e317ab48c3e72b2e4be43258d44ad1f1c1c61e568d8e0e32229abc06326ad5a2e2b5856d14155a262b5856d19b15a1eaf68512ad0b08640dd56778e1a1c146345533acee59f4a9956838ad6157c61c4b358ad6157c59a568184720be4157567f8e121c34596567d81a60344157802d034d54ce22c9532998715ac2b6855f198559ee0fd8226aa67023438082fb2a66081401080e8ac7f15ac2b68b40a82307bca08534b83e64d2a3c3c1f30f0d586607a963ea86f03ecb0c53bf81de50da8b7c0f9277d1ce60788738a2c7458c8b7558b87ca562ab3ac0f50439550e2bc9542aa1b0834a86415983f20562a45c2ed2915597e36b965eac17043c113532f897a4cbaaf9c0412be55756032960aa3cf10e48f355d1aba25752adbc1f52b6d566e370959a83ab08040ea553185ea54c29cfc11d273d520e01f948285270bb4149529381fa4a4a435c06710d521a601b8868acd316bcb3a56498b5659a2b20c05d2c9158de24e9640ac4b081cb125609807e58224abc5b512ad54962d79524a6630804998415180c6054203dc10b00f556ee10395ba8c6718ccb1b5679840e51c297fc68d25fd4a9e17c92a6acef0e1c38054c185fa0aa28cac46508c613c41e5852c855b1194231803107ae53041564f13a3623c4c13d9194aceb06742d25673833a59c62d186d9072159be040808306e959b625d82fd01d159aeb358f1304f646c2b35c27504ee3d02b34c19d2c8d599e118826aa89b17a4125944c91f7193447d566585e609c2b31c02d003209623e7c7cf000200349e75661805a0e4c1c59339072e13dc0d4565f871a0e4c1ca92feacbb08c4137565ba8c2516ab2cc6d70c854d0e9a18076acaf041c05a5655896a0bf434786aeab6308bcad8565389ee17142a956518b8a53c2aa8c059029944061f49522922f245caa89100a65f10ccb0b4867a65e219ab27c10b063d59361c882c525e120fe9978f73107e3dd2ae7cb39196a)))) (q (q (ReplayFast.packedGroup 6 0x2ca457c8b21163617ac37584e9081e1584340883d1002209c419853f069218b2b73c5ad0dbe1bf434c84510e1a5b5433787010dea0dec2ae85a309ce1b5430b83dd0a1a1fdc41c86810bd62dca5bdc9850cae423a576d65114d70dec3804a07855a16b4ac296ed0d3216545358aed1372268c5258a5113a609342f397150f4220a4303864b140d2bb62d695852dda1a642288b7b15da17a4340883d0f3e2084b808993049a5b9ca9157018e1a5c044d0865d13292bb6ac296ed0d3229244e789f50bd61bac19287070d02293c41e870128262bb44195701849a2f6eb8a89cc96f71a6422889b5131e5c044db4a6b855a5bb434c859508a229ac09c8b7b2e362f6c5518c9717460934192833f0f4220a4a7b864b18852f6e09c96ed0d3216b4386968d0e02504c1bd85a309ce2f6c1268bed2aca1e843d188290ff2144428783e70aba1bd432294f719b55c6e648870d1ad55c462ae86f497b72bcc54185e70dd60c949fd956496f704e42d696ed0d322dec380941306f6168cb2884e717b65c442f48681107a1e7c3fa83410a2209341f38a92ae23323c5cf85eb0dd60c945f9d6950d012f6e09c96ed0e1a2f6c2f48681107a1e7c3fa83412aca144412683e714e52f6e09c869917b655943d088390d0217ac6b44bdb97b62fcc5d785eb0ac25476a8e8680ab9b17acac1c3250dd61c725bdc1390d322decb8885e90d0220f43cf9583154e57345d35711991e5c145cf4b7b8d322c2e383970894d716b4b76869908b2116c0469711165622e45358b0b17022e14380941307620ecc1bd80e92ca213642128b6516f61ae41388b3d0612099420791e496f72e045858a6b16f61afc12a966504921934132919cae231a642289703164e297cb808b28ae071c34228971d16e22dccb80c5e90d0220f441088faa97f187c30c83f7297d5beeab38340ad730bdc35f56af8dae4bc2b39c57b0de9567e5f8957915d556161cb819d2e2133b62f495230c0e0f7432284990d7e023c18286810f1a0b0a5a5c0a3044a0782513d6b9067d288e27b8a1782ca15523f0c6d907251976325959688ef1974acb42ad8b2a114434c96ed055a265c3f084771332289c51289c7144626bc12685eb2b3d11de2ca89970fc25bb434c8451142e2d2c5648ced1a6a2f44698824d0122179cb8a87a1105207743f18607058611dc32296fa96975bb42288b4b18c22a5c5cb824d064a56943d0833896975bb42288b4b0e1a2b0c12695a50f425c545e55579864a093419c4b4b8e1a349250bc595132e1f84b574997aa025bda3f0c595055a5bb434c87e11696265c50b89a314a2274c52583e9049a179c19295790c15265e1568451132e27d44c989ed0bd256124cbc4512dda0ab438696730bd2265c4ce9585849a56148805673855a28fa4cbc5e9132e2714126959f864a5c0419c4b4b855a26ac54ac70d13650ab62d796730d3e0ab23f0c6990b2a11445a58a950fc231545518c91192e0fa412680910bce11e4ac4860a8fc31144b7681390e1a35ac68083e915ce024423c87e12dfe2fb2576c4e72b3d2a562ca8b4b02725bb4b7284512b062bb4b818a9507d256943d087f70a2614442ae86cb09d2594c19f824d15312a562f48b95152a0c941269701067d5c0e228970307d256943d087f70a221b2c19d55a58bd25692b81c70d0bd2114455a824d2df21b7425a846307ae0f6436d8681064620f43cf833eab3f0dec2d14aed88a21a64b768595169604e4acf8aed012206c425a8463006200bc00e825b016e05341238f7e95db2bb4b81971eab3f567cb80971aae3f559453f571baaca2efaac1c6992e0d2d2e34c84512b062d2c5358b7b17020fa404885e708f21f8441086050c962cf2ac1c4512e3217a4b8d83e92e3e024423c95830fbd5c7e52f971d8e1a29a2b8dcb1d0e1a2d12b8ccb270e1a2dc2b8bd5892b295c561928338ace716bc1cb9672ab670f5cad9550180620074a80571382260c5ab88c5a32e171b4437e56fb860a12f435f55cd849a54f6192833eaa030f641e5953ca9b70ff430e459980aa02c22cac395011a037ca8085952df65c2ca09859907221b5c19994db0d3e118c012801d278603a416c82dd020e573435f54db81a20394231801d079602c416f94db04b15c2eb6d968d2a02114438096ed073a5b54b85970fadfa5c36382870713e55c2e34c81392e0e5c245d38c9b064a1bac132834f25d65592b84c1390e1a35d4b828bf0ae0f04e43828707173a321cb82d5652e0717acb80d5a50f415bd6415882d0f4a1fe4b7a833eadf7034c073831308c60b7400e80b0adeb1b2c28854d5820e02c22cac0df072a53542ca96daadb32d743828b52a9ab037c1ca85952d1a535406f829d2dea5404228828f2daa5bb4b7d96fd02725c043868d752db22fc2b80cc9b174e5b662f596d8adff1e7cab256fb8e0a1c1c64389f3173a17ac09c96d9aaca418434354d5851e037ca8084510d325bb4a6a968dadb21c14b4654d5adaa5354b7c96fb02725bf6523870d13f95beeb7d8bf11ade0c94a4e906106755bee3868c95293a0fa441e88410fea1f9428985df08e95be662c870d1a09535638387052daa32144f98c87189e52741f481390c92535441e56f5adea00bcb7bc4b508c55bd62f686690c32185c12883cb25ba118ab79c5ed0cd21862b78c4ff034a168ab77c24b29ed) (q (ReplayFast.packedGroup 6 0x16ccaab57058dca1b9c5ec5337865a0ebc99b8366ae0712ec2e8570181ce1742b73c38b2dc34bfc36d56d98796118ab57c6df066617cc36d52b58b664ad2b56c4c9098a331ab4ec323067157e628a86f4ab9b091c19c556f8c2e5abc30f556189de15dc29355338c86547625c841ca95f1b7c95553af846e094a95ac57d25692d2e5a580e8a4cb0cb41d7838c9a6b0a3c420c32d075e0e2a400c4ef108114f629e880110192dee02980ae94cb499493b842d1ee1101669a8b7b1a6a101406f8a652d194ad60a3852e9aaf559ca7b4405880a037c69a8a6516f533b6192880294cb16c425a846907ae54ca420c5770aa5101669a8b7b2daa34d406f840509e61a7c23444059a6a355c06f86e10b621bf4a5b8a6508a25bb4698836d108233b43868405259933b65758bf1049a33b25f3cd630e1a320a420cd351aae037c37085b1296e299422896ed1a6217a495a96e30a5a04cc3408579107a21043cf881117ce4ebc38696e0a93b17e436d53afaaca2fc25f3d56517cd355e6ab96d4a66f4bec1c5531d87220e3417d82a8a63316cc0a3852ca5db0cb4acd4d579a6a2dec06f85b11aae17a437086992dda52dc3838705190e2a745ce8649049a0c94abd4d579a6a2dec06f86e10b6252dc6ab501f888e110421a92569acb1b5c1c54d5794ca2d526a6c5ab09e2149ca6b83cb2b5d34d669a80de9a831c345234d358b5613c42d186e1295e1c02697c5ed0cd2185a606c29d05bd2cf6ab4834090871b84a5b465d8266535a156c5ab09e2038602e80590a59037e0708c0d055a1974532865d01be03841568699096a11a497684510d122cf44218c62967b17ac340883d108220844088b3d0e1a317494c8c5a967b349447d8ac296170cb436d49d796160aa247bc4b508c9037e07082ad13ae34bc6348b3d01c25bb434c82ad16f6037c47b4d2f81c234ba676c88b19d934be383870d1a592f1e196839293af5b64070c2ad167a0384b768699055a4bb42288d2f0dba1a7c23484650d120f5c1ec80df25561b6c191969f1a6a275c6448c7f18e64c644fc49d7978e1c343d08d7113ae2b9a69acd651ad6353498c8a4a91970c944654d2f81c25a325edcbdb2b292fce1f3959717b755bc4154b8189d23502070c2ad01c22cf6532865d81be2e02070d6ed0d320ab497684511702037c07086dd0d3e4aac23483d707b21b6c19186890cba2cf42f48681107a1e7c1258338978f1c345e3963d17b52f1e09c833a967b2cf4386969c967b2fa46b48d5b1a861bb42f584eb17e5197634c865c8d130f5c59e465d88a25c0c3448b25164e2ca457c8b2309d24a642f486eb261903861568b812dda1a64070808d08a25b54380869f07620ecc23480e9079613645c28d2f1a6217a4340883d10422f1c64d865d188d34c66b7870d192934beb83970c978f1c34b848a46970b16d499b4b81855a2dee34f846496cb1c145acc7070ac631b25aac7050e0e321259ec57b0aa52c2e2f996ac959313ac2b583e70a192afe02e840094cb540425a846893330354073831691ef1c1c54b8c6118c62e5c1268649064a57e2463c53b1f25222eab397148b2b1c1c3828a9c8a7f0a3ca4e4349a03e144a156c595055a116c22c85ad2de2561435083490a7e518c46386df0dfa2bb460696ed0d32114447b899918c630dc62d85eb0dd6222a4ccc6992dda23dca75808d113e03a426c8999108611442f58681107a29563cf8a07848e5c524ccc89f0dbe1bf434c8999158e2afc555840f0e0e2b343378701297e1afc1bd95312aa24dac4c2904d04322b0a47bc451179e2f1c5d585eb0dd2222e2078681107a209c44548c7855a16b4a31853f06921a8422c8595011a11444638c6118ca2a5c47b8a06918f0ab429f83492dda1a642ca88c7159234c469a8bd1049a5c543d089d7905223ea463c5ad28c61a84b76869908b2023422889d70e02504c1bd85a309ce231c1928a65113e03a426c84051a5e17ac52a4a65958a2b1c2f48a558dd62fca463c08d08a229dc5e688c7140f4ebc20249d7811a11444eb8a0709b228ce44f80e8940f10143838d32880b17a41268681080a33b24ebc707159914fe1a482ad0b5a5bb434c859508a229945ac8b5715fe17ac3758681107a2084413853f16aa1b7c37e8b3315da2d4445cc40f1117195c312453f8d3223ec5ab4349855a16b435095852dda1a64b78845908b6023450386df0dfa53ac5768349117214fc519888b13f229444e986ed064a1c1c52c866f0e0252fc1ce82452e2a1e6c3d3931c8a7f1b7c37e8aed2dda04e429f89d71746310ca8e8c7293af04e43838bfd19c654746ab49b98ac213a4ab048b98d3226e459e8b6511722e042078b850cde1c04a5f83b306f6554407484d90d7e0414a988b7a869316b436f86fd15da5614b76869908a20d244eb8a5513de27dcb7389c094ab1b7c37e8aed2dda1a6409c853f14aa2c2c6208c712a3b158427495612ac92c2e09c970494ab2e9c5d08b990bd613a42b1951c93af16b436f86fd15da5614b76869908a22c2c4eb866f0e021bd41bd855d0b46139c36a861707ba1c3428689cd148257343f849d78e0e29544eb8a372dcf17ac375832509d22fca585c5ad2dda1a642288b0b0a7f04e436f86fd0cde1c0437a837b0aba168c36a86190c2e09141ee9686869316b436f86fd15da5bb434c84512dce) (ReplayFast.packedGroup 6 0x548c1f28cb2af1f2d14abc8bbcaf0b5e145a9578d8196206c2de578b99ee0f9466253fb8dda4fecb8a5703ae061c02bc4cd1b16a634545e5978509da5e1e376832527f55e16561957917955e0e0f1978182f20782bbfcb69160a2d845a98b3709da1bb42b083e710a95c463229710ab1b196cac647d78fae20aabbec57729954c369869298aef716d4a09577987ba182abbbc1470afa14a2bbac5e90d0554fea9f931caee31e5441657698dba4aaabaed7152ace411ab58c3e72d615d5634185e90bd6323aba6c5eb2e971bac1328626ae6b12ec3804b4b8b6a5d2c1cb9735263a0e441c6802305f60ecc5a5574b8b9211642d2574189661742b9dc4b52b6611a2b9cd49b2b47568c340570980621402b67c5112d925652b58d75d2ea155be32594f6a80f314461f975919214f9662884c5187d4a963308c42a4bf310c551856b04922f6a29fc45307d258a4b5887f7031220e429f83909a2315ac5f94cf3a8c210925edc3e92c522956b64860c8d0f0fa45ed46538bd61a1a30dc61b0ca51a163838c4e8cff0f8c931925f08de402a30dd70914aa0da433f8bcb295e33a4694839718be1c2c69595570cde16bc5a986f51a360c9430d857b03123454b9c84ed06721a14952467f86d22954a5797092ade344433786f50aba186c2bd818927ca33cc5a28cf71a022ad46278bbd2eaa13b4376832506120ce43d0879b03ba4c5c38e82bd0cfe526a9f2d3e5280e0f8cb58962908a61fec5ba8ae717da53663d28a06a80f333c5568bad166e5d34479c247064a23ca9f2cbe316d234f4662832509d20f8cb679740a05b0c94275902c9a2355bc52a94af072e517cbb497712d4e2ff41f184531a220624ba6880d101e1e7c0ee87e327c9344652a956f2ed252bcbb88bfd28be114c1f184eb2d4e5c241cb973b0c3619acba592f90a221434099855d2ee6344436c8333066a5364a03801d2c21501ea0395c307921872a6cc5570aa605c42dc81db0b0e023ca6c4d11872e3442bb9cc6d0e163522ba5c7f70ff607743f187a527cb11d4263974a8c370e5cb9d86f50c36060c0bf833303b64f9430c57719a061c2c627576998f25d163858d60a8670e5caf34bfd987a1c2c6684af7860256e252aca550ca60da43868709295e5c241cb8b1f18ce31246328b972ade19bc1928c5d0dea30dc2628af70af6316a57bc45309da1bb494c8af7101e0f74a194a558ca65da433786f50aba55bc1b4870d295e5c241cb8a551656310c5518ba318fe31541f1832517fa58a252ac57b299a5abc2ae8a550dae1864676c617189701741294a558e1a1b7c30d86db031217942f6974509d65dbc52a8c4b186a2e5462985bb19d92956386974d2eb220345498a5517255dbe58d975916395d165cd8c7d164631acba283252edb1ba4bb5c4e910a95da6ab794af0e1a1c2464e8c5719025d64622576781ca1372bb2c4b308c95d8e27c86daaec312a4232575d901a1fd4b144cef995a15ac677575b8992131462257578992131465d571f848e0c248d952f18b725c7a30dd73b263a4bc400d803107fa186abaac24715695d2e6458ae9048e0c24b8a82bd1a6a2fbaba3c30b061e2a72329c6532adf16bc1cb9556a66f12cc2314d1187220e3417d974a9a1f0f8c97c48f391e6203257bd56f0c2e06242f2930d2549218e0b2933690bb17b430d4653adaa5d1ca57975b0ca61c145f3870d0e0a13ac42e886315ee15ac6234af789d61c343828af708a65d546234af7864a338c57b83e30a1a2ff63fd87a52b99218e2758bfd176e5cf4bab485d8e121c1455e8d11178a344c19286991a1e1bac2f5871d0f365732329d75b295e5d1cb84865317e2341466997311ac635e41f184531af6217437587de90bb2fc41928d7915d634146bd86870bd61f7e34c8d748d0f1c74419879b0fbe20f419c847988f20adc34346538e0621746628be31ac22b742b783250dce1a646ae86530de2217c3ce95cc90bb1c0c38384eb10ba2e7419286e710c615bc61e48638e0e5d7422988632ebf0f8c61e4863872e58a4b5887fb0ff206243d288632e760ce437882450c8a1862baec703199e35dc1f186992c5235c43fc865310c61bc242ecd031a02329c5de856f064a1b9c34c8cff0ca617ac42e575bae1259dcb849692aeb313ac229856b2eab0f8c2629754aeaf0f8c26284532eab143423a97538fc61fdaba3c3970dbe499499b8841032a5d1c6bd575189d61622ba7c16506cd5d3627592a4ae97275c1549749803600c41fe5747865a5bb434f92ff0ba2153436d574598760f8c62657438dbe17b436d55258b8a5492ba0d5cd15b95cfe2da801d01520fdcb6f573d97e215ac5db573b8dae17cc98e555daaba317ab9cc24715855cc66b184eb1a5958feb1f8b4116f215ac5ae563fae6258fc2b88b32ae632cdc2b78b52aabb15c461b4cc3979615bc5d64cb1810e023406680db2ab92d665ac8cc319625cc2b9bd2892316176c9465733ae4e0e2a151c02304860a8c0744b59ae6e2d64b9957379a2a34b42b48cb2ae6b0224014931cae67334c2b08d4aae6334642b28cbc966313242658b30ae5f0e341c7808b2e4d5cb6044808b071d5cae25d92ceae5303542e8572786660cd401957258112021c0f15723844a07940808186ae4317cc121571f873a1c02b6fd6df092d5c7624b971b820e138ab84c3972e0f))) (q (ReplayFast.packedGroup 6 0x2dda3efc3cb03621bcc6738bbb0fbe15ac3868c3a99cf35746628d6117c6346c67b8bc984ca0f8c26391f697772f246738cfb24be32945dd8cf909964ca292fd6ad24c63dbc80b83e310d133ee67d8cc72d5a0f8c9314ce79aba33146b08be319ee099426392089793346c6738bc91a3a5d5c99451bd87c615ac931519585420e64420487181420b722c5c189070a21c42c54d218d5203a41d98d20a1c3073c37e4d21832a0e3a2b4cc370ad2316a64fd5730671324686e8ed1086643625f3c19d0b4d2b9e1ed972695bb0f242104aa38e061c1c63348cbaee20b0a431c397076606541c647e58de643823efcc5d0e16348230dc4eb09da34622e4c3b105fa0e2a23cc5b30a51078e0f1861b0b9211e45aa8d6e8b931c1443181e388f2078cb46453f8fca0ce20f1c5c90e0e327c0f187df0bd214fc23c88ca8b9314fc23c81e316f22b9c3ef41e383c61f7a29fc53f08f25a3229fc7050fbe4c9c3ef85e915460cb4369832308f21c3463b8ba725565be40f1853f17cd078e55186d90b660e5cb24819d0b4e17240a385b30a5a078c2429194954711e4b4687df15ba327c64884790bd246f438388cb953a0934993870718f22a8c63684ed119546f63ef8add193e324423c8ae7a64e358c2f48d4b154613b45734d6b8db634d62fb964484af00c412b4c918e0a3242650c0fd276132463ef932719212086410879f06820ce409986c92ef214b2648cc910b0211e46508aa3954635ea650c47919225a3464f87df0dc211e42f4870d255631dc5d396f9064a14fa64fc4792da932463ef847917ce2b760ce83970dc213c4a9f488b89f2540a3efc7df0c362d543ef88638c3611e469847df8fbe2b7464f8add19221f7c445952508f20e5cb4687072daa17a463c824d09d6218c465cb9d0dce232a64fc7071539324656e84792d251f7e445952515ba11e46b197310fbe11e46bc85e912f20e5c5bc8d7b0e021a842dc930703121624406880f0f3e20e4acf8d350d051f7e56e84791af217a444595252e620ebc5f88b792b3e0c943cd871d0dd61f7c6bd4add8e0a32844458add0e1a35ac27584792a4a186c1cb891b193e35ec38086990d4216e498381890b12324440786d310720e2c14797549ad711e4a928be6994311e463284790e121c341d78b2f193e2e9c650824d064a55f434c864d1935350e98b97509a032a1434c8a80992317a464192ab2e723162632c70d154d2dd6b60977496970b949c2488b88f2222cb468d7b2d265b542f48b4b16ea1c1cb828a9d18da2e7412684e911952dd66a584e915cd2d2e1cb9265033a2a8a573cbf12f0e567a445c47915ba5a346bd87050e1a5b542f48c77154e58ec274824d11162a8c5d3832527f5222e2748397033a222c9328c59174e0fa419286ed10a92b7623c967695470e5c93296ed032a2a5e34f85d091174aac369819d1695194e7cb85108a7f114c54b44798ca64c9c23c853f0c360e5cbbd8cfd1ad6194ca928d5b08a6332c47b8ae31a4a0fec1f18b7104aa091c8de465388f214fc30d8397190a1c2c6b6977b19fa0da45f48ae31ad6350c3768aa316e20c944458d5b08a613b42be92b5262a0f743298d689117222c551c4790a7e186c6a183972ef633f41b48be915c634945b88ccb07c64be42ead4d90ff514fe30d8479072e1c34bbd85d52a4a4c9c29f45d58c3611e41b4870d173e2c9c19283970e12324cbbd8c51192231bc2ea8c7b08a62a5c2f58699191d175638684790c3631bc445861b0e1a11e41cb977b18c21754a038c7a8bab186c23c870d18c20e5cbbd8c51033a16bcbc193e5187e023c1f192f92ea611ea29fcc7b280e318223cc4792a4a5da42ea861b06d223dc9938aa315ce14fc6944aa3a64e2dd45518a6915ba2b0c1fd824b18c92a8e9938b751a0209341fd8aa324be20b43d28c652f09497e880979095472a8c5f14d01a64e2dd45b48b5307f60924632c3e908a609548de4b75956a5e3c6748b45049a1e8462a88292a452cae2be86f488f31b7423c839728c92a8e5b4978b049a5c543f2d5672a4511e6bb485d506d211e45738d292f2614fe6808b7517da357c1f4824d2e2a1e843d188290ff22434b88962888f30e5cbca861b0baa5da41b488f70bd25e2412a83fb18ca11e45348ad114fa092c595447998aa17a429f855d0dea1914aca8823105620bc3f28aa308a611e48de4aa39a7a1584662453f98aa17a4551853f08a60c8c8de824d2efd31965de8ca7168a092c330975c98ab0fa462a4aa39a7a33dc27483e9154531561f38ca6989b1bd4322957a96570c942f484e927f52a8e124850d2d92548a2eac6dd072e51942ea4475a95211d254bc6ed09da4c32445c5b309e25dda2ead795152e5da4386861b06d22a8c2bd86f50c8a175462a925f18fd1756386888b09d6344461a83e908a61a1caca85d50e4b1c94411488b989a2e6c591824b11164402551c8f70e1a31945518c55165631fc639824d0abe4a945ed4c658e1a17a4bcc84eb07f65a0c632976f04aa092cbcb83e908a646f2bccc70d189a2e6c6358b2307d20c942af86ed2ed55e5e3308c34af2b1b74a194c658e1a34443438c34952f5da43868c6518922a5c1b48b97163e093419283390f4220a4a9183e5186d5e4e5738b75049a0da45f697150f461fe468095251a8e34a41f492f9199d5ce62299738af23) (q (ReplayFast.packedGroup 6 0x3bc0dc96090ede0882ab8d57101d1606613d8fecb02f00ec03b5815886e46bac09d33904d9604601583feb01f04740a9580d846e5222c05d541054d602610283872501601e7b285831ebd601684c8433211d56f625995bcb00708e431b826cb003427429d908eafff16f408b97fd8b0206a2bfdd54125f9428e0f690a2aff30bbc3ec57f7806e01dabfac12b02d55fce25496d8afd70064bf557f186560dcabf7c207034d5fb604180811f655fae01783feafd300c4017833726bd4f260f593c926b15f9e027861704b1507607e941cafcb27341328a40afc717b43358618afc308e417c826aafbf12c41e88424a87b10bca1e57dd860209c2bedc1392ac92aee24e84ce956b15dc37a4aa9956a2aa455d8ab8afb309a41294abb8d321c2455d4aa98cae2aa2bebc6d50b46169c1ec9336afab16bca0957d38db21552a4fc4fb0aad1d96195949f073e1d943d78372afa301747fe57cf8b8a4652be6d3670956154abe5d33904dd5f2631c92b8af8f00e408d81b301ea5dfe0c7977f00ed503e25183c708253eae08d81e9031d3e6e0fc940e9d2b5824a4281508c5b3eac74a827f1f3514e6316853906a5591e2d59646af8b1fcc3ea57c3aaca3e5ca7a57c1849614fa29cc5390e395efe1cf9378871b06741cb838ca96716cca59538783164e1abdec42d24cd5eee27b85c50ab55ee6193871caf6f53cc31457b58a76215abd9c32b073e0d3abd8c72b00ed5ebe17e95412b915eb63208cf6a86f00fca1b548b83e6522a937c5b924dd2f9e2d78be6aeef16ccbbb56bf8d1e5afaaf9c0f12be5075608181d4a90703bca4154ed8b5653b2b30c3332cc12596032896484c3018c130547f83da51fa3e8c0630fa123f601f88fca79f07aca9f516f887e00f403b4857a2de10cc97088570022000c9e757ab810224babd4c04f26595e9e1818700af4b209430657a382724deabd0c05b07f95e7e0889374af3b0bf42e4838f025a06a2a5ac69f29695e6e17b952caf33015c02d81daaf2f021c0468496af27022404685a6908f57447ac88471ee95e460b4978f8aae5e2ea688554af1334dc4335711ae4e00cc09f819909f65c42059c10101655e1e2f883f10c2d5e1630f86190be20ff2b50c0d92d415dfe3ad8728975713ac2884ba997562ea2bbdd76705b95de694e9406aee313c427a81aeae4b16cc0a39724aedf17cc1278618ad875b0c15757678d2a1a74157575787325d562da9556aea707fc0ed573d8be6536ab9cc03303325cbab8fc4f907b55c460af8130ae0b10e443451d5a3aa3dd413b920ead9b0b7c1708313055d0af614882bcad83195462045698ad2158c2b78c38ac770a449c29061a0c21a0a432c7a510ca1bc290bc20703b546c658e83e31635469e262971ea347022404583909fb73f6c8d882b523453ff6046963a9fe708341c64fdf9fbe485c7fe82b723693f7e7ef82b305723fca7efcfdf056a469ab56c0cd01b20c5ab49c4f70db55a0ea808468acef54042315671976a154ab24c29106e159160689766a4bf17bc30c925f292f017430b534581c64d1299dd33b07f933b636b823519d948ee10281ae86eb0a441ba5205805a525a7b5d2051ed609ec91d563b879600caacfc4b508c14e4e9c98c150ade307a9c9c56d272555ee23385f107961872a6dc01b0062536aaaec2651a4d54fe08c8152a4df1294937553981ea086a661c2fb055d2eae661857117552b9e36c86d715cd53660bb8366a9a312dc20f5243a4863dd2a54c53b125d48d622d84909a473d0c916842d2469211e2158f62833716bc27f819b108e2e0699b85a6908f16bc42385a308c6066c96e461b8c362e046914bb7832e168a5d5cbab175a15b45db54079a6e1b6a9fdc03900ed4f9608d934aa75b091c14453938ae2304a9c2c24726ed4c3693f88a725154a96556856d1555497e2f786932726186269bc32f1a6d489e02b93aca37b2acc575856b1599465627b88469a6f0cc40194d21895a1372677ccef0d7d34369138f5104f647ca67dcedb0a763d9a67bc30104d933be25784dc99cf16cc27885a7038e535a5fec4fb06621b6a5eac161030d2eee056956a976b53442bf4ba9ae7a2f525adcb4d188e31a42b58c8c969b55742b7856d18791f3e03387ce967f048c09286da96630894b664b0d886221a2424cf7510d2406a423c5af0b41202e193832517151f7e18786b48f0f08bc3c3477f898a46f2344c4ff0b45162e17b831e89930e6415084c9033a16bcb3886ff071d132634b86df0bde0a8434984b5295e11841eb83cb0c2e4654322861d004a00c495e808d07320ac435486a31a421b6c13580a105ba0c14b279539021e1bf42d98d7b0fbe1bcc1918245079611441cc81b117762c3426486b5108e21243ce880b0efe162c94c838f03b61bfc0998689067a2d8c9488b008993132c59884c91752339c6554b0d848a0ac45a68b0d167e33bc5e193291a192cfe59f8b5b237a33741328f2910d23fa25adcce71a6d2cfe5e991bd17692c365ad8b83167e2c342b59328969b2d345fe8bc319ce34325fec4c5176a339c66e4bc9a6fa4a425a6cb4d098a2cfa5ddc32317762f2467b8bfd0d6a211c3ce880b067a162c09981da99ef2ef467f8ce7a5224df419c4bfd898e2ff25e4cbef19a235cc6818d2b07c609948fc91f7085e47d25ddcb73166e2d4c5828b451792) (ReplayFast.packedGroup 6 0xc3479f58a981123ba404698a8b15f0224774808b1e66007c01580171e965cbc1b788f0b15b24f4c5798acb14f0da406c802904d63c9400b98a6b163036400b802904da3c94c53c279314d62be0158017127a100c22988e112c562b61f48f52b15713dc2d458a98b4a601c4b158a784b23c42c52c97d1263198449858a3806200bc19b56038b620fccb0194c8b14300bc27e94932fde1682c4fc395313a0a74b99589d80660694b97589b81160234a17569787f25a5ac4cc2df020a02c2c4bc5f3049e5322c4ac3890db50ca619481350675624e3828c6cb1231c145ce588b8c7219da6a8cda71aa23a2ac44c6df0dba24dac3cc13d1bf24f3c7125877888a112c21c8e7130f239eac2dc4331c65615e2aa84b70aad506636e938b8dc215fa6a8c4331d012ea611897ac926f1ae433d469db0b6352a09ed889027a24dc2ae86dd0dc21b445ac855703022ea434e8da697531b74c45469d807224dc09e9889113e1b7434e8dfd02322ea474580f900ee1c9c3a6941902a92ea66fe855d0da21b8436e8b590aaa1b4c088938b1aa24b541808e6d06ce393c1a58ba88d3b622409e89370aba1b7437086d1113e2d64c2b85570aaa12dc0c098771b4e11242218e8b1cee04449c584e30d3a4aeac3bd88930ed623e08c8154b11b38dc35e8e2cb1171b7c31a8676b11305c409e58878dbe1b7433d5885849634ca5b2cb71049229a209ec6dd027a0daa2efc24b048e2b8a09ec1330aba04f40c381650bbe1b745b2856d30b71c3463b4b658266157409e818702ca2d942ef568b88f656243064b658dba2d946a5536d8d920ce241bc24b26d9177e2ae8133027a061c36e8937106e1b842ef85e31a76389c35b8e22906f1b74370985b1a291c8e39188369a2f1a6433b4ca38dba1b845ac48fd81ea01da09ec8fd02792d469aa81390ee2507247ec1330dee1be49f381e50dba1b84b1f81392d16291c2b79872827b24dc2ae86f70dbe1b7437086d1027a2d4447e8e2702e6155c9f3867b0cee36bc31c8e151a2e51bc35e8e1d1c46126421d84731945345e13a8e1891fb04f40b9987f0bc22d4449b855d0da215549f398771b8a3a2c6fe80ef021a348408c846b11f92d4636f86e11a2e092c5a858778dbe1b7433b86e116b2157436887498c6a155a09ed877310605cc6f48119279e1d3c3a493e71b6200fc0dc813cb1071b7c02782590466095437c93e727e20b72c3bc55d0dbe1b7437086d11c2605cc12a804f04b208ccc3b86f900f64f9c16e58818d7a19eac3fc6df0dc234941258b52b0fb017412c987b8062100226fc481020e12a426f587980ba6172c3bc55716b161d622184491ce161ce6598139140132f665d8703197961c605282e0b0df1214201586d89165232c35c5e72b0554fe0fb953eb0d303e48b753e388d64f8ac33c6dd0dc232f45a081391415619620285a08ad31c1c2b457cd948e04e46964d51b0ae354436897cd01d1618e36e86e12c7e1b7c8de824d2d1334ccb448d6eb0bf15bcc2f58618dbe1b743708cb599965a2465a538b8dee1b7c36786e10116005c0158087011a033406d938b0d261004b6f84dcb0bf15c4692585d8dbe1b849c658598e12334ac2bc6d1040207f42aa4d758e1a35d2c2ac70d174d356636881630aaa08040c34d518da201ac03785569a331c346a54937926e346436f86dd19823544326865b1aaa1a646ac4cc18dbe15bc32f8cc09a331b7437098551a3124de2ae98590c8a615c326865f0cc2196c49b53d18dee1be49e8493782661b7449b8b411272337c672813914166174111985f0d3b1a74bcf585fad721a6c598585d8dee1be436e81e527ce061cc2dc16506d56166c2b86df0dba61642b7856b1add616636f86dd19b2615c2b686df1995615e36f86dd0dc2615c69986671969615e36e86e10cbe198465e58558dbe1b8432f8d16b0a75e4c2e853adad8a118a9bed37d2759614619286eb04ca5734313881f0f35613e05082e0b09b1b841cc9464b097092cbae58498a8a4b6ac23c3d70b3611a2c22cb3f0065610e78a8437238d505600d9414b083014c05b583f887e48bac1ec5b107e6149abc4d78900655e6e25d979aacd3117cb34583b8b9e1c027f9c2071fe560e6132832b069d46765508c970522302a858d19d21623c6a8ced19d04f609dc8dc519da33a0a048f5583580c260d2c1bc0f701f603fc780583580c6019c7695833806200a4011801b072e5ccac18c23129114f76278832d034a4f72c17c4ef305b05942ab582b8dc216ac37e40b38df60b72025c04b016560a60b694caa98713bca61472589d617a41f4860508a61c92c13c05b0a4d4c2e97b84e9261540ce2769032b04b0a841c7838b0dae04b4b128692b0471ae4b2a452d8b6614b2c10c1b903663ec2895c083010244aac0fd7350d5d607637582652f65606e2558422a1f316c4297503187ca18127e5cfcb1bfe06e46d64fcb836e06cc6d74fb79f6e06dc0d98fca9f6f3edc0dc90f89b0740c47c548e79b063e02451c8e70272228a81fcf91207e06d48295045a06e06d48255031a09a06d481c4d83a06206d48224d7da0aa3e540da904096ff35f46c14b07837206dc8814a7f848e09245bf4a5d94ba2c1c1238a7e94bb092c1248a5c9afb195432f86631af9361602793ae9b0736146c186511afd3616326865b1b091dbe3308d828443))))) (q (q (q (ReplayFast.packedGroup 6 0x38346cf8e8b1cae44ac73680f9093e0bb49d84e0d9cf639e46fa8dd91c1a399c7288e3301f2127401c82ed045a4d226cfcd9f2ac70a1471b4d9f81f2127c26787eb26c21cac42986210c4609b4c0b8e28994336846ce8d9f1b2a36646c7849f010a0bb465052778dc21b7c1fd947d0dee1b4c37c83150626006c00b805d01560b7c24a84b50d1e03a493b92b0a2c70c54858956322c61aec7458e711cf610e4a368da0a7571b7c37c86e105be515455f52e9aa96551c16f51638d76458c00f93ab2ac642c437b86df0df21b8418a83131b4239c4c3b83fb26de0b7c9748494a2c742c48b15563a162558c2229162aac742c49d5955f8d763682aadc6dd06d55156018801d2ab55146a428156a75742c418a92c300a24eaca1fc6bb1ce14eae858916308821aec0c28e88a2c71aec74550b1a16210f421d843f1d1e06146d350b1a1624f9c8b1936f1cee112c6cd536f80ae61728b1c4bd1aa210c42258d9ca16312f437b86df0da61be437083150626458c1fd90b1092a0b7c347947d079612d49e28401003649dc15752e98d1e1b4c37c806f09720f24c2e80e92b82006cbb392779fe610128b1ce770896111c6cd81851ce542c637b86df0dc20fec02e84950796100283dc0f9302e45bc7185065a6a61f440088412996f32dc502813916753f96974820507153a868328fe51d4209f474e4fe584fe0a1c7f250659ffe60647565043a2c657ac783503f99da0952817c18513193f26083848d1a413f1e7e18fc5a28e09fc7794fc3850a09e477a4cb1a0f632c4762827b20e13c2609681a6996332c413e8eb6931b42c47e1898d1e1242c47e1898d1e193f0e8588283050a09e478f4f0984fa3c227a0c11d0e6a1cc439b93550e7a1dcc9a693ab03193cde21984271eb9260e21e927492a7120c2c895bc926b006cc3d490f9ee210e493b401f803e24d44a987070d32243a4a9c655003d24d600f89530cc624d24a9c667003d25064a085630ada254a4a0c9410ace251a44cc08d011602241c783930df61b642d34889810e02240ed888913063f1c44c49098e0e2422476c291011a021c045808901223fbc7d98453031623b248bc917207d3cce0dc8fba9e4f16c41f997969e17021c04594409dc7005c0148258923702340438494803f007c48d489588a6568c2c3401f912a036c015801f083a1914b394d8385da1c62658c27f050e419a4c2c087004e005c0449781029924b615b82b520b5246e00f802b002e00a401395c281e3191421c9616803f03c400f88e8918b021c04582dc9143558c817487d9f8643c40db9042803f0da4322827f0dea228406c80d70772007c06d80cd2ae2021c044857d02fe060c0ed88c510fa1c3444148c5810e022448d8fc92abe239c1b788a29143191437a827f003e035c06d80cd01b255c4043808b011205fc0c181db11424ba4b2c89851259228606c80cd002e00a418b8253131921fe46288e3114221fa4c6c27f050e0a148c74989894655d24c3d3850f220af248dc087011602248888fe3036a06dc8ab817920c903c607883691236261c32b8938930b557c47381b3130306dc7e2491b923603c24bfc699063d246e34c836928a903c60788645123621ac1b580870112191437a817f0306076c489892c92fb26146c14955810e022c47749319e6624c474d82b31d4124c615a82b71e1924b6444865710fd248e40c836a9237033400f80d701b60364ab895d291df0e5416e48eb81b2035c1dc489b9efe180c7c440f181e221ae06694509033061437a4817811602243dec3af178d03c6078886b12366294311834301b2021c00b808b0052022413682591e123c747708e9d045a0adc40b8f2129161ef4149481786ba1bfc76588171e5903c6435891b01e2188c4be8623126103c6c52802701ae0364014827301e23b2c0b58531103103c606c802904e6023479383c70946021c74e80891dc2022c78e806701b6035c03e811d03e2205c79686ff1e420bb41b788190a6217442c081930ec61d4c3ee80cb08ae03c4079867d1e3e51dc79448198056005c32288190c9610d4215898112aa3cac79185770801206649c96731245205e0448ee103e2023479383c7094600ac00b853b0b06170c40c881726c21f6c2098455085611ac1ff8f22912f06d410e486b923621ac34c88971135235e045808926dd225e38086450dea1a6435180d9019a005c04580290112096418f88d7178e225c78582831e61235e06680d9063e005c014825901b6035c00f80870056022432295710c8605fc0c1857d08024b2cb2f81db23ce225c46b887e913726344c0486b9136246a3e6c86b0f9a56da44dc08b1e82226c0448ee311d60364014869904d6191432186d7125923ae310834306ba3b3437f811d02b23cda44dc6450d4603640668017005250fc32186ff0d321b5c18f892d2dda096444bc08701160b6c44d865b12fe225c14888ea9137226c4c4829111dd24b606d80d901ae033401580170772468c37d8cb107fe138c8f389350cb624b2a1fc0d900521d7a7a0c0d900521d7c04680d9019a3c9c34c827d063e3d024c6c65b13193cce74f8f0b05723cc248dc08d01123d7c77498b1314e260448d86fb287e62bc4c586ff300e258c47085ad315a253248dc0891dd2022c7998d9d01b20334c5486ff0d323d2c4c6836f11e252dc48d831d113a) (q (ReplayFast.packedGroup 6 0xa5416982c91c56020c063831506261f240d881c303a238046e68039023601bc043806109725e6c03b949927be54c471d872703ce37a471784a10e9a1cf43ec818d07424d623e4c02500de1e1414a82d3059238ac0418087018e018402486e10626255c6e680390f92006c25c979b2f5a526471d8e2900ee079c25082eb26811f2618a80b1004a01bc3c2829505a6021c06380490d621f24250979b1c7500963c282d300921b8471984330d7238f4012816f1b9a255e029814c82df1b7c3708e50804b0b4c71986b1062a012406382950f0a009471883c3007a10cc24f82c91c56021c03081b1038607447008dcd023601dc9a587291c5e57540ff8e290d3e4ef2012c433093e0b4c04386df0dc2015c0b78e350f92100ca4680250362070c0e8979b1c02373471d811b0072160c0fa977e8f931b8423580ad099e05343f58dcd0e564fea0b7c0570dbe1b840b7478585a6047214ac2d301f2047635d8e36818f0c4c06380f501da384c9c08dae818f41ec08e86bb0dbe1b8418982b1018e38dc7389381058a01746df9455023f1f2442640c7823a1aec02486e10562047c4ab80c71c3a36e443481b1037255446eb40c7858a515437b86df0dc20ac402e840308d61254063884d1b5d031e36f805d04b208c411480230dc20b14a2a840308d6012415886b124ee55444268db51b6636a4175803900ee1c9c39787850fde0a5494984cf1b3e19f46e180c71b5a20ec2c097c6a4ef0ac40d88869225736cc13f86b91b89367e3589293099e370c24d82071ab1255e3708e131c6236c443481b1037237340f0c05b0299047e08e86df0dc20b4c7188057023e05be1e5986e823f04741698e3100ae012436f86e10d6238d408f8077007237340a680ad07f5047e24e86df0dc21cbc3f784cf08d60fea08ec6bb06260ac435883dd007a367c08f82d31c6e10fc03b872b0e5e1fac08e8abb1c69047616980770e4e1cf471b82c91c56012437083130d621f4c3f792931c7612cc08e816f12ae02ac0a696251b9a38049c486ff06de38ba0b7c16f0d7238f208ec5810b3e0474700416f88c24af42328031078238cc34a826d093e10543118e28823b07a437080772f8e1c9c3968dcd0e7a1dcc029814d036250740c78e39023a05bc6f4411f85620c4c35d8d9f007a0f7402486f70df21b843588499023e36fc6d8843f058a515403b872f0fde4a4c6e184bb157636f423085810b3e36b40f081e92f8e55446d44abb88da2aea08fc0490562047c83dc6b922c5047e01e907b023e38da83dc03d0dc201dc4348729036206e4399955128d237726cfc03d1c26388c9c0843f1b5e047e08f94689ab31b7c37c831527864f140adc0871dc60b7a08fd7b10e69012636f86dd062a0c143588019022e598c024815b023e04841b5817902fe04fc1a18d591c7237a47008e1303e24d3407a875725c21fbc3968d9f1c6e62348b18e3d2fee4e946d88e31091602c26cfc0f50dbe1b8422485e120f64f8c26a4d59805e006436f86e10802012436e836b0686056c0bc8121023e1b7cb318d592256367c7058df3269a0a149708e770e5a1af4c3a98169ab303e407a8e230d7a35626cfc0491b3e44ae36e836b0686056c0bf8121023e0124708912b1bf24d3cc0b4d9f8dba1b84221963f049661826acce1310b30a14713415b805a216436986d102b604c410286dd06d60d9c1038d590dc25eb45da48599ab205dc3688d590626008401393c310b21b7437083150d72367c25c962090b3008401386dd0dc21b4442c93d50afe057c2ad4d599ab2012436f9663022e38e401d955b068605746fc90b126b24b84396912b00ee03e41428e890d7a3a3a895c049005e006436f86e122c6100435e8e73087e3a22858c1f704ee39ac1ad8e4a9ab301240388021004e1b442ae8ca31ab2057cc2b93c29c1b330409e404980320c54961804899831b743708cc11c1a157c2b38b5c9c1b330436e8e0d30fd330636f86dd198261fc2b1824b1add330636f86dd0dc2157c2b398848fdb1b743708d151982352a024c0491b421af48b186bd1b4e1b7cb318d91003200bc36e86e10802366c3018c3f0e0e3362024c019005e1b7c37084010fda556c0ae8d8b00c60d0c36f96631b22045c0108027005a0ac46cd80490d72369cbcd8da503f24d643a7873328d2361c1648d95010608b438983c304f23674bd68d929cf32d646d147ed8fda1ae485847ed9b1e556c1a18315022e1ac43f6811f0242362c6c681f126b21d5c3f7813f1cf203f426a85e102fe368a73cc02f00321b7c370846b080602c46cd84731b0d1fb625e83150d621fb435c8d9e9c43056c09847ed9b12363c07e8da52526176c3f587ed26aa1dcc0f7821d0dbe598c36e836b068605740a88de91b1661fc0c2813930f237e4706c56316f1367e01080270da61b4496b820b040e04c239dc73b099d32de23781b91c4132860b0836697771b7c370831528fa0feca369277080200c401783cb29022eec0a6985d177600ac018846b22c60c4c3588ca12786126c34d826d196e383407c84cf0fd61cacc0b80770072373265bc6e11b4e36746c48d930c4632da650c6f7092a0b245dd83c1005e00ac018846b22c61b4c37c831506261ac47f298a1035a32846cf4e51b0ce197cae74e0daac63a2a6cfc701076e556a650c1e725aa5e6c10598351942) (ReplayFast.packedGroup 6 0x371c0f58ddf00da1b446ee8ca30a6215542ab8157096e4d546ac8771040e50746e481b527ce36a20e8c17b0dba031c1b5835f0562119c9f381d088cf04f42988ca281bf12e406f43c38dbe08c412c40dfaf5a19040188424818f005415880c71b2605ec0b98dcf1bd6521c9f38db2818f031c06f955b02ca506400a955b02ca1b743708e7881bf05cc063c3c3030a0f0c06382b101be119a269c1eb0a6e055a233c17b03a1037e06f86d10aae328a1e1c0df018e005415886b11b1636746c381eb01de521c6c4817f1b4614dc0ab87570fde557c08ec49f0bc210bc26940df818e005437b86d30df21b743708315056201bc1b58367023a362c6c394871b1226140bf8da30d7636842f086b901bd0c4e2988b5881bf368c3688da725aa285c06f8da4823b1b4c36e80c706d60d9c0bd81850d7604720e1c01d083d047615881d1041e1bdc37c81e50dba1b840e185e1023a36ac6e381b9027a28842b18a46823b178407e83130d7201bc36883150562378c25c801f1ab24b541028a1702390c4e18a82b11c1a521c9ae8db083a337046fc94871bbd070e6df8ddd290e37da08ec20f023a0464a438fcb2822370a08ecde31bc2037e29a87ec818f1ae400a82d3018e4f9c13c8da6818f4f9c6c8402582321c6200ac6b901be03d436e836b018e0d741ad8343004a00540249163302e1c9c3a682770dc237ac0a8934d1b9e380c0e3895681bf1b741b580c706b6037c00a82771c29031e06f8015018e1ae442c40c78d72031c0bb811d002a0a146fe411d802a031c0bf811d0d720a146f1411d81ea005436e836b068600ec0a892e10e5a0472063c0df0dba0dac1a180250592005403880490dc2070c0e8818712ae06c40e380c71c0a37b472a8e172c320a142f08e570d7a394a063c02500e21b7406f801506d6070c0e881870dc201244ab81c706860ac4116831301ea031a189ce1b1bce047c6ff40c7804a01c436e80df002a0dac0e181d1030e1b840248957038e06c41a180c71be238247359619050a178473686bd1cd1031e00a822d004a01c436e80df030e1b840248957038e0dac1a182b1018e37e4708811f823e4d32063c015045a009403880df030e1b840248957038e00ec15880c71bca0a4c3c4872b023b41ec03b40c783da009403886dd01be061c370804912ae071c0d8836b0686005406396750ee24d5408e40c783da005411686dd06d60d0c01d82b10bc233040ab874f25c24da4396829300ee031c70741d182da0d7c0e841c381be1b741b5801500e204cc0c3835f1c1a09dc725418d8106360a06fc6dd02e2060c0bc836b068600941648015062a0ac406f8ddf1ba2371c660822d031a06c40e18dc9273e0dbc6ea835b03a309dc6e7418dac1659ec0f381ff1b92055c6ea811f8e9e4da414940df8dba05c40c1836b0686009416480150076018418a82b11c1a39546fc8083045a046485893590e9e4da438980df2c1659ec0ff8e11052639aa06fc3c10dbe1b8405380ad080639cc1e183c51cfa3a1434b96e4818f1af48b14025802a00ec01280c701f201dc393874d01be1b741b5811f068636a40c6818302ee36bc0a88daa831b047c6d48e0d1b81047e36e836b068605fc0b681791b8236ac0c68dae81bf0c5401282b110d206c406380f9002a00ec03b87290e6651a442687270e9a1be412282df00921b74370836b0686037c08f814d02fe05b40bc805b1c3a39cc6f9818d998205be0f58156823f009415880c701f221342358015007601dc394873328d21b7c37083fb1bad037e0d8846b0dee1b8436881b9036e047c65b8e1d0796037a08fc6df0dc259ec1fd8e0a818f009437c8015048a0b7c02486e10562031c0b7814d003a016c08f80ed109a11ac37b86e10da21aec0e880df8d1e037a0b7c1b110d2047e6df86bd050a371208eccc102ad031e06386bb1bb9031e012831505621aec6df8869036206e40db8e232cf6383a012c6f9002a091416f80490dee1b7c36e86e122c61af433b80251b7e09dc724806d0c7208e4bf08e7b068610b421b8e711d120fec23584951ffa016c6ee835f030637dc74a8e22804b1b7436f91630cee1be400a824505be0ac421f84490866009436e86df0cee1b8413b80c70c725f8473e8e6f06860fec1af817f030611ac6fa8dd91d2a387a063c6dd1c960dac0bf817703060d0c6e78deb290e3852012cdbb0c7209dc6d94015a0f6063407c8025023a0b14a2a86df1dc6031c18986b1023e05bc2338db922de1cbc3f784cf0936128424f8dc3002a54b2233c11f004a047436f805d04b208c4895416f8dbe1b84235816f07430174201416f88d636e42368dbd0d7212d46e284630d2a551c13f8db2823f0634012811d058a515402486e10562047c1d0847310d206c4aa88dd70d7205bc73b43a181f2213208fc0f90dbe1b8402e811e831b009408e82c52756063214ac0ed1099063683d818c83a339c42388e82831b00940e882b101da2134012818d03a31aec6df418d88d6009408e82c528aa0124158818d03a20a54238943e852b1b8474186bd1d0e21a40d8955102de376a0e8c6f70dc21b4406f81b110d1063634a95470d721aec724827f1d15037e231933708ce039406f81a70b45047608e80251b6241ec07682b1109a11cc71884bd0d722eea012c2d30f0a00940c6843f26de38c20c6c0250f0a))) (q (ReplayFast.packedGroup 6 0x3e4c8b781510bb64ea20fec0e5023a3e2c31a92b91f12134c7c78df901ba3e0403281e726c61cac8b741fb89a63e3c6fc80dd1f02079c0fe81fb03fe21b47bc4df981f203f46fc4dc383023df2652c6211b863a4c0c08f7d023a3e2c2698f8f01ba3e04072841f084653ac1e483d30a623e3424980852a3e058c7bc89651f0e08141068f7b0b523e4c2c18ca49b87188408e8f8b01ca381420f83c91b863e22702c0dd04c63e026e1c4d31f1e03747c0806503ce45bc39382650e9a1f6404080091ef64d641018f78823b04747bc8ba9841209a61058700823b134c7c7849f01ba3e040f382691efa03f408e853b1f260834103886d9f0e3deca8582ef06962ea208ec4d31f1e09a47be849f01fa215c749811d0a6509a62698f8f093e03747c0818103f608040ff8e931ef63e4c7c380f90a7621b208ec4d31f1e127c06e8f810a6e04747be818103f607fc7498f7b1f0e03e4436411d89a63e3c0f380fd0bc209a43ab93550fde1dc49f0811c89a703747c080d11c1a3a4c7078f9504f2370a134c0dd1f02134c1348e049c23034407284e29c1f03747c08e0d1d264fbc7bf80e304ea4e9c7c24e0d81ba3e047068f9501ca034413d94451f09383606e8e0b84fe3e02704d541055d38161a58f869c0703ec07b8df99efa0604749426983ce0824102820d1ef2542cb0f8f9281bb37e413480dc9bf3038c135801b01a24b0c06e497f840e1c02134cdf901a218dc1348f9512fe3e14700c2831b8537e606880e327b103760718e9301ba54ec6fc40dd81ba37fe31b8f9481bb3a4c0f380d101c636a46ff8285050e3e4c7bf8f852cce54ec1af835b06ae0d0c7bc8f8701ba3df40fd93131ef6542c18f82c5269a1a547c1874f06de1d6cadb81931f1a1604b9d4dff841608341008f7901ba3df26fccf7f050a0a047ca8f8501a2038c9cb4ba981021c6218dc00d1f061064310954a81bb3a4c07a8f8703ce038c06e80d71b5237dc1428f7f0462599caa38ba906ae0d0c310863d1f161b6c21c831b1f26081c7bd950b269a4e943ab92e11f121f4c39686b300ee13fc0038853082a3e3c251950e9bef3e141438e92863703d40f380d101c610e429d84a70f9e215c17482ed1f1e3e147c186bb058a0c6a6fac34304d5008e0118f789b9f3e3c08988c785023e12011c2311efe00a40118dcf0c8237444638f8a9b9f14c401884211b9e3e2a6f8c20902d537b61748f85022612bc9de497f85e609b408582f312fd379e03683630db64d7c095929d0a010e9e1d387549bcb518420f4de1821251b26eec3032c2212e401580e89bb70dbc0c9477983ee018c1a5800b26c64dc43bb800f04cd002e004800b0ef137560f581ed1ef20d947c34dd18c6e3e5406a80d101a603346e88e931b7e35626e8c637050a3e526e7c53b1b31372e0898f8f093a127c2508f8d1f163e4c1e885512a39372625093909b8f18fc36d4dc3a6ba3dfa6e0c63929fe107a6dfc069021603a26dec36d0362069a3e3c1131f1e043c7be80eb01aa03447c4951f22de10fc393872f0f8e1fbcb1b84cd0b02176c2e88f929b6b07b417487d89b5f020c17693629b5b0b9c1758f85278e3e0a6d5c4a71b3101ae6d5806b1f1d36ae0b2849f093a3e2c96d8f8c80d701ac089810d1f0a3a4c6d2c35f1b2b09ec7c0406b82ca05840358da902e63a4c1af83591f0236547c58d9fa8c24aca6cac49b09463e3404680e905ee09ec7c24bb786be3e02359d35f2a0903fe07f842700ce127404287eb26c62aec6c686b31f2905d66c180fd00ce127404281751f0a36346ca8bb726c5366637f8f9282eb01a408581751f2636640f681e91f0e3dec04492d49b3351bca8f810b0a6603f4033849d010a50f43f387d905c64e5a0bad46f2a3e03f424e85db099a1fac9b081749b2b4d84a0781851f2214dc0b98f789b1b0b8c17282e71f06600c7c04d83885e14ce0c28f9082eb503c29d85331ef205d47c84d5985063e12463d2d5118d34c6259984699830d0c7c183211ef532de23e97f2994709f47ca4c65aa963e0a5ddc2811efd26164c28bb783de07b47c98a178dfe3e1a4c2c1711ef9216600e92b6909b14a4a5994ee8fdb1fb47ac843324c51fb6213842d1edd1f262f085d322a51e265aa8d308f0b319457545418a821b6a39dc54b26711ca61ca8fe48e271c4c15b82b31f3d1c4e7cc82b52169180e63489fd02722cba11ec0b105b508b62d78bb683a313b444a41c7aa3e42120a8c151212211c47c7415188e611b47c6411f823e467c17491a0823f0b9417691aa818f00c411e94db08050126079846f093a1cec0494015802a012408f8d8f02f2060c0b88d891b46362c09e85370a6a36746d2806f0402031a08fc11f009206040c28dcb08ce3892063c4b71ab1012602483432ab5012600a82b1018e01b435d81c703a2556c6d08d8b01fa07ac0248d8906b6521c08c81511b32361c3a782c905a64da46ca8d91045a0634149849b094236346ac82071b4901260bf804883a3061402441c782ee012208fc04d062a4b0a024c0c7041e005402486df0df21b741b5835f06b607446c581871b3260c46c8811f0d324ba208fc6e105620b244ab8d95038e08b408f8d8c83a31b741b580c70d9e1be40bd81d11bbe1c4c35e87ad22c6378c6eb93e725d209a4bf38dcd0c066182389c17b018e1b741b5835f03a2) (q (ReplayFast.packedGroup 6 0x9c06a849b0c664fac25d84b51f1e3e4c7c681f50b06032c40d93c086cb05cc749434582ba3e0403281271ef6020409480bb022e00b41ce81f30c661d743a98345093612e425d84b50e8e3e2c7c98f8d0fba160cadb83c706de16f422b434582ba3e040958129004e36a41a2862f1f2a0d3606e827d04fe3e146df8e92868b009c01080dd01d21d743a98633024e3dec0f9839d02ba3e040958129022e00bc01687e918ca0d147c6886706ca20ec7c185811bb50d160178633024e3dec05d81f302ba3e0403281290256009c01080dd01d21fa43ae87c10ea60e7408b802d1b521a341b28f8306de4d2ca4586db03260e941a683450bca16144198767077a0702346c0651b5219f436d868d0f0d319631981271ef605747c0802f025204ac013802101ba03a43f4875d0ea60e7408b802d1b523e4c6328f8d2b6e0dbc7c1885906c931967bd8867125f11a423185ad0b45219e032867d0d1e1e1e3c38f828fd336a44338f93094e12947c58f8d08421fa436d48679b5224747c5849f1f1e219c2518f8c90cf219c26c8697266d24762a884208ebb18cc0938f7b03e605747c08065010204ac09480bb005e36a4065875d1f26247424f849d1f163e342a894672fbd247601781290256049c7bd81f3010202ec0ae8f8100ca18cc06580270042037424d80e90eba3e4c7c793d5021a3e14436c27b1d25219e35787cd8d161b6a3aecda9094e3e2ca3395c08c67008401380dd01d637e407484af1f1d16f633e8f8306cb0abcae382a882bb05741b240bf9f1e044c0868df6817702fc35180bb05c600b41364365805a09aa05fc0bb05c6045c01680bf095e12e425d84b51f1e3e2c7c98f8d0b7a09cc1a1871506ca3de429d8f9b25c6503a1b2c02d01760b8c2de82731b52049c09583651f0e5ebc31947158866360c74945bd8d5602fa115c1591ef102fe05d82e30042009c01680dd01d202fc1578f8305ca0bb47c28f8704da37447bf835b109502fe01382e3004202ec0178019005a36a4b9380bf04da031631e86da817f00bc013802100325c9c1b680bb05c6045c016812b09fe04bc7bc84691ef63e3405f86210c823e2c06187cd1b31030eae392fb072502fe13983af2b922f1a05dc2e3005e0064010802701ba3e0417782e705d63e1c7c28f83017e36fc74980bb2e4e0e1c1bc80c32c9a09dc7bf40c39f020bbc7c38d991f020bac7c1868f1f1a19f41778f8701760e1c7bd836d05ce3e1401380bf004254c47be886d1f1e03240628117005e176c2c195b70ec61f743e284570b7a0f1c298951d1f1502ee7c082e71f0a037401382e3017e36fc74982ef1f0e0084a988f7d10da3e3c1758f83019202ec017802d1b520abc34683b90662219c37f88590d463e4c09584211ef25ed47c540bf9f0212d47c684b91f160f1c25d8f93004221b47c782eb1f060b9c7c282ef1f0e032406280c3017e0b8c08b802d0d4e0aa415782c506da0e1c7bf8f7b0456160cadb875d0ec61c543e2803b0b7e3a4c2ed8dc290db03742578dac90b31a3436d47e9896a1a2ca9a47e786ba3e1a3edc2f7296a0c7a3e8cf8506020a1c7ca86370ef354ec5dd463385da3e0a008c1f700c637e43bc85410e4e1cac3e5874d02ae4d64298801101be3e2c24f88531b5e188463245419bf236a48b78f8926be01dc219844b08923e2c7ca8f910c6618e42a084208ef307dc003800300764d647bf87572a8e1f4c31088530e2319047c545c78972037417b8dbf002e01ea2bac085094237e425c81811efa01a406e853512ca3e1c18185751f0a042c6df8ddd003e3e522bac53500ca02140f784a10bc237e406e82e70e221d1c497935303621f14bff8f7a89ab0bdc9ba44d39b5e3e0a266d3bd023a3e02101c7d1082507f60fe801d04063e5495b821f803a01ec7c28d8d03023df407d83d11f1a02141e48f8907a600bc06e8da91f1e124c0a8849d030a3e442f0843b099a24743f487e70fb61f646da963703d607a47c385811ef23deca14855102d65ba491d420383fa0f441e48f890406124c0a881851f1e10f40c08f7d1f221784653420390b207f6a6881fd0c823e020fed4d1023a07ee31a8f94823b09e413e8f7f27e23e1206ec11d1d2603742698f8f01a206147c8946d08763e2208ec0dd09a63e3c08e8f8b01ca10fc2258f8928923e520a9d6111f2903762698f8f02a612747c684a11f2604747c580dd30923e4206ec0dd1f02134c7c7815309423e4c1068f8704163de41a582011efa081ca85811d1f1612747c683d11bf21784a3593c90eae21b43f786b109aa11acb7292bd0d2a171c210415389a63e3c0f381fb1efa080c7c38209040a08347bc950b1f26176c0fe8f910a6a054c3ab87ef100e4a4c381857483fb07f40c28e928407134c7c78df9194a080c0fd8f7d01ba3e0403281e705de032c3b987791ef2082c7c985db1b921ac410f886d81a2038c1dd831f1f091de606e8f8100ca134c7c78df90406079c17793630eee0d2c133800f0e31080e2698f8f1bf204747c580dd1f0203940428081017e3e347bd83d1040608147bc8f870ef214c420e41fd89a63e3c6fc80dd1f0207f4040800100123dec10182051ef23e1c9a1946a83fb03747c081fd04fe3e520fec1fb1efa134c7c78df9023a3e2c06e8f8101ca18d495c8f8903fa0bbc17582e71f0e3e0c7c2820d3046) (ReplayFast.packedGroup 6 0x154439d8f79074a1c9c3a6826f04da0d0c17f815703ee3e1a139c03119ed07f6b3281131f1e00461a1835f06b60d5c7bc80111f0d064e01d88fd1efa0a040878f8482b317bc30e41278c6a4ae4b08867107aa187205dc127021a3a4c0ac80ba82bb0f24b0841598226049e7ca86b7095e138a05fce93017e049c7c286bb00de3e2c2518f8d00da3e04067849b1b5209dc7bf960f0dfa11fc27040bf82b2037405f82f727a905660058029002e00ac046801f1f1a3e542518f8b0c6a570a093c06d1b2902fe74980bb9f0a09ec3e88f808043599c5dd400b9b5200bc0058f8b017e3dec096812f0042126c25384a31f263e342cf87cd08d100860ac8f930176380c01082f71f0902ee0938f7902b23e4c18d80bb1f0e05646cc40bb824e3de40c98f810176045c1a581fd02ba1c620fec1fd01060bf47c141fd824e07f47bc4193860205647c980bf1ef604bc09681271ef202ec08b802d1b5200840c980c502ba09cc1a19371063707dc50b419382b23e4c01080bf1ef604bc09681271ef202ec08b802d1b52064c74981811efa07ac062815d075209ca0c9c1271ef214c40ac8f93004202ec08b802d03261d040fb8f87005a1d7a0c9c1591f2602fc7bd80dd010a3e34259859f0ba10086010802701ba03ac6fc80e9095a3e3a0acc02d03263e0418d82ff1bea064c7c0831b05fe049c7bc81f900163e2c29d80bf1ef604bc09680bb022e36a40ac9371010602147c18f8d070e5a0434886da82b300b40ac862104d90c6e7c3800b1f16045c0938f79068a3e6c3ab87d326aa064c7c081f90a76018c05d836526e236bc18d4365817e3dec0978da91c063e1417998130c4205621a2c1931f020d0c0168297860209aa0c9c1931f0a049c7bc81f900163e2c29d80bb022e0bdc319935302bb02fc7bd802f005a020c0428f8302ba3e320c9c1271ef207e40058f8b0a7602ec08b8e0304f63a4c0c08f7d26a600b404180851f063e340c9868f2561064e05f8f7b00163e2c0938f79022e0db41c38f8706963e6c3df83a282bb12d434782af034a11a2095c4a7295102fe09580bf1f02049c7bc81f10102002c7c580bb022e008401380dd05ee18cc0ae80e902263e3c24f94a90e3213547c9415d824e3de40f8808100163e2c03180bb093612d425d84af0e8e3e347c98f8f0fa60572095c1271ef207c4040800b1f16018c05d8f851c06064c3a387d3025612d425d84af1f1a3e4c7c7815d878e14ec38a841282573e1470181271ef207c405d808100c6064c3a387c50e7e4da405f8f8102ba0d2c7c3834302561bfc7c983451f0602fc7c0822f00163e2c0938f790a7607c405d802f01ba170c2c085831f1a11a433e93b7052d0d160058f8b024e3de47c2815d017e3e041a58f870dfe3e4c29d8e0303e202ec040806303261d1c3e2802f0b8616042c18f8d0d1e11a20c9c1271ef202fc7c0815d06963e1c0058dab1f1505767c2812b1c0602fc7c0834500163e2c010802701ba126c24f80e91f1e0434436412b9c0602fc7c081271ef207c40058f8b022e00bc073830305fa3e1c7c1834b06de04ac1a28193094616047c686a908d105660058f8b024e3de408b8021004e03740758df901d23e3c25684a91f2605647c640bf805a02fc0ae8e032c663e120aec0bf06ca00b40ae834486cb002c7c58021004e037424d84a7093e3e4c7c7830127aa03a408687d11d2502fe0058f8b005a02fc17f836504d60d0c6d5834487530d0c38c43658c42002c7c581271ef2045c0108027005a03740758df91c0603a47c78f85095a12a49bf8f931f1a0d0c0ac40bf817e37fa1a2c1271ef202040f881fd822e02ec38c40bf9f0e002c7c58021004e037418081fd0936127c05f80e883fb049c00583010c6618847bc81f101023e2c03180bb022e008401380dd0e8a1d1c06587c30fa64b841a28f9b1f2612ec07480bf086210541e38f8d29160ea47c1836d0d1e5a02005c00b1f0207f474981fb06c9002e0fe8e9306ca002c1a1802d0c724dfc7ca82871f0907f6093802f003207f496180d5083a13ec0c2855483f709fc0fd44d58696285a1b2c02f083e049c7bc80bb022e126c25b84b109563e4c7c68f8f03f202146fc9353005e14c4210400b801612dc7c981271ef2126c0fc84ab1f1e37e408b80bb09623e340428718801700640058f8f06ca4adc749436586ca3e14017841f04f63e0431c8457850e3e521b2c00b1f1e008401380dd02ab044c26a400b805e107c310841d017637e40058f930a8a3e440fe8e9308ae05542248f850eaa4b841b2877b0e5a3e0403b800504cd115e017841d02aa4b8439683a51b29002e6fc802f083e188420e84fb0a62049c7bc80bb022e36a40fc84a126e202040058f7b1f0204b46e343a59c0645bc1438f892f923e521b2c02d05e60d920aac1271ef2045c298815486cb19041364345805a37d20aec34304dd04ae3b087c30f1608bc1a5829306124fd2093c12705ee3e141808f8104f60d92093c027074a05747c0812b025200bc6d4834d1f2a049c9648f8a824f00bc093812902560e94013802101ba03a46d4815d1f020d347ca862f0fd203ac1a28f8700ca3dec04080bb0db61bfc7c981f501961d1c40d87dd08ae3e34345892e88af07d41e3858308ae19f435786b70b7e17647c743a5868a3e1c0ae8f8100ca049c7bd80810176)))) (q (q (ReplayFast.packedGroup 6 0x3e3c05f8f92801308c403680d3001a3a4c13680091f0a0a1c6ff400980da044c7c7849f0e21000600080091f02003e1ad80211ef201b407580d3001a3a4c1358271267e3dfc14082851f0a3e54089810f0c723e3c7be8f8b0046215a004c00100423de403680eb01aa034c066800d1d26018413d834d04ee3e147ca8f7f0226043c7c78f7d03d6003c3ec93630e4e4d848b780091f12001c001871926a60994298885329223e2a007c0211ef201b40878f7d03d6020c0408cc100d5002603680eb01aa0034749916f00ee3e2422484330c2a01747c88f8b271a15e4a48400180423de403680eb01aa003474980611f0e07dc0048f8502263e3c0008f81069609fc13b8f95001e3dfa000c0091f0a00047c3803b801a3a4c4258f7f007601b40108f7902263e3c0fb80eb00c24dfcbf0823b1f0636bc3958540801300040068e93050209ec0048f7f04623e02005c0d304d5002603680d3001a3a4c13d826b1f0100067c3806d019e0034749800b01d23e040c98083010a3e0c7c6823900023e24be88f7f1b9e002c0418f83047202147c6806d019e5f447bf800d1d2603fc463400183260024000834300423de40fb806d01d6003474981c31f0a044c7c7843f2a9201da0e1c19301063e0c0068e93050e3e5431b954a83270d0c0108f7903ee01b407580d3001a3a4c03087d926c61db49b09355038603fc0c98f851f120a1c1408f951efe56fca9d8f8b0c420bfa0e1c0211ef207dc03680eb001a3a4c030800b01ba3e3ca8d81131efa3e149a683bb28fe3dec6de953883270034749806d019e03340058da901fe3e141ab8bbb04621aca07fc00d00223a4a074c34300423de47c381f700da03ac06a800d1d26018413b827f04f63dfc7ca8f8502263e3c007c06b0fb24d8c38c87270eee000c007916f00ee099c7c484330c424ae47c5406b80da044c7c780211ef203ac0068e93010600247c193592c824b847c4872d22dd008603581650042064c7c0402180da00840878f7d00d603a47c585511f2607bc0898f8f094215247c885e1001a3a4c22480ff01d601845d6892712d103a607f87cb00da00840898f8f00d614c4075800d1d2610cc24f940f082e3e3431086231f2a608c7c182eb01d1064e07f87cb00da00840898f8f00d614c4069800d1d2636a40fe86212b72153c7c58dcb2a2d03fe010806b1b5203fc7c081931f22150c99c937f01fe2eda0c9c06d001a3a4c01080ff1f021c9c0898f8f01d6033c066800b1b5211240c9916f1efe3e24425823106c61aca07fc8050e4e01b4010810f1efa044c7c7806b0a6203ac0068e9304fe09dc7ca8f7f02ee3e4422485e111fa45bc2b980351f12140cb2086151f064e341758f8b093e03a64c287ce804300347498f851b2a01ac0b28f8500da034c00680211d2501ae00580dd02d62edc03581c31f0901ae00580dd02d61f9c036810f1efa044c7c780ff1f16002c06e816b00d60d0c075800d1d2601840f681fb1f0209dc7bf80e90c42188c7ca86b904063e243e3916f1f1a1cacb2a84d28407185433a40e980da03ac0068e9304ee3dfc0878f7d03da018448f827f1f123e54b2080e91f0507ee00580dd06be05aa07fc00b01ba05ac036800d1d2603fc7c781131b4a3e1207fc00b01ba05ac03680d5001a3a4c6d480ff1f0a00441ac8f8103f633ca07fc00d097a01b41828171022901b603680ff1f02070e006886c81ff0c0407f417580ba586a07fc06d001a3a4c22b863700da00343bc8e9280db01b47c240e99b5e1ddcad8406d80da3e5405dc6b90b1501be03780e90056107a036c06d0c4203fa036c00d1d2602ec0368e0a8177007c06e82f7017603a207fc00d1d2609fc1428f812a8e3dfa05dc0dd003e05547c7800d1d2612d47c684b91f164ecc3e9872f09763e4c2258df901763e0403b800d1d26002c6d48003007a00ec7c48f7f109608c4359834306c608aa05dc00d04fe3a4a006c0dd00d200347ca801f038602ec07f8f8505ee162c34d80e881ff05d405dc1c30c4202ec7c5800d1f2a007c0c08f7d00d2002c6d480d3021604347c28f8f093e10c41018f8105063dfc027966704620d5c6ea8033018a1acc1e083d71f1210547c6936101fd080e0068f9501aa034c00f834c838700347ca801f03863e0410180d301aa0d32101c0bb1f1600347ca81c31f02188c00f81811efa01a406e8203043e3e140aa82f706363e3c0748f8d093e10c425d83c71f2610549609292843f3e040068ca2840700347ca81c31f021ac42c5827d1f09070e1808cf72a76006c7bf92c3001a3e540858d58823b4b0ca7f81c2817700347ca80bb01aa12ac2588f8f1f1a080c7c2811d27e251b47c484932a3e217444d843d1951047605d800d1f2a0474a7f8f80840702ec06a8175801a38047ca40bb801a3e5400f8069001602ec7c2827d05063e047bf804f046200cc1e483d52fcd02ee0068f95003e037408584cc801b02ec7c781731ef200347c586352c2253ac018821f1f1a5eb47c98f810aea14ca006c1751f0a36340b98f7901763e3c0c08f7d1bf214cc24f81eb085e14dc101800d20c9080e217820282eb21ac05d8f8f03023df406e85c706363e2c0ba8f8c8177191405d431b896a0bdc6df420383d614dc10142ff893e109c9fb427381ba12dc13982f303fa5682139c4b71b523e1413984250a62) (q (ReplayFast.packedGroup 6 0x36641cc839515aa2fcc58b8b2697e70e541cc8d99148e381456a870d16e22c5e335967295ab2b542ae93152d4a157498a969095ab2b545928699162d2b56300818b0df61be45f984ef0aee5df43c38ab50c6360a4318980d0c722b54886911d04ee05ec7774bf38cc21c345a984eb17e65a7c34a8e0f8e162dda706c70d1989356e3868d5a9c0b36647028c792ce619b4705c709190138166cc96730cda1c34ba24e018e1a2da26eec1872586042c086923c948f0e644328ddd1c02291cb39866d1c071c2c5224e01873221943868ddd93fa27ccb39866d0e1227ea432c7050e0e380c70096d71bba199c37786fb10ca2d6e34c8d7a90cb321c37186ef16b621949bd4b5b8aba2d6c277852727fa1e1a701c7052d1d38061ca8dff8e0a37e63838c089bef04249ae4b07960e3f540d98fc09beb005cc084ded82662764587813901ba300a6eec3991bba5c3437781392da9377637d81330dde0374b6d4ddb91361d726eac3690ced374604382da9b9f00bc00e814c9b97534487d4dc98792249a6e1c18b1b7b5e8c98181ba9b5736ac3b84db5970e5f6c5874daf80ba4e8a6d6c0810b061294bc64daba6aa1f9a6d4d2f503c118c6277959b0c62155a6d2d5e5264536661ca83990c75365607780969b1b0e7cbf84d83aebe313a6acc9eb0ad627ca660cf09260a069a654c327043d3296193957c976f1bec30e81592fad26d65b889b504322c9a31dc4f70df61be42e29651176e168425a94730c75328e27b85c52ca251cc2aa4c658e1a323a5ddc2af05b50cfe7cb833e976f13dc2e296510e021b6c1028f088a8f56442a3947329e12dae36986d91c112cf62a185a695ab04b40d6471f89da1c7a511c141029200ca50bd72d260d1fa60f487e8931307a4be3498588623cda4b9c45b314125a61ca9824833700b40cd494589462512324c6cf0c911d8e0898762895301a425449278af260ba48fc1b31f55232e2d594b8918f01fcbf6489b820e61b244bc3b12f3921b603497a885470ccc1514867872e5ce211cc2392cc109860f58260833700640cd48578b5a48d2429c5cb28c5212e2d7958490674b6cb2184949037095412c823301652016081948c831f167c0c747ed80b24cb23f4c0ef112d1f9e0f8980e890b015c1e5848507fd1dee2cf883a82a7054c3f68437085e10a47ab415382a61dec221843b1ec11dee92b84491ea5054e0a992588c931b5c1eb45638bce19242b1877a8faf16f417047d38fae4a5a3e8c5770d351f3e33086ed081e179c13286288f971bacc1c47c784da551c2f986188f87574c8c983018602599a3bdc77b25ed1f060ee82c28f7f028408a47b58732504a3c8d54b07151e2ebfa943b0a511e1ec1485568ef725cc3fb47798bce192c31247778cae0994901415382a649d2289c1390a2506ee09c81ba8e47181cab387228ec712bcaec4761848e09245be475f82520cda3aec2e105b60e549584751af361afa389c5b10a4d14ce29987131f391d16c5194608e83594c0ae94ec8e7f179cba5473b854a090a395c66f0c311c8e193833e8e2b092c6ab83408e231c3454946cd95261c34556469b89de532c293805b07fe0f240b685568d234ce467b468d84ca2b52345c5c5144519f63be828a8ce30cac42846338b8a16b4ac945d9849a20943ce936d0c0d171e2af96ea8b8716cc0f281db072e5dc22ded39b04a91616b39836a81db03bc0768ef68aeb179c37486cc8a9f0c9c64f45498c6e5f720fdc4b303f5150e0d381ad040e16822a0cfa121b514ce047871321660ae486244e1a8c2107226ac02d00625d24a5f840089a704e4b4344cd80ae50d2258c4990b5a11a424944a98212563a253d3f90e0112860428988893708bc3a8829288eb07fc11380d30771115ec1c87232e950dc634187b506e111561f2864b2e2e11ea20bc1210351105602994d48827014c05843d7a8c210821d4c24b0cbe2cf21d2c24b04560d021d1c3a3074a3be413b9158874b0a0413a8ef487474524779827b228d0d961c395ba869b232c303434585420e5416f431b8b62504a181c6f324c50ace15983031f8a0c6c2ed95e28637466c13f8f1886073f0c14282791e5a176c79442b3856645548eb85db23a50ace15982ff04ee45942ed921085ff3c1c2ed8f768567575c906427396d6299c47d8b6c84cf0fa4be0422baace182210fc24b2af9080e16d82e10df60e54b5f849483fb126424a81fb879611a20e1d5ef0715064e31c94ea804300847ff8fe105663fd20c7c2072e81054e3f6843f1ec503fe2298475206503a6277983c81bb15e4a6540cf8272579428940c985761e4419c40bf85421a4a036c45f0d2501ae08380ae80770e5c370946480470c0ca974007894203cc2378583031e1d8c3a987dd0e6e115400380948043008490c82b72371008615c82b5235100461029752801f1204a73801d2b55003621c908a80130dac37981868003000403680d501a603340068e9300123e0417382eb069a09dc7c28f831f2a3dfc35c82c50631002600080c900da03340068e9301ba00247c382e91bda3e147c780110075002600080c9001d00060108f85001a3a4c13d8f8100423e14000800d1d2600245dd4021800200847c5806d01aa034c06681131f1e12740118f8d1f020f441a68152804700847c5800d1d2612847c9864104e50086006849f094e) (ReplayFast.packedGroup 6 0x8c41e1800b25860334069953b0c7a4fc408682590c6e36d41b182530562379c1a18df727ce0fbc69b803316b6501ca7c812f26a20614ae38e49122e282c33188871411296e034804f04620f0c00592c3019a034ca9d863d27e2043412c86371b6a38ec1b182530562379c1a18df727ce05ec9a88357030a1acc36d945d025e53e4ae38917110e3924332866714b53926876918b2036521c84d4e3b87e25de2443c8872ef5379e034804f04620f0c00592c3019a1574069953b0c7a18dc6da83631c360d5c36d929d06d22d621b1c36302ca372c6f34e3583d607dc8b94e2f80fe02147dd418d82320632715c3950715386e2ab90fb0db2385a689cd130cb6342a70bd7632f1104ae040812a9c1742bc86b83bb21a138061dd948e9bdb288c2954dcb8db6370627f84fd006536d602782590bda5f9a2a0cfa10a823e9423990e69b33020c042921c831b07dc0c64125824a554234dd3150d35365628e92d29b0755440f0861c9ab327ec38489f29a87123ca4641f1896a02fa0f4cd4303d207c48534d439d3242826a0cd4103e207ac0fb90f69a8335040f481f321513506851909e8387070c1c9411d9b8218e4018811d01a609b268dc08b2cd933ae10283851e1132ae6558ceb07ce341a633cbad17d6103c5ec42b5a34a3f7415a91b28c13179c1258608985f4ccc3784c278dc25002601cdcb25a115b62b7856d15592c3e0f781f9215d174e58791890ba65cda005c00b25852d6e034804d30892c3e2eb9736827f04fc0ed492d925a000254ad79b0e01291e04182e526c50d3618482490699288624a96310921221eb79866905a21afa432c56125f25f1422748158496196c2a748038c96179c81847df853e090a3c3c4f109e61a8c23446098c9a18223b5d83d0daa5322391c56509da16ec4014631881e1ba4411881f0ef114461cc96fc877b0e6443287230a220ef46a045c18cf252aa1dec8651b3214443918a95072a170461886fb0c620ef40998a46877b358c0c5937b0f361e8c3d7876926f20ef499a46319ac6062c28181392f461e6c3d193170f5e1da444345c18e1a1c8a288c7230e1a36641cc86f90df60e5431887870e462a5415885111aba309c51c8d1b2f461e6c3d3981d06d22f8a288c6f90df61e1c2e089e5183e30ac275813906d259cc405864506761e843d187210ff21dac9918511185219bc60a8c2f08761f7a3b5c5e70c9a0e941f38c148b8317045108a4109d60c9c1b489cd0dd660743d4879d10a25c542f285e7048a28fc3958e028b83062c2e08d2706d22f2c70b97be8b83062c29884eb0272370cbd182110f361e8c98b87690ff2526c2c494b10a22129423880431b2a170440a87308e472a5431888651b320e641ca86fb0df21c8c6048c7913e632340c5878718be5e8c09c84eb0f361e8c98b87690ff2526ca58851108a2023c1ee84971b051c8e6cc8399152a18c443283950df61be43b58c8313e231f4603878718ba04e45878c7b0bce092c3268722961f1dac6cc8865190659cc3378e0a8ed72194587876b18d21bec318954306d52c3e38486f90df60e54318876b0f0e319c37c86fb072a18c43c38a951806318c19396730af619bc5878c608ed72a54318886507320e54158870916b61dac4fb89fd13b227ec19396730af619bc4fa8b0f8bce092c626476b8df604e499187f10ff64c5c3b58d43161e4b326a1c18b266a1774ba84b5b952a0e641ca856b1ab22ffc0c58dc32f46175c6a1879a961f0da44ec8ded1b6a3e5c9914a95952a5a4454a96a48f0f15ec1b484ef2ac21e1c70d97e929a12a566cc8399072a2d6c5878a9507320e546cc8b5b161e38043868b149c030e641ca8d9916b62c3c0c58e008d3715dc7d6869a961f2c8c4d5818b161d2d6eb6a86311b320e641ca86fb16b616e46d28e2b1c3638bc58d8b29163e15ac1b496730af62be42a48265223938be3868e2a9c3713bc2bb8e1a9c572c9458a8b731c4b0da45828e239b1a385ea83981c96b75b546cc8631072a1bec702869b2e32385c5928b1516b62da270bc70d16462c6c58f856b2d61381633796729b4b06b40d596bd025e00bc072841f0ab51a6e27785772ac21e1cc14869b07da5e2a5adcb5309d6162440987b91b1a0da458248118aee03a20fec6fb03f91fd610381aa83771ecc3db87f50ed2204499181bb0bae5d42318c63116b534b6ab293251b192b563868c30910f4de4b42839d1ac65cc44434a4781ba34b2318ca470df6381456a8e170c62157498a8da51c4604cc09c977d1c4a1c2c6954e258df6291c7028ad51c2e18c43868da58aba1bd433593151b4a4dec3d087a310521da499a85e319163214a2686a328bd369609981392efa20de7128c5e8c63385c56a8a471c0a36641cc83950df61be441b8631026604e4bbe8c5f2ce619b471246318c620c9cb3986450cda19ac6458c85049656342a78c5f07ba5582318c18b2ce619b46d286311c4b1c2463346318af659cc33584ef2efa18c43c348379c0a291c70b8ad5106e388e3869673031619b41b4937b0f361ebc6c6870b17dd20de7028a471c2e062c56a86fb026604e4bbe870d06d259cc5e5866b073e20dc6924e17872a385c386870b0d3230ba70dd8290aa9385e60487090d32303a70ac70b185d2b561ca8ad5162a1c345874ad595aa2fce59b8b178e1a2c6a56ace05148e))) (q (ReplayFast.packedGroup 6 0x332c59b869930e633346628ca7166e31543fb88290d2e333c125864d208d331665f84e9049657b2653c5c50b5a1a5c27b986498ab2cdc6629873264515d632c8cd103761c346658b37194e315467085752a4a171450098732dda144c5d696990ff515d666586970ae9338665f96eb0fee20a47798ce09c9331547798ccc8aeb15d4653489f913e392268dc89f1a35386e44f8e1a9b97227c6e54dc1913e370270bc89f1c2d37b644f8dec9ca3227c72847ed913e1fb254ac89f1529288e44f8a228ea3227c3a844d5913e135269ac89f1a6935ae44f8d6a8d67227c3594f95913e5f420aac89f02a91f6e44f87da8047227c0114f93913e627a7c8c89f280d3e3e44f989c9f1b227ca5d4f8b913e4f427c4c89f2e653e1e44f979e9f07227ca5a4867913e219a7bfc89f2e212cc644f8b3095cf227c5734dbd913e3ff269bc89f1a6d363644f97269a5b227cb974ce5913e52fa651c89f2b1d2fce44f9510975f227ca904b39913e54c2556c89f2785280e44f9498909f227c9b34839913e4b523d9c89f25ad00ce44f80328d9b227c94e4687913e4a7a31dc8312e95171e12e88308aeb333c65e8cc48a8f16b4b2841bb998e171c66881bb0cb21b742a385ad0aea13dc2e286970e021a6441c85a92dca3e0a2a3c5c719a206ec2a38575995a33942e38cd1037619643d985750d0e1a6436684e90dba1c346218c410bd21ba431d956d16351a1e6728cd1195a1ecc2ba86990d9a157c274870d186a310c620864d0d0d15d634c8574907308140d384ff19811b363868c388aeb32fc2748575166d171e6638cd10cb206ec2d787b519ca32b450187b30b8e1b3427b85c50d3218cc7bf46cd8d9a1c3461c8c4316361a6427485e905220c9c62086e9109e20e434145c7940616bc3da86dd0b8e13dc2e297cf0e021a647bf95a7286256422e3c6cd0e1a30d461c8c430b8e1fdc4149101049a2c6a501c5af0f6a30f45568697199e1dbc67045478b8a1a642a347b38d2e33422a3c547194518ee4f585ad0dfa2c6c31d813929ea30e21b8c29106e10dcec00902a86af4a042d241bb998e19641b48cd106ae339434c8cd709d61ecc61f8b1b18822e4c61e89eb02720c9c2f386eb031606ec1b992f1261d1ece2758a031f0e062c59c8d8d0f661e7c5d797db16752ebe2f38bf29673062c5d68afb043236f2501ca031672573c5d7818b1a593e1e3868a009c1b1c346664bf386561baca058d8c86af196436e835719a24abc6568cd706d22fca2bac327199a15d465f4bf397e61b3434c84eb1c1a3e1c77c8c409f0f55e43cd870d30d63332706cb931aff1c345d6457592561e942ba4ce597fe1c3460a4ce18d32333266ec7051401311e623870d19a5336634a867699a33364622870d19a133663848cdc86af0d5c66c476f91f60924184876f1059336661a870d194d0d5e1ab8cc7986e1c3465943578cb20d5c6568697198e335e7068c3a998f32f4621870d199d32ee1b483b8995b30fc3868cca8cb31964623870518791966386870719a50d5e6568f8d19ae19641ab8cbb197b114c1f48ce50c8a1bd42ae96292b4a1fda1abc35719c21c2466746599f1232f41ab8cd90cb2331c670865b19cb114c1f494e88cb33e1c1ab8cd919ca1964c2c4ce587d2339422994e899cb1c0c6714cdd8e1630f2323c02d2e110d5e3518cad19760d5c66b83e90c8e337466346479f160d5c66b83e90c8d0d5e1ab8d7f19c9337666e95990aba58a43fb88291de532b66568709194d3e366638f8b8e12331265dccbb0e1232ca323d5990aba58a43fb88290c8e1c246664cd799ae1c246654f89995e1c0c6564f878e0633227c2d26d24c2160c89a4cd999b21c0c66b4d658542359405f431d85ee041418e406da98a59a436a806c9f0715ecb29406d8b5a117c03698090b493e0644f904e9eff08b42534199833204fa7bec3ed0e253dee21691f69ef31b642ab4f6384ea364a79bcf291e2a09d47a14ebba0ce3aec13b905a9e5b10b48bf4ef98c9a4b62779c64d11b53a662c987009d2716aca694e8784ee42e2742cfc722aa3c1c13b91649d07410c0dc8ea09cf316042304e6d85023caa323c5e70c8e18126bfc70519a1337e7368d7f0cc2337a736c6570c9a33624c2c9851ee65ef493c46438dae1b6457b86429cd71a4c17e980a85f70bec5b54985a65e26147b34e698de646d272bc3f30b62581272ac64d2521394e2d9852e9ca31b7cb5796b29c9719bc5954e498dc22cfc28e87ec86a74bac1a94e3b8be608c430c4b65876e60ea428c3270f3a4ddc42882450bca1862450c69703c5177e2ef8b6490fb21f445041b79c7606dc0da90509c7700040d98fd09bcf45f489a81b3211121f643e81b903663eba6dad1892032521c84c4a5b8dc22d64747476f8f2a0af232dc65b0cbe592c3338cd68cb7196c3b78ce48cb7196cb254a09a1de463480e94872139260e8c685e1251518fe0ed81e3035d01a608e806900a20f2496180d502f6061420f841d0c7e3acc8c983fe8c7f464c20043578e066162034c069009e08c41e192c30016033406980d52a760d5c08e863f1b6a0f2469b8e170839221e21589828c7b49ac93e842725110d5e027823100160da41ab43638a2604e419f435780d2013c11883c300164b0c06680d32a7618f412c86371b6a38ec1b1835728b90d8e52d8069009e) (q (ReplayFast.packedGroup 6 0x109c787534fa69e3ca29a8d587208d4d3e79184271e493dee7bd843f086647d27bdcf7b23fd4d3601c80370001261679e84271e7d03c60788984a69710fc21690e2a6935744a9b53438aba110c21b947b050246ea99fc3f309b50f6e36b83daa66b207c3f84a5587ce2954b5453338efa0a32997c7a90f9521961f18864a65b3c1c3798f02a64b0f8c2078864a6475f3ca759652a61f3e3469b959aa60f0fe40a58e92a59b13c496683cb0b4d4c0e19689731a6d4be6a818d351f214bc662783e918bd05067939603299205040a48f8c97134ddc5c452eb8116021c06680d9063e0b72421c5b110854ba61de88c1077a1a7c90e86a1155a61c451952e38af213bc389415b8116056a402c80505c14b66377836aa5af1b7caf352d5877a1a7c90e86a11e16094412786df155a2cc45198f7f014217c4bb181db07120b72785cf0b155a613c5194a25943a289420789fea5a74f9ca3782e0a5a3051c1ca91a325a2288a2fccf27312e17e4c1e52d186660a741c88729082d4b362788b812c8d215e1f78856a593092cb8a52c786721b143784ad986122b62960c30b15314af616f96d305c14ace0488c52a54b20ec20241438296050c7c6529f84ca2ca294ec0d3062a2dac16c526d8496092452f524baca653ac87351bd8dde5b6a61dc5cf187544060508a32a15317ac208862499bf10841e98526833f009c0cf4cad8bda42a21d6c3ad1959195632a8cde89ab00a426a40c78462031a672cf4119c935961ca8d649b2b0f346ca49738b5a25ca0cdc02f03353d062f891009c5f020471742fb87060bea22bc6eb08ad128603384a0824f12e409341f383e63d0244bc0e3112d0a8e01482a28f8719ac3e147c785e61f1a26ac01b09a9031e00d80c6800f07d4003484daee221327c7c8991f1d3e4e2b691bc91af235c7c94f89ae5a3e222b6d2a50ada15c45614f77a4da49fc2168f76a09f49447a8842d249540ce819846301ca53bc82752978db64d7c28e97a097730f9c5dc4baf87660ec45d7471f8b761c7a945c1070b312e461928b908f2f0eec3cb4869836a21a2710c6d50dae3882930c33524c149de0d192730b4a1b647f952738346169a930caad058a1ca20cfc395005e00647c48d2d0536067c5195217880a1692879c01f1f05190e3698642980f485c2e846818d021a0c2298291180d260630b86d50ab5188e4be862311cf239cc10898121e548d6c1d8f82a43b0eccc1d46e78dc61b9a90cc20d041215628f3c01d015d2f76b228f868dcf1b943738bdca3af057c85445998b320b628d4c1390691469644d82e0a343040c16e519ba066535a670c6e119c103c607891e71ea610f47b051958af213bc2d88f7d144603728c6c70d17d145bebf483fca2c70c9c19f515981c65c028a3c3af038544ae1cc9556a23b1b943718b62a21b1b94371870718e144061f78616a1f750bc3538460a1af552c86b46678bda574c1e495328cc7199c38386628ccf1a6433350f79f1a5d8a877c4fb2f21199e38386672d813f561f88fd4a1db0fcc30b46638cce198a873c5c528e9436e6e085a0a1af09b417982d8988b034c93946638cc631127eac5ed07f23f52365c6cb0a19376ebb7861f2956376a868c6df0bde2ff2862c4eb1a791b2e27584e916be1b2c27584e906c628aa859d337080916662cc82dc99db1b5c6768618a163429c35f40e98af203a2854c5f11805429e26c84d71465428e06a80e5044d427e2f58894a13b4c0459f50898b961c023c8c32d0f2141ee00f864520cd1e463c8974ea0cf2ab435f506589de156a827d647096640ca32ac65f0cce1952819c4f10b56048659e81210b4d40ae8ca947331553ffe38285de9ffb1b8436d4fe58dc213c436d4fdd9f5600ca7eac6e10d9a3e421dac3b514653f2e1d583ad14653f1e1de82de9f8b16c42fc85290a4e0fb451145f98b6213cc3668a2307ea14ba2fbc5f90daa17dc51185289f8716b44ba85a1013e37027ddc2d91f320b72266c491099a12527d7c01526893eaec1385289f4313c47d04e1b841a28ca0b4c1691c353e8637082ad27fd0cfe2748139067e143a7cfcd371c2d3e76275865326f53e6e16e82371f33015412c41bb8cb20da40dd4cad865a082c10380c306cd06ee0dd865919a215f437a86450d2e32b47cc8b1b1726612c6214f998c8a1c345d68ccf30962cda1b8c39f06e13e5e2e58701040a591a779c5d1094d38367068c4099ab213c3a846558caa335272ad59d0b1939262e287009ad7208c417977499c313bc6b54cc78d9a14a2662d7010771315606992c6987f4ac416e4c3b8b9a28ca61ad72b0e01289e91d983b035d20ae18f82da8e2b5fa41ff460b8d461d0a008c4a700221c022bac2d905be144e082831e8a0f628c27041bb8376331a282c091069906ee66881bb0aea30fc32c86dd0a0a2c6c2838c3525561a644f58c410272092c32694f7105620b43fc87a5144d141e1f4871513d6144c3fb88290496182c36483628a0b157498a836918822e4c58d8ef904961414283953d2ace182238ac6dd25565e5461a8c3b197a1a5c621457599a206ec32c86dd0aea157437a93150c8a3154955870d199633345008b3702721c52653c24911f60c2441687831ca9315632c8cd10aea157498a870d1996392441687a5166e092cb8a8369175915d632c86dd19a206ec2ba92ab0e1a) (ReplayFast.packedGroup 6 0x55ec38387052d1a19646368c871ade31e28d8cadd0dde0e6cabf95570a3e5c3438287070cb216540488c6d190e103c8084d6f88a635ba86bc3f907e2145435086df1a6e1b6c2f9860f1f1a09b40b3869f155a376c35f416181a203940b083b728da061c9678700a1a31b7c19688172dda0eb425d85d109e24f747f296af28c617c41fc87da8827014c2094deda5b217042ad46858e0a1a124f5d89b02b243448cd468b8b561a2a3edca231d251a2e0d292cc8b8315e4a73456989de15e46f6455ba37a17042b485c10cc6156c37284e90de2217c3f9870713d5156e3838b210d8627ba1b0c3610ab517063778d7b0b821a2c1de92d92e7a435c1db83af25625b3469982d9010e02743ed50d7877a435cba787910dae4a74b66948d0c39170637785c08d171bbc3458d7a93db1714ac9468b8cc61bbc3458b5913d91a2e33194d52e7a4b6435082a90dbe2d940b291b10aba1a2c65685b70c3a2ff4aab940907361b648a351b18dde27b6b6a970d0d865b6a4f5c50d0a1e46c409c89eb07c627b2a78c8d328d23c420a1c6d5028614b2a77c4ef07e25e448cdc3f907e24c3a819d19b29ae53b41e59032a9cf530c493816529a232b41f8861ca9c72cfc6c154db87324b5a361c1390d865aec37854d58d2e4172329c1390ca65f6a3e0c7c10f41534ea049474a9974f9ca3782daa9931bec17054c58e0e4a52a5fc207146552eeb79905c8fbf15243ef54b982ee5882209cd330826034c15744cd89b21332a5ac8470d6e054aa54c647267152663098fbe91d3242447454678d72519aa45d48b0db520ae0458087019a0364415548b84861b321dac3b70769059e1db816706cd4db69b681baa8ff0344b944c45988a5ad2a3ec83f0cb151ee37f855aa8eb15e4a67546991a6583479254678d6e04547c154658d7239b2938c3151f051a363468a789ad735ac8234d6f881e49c2394c72903513556382899c80270f1c0098944992b1aa43538a3294571bac132864d2f6e23ea50fd541256128765158a1d09da287a515c4eb09d228aa56acad518212fee64a8be10dd22fea64ac6eb0dda35522e0c6970b81293e6b78a4f04323252a31cf8d1b9551560c28916a89b044c26e544982a619623a8d3310ea1348e2078776930b060c0c28e82916f348c45b89848d13172c0d0868884d305ac6f88268a08b5e9c35741218242118c99b80e529de168a487c40f121d2846385870d1489262e5db861d01123e3249ec93d0e161c346b649638996131c508493d990a1c2464948f18d261aa4a9348ed93162234478889d127a23b44b14fb789f64c126bacfb7208a000264dcd75193551161dc981e835706aca1fc20512fd08b62e5822ca0b324b482c4fbfa6be3efa978c0172875158e37787050e0e5b6c3c48c6d25e2158c643543da6ca1252a1dc02b08025e5aa16c5e70c4d50a63828c089a9b35348cd541db00a3b12a08d41104824c74a058416a8230e44a0384169e5b57fca16843f1e59502e07182a9280f0e2c1028390a5bb45ec8c3843f1e0528a62b08a28a09f4b748275401945e103c52452dda5ba3d2421c9244a5bb11142158f4a9283500496e8940a80349147a4843724914b7622184291e954aa685196b6a4ab5a6c92a9247085e491292ac4290876493280fd46125ba33ca65acdc10b45243e2f3862529e6181a1edc6d907b5229e65a985f2d11221e487844b114e3d9231ec63d203e4954933842f24b918f631e888724c610c492c5255887610a493c4f519ea2495421992509a67626416c4d0b8aba4aa45ac4cf199e234cc1f183e71a1533c61f283e719e124be2d484b5125d4fde9298f4f0866493a4a6c42129a25f4a4a0cf4f085a493a2afc941129a25e42af895aa03b0a5480e53f5a8c2155a9f5d3fd107d4f8e69283e319f933a61f283e719d14f5626c810309254f1630a8676a74b10b48e34f2ba78a3caa9a5d34b274a110c224922ca74b3d0c21d8f3ca6974e947a253499d8a3dcc7568ef112263db4003c11b000d4a2617995b8a4674f54489508384f648ca826d1890866460a223d3e32512113422084471ead211e42395d12bb64d22825d04b269610b421f924ca097491c7a4843324893a0e7418cb0a06f25f4489842d1f6e000482581b5206d230e4619085085a422a45bc43f086648a20e3c8b71d8505460a881c72105412e825842d20993ade75a82751d6d4f8e94493e3088610ec7b953e39eba112493353b7805e100222ac09108a93b6687495151db14a269db9289087a10fc7ba52899ede111494453e18b6616d41fd53df8cc22bc29ecc5f30c394f5643e827711cd4d2e7a584271e993246648934b2bee3b4a9e8c7131e4e1b329e4c5b1092d4f1e79284291e454f169e28f29088647da9e2c44908763c8a9e1d20123f2109c90453c19eb658ac7b24bb997722efa153c2fd054d4ef6a71942ea76f49ac931844b1eb139b673695fd1e2e09ec8da4e6da3d239b48cc53b39e2e473c21991c89f733ee413b843f23814eae02d8400a7530fec0a953a78c2a054a9d2d83f24794e8e21692029e573cac8fc843f2411095e30a8256a72f4e5c794842f1e494e5e21b844923fd4dd69ba8f2aa7233cac900843324114d3e8f1842d23c93dee7bd934e84af095c2005375a3f210b4900537181e206ea9b6c41d02a51dfe5668aeb0efe2af29b3cf111e2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf14a5e536380ce02142519362964f49b45938247153d567637d82df05c20bc4b275225a44a47c413d8f4eab2719ac37a55919926293410c8d6cab1f2b8c10c8a9eab1b017402b92bcaac7111ca2d88468f1b558c21584451df90af614882bd0f1a5dd2728c4ef07e20fe472845078a0e1072ac3c54d046d5616a0a8174aaf7034c06883b8aaeb18d4a955571821a04042495469870a5422764c03d00ee61a407a915e9d0f191c11b49259d0e2494764827528d214dc7654ec99e2214dc764492591a60a0413d892483ff07fc1008700aa6b038cab84e87aa6a14dc85a8e871d9d2a361cf8a8caae3034418f556d934a0c3c4c94d9f888e367c42352c19e9610bc7a64ad995b24b0463a5563a2ee10e477d555fa68654d42148f3ca773039c9dc5555889610c47a55549ab6656aaaa3d47f1a41550e13289a0a76f00649db553dab661182a9cc0d301a20ee4b81540ba81606a498e544781a6511aa9bd01123920ae491b4f43885e3d0aa9ad469235d2b661878ad8aa63244c0db843312f94c161989304aa5f00b400c825a928f11449a84363916a251c1b18882a6570c24995525baa36496aa96c6e9261543fe6ba897d084e06de0db90ff036e555481e55259aea245c214897caa4311b41f5525b82b24af2402c8611009299692d8a64aa3f1bec16b84969f3f1b7c1f783f70c1e3e7a9e0d76f006609446724a019402258c522525ba78210cc21f925a9b6b36d4875551b8be6093c30e46cd8daa5a5c36651a1a34216628e8c23723a13e4636f860f1f21545e36e92ae912b16ec44a4e579cae17cc87645c78b8e1a0a333cd2f0cd25bcc333805d2fb14c368538494910f221c9864e579e82288c72b42ad89e21b8415693ae8c93192456e86169c2f185c30c805d1c2d332e6b684c719955446a88826caa2b429c24c55118c8e604aa87c3ef07ee34da7c8c3f90a2a0fc47c84dbd9b7a1252a85c23119ed541eb7a860caa0b180433081baa6731be4b3c9338aa07296409c8d38a9ff2b3409c89a6a9eb1c3459454e7814a0452a5dc70b18bd27b63858ae8849309244f6548d8496092453351638e1a177a839ca01197e2cdc60a9163196524b6000892d057241caa45c18b16dd230e0c59378838f230c0e3490f849a243aa31c70b164950a6412956e8e470c9c391490f8c96243a9f1c0a307351de61f387788fa70f943e98802a7bb50841ff852a98071584bb64779881e1ba497b87f7106a1de2035c05500d520ce96d8833092d17ee2fd8c02a7a346ec8df843326cd4746aa08d328f931f248e85311853a60ca983cb650d421a7c833d0a720cd4b5eb31955098930f9c1f28c489ba3022c6e852cd80a2100222ec45d00654a760c1817f29f13e262da83972e163e22930d6dd035d435e6b287ec9f13117c5f34d6fa1ae39f26b2c0312da1262e4c58866972302ac200498b854a3e22036c45f00da3592410c32717211cee8eb860c8ac7158c02f8b548cbf0ccc39d465d877a0e6a209c4132579158e342865f0cc6017c377898b065a0ebc2b186e10e0e1c14b7684bb29aa0eb4b6a8d7b2e1a1a6432e85d125da3edc0d4965e8cbb1b842d584f11fca1714a5b97d7153a062404885d9049a217c4108d6f0ece157432e81be8ac7262c32f866300be1bbc38387052dda16e482e86990d2e5b6cb4685630e4a171463c498b8e0e198c02f86ef28525b54125898b0a9d197e34287073122197c02f96d704964b243d08829131618328ebc601131528ae2f38a2a8e7f193439f473b8bfa1cea8dec3f327a146c611f92b0a1531ba485450ef805e43ba0b3c33102cd3df62798f7c9f8703347e14dc78dc2371a34dc5770d3536b60fa8daca21b009c93050db8bda475a036c6ff00d9296e36e8a5a8ba716e42e947918e0a1e4286bc42d1ce54346b1a8366a06709946b94ded8ade1b0a4b4c9690e0133a634c8b72976f208c40f873e83e302fc0f8846093db092c536490daace24324c5c3e5037524263d6886382f614ba3c8cce927c51a06c5195b28ab706140784361811202342d242abad2613dc1b0405fa976017a12ec5af13d9065e6de90da80bf4174a6a92d90ab6017cc26973d07324b5c0cb92b12d9a0b6405386b92f09065e19683af10825bb4431879102c351fc68d405f8ab6017c0b0861d1212050a0b0c05f0ab64c9ca62805f0ab64c9c1f883f929aa078c96c86ef2e0e065c35082ab0cc61b7c6b7885f04ba242469b81610bca1c1cb4686850d0216520b0c147264e522c36d851502c22a5c371c35b0e01065e0cd88e1260e3e344c58fe507e234da02fd4d50ab6078c96c86630dde017c30e85f1032e2d64371419782ca300c2ae86e280bf017ca6a855b03c64b6433186df0dde4ff437192f50d4215745ac982d0d3e289c36c819728b91b8e37787050e0e5b542ca8c871812091c3718c2e832f005c598979880bf1a84a6a855b0dbe066c34f95e71bda262c5db8017028a065c0e68a3300f2017a6f6c66329aa156c377869f2cee5f3c5ac8d6f10be1fcc1ee86ef0e0a5b6c38392f718d935be88686f08ab7156c6f694c492b31b9437189588ab71bbc6bd86850ab6535496c86ef1bda43444848d6f27b218742f886490fb655ec0d5970d0e0e1c14b46865918da321c63c8c09081e4c426b7c55b29aa4b646f690d112122b748d890d70ab653546f686ef2066) (ReplayFast.packedGroup 6 0x478209ac21104262c92009c06704960e9409b813500263c4a08fc46b136a563c1239851023e1d9c3c794b1042a56046424215843206fc6308b9f026653649ee411f8f3e0ca44138067048e57341a086c5026e189c009966a800758f408f83a329e2000c4fa89f913e626acc25870513820da44fe400390de26d45178a3f133e2214c288411042a0c2400189ce90df019c1a6886f131e268c4cd899d2eba2dd4208821513222d2c00149a197e627dc524834d13412fce1d18bf3191e2ca464b8c870e0a326cc25836917412fce10c8ae5069a35a25f3c5ad0b42572c7e1484b8dfa1b4c1c54839802e2384a1d47e183461f8493945c99efa3f72266cfdf0f090df637c86d3072102be1be86f9015e117c2028d3100da1a84aa082a886fb02bc22f85ad06fa504c932836a86fb167c20240af80da16b42e486fd0702524c27884fd015e125c2668400815f01b42e4943306fa02bc266c01b05fa1a5c154437d8b9216b437e8381292613c41be84cc8b93022c2d686d10df21b4c93988390b9225d241cc6d10b5a49cc36986f9011620e42e4c5c9214d20e63688be700da16b436e8a210922034c082809f0d7e3364370987b055101b62d6839500da212c93b86fd002a20e417082d9014a346a41cc84b0b5a0e5437e955702b649dc036883905360b34aed4839802a1b4c1ca815b05ba38ac0528838909701b41ca85ad0b3e116469486fd072a1b4c00a8ff32b8e0e445f980a509b2212a694c06d08b611642cf808d072a00b400c83351f1e3fcc1c88bf3155a029417085ad2aae598a036c06d0b5a0e54b8585a080db01b4202484b872a0b741708499053a3e521c6c5af296e1b4c42586ff0719349e32b8ba09a4b039406a80e701b61ecc18f4d159ea2555492684391e99070e1d7832d038532ce08686be98bf17b430b94910f85307e386834e97971eb486b4b53811602343494ac38062007412d434fadb60da41a748fdabe25f8c3e1805d282d0d3ea5d8d2b0d320d3c69294bb1a562f2c5a98d270c9a092cbae86971a510d3e47e8245069e52ec34c8d2a91fb52ec69596db0cde2f2cbf1861f1a4e5f742c28cb315ba348c68a434f98be349c47e8ac317961bacaae8b53064a5c543d0879b106a1e9cc0e834f183e0e7439f8d252aa632cc69486572e9936ae2f5963a91fb317c3858d2b06be2f2c47e86992aba32fc5a948fd8e1634ac34c8cb30cae349a1afc3692db50d6634c97dc831b1534bfa40038006463c032834301961f649708727031a416c01290b502ca0d640bb835f02e63c321afce2d00e24fec1eb95b6831b0d0c0bf816d02f205ec8da90b522923c346d58157235a14c456e892480070d0caa5835f06b6467c85a91ab0106018c38c818d01961f64001905b25c21c9c0bf817902f6055c8da91491e1a14dc47e91af2bef110c22491ad257646caaf7d1af0a6e42d2575cc8d1af22bac61893f916f157b633d8da71c7a0a0473251079dbe441413d9106abd71a443798e6c9fff3ffc53f46918d2226324c1c3bd05c1174e2e989832e6d05a6013802d02d1579610387b2a68308dc30c4fc189363f02661c0d7040e04c40194387870e330a6d5c061088603d49a08daaabc71a3c3a153d38b0211a295fc0fb27a5241608c8904a1af1afc9f8861888db021424e846d257d36ae01e88fc8fd336ac3f447c5897628ca3bacee321ad08763e2877504394d1e0dc9347279d0a5e71d82969bc7378c37e55dba14e25d2aecc24d0c0e559c9bb55d78de648da7c4cf8903c52bb632e85c515d957562b088d88027021400955d3a926573eae58dc0ab9313ac68855c3864a0d3a3e0c30b140e091c3e053f781ea50329d4d3a903754fae9f58446a72f1bd433781baa5834fdc9cb92c0ab7f0f9c0dd4925924a39b201bc037007e3b1270dc4ad1c3504c636a86d70261416628a8400912b13b444a492d925a4162826d5bf20993c0eae195c91e0210bc78155c9886610dc8c355c3a2fe3bf42249180ab7f56fc21c84311e0156fe8bf844b1df94e5e224843724994e469cb9390ab7b03d407c90aaa9ff53fc5374a7fab7a29fc1258a6eab7b29fc5784353864a09941a98a06860317b433583012a6556c61328cbea6fb554cc0f4cbf940e0c249be4c39997e30e2aa9c4c912d11946328830b04ca4df45034cbf8e1a32fa9fcc30926554db642f82452aa53f5636f8fd5065a5172995c247130d3e1e7c384ef09e207fcb81836927f14b3e99595bc9f0f4b3cad8857d09e613bc27886e103fe1bd4b818181076218d43558f8726da1464a5b81bb276709547889163a2c62c9a788d3b3308611242178f10ab7b324c1858a9eab6f3c348d78437236956c62be9592a59f036c06b84ef09e255349679725072e56961b484a691af094446b55a3a096054c45b818307763cb29adc251049e00ca9a6c11926b54a4e9a68076a09b413478350afa52642ba868c6d721a156866c683929e4b0e6c81f83928ebf08d43af48b3a0863a0c6588ea1007e22cca414d0d9a1a47947b3827d1e494796143961c9a1b48e479f827f23c912ce68684b3050e09fc8f044b39e7609f479043d98d2e023436f96e52dee0f2c1ec86170c3a1c0433784b32eca59dc2cf85910b8a172ca6d955727da56846fb817b030a3a4c5ac89172e1a1442ad0c6b728ce060ca2454bd9a5e53aa1e2c46d1576)) (q (ReplayFast.packedGroup 6 0x2c947078ce9068e2dc4b6b8b790cde1bd41a6829103c62cdc32b857b166e29a45a289b3012218845b08649081e404c9b280b5020e55fc0784291adae2de433786f52d3e17ac534834905221a0c41e88270af62d8459b87478dd222e21a6d6d716f21a7c3378b370c423d0420f83690c422c14bee8777081e16145b04347868e2d141a6834903c626ccb4f85eb14d22c943268504869b5a7c53482910c02177c3268d6a868f5a7cb6b8b7914d20d1cbb4834c868f5a7c5348347069b0d243b78b24868f2c941a686a1068e0ecc3a34347869a2c1437596d716f21a843d58b692d3e17ac31087012e6a1d1c06881ff243a082c1038b61142e13b44d086bb0d6e606c59b864b081e382c9e6834724a1268637d8a2103fa479c3d94747916a429c59b864b160a18043108a690bbe09541388a2b0e8e09942139196869b5b5c5bc86a10f565a7c2f586dd14d222d41d796ed164a5cd41d6864d069a23c4853808f03f91eae3d5836913411eae1b4869916e62c1413286eb166e19bc5b88003069216b459297b31c461eac0c488352ca21f3c5b049a186b21a645b9869f00062c1436e8b372ce62d842838d2291e30ebc19696e728e24992230c5ef003a0fe4b4b90fb02b2549c47880e708c1267e34f907a9147048c36b975707e6360a43cc24d0bd20a44830937690df59e4c4a446f9e824f021a4c879114621bc337834918560da442b4349982a195c31088a310de19bc1a4846f069e3054b398369184654ac2b0840f24fa06147b397dd23ca0da458a8b8b17925c521a4c86f048a2c541a489a3114611bcbab839900be5cf4618866f29c2187cbc280572d990d2658a89e5134230c445183490aba267a4dac6f32129268e1238a8e869311bc1a789e5027209144d08c310692268c604434991460d241ee861e869311bc1a7834906d2202a4d1c8a30cde38524d0c46f069e4e4c33186c3162922163798f4688df37e461883691bf230c4451888508dd267e7d6886e931f13bc36f802f21b6057c36d894d293d228e43c8c2906d2228a4a2c24b0612176499948a39812228c70a491f87ca19841259573259111be437891f185230ac2378b14923f30ac5c5866f156a30543248c23081e5f743bb48a3962a228c3308c1491472e2cc258c2d162a1a542378c2a910b302433588571c2921e66048707186121be70a8c0890af34bc3e183c91c0a212e180919288df305432b8b8b0dd609941f7883128590fbe1259428801b50741f78aa908de003476148039dce10ac77447e19b4e1f76740842d1ced011e01f80471d491ef68c1917d085a3c1a3d9c00325491e3ebf495ae8eb35aa4b6488028ea70bdc289447b898a11ecac488028e8f1cfca7988da8e6f1564be986352cb518964e0865730a1171e27894cc88b314ec9a343efa12642442258ec08757296451e845314350e9645188788747525c30c438184f23a721becfe11fda09dc75643298c2a0f6c9ad42ed8bd658ec60842e5a7e24e9a151cbcf16ae281c56342159836338c5598dab1681084e3728c2e8423060ca5a41a38bd6171c31241378be21872057ca0b18362d049b98cc880db245c0db843b1ae9000e03685ad00060954aab8697015e29ac90b40af8b5a000c0368f8904aa555c09b80af0c2a068c35f936b0929068e001806d0b5a3e2412a9557026e02bc02e8253005213644298f82815f02bca4a41378b5a000c0368f8904aa555c36f8697267a1dec69881370c2219bc585836a826f529c37f8f24815f01ac24b40038d2e000c0578137034a022467281918cde0daa09bc5ad000602bc90b836b0e561bfcb2f40af8b5a000ca57806d015e04dc0c883f3034612545109365020a439c1b48b590afe39b20d1c003026e06441fb88570b5a246c36f806d080a1dec698832d075e5b84ad041918006215c2d6891b2aae01b4a4a861d27b21164202877b0322034c15487bc83233f2cb2f4137815e000c09b86b70c3d04de19685ad0006555c65b83ef07ee04dcbc9949307020694b908032826f16b40019557196e0fbc1fb813709b2135c03686d50b3a0eb415187bd0d420aa209bc3612de216942d080330702572a057c003295e5bccaa587bd2dda5bcc36f96790d42604a001c0af0d2e000c22d84050ef634c41be813703220cb45e383ab018a604a0c8c4051a620df457b413780da458c05786970006101422d877b0f7a214c10981370346214c2d680af0d2e000c202845b0ef601b40f1821306da160423584990dfe568401a805b00a208443a887b310fa03ac10a82e50322415c13f8eb485cb441413f8ede8323046c0c887530e6e025411dcfd704fe3a6a10ad06322aa443c7f0891f0eb25822108c36b02ba1bcc78881ba8347214c05786970006101422d877b04261bfcad0809f1f05000e05782130b5a000c10884d901c6068c3f08e1b0b49084e2d688388423000c09bc6a1214d04d6369837f0df9047eb1e80138bbe08645934003815e1a5c03681e30b5a125451080d3020a1afc34c80030a9209b411d8841075e1c0499c8392800701b4057869703c616b424a8a210206041434c90e709221afc0ae864501d6015c1ee9365011e0db42c0846b2ba606240d28be72cf21bfc42586f906fe4d7c36d80330bca08a44d08003074653c4033811f00265a7c5ba94e90106128c4a287dd026a1d1c172826305da) (q (ReplayFast.packedGroup 6 0x1854307950f13062ff4b49814d035207f4932874302d23374b6b8671125a04e461b8cb927f2304a0b4c215193503a63e3866f185a2d9434f869702d2282c5a080e9048e09145598633955a260a0b4cc2d0d422d94853869f02d2133e258849302fa2ab4a8041698dbe30b43e386a116ca429c23589e501d61a7c358853107ee0fcc307950f17fa5a4cada814d035233744be81b7093e133c3f59361281e3f3c87e8f33207503a63508b65214e279434c869f0d721a5c08a80e902d205f430a8633035221f20bec6a10dbe12c424c84930df656cca80832d16d60b720b4c02d005e3e7c25840e98dbe0134074817d02d205323e3cc2d0d422d9485389e50d321a7c34b93071e821afc20f83051b7e2a5408287c709620fdc1f9950f187a11a4ab583692e9e0e741d786ff0fea5a8c672814d048a333432c941d2a62276438394ff137a540c99589e893b327644d58993265627e2666c6631936195c0574c3d89ee1714b3996709863033400b80290d424b0c46e8317232609b44c64c2d86d223a2615c817206930a636f8bfd1a6e00cc118974e98474c440f147c584021f1260dc2311f311f267b8920b04f648fa394cf5b23f609ec9184235846a08cc39492f28703183c7fe437d8bae1f2211dc37d04760a141c04c15afc2599416c4c098dba0f5a5fdc0d327392436486957897e7100402b82e097cf47248e08427239d2f361258247156d2f2603297f8977330ec38043538dd60d4a5dbc4f725412e2e27794d296f3136c1fd926296ef20fc56e844696e70b84027881a96e349ecc0d928694432884bf54b69a6ea4f1c221843723e91826414860896c33d849b18f68952b2ce454a4b4b9dd644f4219913682c30e5493288412dda081c0b04b45a6f60d2259bca4d061e27d259acebb1d6e0a0413d9056964b1ab41354b15861e0c245744b0f8e1a3262585c70d17dd2c1625c8de495ef4b74780844322f12aa678192b925b92a3e13a8f0e84f32a3c13c82771e712a3e8ef82851e392a2624786fc9487290c38689f894d727dc3868a4094d3271426289cc94b328fc38689f494ab2ee48eb83e3179928b69a78f1e938f27244e289c7264a27423acca59145a29541a7875917d64c545f7870b17391d665de8a2d0c422e743858bef175a1d645ec932317c632f434b8bec94ab295401d834894b31b74955834914ab2eb42a783dd07ce4ad41a74a2d975a15f42bd834f14aa2f62515cf411ac9288601680271f8a4eda0ebc2d703ae2dea0cdc19b0735279634f8b650d4228ca4e7c5e72592092c32695689367180412582552399265609c89858496541a4b5c709069d242612597a48f7b16c434d47798ac21de23c6c78d0f7920060ae880091b3091402f47b38f6642ca3e9c1ed257d05a600c8168852f152414b40f381e654622fdc3cd20b117d62fa85fa8d0b192c3e940478d0a5be201cc039008d235e091955091a33c9c72b46e78dce2fea0c6c20b0319215e102946884bf097c7dc47df8be61f7a42ac17f1309156e2ad863c90a31b5ca08483d89f24fd23fac7f51b49202e0c28908832f0d840cb47cb87323c2a12bc05d04ad1a0e33586831a5e212c1f888fc8ce32a244ca8ab30ada033c55544578afa535a1b9c19110ae0d2441e86a503220dacb39952b0ce21f2c1b98b2b17d60644b398d450dda25ac1a7856109d21bd438084a702fe081422b861f0c2e09447108f8c88af0d3c5f586a510161b7c1ee97e910aa194c2f28a4107465d5c1fe437383221a941b596732a5619c441e88d7069e0dcc37486eb17b10dce1a487cb2ce654acbb7826f06e6115c3638851265d115e32b845686e70d243e5967311a223545ec8c670cae1584274927f240649f4428826302ee06140bf818310621a5c5878cfb06e6460c5f6813921524fda46bc19111732cac1b547cbace62eb461c8ccd0dd61f2c3d488d710a119c61a4883d03220dacb39869711722eb461c8ccd199e1bac3e585eb0f5219c446bc4e91c960d3a45cc19106d61bfc41e976f04de1bd40c28d150d7612ca41ec6a503220dacb39976f04de1b7c1ce88b90c3e185c12282510dae17c437a83d70aba05dc2be817f069e1c042dc8cc32e06536c46b834920e64ddc3cd87fd107a2fac1cf8c86907b20f446c839f17b1268eaab8fc905b922e60c8836b2ce62b741ee839d0d4a06441b596732ede09bc59586970dea1c041a7855d0b7222e45f58d45064a1bb497b84e90ff621543d285e52e2a091439548b9907a22e43758325073e46a41a483951346351c51685eb2faa431442a49a3a616103c66789a18bd65db245ccbd918ce54b245ad4dd0ff520f65ce8c3d1a4631b2413c24526e5207e6f6834e8f57147c1fd476fafba3cba352cb251c1e0d361a68ce88d0719b4b798f4106010d360c58657166d062e59b96d5016a0d34a8b89b328c62ddc3d58b69164a1a945b0868316e21dbc1a7831b072a0d240c58e248edf2cd43bc4683adaa0da434146a5869a5b54a318b77016a22d43528b710cde4c1c34146a5adaa518c5bb834d016a0ef418d834f0d2e5a7c1b48b05176e565a1a6d46316ee1a5c59b834d160a5a7c2f58b450d062dc48188823103e5d32341c62128c62ddcb6a80b50cde5dbc1378b050b0a09945b0952b2bb90d361b496d4868f1adc24c40b5816a1a5ca318b7685231bcc3528c5e816b) (ReplayFast.packedGroup 6 0x49e99382e506620cbc1968127077a13bc37092e328ea1dd420942e586620cbc17282ed010e0c42176c2e5065e0cc417683119b9200ca176c3cf024e0cb4197833105da0c446fa43cf879e0cc41de92eb23350f3e002832f024e0cb41de96cd05ca0962188c3bd09de16c42e48f271dc64af2176c6e1077a4c22172c32f065a049c1de958c824f0b941978331079e049c046803307a2249a093c2ed077a1b8409385250df9049e17283310dae0bb427786e106d2049c3ba83110c2d049e17286d70d26022c1e7832f066200cc1b482ed0af25c7c20d845d13d61a5c0dd84db024e05ec9f5445d88ba1a4c045919488bb023422e43cf82920bb649382ed09720074351841e878b567c34942ed85ca0cbc19883bd05da23040198dc928e90f063b191a485db0b9436b8b5305da51d2188c0772c010bb6172832f0662466c12c42e5ab3605942bc85f484934b742248af6842b09245774157805e009c0168a2302fe13ec19893b72e8643ba0a5c6a526ee0d2204dc5c520565eea002c0cf0d3e001403b86972db2026c2e297bb2dda40aa04dc09b0d6e033c61680770d2e279404d8113020e055c10a81110d322d940a5421580ba4cf4902919b07f9055e36f83bd1306555c12780b30c2a184c70b832d2561026e03b80cf185a1a645b286a10d3e026c0ab83bd155a555c3e586bf0b6e3e44a77415780ee055c35f80cf185a026c02f86970cde1b7c34c8c9b16ca0854155caeb2daa1c34b4682ed154d055e35c8c2d13ca041434f8a9516ca033c03b809b0d2e1a640a5c6190dae0f3c97f85c125ea5e8431f85b72aae451c1cd409b96ca1a7c36f805d0c2a184c35f8bfd155a466c99d40778d2e055c3508c2d0d32133c5b2869f029601dc55686b9207e5d3a03bc005019e052c1ec83c10e02171461686a10d32133c03b809b02ae2d9436f86bf0c222ff40d4935b13ae2f1c49385b70736555a0a5c09b02ae1a8434c84cf00ee001406786df075e1974aab814b0d7e184437f82ab0b6e13bca1890648297026c1d7865d2aae30b4067800502ae2d9434f8aad2cee4814149954f0789026e3508699099e01dc00280cf0dbe059404d866f156a1afc30b94cd28f6434204dc6a10d32133c188800502ca5eec34f80cf185a1a8434c84cf00ee055c34b8465078227945b286df08da48140a5809b152a041431f87ed299a05fc1728658813730b400281652f761a7c06786a10d32133c03b81570d2e11941e08b6513ca11b49028a2701d614c435f8611093a4f9c04d8a0309a230a224ec15716ca30b44f2800502ca5eec34b846d240a12746fb817b0c7d12763508c2d0d32133c03b86bf16ca1a7c598946688db1a7c1de8aad2a36028461f414b89de14b40a5930e878317c4b8f4157985a001430e861f0cde0f0436a815702861bfcb384157819e00143508699099e18740ab865d2aae0594bdd83c5924e16da1e0c61d0dae1a8434c84cf2e9d055e36b815686230cb40abc3af2e9d01de03b81572e9d0a4e91d97cf034d055e0b280050d6e1bfc4c040778dae1adc30b40058d321a7c9fe841f0be2185c35b8c2d0d321a7c20f8031003a4ff42f8861d04a60ef4aab86df28c20cb45b28aad0562185c33786a104da00bc06794bd13ca03ac35886010d2e4ac405993e7140602840d3954f0b6e530c281841f078214c41a186ff29fa15440028d991ed657ec912849d0cb23cac76c8965155100166a08311000a0a4c0ab92e10e5a0f1403b803d23c644b4911849b24250f1679d8f1f1dca126c7984293a19a3b3c8649521219500166a080050526019413d82e71da23b1c76a8ed70bc211b2149d0bb21823b2c85f803d078900160ab874f0eae4b849b487ef100e1cb42b9856d0c0601dc7648005222a47b414991d88c073ca42f08ef48adb09ec30185e11dfe2aec77d43119a823cac9a5827b05ce15b40ab87550e360c44301843b1e920eec77d46039e6a3d3424d8eec8adb3b4421d8ed6819f30b44f2869916ca1a8434f90a7019e4ff420f94eb006200742f884930c3a029412940cf8dbe2d94616869913ca033c10a80a3013e1974aab8a89090e15b41ed8d368adb1a8461686990f8e2d9485389e5019e041436f866f0d3e280c10a80a30cba2a2426795570b5a1fd424393e701d614c4ba784d18dfe19641a188b71e5a3dec532835d05ce49bc64893572f5602145a544cfaa764f6467b4215865a0ebcba7823919ed05f65ae8acd184236ac69c40cf8f8e30b43508b65214e279434f86df019e5d545c2860f2a1e5a4c34b81fc819f1a5c06740e9885e245a067cc2d0d422d94853869f099e1f1c3378c2d0d422d94853821502fa03a434f86df07ba0fdc1f986150c1e543c5fe9693029a06a431980cf09a236fc54a95312df913463a1892d15d61c3430140cf9522269c5378acd1f26033a10ac69f0dbe0cb4b7680032b6a07f424992651082183c437417d8f8e1ae407487c7185a1a845b290a708d62794075869f0a621b7c0be83f707e61854307950f13062ff4b4995b50e8605340d48215022a0594268856d28aa3552268c6b1068624b4299988f0eae1fbc3388247056a3f6c38284d08ce319bcb6a42159306042410a8d550ce2091cb6b467183063c4210ac6452dae1c1440f40e98f8e19bc61686a116ca429c4f286990d3e1b7c074810f0d2e05f41ee83f707e6)))) (q (q (ReplayFast.packedGroup 6 0x5594bed80ad069d072e03e81cb06d223520e5c0b9039e01f436e8395296e071438688be838b49942c996ec817b008c44080230e1a21ea05cc023017202f4060c70d110102f603e80bd01821a940568460818302f4040807f0d4a52b41a740bd8e1a02e603e8023010201fc43d88a52cde1edc3b494b1037e23e4056c13308ad008e011807d92321c344bb4023817202f4060802306d202e4056870d0102021444988d50d4a00ec03e834e81831c344ae40bdaf2a008a05cc0230dba02e4a19890081730da445f80ad1122008c0408085114a00ec47c807d91e6526a011c0ad0dba06c405c80c1017a01f40408083038a12d40e681cb0e025e9caf188c72252074cabd8681004643d4102800f08d2449c2c085db043a16fa102c8c70102020c34b84df063a449c89085db120e224c186897083a70edc03e8a330102020c4638101020a0d6caac41cb839a071425a80ad0dba020404195e30dfe448c0e583690409072e04180812246231c34b81d3063a072c87a42058d02020404188c700fa08142e5933703a6028c87a8a331f060bdc0e5d1210776072a102d73b314620ea0e6c1c5096a1b740e6859f040e56eca8487cd24c1073638097a7040a32ea0e5c9150e12241a0e2c0ad038a02040428083039644949538743054e446434b8233063a442c13a912e839702b40e286dd039a43820e2c6dd010a01fc0418fef1c5e1d0c0e287012b764bfc73541c580fe02140418fef0e8638bc36e92fd2ff60814016823f06ca0a4c80a86a30d2e0f5ca25900d06323e9429d8ad91ff102b636e808500fe020c0568465038a072c14d8fef1c5e1c04bd3923b10ae00b40978859055d0a6e25a81cb08ca02b436e829b118e545c38088572a790a6e0e284652d7d072e0e28465015a020403f80830396081c14d8e2e839711940e281ca85375afc7d941cb8976174409383be838b5da4056807f010a0d140418fef053a0a8471783870712065414d846500fa071436e97352e06607c51981270af659cc44595930c6a136c7bf80792751071603f808501063fbc14e82a11c5e0e1c0ca829b073201f4a0981cb038a5cd4b8192d50f9659cc12c804f28cd0d1623280ad11ee0d1426495a71aca07c2232c3992fa902b61cc86dd2bce02b4c2683bf810202141df895d06920d3c352949b263659ba1dfc465077e12e63868900877f020404283bf2935119638688f8877f0efc38688a4877f204c3dc966f039f1c3446f40ad839e028405683990dba01f404080850106499425c943311ee449416682c9077e442cbf1912f253609d488c43bf8dba073ca198465127a01f41cc80a1097202b436e984d03a60efa25cc2a1071e0ecc64a43bf8102021404188f7224a43f4164912f077e23d448088f9197a2442232c36d014202b415886dd017202f403e8081010a020c358838d0d2e23dc0e9912521fa0b248978f8307661e5c89941cf839e1ed2230d4c72cdd1176040808529364a6449f44198c6e33da20bc70d19fd104e2ca83f58e0a0ea63778d7b07521c1cb8686970d4a0ac40f18c8910f20d221d4c2b10c021bbc0d886630e0e1c1435285df04aa17642b1885f079e15746bd8697191253142f483a9026604e4759834e879f198c37892c70d8255a21e2cb450d490f0650d8c59043234120bac745083d055e1e7812782ea104cc2681270dfe25a2093c3bd02ea309cc158157024e15dc351869725d60f04230898f07890f062bb959882eb049c1de84ef0dc20f3c2bb8c270826173c2e6846502ea16cc50f83f509b60ef450f83f50dea0f04ac9944501a602ec2cc43c1877a4bac0dd867507821ab431a8dbf0a26054cac28fc687eb1bd435c866f07833e6c16c4175879e104c2e685cf0aee1bd43a083bd024e13bc370803b112e1174b968bb902ea533c20b816d071e155c95186350d5e05ec3379397062a1adcc06934b1e5609d413d95eb1e2a10ec787424984924b7421d8af682eb0f3c22e83bd2e5a15dc37a87410076225c5dc8413024e13bc370815d25ce5af40b983f52cbe56e40ba8e51078206ec20c83150939106609386e109de0f3c2bb86f50e820ef4613803b112e1194292845d02ba56e4b968bb908264b9c0b996bd2cbe39440dd83f502ea0f049c892c105de05c478181ed1e2203ac2e688f70a621abc310849d0a2654c413b841912c6564412589ba88332d847b48f6126c20f1c2518418893b3c449c8827504ee39b47a194f088db295c4ea984b137511961de8c272aae1f4222ec3cf0dfe104a20dcd7304ca2fba209c5770dea13bc400855502da533a124c2491df50fd62bc84ef003600b401896af06664f749688ce10b56492a1e7c12706d50f163708033066e43da197c3bd0d3e2ab41704311a9162c62172d39905c1055e01885fd053e0f12093c15705ca049c1888927083613bc37082371dc6598c35985688623530c49384b70dc237920abc31102ae15e49938165024e0ef427786e1299e05244608d33107a5504511431182ae530c49384b70af205941728127077a13bca0a97eb1bea0f24511803329a2371c02b80512e9e0b8459c818682af15e40b284ef25c650841fa83bd1182049c27785230aae15541e494d109de1b840ab92f885db4f449b3843f27490b96093959b02ca15e4656412786d21b5c17281270c2e5a5c4938005077a19e420d92eb1a6d) (q (ReplayFast.packedGroup 6 0x5ab49a28cd70cc20a3403d86bb04e61bcc7c1810b1e2109ce37a82a7136501ee10d81271332335c330828d04e60c1410e952b27fa107c22c8031003a33dc03d86970b0a2ad48e1832d07ce0a4a03dc6f300f6466412f8f16851b086c1828cd716da192ca7b882d0f064a441b48b0284e7086c10e855d0d721bd210dc12719ae18041b283710c96086c5918a6704aa5234139882d06121e0c8dc828d1cd257dcc0a421b86e2179c093948d06d2086c2bd8c4d064a2f8c3868b9a84370da4093948d06e2335c325821b29ee20b43d2860104aa0d94a95957917362f5c13cc309081e46ba10dc36904f2049ca46860104aa0dc42f38cd70c960d94bee8a7b07de1bac10d826510621bcc3148437233109e610e869719ae0dc43258365024e523413c882d0f4a117454d8a0705751176093948d19ae0dc43258365043a1a5c13c882d0f4a180412a91b906720c8c22c91cd081e59cc1848ace88b31b74582437186ca2db41b8812719ae180463e8adf049a09544a2830900e246e43798e692bee56da1b8c66119ad0d9634c821c869b1ba4487432b86560dc2186d1cd054f474c0c284331e3509e68238d6711f62b82093c21d0d2e09e4a8b836504f20c3410e9517054e0d34068869919ae1b7409393fd113625bc24786bf27da51b437983692fba127222bc6f31e05049e66b821d0d32049c0ab952b061a4f9c1dfc57d2969049e186821d04f2545c34c86010dba049c84e8956824f0a9c1a6943f03fe335c09383e70cc20efc4ca86a4877f335c1f3856b1bce0efc10c899516450efe379917a861b087413c9517054e0d34a1f81ff01ca335c300830d077e0d9422b8d7507ce049a22bd517077e373cb6f84b10df61aec96b82e0877f0c6c9e481fd0afa5b8a186c21d04f2545c153834d287e07fc07280d10d32335c30093fd061a504c61395df276e0784a36953106c90c3610e82792a2e0a9c1a6839503560ef40ff8699061a0d9651c870d13e10c3666b83bf06ca192c18643bf99ae4ff463f8d671abe34fc3bc840f0432159468f897d0a4646021b2c3dd19ae56541b28c7d0c6231aa1b2c3dd2b2a335c3868d5d0c6234f21a6c21d04f2180434f831daa2e0c743508697155a429c51994e7014a080c0fe804f0b790c765568c551406429c34b81fd184e0b846b28abf096109e666b821d077e0d9434c869706d20d341258279063a0ecc1ca882d0e021e94b4e8ff2869b2d7c1a68b6d0d0a2d0a13cc24b063a559c13c4365843a0d944cf836908ae1a5c45888cf3096258222bc21d0d3e335c1df821d0d3254ac1b28601155a1afc37986bf0ba25e9cb8186dd1de652dc1ca841102a64ea451095850a4a37c41708a03001110469f38b72877f08741b286010dba1a7c0ab83bd02b6504c34c86a10b6e15ec1b48b3102ea3e0c55680a116e604520bac69f307648740ba921886cb087466b860106ca0e22157ce090c8e0aba1c4d64507f61b74a2383450226044408681070d320e24c0d9703296a0da40bf83b9296e16dc059832103b50e2635b967286cb087435b8b2a868b1a7c26e431daade0c741f28cf8863b548cab78d66861b35743868c7c860f335c5b68be514763474bed813913710b2eaeb923885831bcc90142bf8cae56c215dc3691735087615d870b043a0aee640870d1ac10a9e481870d12bd0a6ebb792b085272b0468f932b183909e6b8a8b88847f1c341a4421d8e1231e210dc2650cae0fbc125867c840b22147a241f98d1e124a0e9c2371895024e01181eb02324f3c9a9874f26aa1ccc3b88093060e086a0e7c1eb0bb611620e6d211240e12940e5d211218645949019071241a07e42ed8904837f430c0bb920e837b35a41328be8816b1c1405a4127983e3172064c4ad297d030632696ee817b32bc6648ce3112a334a056c40d082230e203ec24529c21cac33785f30dea33dca60818504f1008e011870700f9020ebc381f081031644202407faa021eca03ec9070e0a008e04088a500fa22fc011889100fe020c50382470581020604080230e1a224a040c07f01060c240568081057d02b60568247017a086435240ad861201f405e807f01060aec3c987692942030405688d4810302f43c98769010201fc0de40c1817a0c2403f808305761e4c3b494a10d4901f61b4807c815b0c9403f80830612091c06440858b764a6427686e9081e159429e40238046030405681cd015a01f40e58127039e02140e9890711fe4a64406880f10261e7c3f187b9037e15f41b483950dea22fc61388f52592528c485866f1229074e056807d0396049c0e78081010a1c344a884ed0b1a20343cf857d06d21bd446a92c912ce1c2c3378970839f0204042807f115e229435288ad043213b472a41cb815a008c040808500fe072c45788a510e61a9445584eb043239520e6c4b912b9072e03e8369017a02b40e681cb12860d3c47c845d101252820e6c0bd00fa02b436e8023010201fc1de86fd0b6e072c1a788f9119207343b288e48397020403f94b103961d9c466879f2fb507361a788f9119252843b3879f2e2a1c2c12292e91295072e040808500fe0b2a060c0c110f506fe452966f11bd02b605688a501731c3435240ad8172020403f80bd039602b446f8395305623e4a5881392dfe1d9a056c70d00fa072c05e808100fe07343d1876929620d3c05681be839b) (ReplayFast.packedGroup 6 0x1b8a097c0b50c1e001433393c527ce02f45ac8697055a1d0ca378fdf28da035406686df078e1b6c028945d1bc24d7c3d68dcb16b600ccb41812f2ad6245c4ce8705134d0f1e05a80050dbe1b6436b85171b0a0f1c34f861d019a15a228bc0050cce54ac05a856d0c2a1b7c36c824507d602f45ac82ad0dae1a84c0985171f06035434b874306aa1c040e9817d0ba115b61f58005017a2d6436c86d70dbe199c35098130a2e3e0c06a80b50c3a15a6a87819a8a2f2374266d6ad1cd90fae05a80050cce02f45ac86a10dbe03441db87010d72172c100820b2a220d9cb1186d7078e39b42c68bd4878f4d74a36861c816b09e467680b505570edc65040b598621a7c3508a33016a36fc65940b58d420ab46188279000a199c05e8b590d2e02d400c92052f0a429c9f581690cc6475205ac6a11862001433380bd05564cf405a861707460ff485393eb0cb102d615682ab048a33b400286672a5602f45ac86970dbe184c6cf81d31872198c37280b485571a5c61882ad000a199c672805f0556326a1d3c5950f090ab6002869700fe205cb7683ad1f061a7ca3f800300950aa6382814a84f338ec34c8cf68423001405e857e828738ec67b404b80961a640a180bd0dbe1804a9594cd0afe2d640e3821100be198c902903f046e4ebc6c2927d250a3dd435086b300aa0f1cae88a3324d6406c075847107d5084602581c7017a050c2bf94cd0d3254ac36f8c9b0d423e0cc09827904221afa13cd44d021a19645ac857f0cae490a108cdbf28f9071e068934519dd012e337804b1f06172c38083b706d5012e05e81430cde1a6434b80d30336091430886152a765294025817d038d074ea5a8168838f02f4337857f2a5652d4623417d817a19bc5ac86450dbe4b641d4885f0f3a071c05a832d2dda0ebc36d859d178d012e99e824516b21914025804f27de0dac69b93db075e05f41d4885f0f3a02d40e3c6c5067244720becb590afe326c0b4817d0cfe011a0cdc0d101a602f43378b590afe1a6434b973d00be09b4154819b009636fc266419b96b215fca324143800a06442c240bd817a050c2bb8fac828702f4002836a817b074c2cf86970dbe02f4bc38cef019a050c278982b0a2a3a4c1fc819b1f1a4d04019414383a602f435f859f19de043434c86df0286186436a869082871a5c05e94a703a61afc2cf8cef020e034434f92e51c961b7c902903f02860fe43099297275e170c28c95570736070c1b5414383a602f434c903f240a392c12286bf0b3e551c380839d19de043408380d1019a1a7c9729787083a1a5c36f86170daa17cc0a18f8d0b1a03840d486fb0cb24c7481b8ccd2e1a3ddc5758a370b7628f205ec1d31c96167c34b86df0cd254ac4cb8279017a481415686b72a161a844eb8659074e08dc0e3815300964d746fb80d128fe1c041b581c302f648ec72995252e1d071e28b8185038e22dc7bd821102ee0dacc1b82e71e5a3244b11834303d6009437f926f14c90e9e46e8253108a015402794b5038e22dc7bd818302ee0dac173946719220d0c0f383b702324d6482595a3074d02f6334952b0d2e167c4cb82790ad2074c725805f0c3a4f6464d85bf0b821adc2b680bc8b8323843ed456d99ee15b22dfc6d5263253b4293852b0df621444768a2284f31a5c2cf89970cd254ac72581d307f20fc49e2805f193617042df82792afe012caa28ce70b9a51fc37197dc84f319a4a9583f907e24f1402f85c11936183c2f492b704f205a405e8d8d1fc909e664d87850bea1a946468d4b048e09e22fac5f519ea2d9c8d38c768beb103c2b295368bd3017c64d85cd2a9619643c28fdf1262216c21b83091fee485415b91ae8b9b017c32c85cd16ce2b6c63b8247061256da2e6c40f29e1170664d93c50052022c0138087019a24e444e895b057651b420788d3126116fe7258f9106d5074e35c81d32d5a1456bc38a230be6185c44f861886bb02f464d41d38b3e1a7ca2696b9054e4c4c0e942a7a7e251bc30f41d3af0e167c72586992b821a7ca2681d301e219620e9c35d0d32392c2cf81d300be186436b851f2aae1b7c28a963507f21a5c1b582a713324d1435094d91f1a513451983af033651fc1598aea83a714540e9435d9c96535c0c3836b13324d141ae95e883a71b7c0e945bd887210ac7ad459f87e616c42cf8491279213642de962f26322dea2dec6d50d6e43b22cfcc2707e61a5c03f839b263213c434f96828b23216c6468c590e3e320a05ecc3919c617ac05e419b8d16066a2c6c059275d15e619b959a8ae747f49d18f2e8ae36104a33456d830a0bb61768f7b04ea22da2b4c4f327d114f60bf8152816b02d46178dfe8a774cf49028500879f15c41a743a98cc61c1c382905d0d421a9429d80050d3e2d9464283a9153a055c1a7853d079e1b0c12287cb2e1914f63828707000a32141d48a9d02ae2d3229dc7050cc61c1c63686e5252a1bc2296c6df29c513ee97a9749066d008e0118bc889bf008c38b402580460092268c023281912ee01189648973008c38c446580464d4a230c02327611176011870e8197008c065437580461f621b8c0230f310d9630c96f30be633da15dd6a104d90a9eb56898c85270e54aab81c502c10a36b2e8c1484e7091c1ba421b98c615ac64341278f9e4cd4b54407b8c02087409382550d32523410d821d024e))) (q (ReplayFast.packedGroup 6 0xf7467682790d3202f43d487d50ffe024c097931f06d630246918b16825f615437a8c0903061c345c98b971a4e103caea928f0bb6460a049c8310f52015403e86e9001a0e7434b80b50d4a4c7c5f685eb00ff1d1c5d6407d80aa00341ce80b525b2012c1ee8699017a326c37a855d00fa1ea403f8ba10e1a2faa03fc6ed00fe1c341a786a515ca175497b407f96521334ae1407d8f3a1fcc97b82a280ab02d434c805500fa1c34638407d816a1a6413c836b0dea33b46048055009604bc03e870d173101f661c8657030615740bf82650eee1dbc0df907122ca02b4039843300ea04640f58465241a0b8c91397131fda215404991ea80ab1a945ec8c6d1a8a2b4415f8c38801b012c0978ced04f21a6405a80bd0d2e1b7c02a821103c601fc44c80032afe19246d494cd2e924bd40e394c107161bec2d087510d663a1411d898d02aa01f461c827303720034a0e86571a8901f634b80b50d3209e402a8211000601fc324804b017a071ca668ced2e9253041c586fb0b4222640f18751025e1b7c03e82ad25ea5d246d4957f28ba1b6c35980350bca3a1411d898d02aa34540f6800d0e1a523c4fb86251355003610c81b9283a003432b92b280fb015434b8211016a000c15680bd299a33b4025974925ea1a640f1957f113209e409786df06d61b6c35985e50476074c03e82b70e210ab605a869900960f7434b821103c602f41a786a509d20ab40cd92f70fe21ff402a800300fe33b436f94cd2e9253041c586fb0b4216e436d85e52baa560c5d642ad97d6194c5204211817a02d434c82790d2e015402583dd025e33b4358819b0b020dac37a8c090e021d0c0bf85b90b96060c18384d1055a0cac28b83eb042208fa1f5c3eb1601145e5ef8bb3117a2f42108c32727f20842195cb8d15022fdc9fc8b08855b0cac28b823f073e0ab228bcaaf19b6305c9fc8b3a86570cac19285171a4614e41e389a1182514e61cf8e231e42456c4c490688a2f30e432b82bf151a47ca195d69f0bd60cac32b8d2323e60e7c589432b96220cac53044d189a2145c58d8b211a462ca228bc5171542467464b8c0b26563c7414391de8a2f0c9428b8c05153236ac63945179a46310c4d08c3689a32e4c6938ba11732103c1604307860e0fdc2668ba114e22e1c6d58ba2899b09941928c4118e22a8463196132b990fde94f8af8860f0c1c05c43eb95f62c2445e8afe860f0c1c11f43c798322e3c6128d2318650c1e38085b9060e0f1c9c2879b0ffa0fac5d98bf717be57545e843eb84ca1c346b843c795622b5c5798d2315050c1e19393f9042209941cf8aaf055b222425981551a29084653b8d01134229e20cdc55d0dea0daa02ac12f04f2015438086a128fe0c5c4c64055809633b405e86df240a5262025c04b016a1612025c61f11ba185c9028f8d00aa1b5434f85e5267a091413c8699016a1a5c02584b109b208447c1819b045a5cfa0cdc69f0962038c61c92d92e26311c37a88550335084602586970c2e1a7c30f88dd240a3e3402a933d09621364235869908421b7c36a858d025e09e405a88470d76060c7c1878d03ce50fc0ed9037078e34346588ea1081e4efc38689f680971a6430f933d0c2e108446e92051f1a015436f86d50b1a1a7c0978279016a02f434b804b0422211c0789645289a4b9431f83c710aa34342078a25060e290452897591429084630f8617016a1a642f28245042105f63808c35180d05a6a2692e518723a0c0cd404b855a1a5c30b869f2cee1a6430f933d084223749028f8d00aa00d436f86d50b1a1794122812f04f202d40e3804b09ba5134972816b0dea60d40b4817d078e2154686840f14d50f1e42a8273939227bc4cd89b1057e28c20bec78d0c2e03ac30f88dd240a3e3402a82450dbe06c4a1981db2af6062482780231a1a09cc0be83bb01961034638417d945a0f1c0be868c878f2c041328b6284e730945ef8c731c46354a0bec9872d55008e0f68d0d0816032c51682ef004613443b69422819707b417487d30ee6032a0b4cc3919623a847419043033650cc0ed957b031212cc0be816903da0eecaf08b1b04e62ffa0cdc9c3140a066c4d642ad8c2e1a6430f933d08421794122812f016a03c4108cc3903a738340e98b9303362c6a0e9c0b91afe066e13286e9064a5c543d0879b106a1e9c29c417d82d2066c0be8b3b155e4cac60b419b95262c6c9958bfe82fb08fc7118a7327f22bea0b4cc191766336c7118c42825f04bc3d6946f0d7d04be36f861f0c2e1b546c240b586d2084405e80050dbe0f1c05a81690c221b6c99e92050a02199c30a8245025e1a5c15687432a5605f40e94169816a001435080bd16b2199c09786b902d2133c736416987d6001435080bd16b2199c09781691f06035405a819b055a1b7c1fb93e315110fde1f580050d4202f45ac8667078e04bc0b48f8301aa02d40cd83f70c1e429c15686b90dbe1334a888e6c899b1a5c3a186df0db625d46e58d310dc6090a0b4c02911ba09b4266412f90d604bc9f383eb016a1a5c1568743000a199c05e8b591f060354086810b0a2e17c430884b11fbe017c3bf81688a2f0fac7c1810d01aa04bc9f383c7000a02f434b86df0db6187499e853b096259dc025412fa7ce0f1c05a8697055a1d0c0028667017a1b7c9e280510c1e1eb4a2e86db025e191c12189751a62) (q (ReplayFast.packedGroup 6 0x11acbab8a89091200de0768049006e447c4739071037e1dbc8b28fed290603d40f94037806e18b47e08ff4806f00dc04c89132a620a5204cc0990e6a1cc49aa873d28d64294a2190c681db0a4c68a8fb5138638341328278809360d4076862d01e6012413f95bd052a239c81190c1214213049f2404992263b4c76a8ed71d5e10c401f804881e73b3413f90b681db068c07e80ed04fe0d2c75c94871d3d03b607691dd11ce3f8c78e91db222207cc07941a38346239c0d2836f273e276c4f38d23137d069688d91171dc22c347d841a384fe0d2c24d8edd1d2e3a54758413f80ee1b5c34f807f0c2e0e8cbb786df004e00ac06b8337000a174499088e107f903f68b3915704fe3bda076c0fd01da3fc203fc39500ee1b7c3508211296e01fc0d186d70be2468c34f81a50e020ecc5d78aad0d7e42c45ee810705c20b749ad8321117204fc2db41a5872a468c36f94b700ee1a84bb78ff30dfe2ab42e886bf2162055c7e485b705c2094443341a3842201dc2c2807f03460ecc54b840500fe068c1d980770746185c36f94b7072a5dbc34c81a528ee12244aa8f83020e0b7417d86db0d9a51720d2c69900ee185c108807f0c32068c34f940307660f7412286a12ede09ac1d1839505621afc4cf8315221a2ab49c08baf02d6022419182a7034a11acbab8c271146089c0cd8363039a07a40fc8f05209a46142c18cd683f307e494190eb24f240647b984a304c107e617f85db110e40720f4d1452206176c8a041a580560dac59583fc83471a8438083952e5a01dc1d1861928fe0644696838f14560b1467741918192579203fc6df296e02040c8808500fd064636f94b70dae064474c95c6832301dc1ca86d723461a7c2f886d529b60ecc37f8aad125e1afc0d2935b1bb501fe34c80770c2e0f7430c824507460844350976f0dbe52dc2d694db04d60e54c15808106da0ac41b586f5103205dc2e38da907fa1a7c36d818300560c8c03f81910b5207a42e586ff155a0e3c82184b319620b34c108ea1290600fca47873107761cf48899513217106466758e98819f22d497b407f80fe1a9438683f680ff1bd42ae807f055a0a8c19c87a30ff24bdc60f407f8dea1574132807f13a62f4419f8bde80ff17ac06783390f4220d4386807f17b1033e2f581551726300c5cc40778cde068c03b40859c925a4c1c2954e80ef033c122807725b20ea442f807d8f3a0aa203bc6970cde19a464d8085019e1854122864506d601dcb6a968d0bd61a74374807d0692052c193879b0e3a13a4276834f0322358a03ec659081e1ba4023870d098a1644432807d03232524a76408583220214067861505da0b3435b81f885db021436f942f0d721bf424382dc8323033c30a86fb05ae0d1a042c085019e09140c883a910be1e7417682a8810b0644108831d0cde033c5978b412eae1a9445d86691936064430a8611049e094403b952b1a32103c188833126060ca45b7845101090c461839757137a22ec36f8dcb0db606ac18886cd0afe44ea18ec66f15aa19bc0c89757019e1854308824f04a209149bb879b262e0cac64689fd0dbe01dc34e9387063a320a195c66f019e09149bb879b0cd2326c0c897570c2a184412782510dbe1c346bc85eb00ee3464374831d2f7213b46b1431d8b5a25ccbcb8d371b950c1e2ae91bd16b1033e06782ed8cde068e108836a83170c54c3840cf8cde0dac0c5866f019e068c0a0857e8347062c35b80cf2eae19bc33486df0ed62d640d186fb12360bb49f3849907ba543c307946d1bc2532c36d852d0d2e59f4147954b09ce245c9ed8511073a0ea442f87b10fe614344d7942513bd0bb60d186fb05da062c35b866f019e1dac5ac866912361ae4736954b06b60b6c38080a50b963e0a176c66f0316033c3b58b590d4219a436f95110639068e337818b019e1dac334952b0d421b7c990869703460abc16c82df0d7a25bca2441a3a5a64f9c92d418b860e0644334866f00be326c32286df0d420844a9586970d721a7437482ed0316334c1a48d79081e0c9c2f581a3279a0a3c27382db30264f9ca7842ed8cde1964337805f060e1a7417684c5008d0bb60c886b91ba21adc33483072a561a84337805f1936103c2b292750afe3e440c284cf05d90c76736831501750c1e002819081631664958801b01620b9205ed84d01790b8e12282ad05c62e3419393770f461fe45f5870519361c245fc866f1656066c5e78bb11a1e0cfc4e8975717810b8e17187070e1a1c2c64d83731ae50b8e12282ad18164ddc3cd931705c60c9464387050e12326c64c866f1656066c15142e3aeae536c63e8c8718a61c2494c8c9908a60ade34b8c96854317bc15093bc855b31c43868d4485470554638833f13ed0a4e8038fe704fe3a8a13ccf2123e65c148f74211800a0a4a0e9c3971315071e634807d1545055641b807d8d32318c0aa8c6100fa5b6a0aacb1f04961a64631864d06be2e5c34c8c630bce181c41694df163d050e1d4885f0f3a24aa097c5e70cae0fbc31d40938d3e1b741de9321063901f63108c370cde050c1b496732a562e5c6918c5a80ab19bc006404b97461c345f6400d816a161405a819b00fa015402583dd19da09e434c80b5017a00343ce87f325ee0d3c049870d172d024e1b58c091a462ccc5038aaa801b015403e86e9001a0e7405a92d90096) (ReplayFast.packedGroup 6 0xda40bf8010806f020c30985ef0dbe1b5c011973b00ee1afc169849305a2555c37a857d0b6d008e03b80830bde1b5436f94db00464c84c1580af0536026418a8035006e022406d81a11f05026635f928b05b9008e04180770bde1b5c36a86df0df60e5401183610b46168404c954908de0684ad2409980ee1afc25a943f1559020e03b976f0dbe185c1d1808301321bec1cc80ad019e02240d58197025a372a067c0ad00ee186404c82d10c2e1afc3d683bd2c860b5c1cc86fb01060f741d1976f0562033c07683690dea1864122829716561a0c2ae86df10aa3434750818302fe289436d904319621b2c1918337007e520c3fd81170e6a1e943a58339027503b635f87ad07ba186412286df0db257e46ca86f51f7e0da42ae8183022e0a5c459885520863a8465886cb290600fc3fd87350f4a1d2c09d93772e2a26fa067c361196902b604c8697004502661b480990dbe4c84076808300ee185c1d186df22dd02660768099010601dc30c861707ba091403e82b106d22f2caab85b708d6122424784830d7e5ae414b9529285e00d438083b908ea1a6437a81ab27fa14b40f382090aba1614c1a80ad209a54c4443926f019e195c17189b6819f07a40fc81ca815b1a643588c391c1a335c2dd8f05015a276c4ff89ad064e033a056c8e712fa06dc10b8263015a1182076c0771655020e03b86df296e02bc03f85b10b56020a04cc099007602ba04cd75700ee0e8c30b86df06d245bcafc977680fb0264057807c81b717c42f7976f26b600ccac6861e815f1b7ca5b80af01b317bc03f40af80ee185c03f82a1090602fa04cc0772f0e01f41ca807f30560c6c2f781f080fb0da41b9405f80fe4b641d4805f10be091403e404980fe0dac01a80772ede1a6400287010d3e4ac467b8c9b00720e741db93ad1f062ab43248049021a041c6ed80b3048a0d5c057869d081e3432024c077062a1afa01cc69906d60d0c01a807f00ee5dbc35882b1002e009c01580cd01b6007caa682bb084a4b0c04c80490072137441f85d3125100e600f808d010e009c00b808b01123c9c18381e10071012600f80db019a023404380890afe3c9c29184dd009205dca988887209a36d42ed8882813300ac06d8425019a01dc30f8617048a1b5404c80f12ac613747938bb48133007c4718c39127222a44948567042501260c28177013228246da934901f24a4c393872f0e9a1fbc9a690ae8073483c93e901b2442450c946918b250a426c077803f05d608bc0fa811b094100de49796c50b5100d603b8035000a161201ac69900fe01dc14d8023006a00dc460927105b100de011955700ee00e401a807f00ee0a6c01182dd006e01242e884ad1a490126011955700921b7c2c786da806f01fc03b829b00460b7418a8245006a5dbc67b80490dbe184c34f8f830ba243cc044802726422384a6d9551044e00dc1a883690abe30ac06c888d10ea256461740d982ee245a01bc227004e5544690803681330004762904110d2415201bc6df07ae1bfc1b3855b10fd00d603b807f2ede33dc14d80232aae012406b80e50b960804103820b041a0aacb63803504a2026416e80370be2330c1b5817f0de900de03b976f19ee1ac436f82b10c2e500c35986db022e2cfc35d86cd02fa16dc0cd846b17960dac01b83728133555c03b803985a63f2435f403584160344bb786190c3e4af42f8958d1a860764661402380fe01dc1cc829b00465bcc30f8035113651dc16d403580ee008c30c86fb077a5bcc36a869f0be2515c1b28399009216e435f86ff062a0b5401c81e70b96080410382ab03fa0a9c03b88b900ee187c30c85e52de601fc158836b06e65e146d4803524663a1411d80ed291e02641cf89a9139627244e1872313a102661e389dd13c207444f140398d3e614c7c140238132184c06c807705a21bfc35f84ad05ae1bec350802307b25b1c2e59514804701dc16886bf095a02642f6976f19ee0ef436f804919e6184c2f885e50daa1bfc1cc933105ae091437d807f0562125c6909547024203ac08685a728e660d41b38169209e1e340f68cb11d063a8401c95e1004627841cf89c8813301dc02486df0c2e1b6c03b82d10d7e1eb41de80d907324cc425682d704a2012403f976f0dbe0ac43668dc1024a1acc8ac85d10d32079c1368167013103661de807705a21bfc1cc86bf266212b416b807f0df60124bb782b10112009c06b80d90ba21a64470979304da554436a86170f5a03cc1a88d41208632c47418ea109660e9401f95e1073e21da079c01f06ce0da40bb855f2485012603b86d90dae186402486fb077a0b4435f84ad01e6035cc2940f380920ef403b86d70c320b4435f86fb0c2e32dc37f82d7073201fc07986d90662543c59e954681e701dcbb786d70d421a6413693310c2e1eb430c82b1066e1d7c09681231a8202661b58373208632c4750803f0e1a5782024c09900fe46c409f80f300ee1a7c35086d70c2e012400281570b9e419c27d40f380ee1a7c1058aad13461afa04cc0770dae2f2c30b404980ee1b5c30b813f0d321a7ca0186a119aa1bfcaab895300fe46c430c86d90562012428a88d7114607640d894db09f61744aa383691a1615fc41f88490cc60d72024c0770dae185c34f94032ede1a8413695570d621b7c15881870aba147c2bf836906e60cdc27d8117025a))))) (q (q (q (ReplayFast.packedGroup 6 0x39746e98def280a381a07bc6e10dbe018436886dd02ce52e41e48abf257605bc07ac2870502074431c8e3c80c3046c0b7804102ce07c407b844503061b7c36e86e101ea01840c9c79119e103d635b8e2680c305fc08d816f0082059c0f880f7088a1bdc37c80610d6e378a030c6d10dba1b84a5c8177023605bc0b381f101ee111400986df00c237bc6fe827b0cee18e46f5406188d61b74370857f0a621b44a5c811b02de059c0f880f7088a004c37b93cf0e9e4d54399960900c237146db849704f6064c6d9406182ce0104009848100c21adc732406183e207bc0b780f500c21b7c36e827b050207d471e988b03a107d636f9395183638fc72384a5148d03de0c180130dbe1b743708e591c3a03dc235857f02ee14c40bf8df31bae4f3c3a787332c120a0413d8db91c62306c72140f7830638740f780131cb203dc36e86e10da252e42bf8177283614c40bf8df3020e375c6dc85dd268d07c60b781f11bf607d40bb8e8c83eb046c0b781670dc2110c21b844d1cea39fc74884ab1b5e5f240e841f18dba1b84368814f03ea07c474641f583ea3a440a780131cc61b7c36e827b0cee393431c962d283107d600982871cc507ce21b811a83b3110c08d416f8dba1b8436881d902de368c0f8c55516b105bea0c81d902ce58b402086b71b4e07c4320816f1b2507c66d386df0dba19520ecc6dd0dc205dc0b68da303b236220f4ce6f1ce210cc6cd416780821a64009804102ce1afa0ecc3130279068e224811a8083010436f86dd03d2068c36f86dd050e09ec0ec41e980261b7c02086dd1c8205bc33d8e648347364c0b781a283b319ec72741d183a207646c8827b1c5107661408f6283a3004c6cb8e2d04ee390209dc6df0dba1b8409d404180261b7c37c86dd0dc201043398b7f2a96059471e82d90275059600986df0df208c40b24095b0b638da020c641012a010431b8d510235072e219811a81bf0b8409d40958082004c37b86df01be397c0e881cb1836396424c80951b6d074600980df1b2e0a1471641cd8872046a0e5c05d0785037e14380411b421bdc36f82831b220f0c60d805d0932361c6cd809588e6198c04a40418082037a0dfc1111945037e06f80130dbe1b74af641a38cf6369a0cdc0131b2e110c72c40fd82361b8407e986282fb12ac37b86f9023606aca48985d0a62016c09e8de281bf005406f416f802609fc13e8d9682cb3eec12a40df8236621c0d1988700261b7c25580411b4e39946b2841f0c8209ec72740418dbe1b7432d401580ba004c36f86f90dc209546b294810806122c1724013802605bc08d86df0dba196c00a866327bd004e36f86dd126e004c0be80df008205920bec04100261b3c0be98892a66369c00e92c482fb010400986df0dba54ac33b81659d02369c9f393f10ec60592020c17d0026066c02086dd0dc2046cb2181ab0afe06920cdc01302fa4b6c37b81bf033620ca0dfd889002601c408d86df0dba1b841fd857f088d05f608d80130dba1b840df81cb1cf611240be41cb837e046c36f86dd0dc210cc21c8e8b0cf6005412a813b1c6d06fe08d80130dba1b8402081bf1d0210dc2bf8e8e837f1b7c36e86bb0cb506ee03881a10fb905be36f82b104aa05ba0d5c44d088639da0d2ce73088a3a3a0d1c7e103430684b0a8d9c834310ac21c8d9a83374dbc2484197979a2d1a0bec57f1cf905be0b782b100261b7c36e86e116b23ffc71c416f8dba004c9c5416582361bdc36f86e11d16369c2138e7707f64edc26a80511b79025636f86dd1a25010636f86dd3101004eaad80131f5e54d2009c6d300260bd4179974e80270d0c29886df02fa00544cc9713271e095498983172d5a36fc0758165023605bc6c38d911b1e362c6d080410bbe004c0f584c528a202520b7c17d002a4c4c0b286df04aa0d0c36e816f1ffe384a0b7c11b0dbe09549c797130a621b840cb8e371b6237a4224843f02de38e4718874f02fe0fec3998dcd08d658220cbc6d102365c4cb5689990dbe1b743708a7f002603f4b1e8f8b028a05fc7448557087e4e34739417d8dba35ea0b4c6e100bd059e36f86dd0ced04fe02d938c8277017c53f412392824adc92a41218bda0fc47288300823719640dd802319a1045e04887c081e70b04900404b80aa5a3407986452d3e180437a855d06d2290c02583252b7e46a2079d69f0c02290cadf899480bf1bbca6a968d00be4b641d4885f104a198c377904704965b5202fcb5529aa1bbc0798d7b00734b6437780b5000a1a8403b803500be00e434f8701076e419a079d2d920ba1a5c07940fd8ade0f3a07cc39910e23e0a079c0f30752217c41286ef2db65a3407c8b5508ee196207cc6ef1af61c141d4885f0f3a0844bab88d9029503ce3778d7b016a16541fa8b5481db179c2f58d8081b752a413740d98db23c24c518b80819f1bcc07840b38e12177a057d3e727e202ca03ec4b500f902b6257881c81072afc5f9407d8d0211a202ac34f006f1c340aa402380aa1b7c03e8083004600dc2f792af006a02b2011c0cf010617bc011807d006e01dc05784d72d960a6c6ed86132a3e555c24682dc819f01f435d8036815f020c2f7807d006a00dc056d6452b4901f606c8082806f020c2f78077006a1afc15380372ede17b467b86f500fa060c1594037806e01dc35f82d300ee020c2f780350dea) (q (ReplayFast.packedGroup 6 0xd7c173827b06fa3c646d6910684bf191498a82550436097c1af83630d4a327c0de435f86c6177a12fc25f23823d6413a8dbf245d086e52a826519560f8c02a4197a62a5f7412a821b23f2466402a83e707c6065c85395711e55086ebee8255043629748c8843b14aa429c8cb421b86be086c1b28cbf0d4a15ac5ab436595ca15ac563435f86be0d940978a07158a15ac57143658d4a0d8e2b58054812715ecb29869f02ae0ef40ad816f155a024c208838927510d7e37587a1106a18aa079c531081e1594a9580f286bb35a40118d7286af199408d4351953a281c5ce434781360cfe15095c086630f8c08d42dd85ba0e1c0ed432b8ac2046a194d7590235077e0ef807a863b151c03d43138d321c0464d85b9213d0c46288823083cb14749d5413182623e32008c01103c90c1e18383110b06200a188c5bd1ec90c1e7aa842b1ebd00461cb801081d306dc074897c860329b409c8aca85ff1c2c4c942fd97ce0bf48df8429238d0bf6217843b23750be617c8309061627ea17cd5431321054e0a9811a85eb4f0c17a91f7085247fa17ac42f087647d2179c2fd14650bb600d8019003a0bae0b2833705c714040be42d796d239b4a78955f268610a454741218bda19acbf195f12ede0e8c7ea8121282e1f0a169c699139e0ab2162cb2105a631bc1628c7500fa1a6415689cf06d22e62169c07d004631d4162c70918d901f6c498c768027004c03e42c180264eba06dc01301b5021600980848577004c8b742b980261a02157c01326410aae00982ae8553004c84e4175802605d2153c0130e290a8e00991d08543004c3a2429b80261e3a14bc01311e10a5600992ac8527004c348428580261cda141c0132b0d09fe0098e8684f3004c283426380264c12130c0133025094600987748483004c50f423b802656ca11cc013203d08de00983d68463004caf3422f80264a2210ec0131cd5085e00987ec8427004c660421180261382105c0130d65031600980c48413004c31741f9802652720fac0132fd107c600997ca83df004ca1a41e9802621b20e8c01328b906ee0098b3e835b004c11c41ab802656e20d2c0132a81068600993ec8337004c9af4193802608da0bec0130db505be00986fc82d3454c87885832299059e00994b682cb006c00e85fe827f20cc255971a827b0fcc971811b09ca4b6c29e413b8b5a01ea070c01301c24ffa07ec013255d03de327811a81eb004c95540df898e046a03dc0f5043a037c0118d5b00f6037a07ac21d01be008c03d8c7a81bf037c63c87051905037e38687071ac5027e1f3811a812b04e4be140838026017c96c8697075e1c041968699075a1a7c00a8563010617447db92ed02ae4bfc0e14083802616aca5b8fa0802b004c34b83af0e020eb440b8f830d3e1a64350832d0006309c85381fd2e76027ca4a83ed0ba2004c40b832d1f6e4bb40e182410065004e00a80130df2025404193e705c10256c418014810700549f3801502f605cc0c28083023605a437b86f90dba1b840f2809501be04ec7098db11c7206e4514813c81bf004c6e68dd30572000204ac11b002a1b7c36e86e10da22bc456694ff07ce377c6eb856100a24e342ab8ada8107060400a4061a79e5214b0440418876046a01ec42f0235005600a811b007a10dc2ae80610082004c36e86e10da22d6404a855701061afc0ae98748107005408d803d089a157437086dd16b21b440308437012a155c041817c812b119c37086dd16b215440b68dd8807b005401e8d8b08ce05b46c4403d802a1b743708b590a62005409e8d890236053c01e8d9b0dbe1b7437088a702f20f9c6c785e3069d00f600a855d0dbe1b7437086d116b2119c2ab813f1b11005600a8da3012a367408d803d1b36109c6d0804103421adc6d3403d802a00f436f86dd0caa19dc6d3403d8dbe1b8400a803d30fa004c36f86f90dba1b8406f8d90807b1b7c37083fb0026365c020848b00ae1afc20086371aca364c13a8d90802b018400986df0dc2005425b803d012a398473983c901ea4ae204ac09500c100f60308015023610fc01e8095088a03f204ac6dd0dc215142bf403d80c2010400986bf1d121514aba401582361b7c36e86e1002a064c08d86df0dc20fec0b240158236004c37b86df0dc24bc400a8167085a396c01e82811c6500f6009842d1cb6010421f8e7b09b200f407b80610dbe1b8413d809504aa598c722884f214e032470d82b1253a554460d90371c3e079c7338e011b7502560098e5b04f602547224167823605960dd80410d6e07a204ac2f902c900560b380950026396c14080151c6502560098e5b0dc21b7c37b80410d7e025424a8057080200c420c827b1c89025637080131cb6046c36f83cb157e0a0404a416782ce046c21c80130106399414080151c7903f674780838d6e0102030c0410dba1b84368816702de046c03080830aa62d6473e84390d6e296a07bcd6f088610dc737408382ce018408d816f0082020c35b81ab0349020e041816f02ce1b7c37092bb079203d655f80f48107018408d816f02ce12f402080130dbe1be43708e61086e11340cd8e5b1cca0f246d7988d010603f2030c1f102ce010400986f70dbe1b4c37c86dd0dc21b440c1806107f64edc23e848b0b4252e42bf817f02ee4aec1e4938d0a62079434a80830036502c0d680f71c32) (ReplayFast.packedGroup 6 0x573cbcc80a909310296157809b07360dac01186a10b5a246c34b869f1466129c5c280a303ea4c346988b312eee4eac4bd409b81360dac2d680fd12e6011434b869f00461a64057891b2fba1a8410986bf024e28cc25380a5261a545416d8d312cc6064c7ca41278b5a03f406881ff1f2e50fc5d485cb0d12168c124935d024d092616d80ab2b9d084e2d6891b02360abc07e8aed0d32108434f8023152a2ab435c82d505a23e5ca1f85cb0dea1254258818502fe11441ee953102a2012c33094e882a30acc51f40af8d76026c157836b0b5a03f4576869912e6108402286970d6e02ba093d551001102be34c97dd09b2046c15785ad01fa2bb434f80230d421bd4595818502fe060c9788a33287e172c2d28451196e120481b82db048a02bc092d4011a1902be02580d926a1026e34c809b015e0a84a2d40af813602bc022836b0d3e008c34c811b068a59141fd944d288e043408382db2c72129c35b94b501e3046c07880d98492343204dc0af0d320cfc04d40af8d2e0dac0118699309a13c42d58f9704265f5c2d180d91fc9026e1b5802307f6046c022869702a23b8c6b2966304ce5bdc04d82c726ba0d9405781e9024a03441cc95bb250104961b580232cc6359477183fb02361a64bee935d1bee0d9402781e901a20e64abd81252fea267c87f81270a82061409182f5069629a44e3426782360dac9f382c682a30dac01183fb023601140a893e70437033c0a9415186d6008c16d86b90dea02c60c29370808b1a5c1b5869f00461a6404582412d021d0c8d892b109fe13f427884f71812006c1148233053202c438085cb0b1e34c40c695bb05e62ab43e5941301d60534167930d0806099c08d82c70212350487f81270a82054408c818502460bf417a821b04ea0114177922b094248a2093ca0d14262714507812714290b1e06794b484cf022c556826681631a5c1b5824109e21d0c9588233003613f4b408023016216b415782c7059e100424c82678d6e40bc37a40b18d2e0dac12084f70e864ac437f83212af6006c34c91b1181213c427e80232dee100c2d286fb0b5e02c435c86bb25864dc203ec26700f90ca638084d9214e48d42e58500864f171403d41ad835a1e2214ac40f023506b608d8d7b2daa23a40d68245049a0e9c0ab96db07ce1a5cb4683290e021a641ce8449082608fc32588db29d2208c22887af064e0a549bc4329877a05bc34f85cf155a0cbc16c8fc9051e267c5ba41ad9af61a5cb468d7b06521a8490e96d502360e943868661309655f40d68386874b35ec19486a1243a5b5408d8661309655f41d281ad86460ebcba78699035a09b2194cd7b065208fc6bd83ef0d32104a193d6d5047e0c9c46196492e1e0e9c002c0fd00090fbeb6a83270236192cabe426784ce34ec3bc811a84cf099c417904906531a5cb46426790460302002c1b1008e35ecc2683112db601ec27586972d1a0ca418983ef04ce1e241b580050d420edc155844701f1099eb6d96d5047e0c9c133804686536134b6d81b1062201ec02383292d1908fe11f83ea85bb131408d4235872a01fc0ad80032cc6359411a87b3006602ac02e84928073015427583e72b925b3c01c96d4859b0b3412c805905b911261d7836a888f1a7c4748aac88874d44229804684c713d4131443bad1a01fc3c4899f1ad510deac58412886704045b9403980725f32189c03906250c4601c831081db00e40764049807201221e0c039078110be01c8aea883300e452743ab80720eaa209c03919350ff601c861a87ef00e428843f5807222ea1f7c03912f10fb601c8be087d700e460843d980722f121ebc03915790f3e01c8b4e878f00e462c43c380722cba1d4c03916310e9601c8ba6874700e4553438b807222721c3c03917e10df601c8a6e838b0ebc38083ad0d320cb41ca95c700fe059cb3c81c504c606a21b9c039009201dc468436f89e201ea01cd4d50071032e07d80ca86cb4f9c9f8804f27350c3e1b28af5061e2a821b2c3090616326205ec3091749020eab1811a80bf0c543df40398072020c5aa403980be417405e803886c70ed48448a32852b0624c55807a8107020c96c414385b21d4c16f408380be050c04185630b660a5420940838106198c1d4885f104a091439d40838e061c1c02f814308262c7462b984d01060d8c600408388261804c26808286c7050c96c856326da0ea20a1c05f0826210c6ff96d702864b621afc49517221242173cee3105509ee2d0807a84bf046cae086bb0c79092621584391e4609f479e40f18492221479782e71a1a046c0788f5d09b612b469092e5020e008c34b80eb20863a840218067131a09546b282b12b563db4251847125be07ac0bb8eda8493343408d898d087210b412484db0046097c841857284bf0174a0f4249887210cc920827b241906f688f913104f63bc20cbc40b081a0ab2032c0230d62157498a83630d4a01941ae8ae3190a0afc1b48be880cb008c2ae931506c60da42ae86f50c8a1a941a783e712121df41af825500ca5f74144828b23220c14038843727fa53c2032c34f037a0f9c4ca97e50eb209944868364805f095434f853106d215ecb39931502ea191495c97dd29d6107c22c802b005e0a841ea83230d42021451980eb032e019412f80f5214e124cab893d51b9e06a412481052cd60024736934b0f76))) (q (ReplayFast.packedGroup 6 0x1a841d797350d2e5bb41d68a33020a00c43d9849502160cb434c8367123a50549b8406d875e5cd400986972dda0eb440b86bf0d4228cc085832d0d3209b41b3817700734fac08d40138d32004c01c806d0d4202d41d7832d0d2e5bb406181e3075a009c2ce826080db0d64009406b82de02a41c88597004d00e601c86a1072a004c34c8697038a1aec94d963905b100e6350816700261a642d7803b0d3e00e490e953b0f9500e60b080da802701b400980f52c890056b4684130f1203b437383fd2d2a5dd2009c015072a01b40098c272c89004e03683b3002a1a5c0b3801301ca03440cf807f072a487407180d70d321c0435d82010192172c7f9838f0b6e1b64199828f091a12243ae811b08460f6c12281e92aa240dc09280d90095005601c86bb002a033a01cc00d0d3201b490e86bb0766005401c86fb0d2e078c4298701075a1b9c06880d701c6032410085b900f6104cb4685eb0f123ffc4c694a500d62b0c1c987b30842568436c832300b20174070849707fa110ca2c8623075500e634b80a8802b206434b81e326ca01b490e869908265a340408003023601ec00687890c9600541ee83a72daa00e412689472791005634c84130f12192c001807b0bd61814b6a83a7007220b41a680150f4a55e41f640a98766038c4bf8a1681035914036c6a10d3201b4853811b0d2e020403f81670d7633bc0888107021a23bca64828f048a04ac05484132d1a1e243258d6a8153091408d86990dea1c04a7e80f10f5603ec0548593004d03c637a86990e0253f49f080f08257059c677810729920914477828f072a0b94086811100fe046c34c83af08920c841c186f508b202a409582cd01f703ec521412bafd6082a07dca5901b303646b540a9823602a41fd817f206d02a6290851f206d020604080a90d76033e011825513190216a95841f29d60f54042402783524a8409680268153078c036811b214e12f434c84132d1a00343c483a72e1e1154023408180da04347c1406d80f201b440c88e880f31a5c03f839502b501b6b8980170052263412d802311d1004e040847f2ec1003e1b5800f015205d435d8699024e1bd434f8423019e0ac403c86970d420aac7798ba9287e07fc0f3801300460bb406d86b1023601140c2817f0f1a03ec37f806c81f71e34c1a855d209e04ac0eb80fb05d20eec1b881971a1904ae8278d0d087210b42b98de7243644d49d087e480db157403d812b00da3432095c1d7060e03ec2b98f771db63bc47b395f5025505d6093836b0dea1a64011800f00f202a434b82ed008a0292093c36b0152003c34c802300f21a5c1769539023654ac96186b7008a0b1a067c36b0dea06141b586f50d32008c007807901521a5c09380db2a72046ca958175019e0d1426b8ef3268a2632036c06d085a3e120ebc2051e7a10ac79f417583ea4edc20084d505d5049e13f8ac32a5e0cdc2ff82e282471c3416240b18542107a054c36b023601e401186992ce615ecbee86b902ea129c05780930152155c0b9802304aa0192054c0a906d6008c34c857b02ea046c25380af01260954b39807909f256ec058818127ce076c96695252c7a1adc17e40b186d61a642bd81750236008c25380af01260954b3986b92fba01e403240a986d61a642bd81750236008c25380af012659cc35c97dd0d3e01e40bd816d1ef2155c34b82a902360954054814503de152c16b40a984aa046c6e781e1083e0b5a03cc36b00461a6403c857709de05d425387bd0d2e02a4a67816d0aae02be15094d081532884153941502ca15e204dc17902e22e2a03cc00f00f230d40ff8cc5094d01e61b5857d06d6003c34b80792e062ea4a1f80d70e0251fc34c952b00461bd42a486b70d7202bc95a80a90e26026a057c11b28da07d4510800903ca085c24e407986d602c437a85492af6003c011807909ea13cc6f8923b015251b40f28008815313cc37a86992a56008c95a809b063616c4bcb90f92dbe0e6c7e281d7059e572a04dc11b0d6e054ca3c817b26ba4b0c87f852f05fa006c37d92bd2c7901e61b580b10dea1a64a9580790a561adc0bd815280f30dac058977704821bd42a4957b0d3254ac08d802328da28846f880090536094418d839b0d720b6c245849c80db10e4183404583ea1002013d30102f9003e1b58697001e02bc04d80230d32046c1a3952b0152095401380d103fe3e5ca1f85cb2c8a0fec9d485a505fa4f9c961804d0b5e01b2013c36b01521bd42a486990d2e003c05783472a56026c0228023024e1adc1098123004e4ea47c186b900f1048ebbb8d4c80f3095408d93e700f205cc153812305fa0bd452e8b2706960e7c2a085331515084e1b580a90dea1adc04d802304aa152434c8697001e02bc1a3952b008a13fc27e84f12b96009c9d4803300f23e0a093c8eb2af63e0a036c06d2c7902c62be836a81530dac2be869906d6003c04d869f00465f7412a80b101520614a26898c81631bcc1b540af85725bda054c36b0dea008c00783fb0d3259cc052d52b0161009e1b58023001e0fec34c8029002e009c066896d066e08e41a2801182364b0c10d400f86d6008c2d68839014a136415785ad01361a5c1b5839b0d6e3e0c37a81ff287e172c2d2817f001e0042032c0651cd9029604d836b0046095434c97dd0b5a246c1578045073602940ff943f045a) (q (ReplayFast.packedGroup 6 0x8c12a869900425f7401786b90dfe001c0ae952b08b215ecbe9816d02e651d403240078072003437986990072008c010800f005e0ecc34b8027001a1adc08d801f04aa001c17e80792c79001e01c80210d32008c007802f07661a5c01386ff080a003435b811b003e095402493651bc205ec0b980e90ab2033cb1e840f20423f6488491c72396001c8e240498072003435b811b003e008c9d940398042003c224802f8e02007c010800f009200e434b806b0d42285c0d686fb001a1adc34f8039003e1a64379869b04aa046c03e807f05fa101c017407f82364ae41fd81fb287a3c4203ec039003e458a03cd4b526ca06040bd952480d700e4024801f001a1a64a3f804b2a565c0c37981ff04aa046c35b806b0bbe2c9cb1e821908ae4d940bd946d2a4901ae17e946d1e21012e010836a80931a5c01c82070d32009a01cc02100460daa01ac3e5012211ea010c699003e02d46ea800c803f1a5c006801f001e0e54010800300f2059c34c86b70d7208d497482030316123c0558487018654ac5734021803e003c350807902ce0e540068077004216dc34f8039006a392438086b70d72172c2c98a332b8e10cc08a8335013a05ac0a68008806b007c0078167004216dc34f86a100f20e5400680770d320ecc2248a33155a10cc04283fb006a1adc0064039803e003c010869f0d3201e41ca800d00ee2a548d0803908920e0c0df84a908b21bcc9d44039803e003c1ca8167004216dc34f8079152a468414786a1001a01dc34c8e490e021adc2e587c503aa10cc17082451aca0e8421d8425006b0b1c08d4021801a1ae4006801f001e0e54c158157002a046c34c952b02ce01dc208802101a25c0c1df9415006a0e0c7dd40358a32066c2ff8ffc80430034007839502ae1adc34f807702ce104408d86992a561a8403c80a9146608045d482c70a4a002200fc369002b003403b8d1680271bcc8c0400d801a003c1b496d5001a1a5cb4680130f121a64209811b0c96092c00a4013803e1a5c009807b001a003c05a80350e020e7401c802107e900e6006800f0d2e02d401a8701076e1a84b61801f216203e40244021918a374481a882707ed007e34b800d001e007c01180b5006a1a7c18a870111d20ed200fc697001a003c34c836908261e24b46864d047e32a4b6a4015847e3294b6a4013801a003c34c80130b56238434b80150042007c35d831502de0e6c1b48fa109e23ffc12e94b3023654ac32a830c8043003c01180b529b60dca00fc00d001e004c470801501a21a848588021003e3922010c00d001e004c47086970d32098c00a80d10d4242c42d584f10d3e0084c2686bf167a12f4088810d0846114423183cb02361e341b483c1086e1062010c6bf001a003c0098fa111c200542788699021a0a4a00fc00d001e004c34b869f0dfe232c23183550475005634f86a106c5004e006800f0d3e1a5c0098015004602d401a94db00921c0426c85ad06c20ed200ac013001a003c34b8021007200541b4801f206a5a343c48ca907e900e60068697077a13dc35d82af0462090404c402180260034007869900422d944b684f70d763e0c08682550525008600a801f010e003434b87430026095401c86bb131a008440c838a802b004c006800f0d3e1a8434c804b0e02172c85380151f05012e006800f0d421a641db83b5214e0056086811b30360fec00a94b48073003400786a10d32098467b86e3001a003c01484ff09fa004c35086990dfe172c1948f83018e0434041801586d215fa009c0150b8a1afc006800f00261a5c05a83050d3200e4209968d0f1210bc7ff804b07520af41be404b8e1a08fc03e83a6807300341b4800e802b0034007870106b61afc006800f0d421a7c00a8701076e36fc0098a950d2e0da4006800f016a0954159842e802b00340078013016a1afc34f8699002e00ac043808d12da10944ba840326e2061412f40138d7e003400786970d421a6400980890052005c0158087011a09b400a85a5092a169c01a86ff2c46100c0bb825e802b1bec2d685af02b6008c0244013862a1a7c1da908915590036009800d00f21afc34f8aad07664224006807900261a7c35f8aad243a1a5c03f81670d32029401c80150a3e54ac9b840158026003403c869f0d7e2ab490e80a5007215740b083b3062a5ae434b807f072a1a640618a9501520c8c2dc8191071e0a3c164801500d605fc08d952b2a2e54c450e80cf01b2012c52540d9924229244db8661043d033e51789b105a62722052c00d00f2004c34f86bf155a48740b0892281032ddc08d40398d3200e2036c0d711325c0a035c6f501921614052400d8d42004c34f86bf2d5a4d146df80130d2e078c03686a10d3201ac36c81f10d7e02049899345271e1a7c0068255066a0c8c9b883dd019e000c03d81a903fa309c50b81e10dfe161408d88872a620544139963d009616ec29f86a481031a642c2952a80d701b434c806b0b0a08da035c6a100261a5c04094c10d7e0c5c0859345271e5ab4006806d0d32078c9b8819b0f6617fc0be806b0df64c34067c36b01932cac1fd40c381523fcc7c140a98e020ecc7c140818062006c03680130d3200341b585850dea15f420080a480db004c34b81e30d321a8405a83af065a5bb41d682970df61afc036802d01024bec06182610b3a070a040c013102e) (ReplayFast.packedGroup 6 0x17437d805705be5324035803b032e066498a95352772589c38086a305f608220cdce0313e506660cb83f900bd065e37a80048107001400e805b00b2014c0a994c909b61af498a8082832b092c4fa40f980d603e2040c0810c2a054a0b1c07f092903de97b97c501ed03e62a1808481ef0a5407b80f882bb5cd4b13415783e645fa09fd32d1e0200f477e40dda5b6124409f84da81273b0c84a8093213102de7619099039a422a01dc003007635ea04dc02d06664bcc11994072ff900ee55a809b0076017e00186748077026c2bb80dd1d66533cbf58ab52efa017c03584ef08f24c5426d815d0aae058c0b981712ffa055c355957f0632065408a963d007602dc17f89a48317068c786415d8aee0374a67815d156905d680881cb1d55057e0af8ea70346403a0afc03d03e63aa20a8c1512272068c7744151807a054205bc0b71fbd0376277809b0aee000c37a816d0e9219d205bc93103460ad204dc5772b2613bc2bb809b2ac203741f8816d2f1d026e2779777004620442bb86fb00d62ad426d809b02ea0fe41f886150a4a2e2c0af816302e65ff40c580b70322065648b8913034606da0c8ca111ab1062e46082a3006505d62bb84ef28ea05b42aa8557195a534430e815726790596001893c82c30da4002415b86565daa0a8c1f31dd9051601982a50d2612d473c4135810e4402097d1d71219029e053845d0e6104b6096917f23120734780412d825a072c0708f06825b3bf406391828237046c042812d2fdd04ae38097350092038cb134127922607344be412580d604d4042411b80d609ea07dc36f00d614a203dc065064e01ea07cc44f023503ce205811a81e3103408d40ef8812046a076c3df023503a6213811a81c310c408d40db897e046a06cc42d0235033e21f811a80e701cc08d407580ea046a063c44b0235030e21a811a8173195c08d40b5887a046a055c42b023502a6222811a814f0f8408d40a58996046a04ec42902350266220811a8127113408d40918aca046a046c56b0235022e2c08500811316040d7407b8b4601ea042c5a700f501fe22f807a80fb166c03d407988b601ea03bc5cb00f501c60ce807a80df16bc03d406b8b5601ea032c4f700f5017e30a9584809703bc9a3400d849e0032024c003303d011e00195a88077022c179403986ba104a01ac6eb263d00be0019044804f0f340f240218cd6212a00fc6f318bd0056001937c8023018c26f400facc60942006c7df2955001e2d885c8800b35ec001c015001e000c1cb8007071a0014011815b0f6a1a8401d80f5001a046c1c480110d3e02a435c8b310866017a008c003002a003c01d80050046046c0038397071a03d41c4869702b60fec35086990042007c1128b3118765cd425b8011003200740b2850102fa0e0c16f8365043500860078003072e001c07a80050046056c01d83fb0d421a6405380a1187654ac008401f80060054007803b000a008c08d8007071a03d41c486970d32066400f801d028a0594a6881db032a024c2809703070a05f200fc003002a003c1cb80050046001c0ad803b01ea0fec350869902361f5c18a8c3b258654ac10d401586d20016002800d0c8a1a64209801f024e005405a87892daa0e9c386824d1aae052a00fc0030362003432280f50076007c03b831108921a5c3c4807b0e025a342dc96db0e4a011a002c003000a22840108003000a00ec0e380f5078e06c418884490d2e01ecb4684eb062500160108003000a0034093802107d60f0c34c84130c8a0e8c05a87890bce5762010c02100060e64118807b309a03f4006811b0c8a1a640aa802718921a5c275802f006a313c65e8c88806b13ac5648d110fee182464b402f8d4a3444b4f402780060084c268155073208c400680230f6a4f8407e811b190a00bc2b583e3098a0e24181402186d2001a00fc8a10005001e00188a1001d000e34c801f0042003c00380030236009c01a804b00465f7401c8255191e2c9c64289f5173e2a7c262809104ca465cb2b8fd68073009c08d8007003e0084007800d0d321ac401197dd0d3e021405c918d00721c341ae40398c8a099415f86f315c6594c0798ad2806b009c08d8021001e001c001801f0d3200bc01a83cf00462d1a01ac0350046104c1eb82bf07b100d66838ab7057e2efa017c3c700463142013c11b0042003c0038003003e1a64013802f007200d4629812f172900e655c812f14e900d634c801f0042003c0038003004e00bc125800d0c8a1764184877d051200d41328416806b1c345de402f963a2d2457e8ca714c5009e08d8021003e00343228699004e1a9401789ab14be00d4594402f82361a640068645003e008405c802787ca092c48f860d105a1e9419c86c9004e1c3453e85051399009e5d0835114e200d44e040078072003437980070072008c34c86b1004e31941ae40278d32001c01394f50d49009e34c800d0c8a007c003802700e200bc4a2870d15c900be0108699001a19140038ba130960ada013c0390042001c08d801f0046095434c97dd001e00bc1d980272a560ab4024892505ae28840b540498d720032013c02700720084006801f0d32003c01783b107661a7c3de809b00924ff40379475019a15c2024c02709de00bc37f8552804f00e4010800d0236007c01182550d325f7435c8064800f003401c811b003e)))) (q (q (ReplayFast.packedGroup 6 0x2ae06a80d10076001c07d852902de005cb1395cb06f21c02036d5fb29e207cc79b401580da005204bcf0102ae461a036c0ab019d00567ab9267039a495a009c069015e00540bd817f032e05b40b08013017602fc04b80270076001c00780b102ce01b2058c5df01262c54ba38c8a80db1a9405f80bb0c8a0f142a487a10d4618d43909773124a0c1435a8d6d17de612c6bb401380d202bc02d80150d4a05ec0bf81970c8a05b40b080b100065f7433a860f0c2a004c03d819d0076001c28e83f102de05f4191806d06760d243d0879b0e421e9cbb98925060a1ad45f78d73303a322a03dc00300de05bc89581c9063201ec4929772802701a40bd817f032e000c33a80af00b60f7400a86a502c204dc1a7819d1f3a2eac1a487fb01ea1e940e88323002504de0cb860f03761854001805b0076001c0a3851d027a0fc40b7817d00da0e6c19b8017034a0344a9a823c80db36341bb806c81634ff4057c0150d4a01a40bd817f032e05b40b08153000601d41a780b1040a54ac33a83232fa625342988327040e04dc2dc80af09d606c4122836d067a1e6c3d193170ff216245d5939f041502c60bd80738c6a054a01bc09f02c9005600a8073006d025e034817f032e058405d821280e701cc048803b024501ce034817b02fe065c0b08f6f00e6498c10b851d001e473c1408277247a08bc904400f8c2a003a039c06902f605fc0cb83dd02a601cc03ac635037d01ce01b801580d205ec0bf819702da0584281808d1ede085c931833102f63dbc10b8153002a57ec31c97dc802b000c0bd8f6f042e498c0a9807300ea43a417b83192772144c1589017012e1cd49aa86350cea5f74102952b0162005410497d32a1a1f9c89f4217816e473c1408277247a48249bf9665017624d20cecdcf033a4eaa092c08d006d046e092811a8427016c9db814d07f603d4022420b9dae076487442098a62108ca7d93b92bf61f240ec85351dad081e6e7852d195a1082009c33b0d4900160098004827f04fc00240c981920012090c1210009008e0118004840b11640024203840a0012100c2cb000907f614880048043008400241fb8eb200120f8cb2b0009007e00f800483d323f400241e7ab2600120f2cf870009078665e800483af39a400241d3860600120acd77700090476afc800481874ad400240bfa62a001205dc66b000902a6336800481331bcc0024093863209548d94069800a01a484c86f3136a024c054908b03e63b0c6f093e728da05cc828800101a203548138537013200ec00380fb0a52170c27a96272ffa425c81e85d70fd102660028069213226d4054908b03e63b0c049836928de41dc005906d013202de30a987c80170014a3680d300a2002c138866b126902a604993fd00d218d484c4093800a01a484c89b5210a076404e8ec321160474836809320ee02a4011827520be013c6b280b6815300140349099136a421404e908b03b23b0c05492c306d2034c06a80b705420f541e983d10c6a1abc33a80bf0582056205bc00500d242644da908503b23b0c96180d5013a422c08e906d012641dc9f3841d083e19ac13a905f04aa206c1de816e81530014049907700d242644da908503b23b0c04e908b023a41b4027809984ea417a049c005210a01a484c89b503b23b0c08580ba80d302a40028645013201a483b946f012615ec1e4951c8133191484580b70186074a034c099210a0a1c13e8ec300d241b20ead673000902a684280998152026476181d3830a42520e3c1d3184507160038166838715f400241bf800e00ec56e8cde836f000cb5341af807a53c20d6c09f130906a65838d7c833f35d44be80d912250676307852c8333027c40a415d8d4e045a097c0b92a0a21745be40b981720d5c5c141298d4a2fbc4868d6c822f5c7426d40bda3a63c5405491be815702a40558f60816b02f406380b501c23d4a05ec0bd1eba03a47b340cfa4f203647b940bd819e072c92e408582760212035c30b0179017607a84da800f001400386f4802f129c0ae93d72c4d001e0018005002e0da42d985b100761bec26d800709e6146428d805d00d651e41b2959c80d7054c20e80e521465fd40c3405d8df6005c97585b3000e1b5427a84f30a324d6c30e40178c8a005c00283690006017403586a50e16020e0028d6d15d22fbcac99033197d01ae386805d800a16c400184db0b660da401d82c500b201743848c5680bb0014048800306320b7491e92cf0e12564c5d297dd2652326202cca9d0d4a322c4f98c4f022e2e7200bc00506d219142d8803b0c02095400184db002e0b149368053153a1a94627812f1739014e04891cf009b0b740528c56802f000c38686a50e16340c574812f17dd001e00380170b621bec0268059100a014a02cc19304b1014e002803b002e16c42928369009a01646a1947901a2014c0c34059800a005c1b485b10df600ec292804d2b3a0b840c3953500a75fac0b5404d800a0da437d8007002e4bac29285b107e201346c682a30dea0cdc30a812925a620140c3404d800a005c1c086f4802f149c37d87130a56571400b84150032000c62282e529120b8200cc0050046136a00bc0050dea00ec295817b2aea054a003c0051f561bec00d80170032001c00e803b00ba14ac026805900a6020ca6482df083a108417880d5262a0c7a02ec0051f56) (q (ReplayFast.packedGroup 6 0x26c055907520d60eec1a58b9c815707b402581392a7e3fdc9c187d2813743647d190252e9211ac9df4025804a40a47d490e50156433a012c063004a47a48378feb01364802012c1ed05de0d2c05b9011211a3a5406d8024816f0d2c17781ed01d2127c05f84bb004a02dc810827520f10016077800522da414c8569161093e0ba40fb8119069612e2077c041007a45dc8b4915d016e09d48a5401180ba0404086810301d608a403480f3230e42ac8af8fd122fe03b471a811905de00fc23280ef002103ce02e8101021604340678fe9202e3fec7d3834b077605540468b9c819f017408680690036040c0dc80cf01da49d46ee80f300ce032a076c32b01220d3a067c03f037207b402e810b021a08a4067846b2e9203e4a9f811900224d5407687710fa648b207cd0e921c6027486e40cf83da01849df90e9219a02341dd8154811301740cb81730062034cb08817b01a20ee40328101021a040c016808b259a5d2405d846b288a03e406780890a623504082806922e6434c0309002820b0414084811322e200f48ba411380c24efc2f090d4821341fc01e907c820b400401e900481f304ec0b140bfa4c6421c92c922f22f6402c055c0670137127c0dc80ca8117022c927925301d24922045c08b249a0274923408b808200f4922406580ba01940bd80fa80cb01ec00385290a5e019408e407d94020b740528a1880cb001c29780650c2a079c069816104e202aa03dc17b00b9019602e817b0062019400d93dd023a01740808031021a001c0329415092a0354abb93d280cb0174003886280bb022c03d807d003600a40168f8100ba001c01d80bf032e19140188d8d01aa019420f810301a2034c0be816706de0514b1396ed02d619d400482710c020fcc09e84bd0146026c56c8729061e0a545b881d91ec9026e01d8ad9013616ec35280831915028e09a815f0146080a04dcad90b765d1a045c07b00fa0a9400d8029005a3e0405f819701aa00c4032841f0206008c34986b702a6121408a407d832e0194001867500ba01ec032803b01aa0344017894f2d5d0176001819700ca19d4016802900363e3407c861d00f601940cb80f901aa00c420f815300ba00b400d814d0466041ca8d80290206034426d809b022e01f403f82c101165ff4ad0819f0dfe0ebc142814f020a1c2438589f2820b27544d28a5306a626ea03ec0f901aa00c4032841f02a601ec02e84db0136045ca8d801b27a600bc03e82c081371bec04d813a81f300b400d807b2e9203d40a681970c2a0354032810301a2034cb578161030e09c40b5854d0cbe00ba05fc19700f603540188065083e044c0828153017e24d4011861506320e5460640bf8006001c03d8167063101ee0cb816100f5028e06c820080f700c406a80d101a60ee4032841f020600b4014801b04e202fc0118f8d0e0201242dc80a30226041c26d8109030e04cc07c814d2eaa01ec122819325de139c228807f0b0e20343cf83c5068259fa03dc13302ae049403d41578c3a0f74092815186921a947ce834e8213006c014802d1f1a05ac0c682831306187423e821c814702fc06980d1077201940248701003600a40168f8d04e200c406a841f0206054c30a8109001202ac0b5818d2e92069405186930cba120c0b74109817e03540188065083e054c30a80d301a20ee4024802304e2040c016801b0266004c09f810902860fcc051814c8287054c06882bb000e21340a38a0102a20414036410980ca04cc00980d50062107c0a9802301a609c406882dd014a01b418c8513001a0a7c0a188a3021256b40a88a188147008cbab80a30632045207cd897184e051c1cd40bf80be01960b081970062584407c81970176040c0688065126a009c01d80070f160022032c0f9032e040c068802d0036054c089810700ca0b941de8399072a5fd4004814d002e0dba032c153020e03e436c8197017e040c06a80d109b605b407a80650f0e4f22032c0bb04aa1914018802d00360534004816b031a01945db86a327a6067c0cd963d0e12055c0b4416d81760954014802d003634d42a4860b048503e60cb80bb005200b400d80bf02060354068803103f2043c6c686a3094e03e401d8557064e24d40b6808927a6054c08b810709b616d40acc19f0321046e38689fa81f3065c0878029005a006c06981ab01a200c40fc8d8d032602ec05f810302d6005c004811b063203e426d813b02de0e6c0ac893502e2249456c4171826a39b40afc09d03b23cfa09acf3d245207cc91740f9820600b40a98115126a12140a380f88237040c0cb802d01a205ac0048031003600a40fc8d8d002e034c3518193034a02ec32280bf0aea042437d814d0236149c22883dd0269055e2369590827f191409f81a3039600120a8c15102ea06d489d81cb1ddd05460af81b502a104d60b294e928bd042606a80d101a604d4a204103822204240cb81030176043c0a98935026f001c0f281790a51043e018961082070584081406d80da06bc73641038222042406a8031083e054c1ee8197000619d430a8103021e034406980292fba05c4598817901565d2409b80cf2812260c27381572fba04960928e6c82af1a941a781570ca6291452086511339055e4e68139166904de00181110206035406880d30276125403f802f288a34c4b5740cf806200b400b808b2d5d) (ReplayFast.packedGroup 6 0x64003813302f605e4009805100fa086402640078006003c0b080990012001c05d803b01f614bc294801700660fe436c80d7001a331a030c003309a002202fcba500b71c245ce4053809a313c06f8c8a80a304fc04b402782c2039c07283b92e69003e0b0805f03ea003c02883ff00a651b2007c16100be07d402d8001000600ec0e18009144207c42a4800705ce09a431a85f7030e227c14d8147004e1ab4029800f063e01b202fc161000600ec0e181f1000e149c297807506de05ec00a8e11002d016e02f81f080670584005803b002e0834095400f9136016c007876305b637440d28032808f05845d2403f84565c52000c17900c20264000800700c900060008061030202ec05483fb008d0006034808300ce018c03081810152083c43090a318aa05840bc800100aa02ec0548099007e0234039987d126a09ac736403f8d4a0d240cd97a30272370c3d1813b0ed200fc0e082b900fe023c258987d126a2eea041c06700c202ec054864502c205e400081670276015404180890e121a9409c81ad02c90226384819a81075a9c041811b1489020e09c81ad17ea35b4046902c800301840548063030202ec322800100aa022c041830101122bba041c0bb016602ec05480830e125d1a045d63d2ada020a000c0610176095462a80a910c2018c0c080990c8a07fc113800104d6022c4b580bb0152095404c830b1cda020c04685de8117015459a8e6d0a160234094408384aa0c640418092811306b4536406980d2018407e806704ae058431a806300c2060405480990632152403640838316075a03dc6a503f62fa2034c06101320604031807280cf018404c813680cb0794294406380c202a426d806101524aa40b0806101524fcc11180f5094d01860c1819680bb01a402e80e1018e3afa02ecec50396423a02cc1e91e820082023c635015a005201ec111020e076a004c3190386001c023805d03e2191403080090a5e05ecba380a28013017402381f1276a00f40a0816100121c2c02c403d80ba177c0f893b500ba011cba380610386001c18c91b5235e00f40f9809310163c32030c1f1038601d202ec709008d014e0e180cd00023f12004c1c329660dbc36c81470186001c01d816103e2002400b878b03c60e5c8d197231929011e0db804b038605840f88645008e322c5f78083197e0c9410f841b0d4635da023c05302c200ec09981f100961c345d28325008e01741624047848e0d043d088290c8a324c10f80c1008d01760b08ba50386079c04881bf19325f7413282952401014e025803b036e048c123816103e2070c003852f276a14a427983dd01f6191401d83190b7601740358309121a4b3c1f9933f00a501768db81d7031a509caf7400982c203441118ba928da002200ac153013202d400a404f8e1a340a017c4af005d012e574870d1549010e09381a88083000c26d813b00fe057201fc49103ea0d7a008c5b5002100b63b0821480534d7446e933d240a013c0008032800b0014a36808a80234aec00840258e16321a008c4ab29d6045a005c4a701ca00ba002c00b000a068c01e8f4a80173d3492681f324a500167a781cb249d00060018161032e019402e810b021a040c0188001008200148c3917f22d602748bc92cd0c2a002c8a7827522bd0016020805d021a0194002807b000201a4008803f0036034c068810302e60db411480cf037200949298ddd21d21ce490f82330642473c89f93bb286d0096008805d021a0194002807b000201a40dc8041007e065c0b9810b01da009407c81eb02324f3c025874f011a50aa012c1b90062006c0148d8d005a4b34ba4861500163e3405d846b295e090c030829d21820be48664011832e043c02e810d000204040818fd1000a0db4032807b00d200b4018801b0052363480b80ed02e63e9c9e7874f0eb64e247de8197201e027480492cd0c2a002c7c6824301e60c84801400180ba0404032807b02e6010400880430002009401e85e101da3e8c352834f03d62d449e74041806258440cb4011808600b4081805d000a00c400d80291b1a019400880250bc203b401e8041032e040403192cd2e9218547c680bb08d6002c12194af00ce409485e81b92fc9019e0f587e900c20414190903880c7436484081eb0095010e008802500ba043408080eb0452019c045817b011203a48729011211a018c02184730232582405396068113437c8059259210e073c37f926880cf01740028031032e019406a80d3259a185405d800b0cbe1aba012c19700ca01740858103006200948c0916d01d245ec96686150016454413a9160804b00c4020803d22ee45a496686152296002c13a915c8023040c02e819700ca042c0088025008200f48bb800b01dd00960cb806500ba0404085810301d600c48c0916d215a3f4c03380e9093e0ba40fb917b06ea4b34ba486150e6211acaf99150802301740858101005a040c086800500360e740448065029a065c008809b01d203ac05f800b0049026e8729011211a48dc03181b90776032c4fd84c313e50046020803d0bc207b41ce802d003603b4352834f0112053404d80110156002c8404089806200a400d81c680230d3c0f680b6800b065c032805d0202042c086810301d603440698031077205ecb08854902e60224008800503da0094020803d0bc203b4352834f016f))) (q (ReplayFast.packedGroup 6 0x1c00880152eae0e640b08023001602645e98bc306622fbc26d808d05ba498c30a821725a63dba013c003036e05840058645002e1c2c5854017800e015409c86eb04ca5f6c3d087a3106a1fe4313862b0d8e194c04e850e802b00740b24011802206dc001802702c2005400b89c10ca227ea00bc0270006002c32281b72b62009c0b08003002d005600381b7004e091c02a813906821e843c081610006002c322801506124a4400b4015800e06dc0088027048e015409c83410f361e9c0b08003002e194401a8c8b073a00540468701205a0c9a013c02700062a943848a9c804f000c38689ec8043062418e401182c2001c00e8621036e000c005864501325f740088247002e1bac1328a070ca232fc3d08c8b02aa324c3c08835051602348cc861523f203643154017800e06dc123800b0132191418c801d0c4201ac00b8bd317ea2fbc04681d70c2a00a499e95c1014500460018011002e2a12008c0030096001c132800306321c2c0aa8a9d111e1884bee800b013206c404680a523d248245fd84db0022384407a9201094e0ee407893f323e2032c8b0401f82c22e7a00ec009036e007c09c864d003a000c0b081b7049606440fd8003002e1c34023401f836e03040db824b2df500760db85e70c9a092c01f8ef90496142475e88310e7d006e001800a8033000c007c675001500361f4968b03c2023c03780712f05002e0cb855d0016003400781b70e16001c1ab81550e1232141258199013e26545ed834913e603d4627401782c21c2c02d400f82c2003c5858ba4801f06dc0038055001a00dc00581970aba0034b1487fb0f4a4b240b2400d8032075400b800f001a1c3400ac00700aa0b145968047012a27ea007c0070032005c00581d5032e15740b08015058a05540238c5700a616ec376800f01fe4c2c64e829503fa326200ac70d0031003e26d8017032e06140ea816107ba0cc400a893b2a561aac20e8279006200740074019800e005c00581d5032e15740b0834f0d4a35245f786ed064a40b409c8a45001a340c198815b2c5217943fd87a52e2a091430c40178016065c0c281d50aba05840048357002e136c38486a5003254acbee801507ba58a43fd87a500363dcc93c920d18ce09dcb8a401b8e16014a00cc00703aa058402c40178012002c0cb855d02c2003438587090d4a27cc5ce813920590036003800b032e060c0c2817f03aa0584a5780fd00b2009c00b952b01c63844a1f801503b61abca72925e8017002400d800d0276065c0c1818502fe07540b0800b07ba0064a278f41004203740b780151c222fec017944500924b2c1bd810702b1006601b800b8036065c2ae800b003200cc18c8255003e00ac097802d2a0a46b42698b368067002c00d800d0276065c0c1818502fe07540b0816701ba009c00a84e3022e3844020810700f200ec253402b86ae007e12a8197030645f408f91c28033002c00d800d0276065c0c1818502fe07542ae8161289e3d0401080dd02de005405a8e110ec62fec0178049288a4b2c1bd8107008600ac00c83571265002e00d800d0276065c0c1818502fe07540b0800b02ce0c6400f80331e820084bee8e83032100ce003800d0276002c0b38319032e06140b0987d00665f744c64033800e61f449a800d0276002c0b38319032e06144c68161164900ae00d800d0276065c0c1818502fe07540b08f41004220ccbee8e830089007e003800d0276002c0b383190036065c0c1818502fe07540b0808f010e539444d80572c62034c06a816f292204b401e8033003e00acbee8049008a0dec65881b3027202e40de403d800e07bc2fd837f010900ae006813b02de006c0b3819702fe05dc0ea855d02c200cc00f804906f6021409884e70c32143412287f70ff607743d287090d4a5d1c269971505862642005c01b001a04ec0cb818503aa0584013802b007a007c0b797dd00160e6c03b944517f60bdc026849503422632026c00702c2002c0ea802704f207d40cb8183030a05fca72803b8ef600ea022ca3514a60a54686403d800e00ac0b081d5004e09e400d800d0276065c0c1818502fe4edc49a987d008a4ac402b816f07360b6ca9a81a70077010c0c8402b800e05840fa801b001a04ec0cb86a300fe05bcbee839b005661f41af8763205d00ae97794aa803700ac00483dd003500ce03f925e803700ac0cb818302fe077c00680fd003500ae0b08197030605fc0ef81d5004e09e4006813b030a005470884e3094e041c01e818f092d006e003816103aa009c13c8319032e1574015801b09aa091416084e70a1a1fec3d2814b0e1206dc41083388057065c0c2802b18962632015c1612fba190c34380c4801b001c0cb8183030a05fc0ea816109b6003400a80c92e9200ac03781df2256009c0fa83192872007c137898c8057065c0c284db02fe00240c8805d027206da00cc2c501ee27da006c197030605fc0ea81612a561aac13c9491083a08440ef803100560074191800d001f3f340908252801b065c2ae8259001200340b2809f235206da006c4db032e06140cd807d017a06dc386819480130154003c1f10006026400481c50076000c0b08027001e09e400681f1013202ec0038549026605ec0bc8149001217e400c8051002602040a1858b00d900360f8806102c200ec013800f04f2000c04c80090bf2) (q (ReplayFast.packedGroup 4 0x27ec07a854f181d004e002800100063262000c00702ca055404f81b702ca0034358800b0c8a092c306882d0f4a003c0008013000e092c0aa92c9068204cc09c94f9004d004e00386b1001e00040b2800b0c8a06dc125860d105a1e943ca8815001a11ac0aa831904aa0d0409c8013150e03d44c94013800e1ac4005815506160b0c0eb9149011a0882006c00702ca0554001800b0132003462b8c8b07d25d6c0468b78801b001c001800b0c8a05540b28005036e027c1fd805309b6074c046832b190e313c162824b03322654058819b06921a8c1de800d1911004604681d2800b00540038011002e0e6400281550c42008c00597570132004c0b0828d174a099402984db0056322a009c161000a004400b805b000e008c00580992eae0e640aa862106860994146805309b6004c904850b23ee18549698f2903e64ff48ff4017803a0054011800b0c8a06dc00b8190803b001400e801f000a008c0b0805e804f05844e04005804e005400280230321001600381b7002200540b097570c420e6401482652aae01bc01184db0dd60c94975800b01321914016870d069e13ac198802f28be13241a486a90d4e0cfc0a8839f1c462cc4099818903b602849f3800528a6061a017c5eb279500b600880152eae1c2c011804e8057023490440298e16) (ReplayFast.packedGroup 3 0x4011800b017618040028003004a00e2001c0010046002c05d80050e122c3a000c0030032001c0b081650d4606dc125800b0c8a0004386945f309601ea003c009000e01540068001036e003c003813907f6000c26d80af002233f40528d0880231c34665400f800e01541fd8a130662000c00584db00fa004451f400d8006001c0048055000206dc006816117ea003c0468d6c801f001c52680552fb61e8c3fc8769027240b428784e91a9e35b40109684801b1c2c00040098006002c32281b70002003c0b08009013e265438589d530961a8c52b4001836e059400680010026006c003824b02aa1914054809f132a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40258 : (runProg 6 (evenMask 217) (s40258,get4 s40258 0) p40258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h90 h92 h96 h100 h112 h118 h119 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u28 := (R u92 Z1394 92)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40258 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,Z7002,(R u1 Z4 1)⟩,⟨(R u71 Z740 71),(R (R Z4995 u100 100) u112 112),Z7614,(R u71 Z740 71)⟩,⟨(R Z1762 u100 100),(R Z5510 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2560,Z6238,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4095 u112 112),Z7145,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z982 20),Z5217,Z7834,(R u20 Z982 20)⟩,⟨Z1954,(R Z5629 u96 96),Z1954,Z1954⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6646,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4439 u96 96),Z7303,(R u71 Z361 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5318 u90 90),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2131,(R Z5734 u112 112),Z2131,Z2131⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6788,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u92 (R u76 Z589 76) 92),Z4688,Z7470,(R u92 (R u76 Z589 76) 92)⟩,⟨Z1481,(R Z5408 u90 90),Z1481,Z1481⟩,⟨Z2295,Z5858,Z2295,Z2295⟩,⟨Z3512,Z6888,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,Z7039,(R u65 Z25 65)⟩,⟨(R Z784 u12 12),(R Z5014 u112 112),Z7683,(R Z784 u12 12)⟩,⟨(R Z1815 u100 100),Z5549,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2613,Z6326,Z2613,Z2613⟩⟩,⟨⟨Z287,(R Z4256 u90 90),Z7175,Z287⟩,⟨Z1058,(R Z5242 u96 96),Z1058,Z1058⟩,⟨(R u7 Z1986 7),(R Z5650 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z6720,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4478 u100 100),Z7332,(R u65 Z418 65)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5343 u90 90) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2175,Z5765,Z2175,Z2175⟩,⟨Z3335,Z6809,Z3335,Z3335⟩⟩,⟨⟨Z638,Z4932,Z7503,Z638⟩,⟨Z1564,(R Z5438 u96 96),Z1564,Z1564⟩,⟨(R Z2342 u125 125),Z6010,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3568,Z6909,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,Z7066,(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R Z5037 u112 112),Z7725,(R u65 Z856 65)⟩,⟨Z1832,(R (R Z5593 u96 96) u100 100),Z1832,Z1832⟩,⟨(R u119 Z2658 119),Z6406,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4320 u96 96),Z7222,(R u7 Z310 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5269,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2035,(R Z5674 u100 100),Z2035,Z2035⟩,⟨(R u57 Z2939 57),Z6742,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4556,Z7390,(R u76 Z470 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5361 u90 90) u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2217,Z5794,Z2217,Z2217⟩,⟨Z3385,Z6833,Z3385,Z3385⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4953 u96 96),Z7542,(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z5459,Z1659,Z1659⟩,⟨(R Z2426 u63 63),Z6086,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3610,Z6930,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,Z7091,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z922 20),(R (R Z5196 u90 90) u100 100),Z7806,(R u20 Z922 20)⟩,⟨Z1919,(R Z5611 u96 96),Z1919,Z1919⟩,⟨(R u20 Z2682 20),Z6518,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4372 u96 96),Z7270,(R u71 Z329 71)⟩,⟨(R Z1128 u118 118),Z5288,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2080 u112 112),(R Z5702 u100 100),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6766,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4636,Z7419,(R u76 Z525 76)⟩,⟨Z1379,(R (R Z5383 u90 90) u112 112),Z1379,Z1379⟩,⟨Z2244,(R Z5820 u112 112),Z2244,Z2244⟩,⟨Z3447,Z6864,Z3447,Z3447⟩⟩,⟨⟨Z702,Z4970,Z7579,Z702⟩,⟨Z1714,Z5479,Z1714,Z1714⟩,⟨Z2472,Z6158,Z2472,Z2472⟩,⟨Z3674,Z6957,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7011,(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R Z4999 u100 100),Z7623,(R u71 Z748 71)⟩,⟨Z1766,(R (R Z5514 u96 96) u112 112),Z1766,Z1766⟩,⟨(R Z2584 u58 58),Z6258,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4104,Z7150,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5223 u100 100),Z7844,(R (R u20 Z992 20) u28 28)⟩,⟨Z1961,(R (R Z5634 u96 96) u112 112),Z1961,Z1961⟩,⟨(R (R Z2745 u55 55) u61 61),Z6674,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4444 u96 96) u112 112),Z7313,(R u71 Z365 71)⟩,⟨(R u20 Z1193 20),(R Z5322 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2145,Z5740,Z2145,Z2145⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6793,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z599,Z4712,Z7481,Z599⟩,⟨Z1490,Z5423,Z1490,Z1490⟩,⟨(R (R Z2318 u46 46) u61 61),Z5958,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,Z6893,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z7049,(R u65 Z29 65)⟩,⟨Z811,Z5019,Z7705,Z811⟩,⟨Z1820,(R Z5566 u112 112),Z1820,Z1820⟩,⟨Z2637,Z6350,Z2637,Z2637⟩⟩,⟨⟨Z291,(R (R Z4268 u90 90) u100 100),Z7193,Z291⟩,⟨Z1072,(R Z5247 u100 100),Z1072,Z1072⟩,⟨(R u71 Z2007 71),(R Z5657 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6726,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4488 u100 100) u112 112),Z7340,(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R (R Z5347 u90 90) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2185,(R Z5770 u112 112),Z2185,Z2185⟩,⟨Z3352,Z6813,Z3352,Z3352⟩⟩,⟨⟨Z647,(R Z4937 u90 90),Z7510,Z647⟩,⟨(R Z1579 u63 63),(R Z5443 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2347 u125 125),Z6030,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3574,Z6913,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,Z7073,(R u1 Z45 1)⟩,⟨(R u20 Z877 20),Z5042,Z7772,(R u20 Z877 20)⟩,⟨Z1836,(R Z5598 u96 96),Z1836,Z1836⟩,⟨Z2668,Z6430,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z316 7),Z4331,Z7240,(R u7 Z316 7)⟩,⟨Z1105,Z5273,Z1105,Z1105⟩,⟨Z2044,(R Z5685 u100 100),Z2044,Z2044⟩,⟨(R u57 Z2946 57),Z6750,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4570,Z7400,(R u76 Z481 76)⟩,⟨Z1355,(R Z5368 u90 90),Z1355,Z1355⟩,⟨Z2224,(R Z5799 u112 112),Z2224,Z2224⟩,⟨Z3413,Z6848,Z3413,Z3413⟩⟩,⟨⟨Z684,Z4957,Z7548,Z684⟩,⟨(R u65 Z1689 65),Z5465,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2441 127),Z6106,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3633,Z6937,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,Z7098,(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,(R (R Z5201 u90 90) u112 112),Z7812,Z958⟩,⟨Z1923,(R Z5615 u96 96),Z1923,Z1923⟩,⟨Z2693,Z6582,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z333 71),(R Z4396 u112 112),Z7283,(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R Z5295 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z5710 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6772,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z535,(R Z4654 u112 112),Z7437,Z535⟩,⟨(R u92 (R u76 Z1430 76) 92),(R (R Z5390 u90 90) u112 112),(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,⟨Z2250,(R Z5838 u112 112),Z2250,Z2250⟩,⟨Z3456,Z6869,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),Z4977,Z7584,(R u7 Z707 7)⟩,⟨Z1729,(R Z5488 u112 112),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6178,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,Z6966,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,Z7018,(R u1 Z16 1)⟩,⟨Z761,(R Z5005 u112 112),Z7630,Z761⟩,⟨Z1782,(R Z5519 u96 96),Z1782,Z1782⟩,⟨Z2590,Z6278,Z2590,Z2590⟩⟩,⟨⟨Z267,(R Z4203 u96 96),Z7158,Z267⟩,⟨Z1032,Z5233,Z1032,Z1032⟩,⟨(R Z1971 u118 118),(R Z5639 u96 96),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2764,Z6702,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z369 71),(R Z4455 u96 96),Z7320,(R u71 Z369 71)⟩,⟨Z1206,(R (R Z5328 u90 90) u100 100),Z1206,Z1206⟩,⟨(R (R Z2161 u46 46) u58 58),Z5748,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3318,Z6799,Z3318,Z3318⟩⟩,⟨⟨Z624,Z4922,Z7493,Z624⟩,⟨(R Z1498 u125 125),Z5428,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2323,Z5974,Z2323,Z2323⟩,⟨Z3531,Z6897,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,Z7055,(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z5024,Z7709,(R u65 Z840 65)⟩,⟨Z1824,(R Z5570 u112 112),Z1824,Z1824⟩,⟨Z2642,Z6370,Z2642,Z2642⟩⟩,⟨⟨Z295,(R Z4284 u90 90),Z7202,Z295⟩,⟨Z1076,(R Z5254 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z5663 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2878,Z6732,Z2878,Z2878⟩⟩,⟨⟨Z436,(R Z4496 u100 100),Z7351,Z436⟩,⟨(R u121 Z1277 121),(R (R Z5352 u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z5775,Z2189,Z2189⟩,⟨Z3372,Z6818,Z3372,Z3372⟩⟩,⟨⟨Z652,(R Z4943 u90 90),Z7516,Z652⟩,⟨(R u127 Z1594 127),(R Z5449 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2391 126),Z6046,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3591,Z6919,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,Z7077,(R u65 Z65 65)⟩,⟨Z909,Z5047,Z7780,Z909⟩,⟨Z1871,(R Z5602 u96 96),Z1871,Z1871⟩,⟨(R u20 Z2673 20),Z6466,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4341 u112 112),Z7246,(R u71 Z320 71)⟩,⟨Z1113,(R Z5278 u112 112),Z1113,Z1113⟩,⟨Z2054,(R (R Z5690 u100 100) u112 112),Z2054,Z2054⟩,⟨(R u121 Z2952 121),Z6756,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4595 u112 112),Z7407,(R Z514 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5373 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2233,Z5805,Z2233,Z2233⟩,⟨Z3425,Z6854,Z3425,Z3425⟩⟩,⟨⟨Z689,Z4961,Z7558,Z689⟩,⟨(R u65 Z1698 65),Z5469,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u112 112),Z6122,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3647,Z6941,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z4056,Z7105,Z141⟩,⟨(R Z968 u84 84),(R Z5209 u96 96),Z7819,(R Z968 u84 84)⟩,⟨Z1931,(R Z5620 u96 96),Z1931,Z1931⟩,⟨(R Z2713 u100 100),Z6610,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u7 Z337 7),Z4416,Z7293,(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5301,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z5715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3095 u28 28) u58 58),Z6777,(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩⟩,⟨⟨(R u92 (R u76 Z578 76) 92),(R Z4663 u112 112),Z7454,(R u92 (R u76 Z578 76) 92)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5397 u90 90) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2259,(R Z5843 u112 112),Z2259,Z2259⟩,⟨Z3471,Z6875,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),(R Z4983 u96 96),Z7601,(R u7 Z716 7)⟩,⟨Z1746,(R Z5492 u112 112),Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6198,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3707,Z6977,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,Z7029,(R u65 Z21 65)⟩,⟨Z774,Z5009,Z7641,Z774⟩,⟨Z1791,(R Z5528 u100 100),Z1791,Z1791⟩,⟨(R Z2608 u118 118),Z6306,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z272,Z4236,Z7165,Z272⟩,⟨Z1050,(R Z5238 u96 96),Z1050,Z1050⟩,⟨(R Z1976 u118 118),(R Z5644 u96 96),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6716,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4463 u96 96),Z7326,(R u1 Z389 1)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5338 u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2167,Z5759,Z2167,Z2167⟩,⟨Z3324,Z6803,Z3324,Z3324⟩⟩,⟨⟨Z631,Z4927,Z7497,Z631⟩,⟨(R u126 Z1546 126),(R Z5434 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2330,Z5994,Z2330,Z2330⟩,⟨Z3550,Z6903,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,Z7061,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z5029 u112 112),Z7716,(R u65 Z849 65)⟩,⟨Z1828,(R (R Z5589 u96 96) u100 100),Z1828,Z1828⟩,⟨Z2649,Z6386,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z302 7),(R Z4298 u90 90),Z7216,(R u7 Z302 7)⟩,⟨Z1088,Z5263,Z1088,Z1088⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5668 u100 100),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 Z2911 119),Z6736,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨Z459,(R Z4508 u100 100),Z7378,Z459⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5357 u90 90) u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2204,Z5784,Z2204,Z2204⟩,⟨Z3378,Z6827,Z3378,Z3378⟩⟩,⟨⟨Z663,(R Z4948 u90 90),Z7520,Z663⟩,⟨(R Z1600 u96 96),Z5454,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2401,Z6070,Z2401,Z2401⟩,⟨Z3596,Z6925,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,Z7083,(R u65 Z69 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5052,Z7799,(R (R Z914 u84 84) u90 90)⟩,⟨Z1899,(R Z5606 u96 96),Z1899,Z1899⟩,⟨Z2677,Z6502,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z325 71),Z4346,Z7265,(R u71 Z325 71)⟩,⟨(R Z1124 u118 118),Z5282,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2072,(R Z5696 u100 100),Z2072,Z2072⟩,⟨(R u121 Z2963 121),Z6760,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,Z4604,Z7412,Z519⟩,⟨(R u92 Z1370 92),(R Z5378 u90 90),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2240 u123 123),Z5814,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3441,Z6859,Z3441,Z3441⟩⟩,⟨⟨Z696,(R Z4966 u96 96),Z7570,Z696⟩,⟨(R u65 Z1704 65),(R Z5474 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u64 Z2462 64),Z6142,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3661,Z6952,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4068,Z7124,(R u76 Z178 76)⟩,⟨(R u20 Z974 20),Z5213,Z7825,(R u20 Z974 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5625 u96 96) u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6630,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4431 u96 96),Z7299,(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R (R Z5314 u90 90) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z5727,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3206 126),Z6782,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u92 (R u76 Z584 76) 92),(R Z4668 u112 112),Z7463,(R u92 (R u76 Z584 76) 92)⟩,⟨Z1475,(R (R Z5401 u90 90) u112 112),Z1475,Z1475⟩,⟨(R u76 Z2272 76),(R Z5848 u112 112),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3503,Z6884,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),(R Z4987 u96 96),Z7608,(R u7 Z723 7)⟩,⟨Z1758,Z5500,Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6218,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,Z6986,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,Z7004,(R u1 Z5 1)⟩,⟨(R u71 Z742 71),(R Z4996 u100 100),Z7616,(R u71 Z742 71)⟩,⟨Z1763,(R Z5511 u96 96),Z1763,Z1763⟩,⟨Z2576,Z6242,Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4096 u112 112),Z7146,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z983 20),Z5218,Z7835,(R u20 Z983 20)⟩,⟨Z1955,(R Z5630 u96 96),Z1955,Z1955⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6654,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4440 u96 96),Z7305,(R u71 Z362 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5319 u90 90),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2136,(R Z5735 u112 112),Z2136,Z2136⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6789,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u92 (R u76 Z591 76) 92),Z4696,Z7472,(R u92 (R u76 Z591 76) 92)⟩,⟨Z1484,(R Z5409 u90 90),Z1484,Z1484⟩,⟨Z2310,Z5860,Z2310,Z2310⟩,⟨Z3515,Z6889,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,Z7040,(R u65 Z26 65)⟩,⟨(R u76 Z785 76),Z5015,Z7697,(R u76 Z785 76)⟩,⟨(R Z1816 u100 100),(R Z5552 u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2623,Z6330,Z2623,Z2623⟩⟩,⟨⟨Z288,(R Z4260 u90 90),Z7179,Z288⟩,⟨Z1060,(R Z5243 u96 96),Z1060,Z1060⟩,⟨(R u7 Z1990 7),(R Z5653 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6722,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4480 u100 100),Z7334,(R u65 Z421 65)⟩,⟨Z1235,(R (R Z5344 u90 90) u96 96),Z1235,Z1235⟩,⟨Z2177,Z5766,Z2177,Z2177⟩,⟨Z3339,Z6810,Z3339,Z3339⟩⟩,⟨⟨Z641,Z4933,Z7506,Z641⟩,⟨Z1574,(R Z5439 u96 96),Z1574,Z1574⟩,⟨(R Z2344 u125 125),Z6014,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3569,Z6910,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,Z7068,(R u1 Z42 1)⟩,⟨Z859,(R Z5038 u112 112),Z7728,Z859⟩,⟨Z1833,(R (R Z5594 u96 96) u100 100),Z1833,Z1833⟩,⟨(R Z2663 u123 123),Z6418,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4322 u100 100),Z7225,(R u7 Z312 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5270 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2038,(R Z5678 u100 100),Z2038,Z2038⟩,⟨(R u57 Z2940 57),Z6743,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,Z4559,Z7393,Z473⟩,⟨Z1341,(R Z5365 u90 90),Z1341,Z1341⟩,⟨Z2219,(R Z5796 u112 112),Z2219,Z2219⟩,⟨Z3386,Z6834,Z3386,Z3386⟩⟩,⟨⟨Z680,(R Z4954 u100 100),Z7544,Z680⟩,⟨(R u1 Z1663 1),Z5461,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2427 u63 63),Z6090,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3611,Z6932,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,Z7093,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z924 20),(R Z5197 u90 90),Z7808,(R u20 Z924 20)⟩,⟨Z1920,(R Z5612 u96 96),Z1920,Z1920⟩,⟨(R u20 Z2684 20),Z6522,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4376 u100 100),Z7273,(R u71 Z330 71)⟩,⟨Z1129,(R Z5292 u112 112),Z1129,Z1129⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5703 u100 100),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u57 Z3020 57),Z6767,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4644,Z7420,(R u76 Z526 76)⟩,⟨Z1381,(R Z5385 u90 90),Z1381,Z1381⟩,⟨Z2245,(R Z5821 u112 112),Z2245,Z2245⟩,⟨Z3449,Z6865,Z3449,Z3449⟩⟩,⟨⟨Z703,Z4971,Z7580,Z703⟩,⟨Z1723,(R Z5481 u112 112),Z1723,Z1723⟩,⟨(R u64 Z2473 64),Z6162,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3675,Z6959,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,Z7012,(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R Z5000 u100 100),Z7624,(R u71 Z749 71)⟩,⟨Z1770,(R Z5516 u96 96),Z1770,Z1770⟩,⟨(R (R Z2585 u54 54) u58 58),Z6262,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4106,Z7153,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u20 Z994 20) u28 28),Z5224,Z7846,(R (R u20 Z994 20) u28 28)⟩,⟨Z1963,(R (R Z5635 u96 96) u112 112),Z1963,Z1963⟩,⟨(R u119 Z2757 119),Z6682,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4447 u96 96),Z7314,(R u71 Z366 71)⟩,⟨(R u20 Z1195 20),(R Z5323 u90 90),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2151,Z5741,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6794,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z609,Z4716,Z7484,Z609⟩,⟨(R Z1495 u125 125),(R Z5424 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5962,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3524,Z6894,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,Z7051,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z5021,Z7706,(R u1 Z814 1)⟩,⟨Z1821,(R Z5567 u112 112),Z1821,Z1821⟩,⟨(R Z2638 u55 55),Z6354,(R Z2638 u55 55),(R Z2638 u55 55)⟩⟩,⟨⟨Z292,(R Z4275 u90 90),Z7197,Z292⟩,⟨Z1073,(R Z5248 u100 100),Z1073,Z1073⟩,⟨(R u71 Z2010 71),(R Z5658 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6727,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4490 u100 100),Z7341,(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R Z5348 u90 90) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,(R Z5771 u112 112),Z2186,Z2186⟩,⟨Z3353,Z6814,Z3353,Z3353⟩⟩,⟨⟨Z649,(R (R Z4939 u90 90) u96 96),Z7513,Z649⟩,⟨Z1590,(R Z5444 u100 100),Z1590,Z1590⟩,⟨(R u126 Z2380 126),Z6034,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3577,Z6915,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,Z7074,(R u65 Z62 65)⟩,⟨(R u20 Z879 20),Z5043,Z7774,(R u20 Z879 20)⟩,⟨Z1837,(R Z5599 u96 96),Z1837,Z1837⟩,⟨Z2669,Z6434,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z317 7),Z4334,Z7242,(R u7 Z317 7)⟩,⟨Z1107,Z5274,Z1107,Z1107⟩,⟨Z2047,(R (R Z5687 u100 100) u112 112),Z2047,Z2047⟩,⟨(R u57 Z2947 57),Z6751,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,Z4579,Z7404,Z484⟩,⟨Z1358,(R Z5369 u90 90),Z1358,Z1358⟩,⟨Z2226,(R Z5800 u112 112),Z2226,Z2226⟩,⟨Z3415,Z6849,Z3415,Z3415⟩⟩,⟨⟨Z685,Z4958,Z7549,Z685⟩,⟨(R u65 Z1692 65),(R Z5466 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2443 127),Z6110,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3642,Z6938,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,Z7100,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),(R Z5204 u90 90),Z7813,(R Z964 u84 84)⟩,⟨Z1924,(R Z5617 u96 96),Z1924,Z1924⟩,⟨Z2694,Z6586,Z2694,Z2694⟩⟩,⟨⟨Z334,Z4400,Z7285,Z334⟩,⟨(R u7 Z1141 7),(R Z5296 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z5712,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6773,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z545,(R Z4656 u112 112),Z7439,Z545⟩,⟨(R (R u92 (R (R Z1442 u84 84) u90 90) 92) u96 96),(R Z5391 u90 90),(R (R u92 (R (R Z1442 u84 84) u90 90) 92) u96 96),(R (R u92 (R (R Z1442 u84 84) u90 90) 92) u96 96)⟩,⟨Z2253,(R Z5839 u112 112),Z2253,Z2253⟩,⟨Z3458,Z6870,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4979 u96 96) u100 100),Z7586,(R u7 Z710 7)⟩,⟨Z1735,(R Z5489 u112 112),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z6182,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,Z6967,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7020,(R u1 Z18 1)⟩,⟨Z762,Z5006,Z7635,Z762⟩,⟨Z1787,(R Z5522 u100 100),Z1787,Z1787⟩,⟨Z2596,Z6294,Z2596,Z2596⟩⟩,⟨⟨Z268,(R Z4227 u112 112),Z7161,Z268⟩,⟨Z1044,(R (R Z5235 u96 96) u100 100),Z1044,Z1044⟩,⟨(R Z1973 u118 118),(R Z5640 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6713,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4458 u96 96),Z7321,(R u71 Z370 71)⟩,⟨Z1212,(R Z5331 u90 90),Z1212,Z1212⟩,⟨(R (R Z2162 u46 46) u58 58),Z5750,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3319,Z6800,Z3319,Z3319⟩⟩,⟨⟨Z625,(R Z4924 u96 96),Z7494,Z625⟩,⟨(R Z1499 u125 125),(R (R Z5431 u96 96) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2325,Z5978,Z2325,Z2325⟩,⟨Z3533,Z6898,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,Z7056,(R u65 Z34 65)⟩,⟨(R u65 Z843 65),Z5025,Z7710,(R u65 Z843 65)⟩,⟨Z1825,Z5577,Z1825,Z1825⟩,⟨Z2643,Z6374,Z2643,Z2643⟩⟩,⟨⟨Z296,(R (R Z4286 u90 90) u112 112),Z7203,Z296⟩,⟨Z1077,(R Z5256 u100 100),Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R (R Z5665 u100 100) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,Z6733,Z2897,Z2897⟩⟩,⟨⟨Z440,(R Z4502 u100 100),Z7364,Z440⟩,⟨(R u121 Z1279 121),(R (R Z5353 u90 90) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z5777,Z2194,Z2194⟩,⟨Z3373,Z6822,Z3373,Z3373⟩⟩,⟨⟨Z653,(R (R Z4945 u90 90) u112 112),Z7517,Z653⟩,⟨(R u127 Z1595 127),(R Z5450 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2393 126),Z6050,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3593,Z6920,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,Z7078,(R u65 Z66 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5048,Z7787,(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R Z5603 u96 96),Z1879,Z1879⟩,⟨Z2674,Z6474,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),(R Z4342 u112 112),Z7260,(R u71 Z321 71)⟩,⟨Z1114,Z5279,Z1114,Z1114⟩,⟨Z2055,(R (R Z5691 u100 100) u112 112),Z2055,Z2055⟩,⟨(R u121 Z2953 121),Z6757,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4596 u112 112),Z7408,(R Z515 u12 12)⟩,⟨(R Z1365 u28 28),(R (R Z5375 u90 90) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2236 u123 123),Z5807,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3427,Z6856,Z3427,Z3427⟩⟩,⟨⟨Z692,Z4962,Z7559,Z692⟩,⟨(R u65 Z1700 65),Z5470,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z6126,Z2459,Z2459⟩,⟨Z3651,Z6942,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4059 u90 90),Z7107,(R u20 Z157 20)⟩,⟨Z969,(R Z5210 u100 100),Z7820,Z969⟩,⟨Z1937,(R Z5621 u96 96),Z1937,Z1937⟩,⟨(R Z2714 u84 84),Z6614,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4422 u96 96) u100 100),Z7294,(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z5303,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z5718 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u92 Z3117 92),Z6779,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u92 (R u76 Z580 76) 92),(R Z4664 u112 112),Z7456,(R u92 (R u76 Z580 76) 92)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5398 u90 90) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2264 u12 12),(R Z5844 u112 112),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3472,Z6876,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4984 u96 96) u112 112),Z7603,(R u7 Z719 7)⟩,⟨Z1755,Z5494,Z1755,Z1755⟩,⟨(R u121 Z2542 121),Z6202,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,Z6978,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,Z7032,(R u65 Z22 65)⟩,⟨(R Z779 u12 12),Z5010,Z7665,(R Z779 u12 12)⟩,⟨Z1805,(R Z5530 u100 100),Z1805,Z1805⟩,⟨Z2610,Z6314,Z2610,Z2610⟩⟩,⟨⟨Z284,Z4244,Z7168,Z284⟩,⟨Z1051,(R Z5239 u96 96),Z1051,Z1051⟩,⟨Z1977,(R Z5645 u96 96),Z1977,Z1977⟩,⟨(R u119 Z2857 119),Z6717,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4464 u96 96),Z7327,(R u1 Z392 1)⟩,⟨(R Z1231 u84 84),(R (R (R Z5340 u90 90) u96 96) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2169,(R Z5761 u112 112),Z2169,Z2169⟩,⟨Z3326,Z6804,Z3326,Z3326⟩⟩,⟨⟨Z632,Z4928,Z7498,Z632⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5435 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2332,Z5998,Z2332,Z2332⟩,⟨Z3563,Z6904,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,Z7062,(R u1 Z38 1)⟩,⟨(R u65 Z851 65),Z5031,Z7719,(R u65 Z851 65)⟩,⟨Z1829,(R (R Z5590 u96 96) u100 100),Z1829,Z1829⟩,⟨(R u119 Z2651 119),Z6390,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4308 u90 90),Z7219,(R u7 Z305 7)⟩,⟨(R Z1097 u30 30),Z5265,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5669 u100 100),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z2914 119),Z6737,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R Z461 u12 12),Z4544,Z7379,(R Z461 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5358 u90 90) u100 100),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z5786,Z2207,Z2207⟩,⟨Z3380,Z6830,Z3380,Z3380⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4949 u90 90),Z7539,(R (R Z675 u30 30) u46 46)⟩,⟨Z1614,Z5456,Z1614,Z1614⟩,⟨Z2402,Z6074,Z2402,Z2402⟩,⟨Z3606,Z6926,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,Z7084,(R u65 Z70 65)⟩,⟨(R Z915 u90 90),Z5054,Z7800,(R Z915 u90 90)⟩,⟨Z1902,(R Z5608 u96 96),Z1902,Z1902⟩,⟨(R u20 Z2679 20),Z6506,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z326 71),Z4358,Z7266,(R u71 Z326 71)⟩,⟨(R Z1125 u118 118),Z5283,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2077 u100 100) u112 112),(R Z5698 u100 100),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6762,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u76 Z520 76),Z4616,Z7414,(R u76 Z520 76)⟩,⟨(R u92 Z1372 92),(R Z5379 u90 90),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2241 u123 123),(R Z5817 u112 112),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3443,Z6860,Z3443,Z3443⟩⟩,⟨⟨Z699,(R Z4967 u100 100),Z7572,Z699⟩,⟨Z1706,Z5475,Z1706,Z1706⟩,⟨Z2463,Z6146,Z2463,Z2463⟩,⟨Z3663,Z6953,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4071 u96 96),Z7126,(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z976 20),Z5214,Z7827,(R u20 Z976 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5626 u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2718 u84 84) u100 100),Z6634,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4432 u96 96),Z7300,(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R Z5315 u90 90) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),Z5729,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3209 126),Z6785,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u92 (R u76 Z586 76) 92),Z4674,Z7464,(R u92 (R u76 Z586 76) 92)⟩,⟨Z1476,(R Z5404 u90 90),Z1476,Z1476⟩,⟨(R u76 Z2278 76),(R Z5850 u112 112),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3505,Z6885,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),(R Z4988 u96 96),Z7609,(R u71 Z733 71)⟩,⟨(R Z1759 u100 100),Z5501,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2550 121),Z6222,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3715,Z6987,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,Z7005,(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R Z4997 u100 100),Z7619,(R u71 Z745 71)⟩,⟨(R Z1764 u100 100),(R Z5512 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6246,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4099,Z7147,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z986 20),Z5219,Z7838,(R u20 Z986 20)⟩,⟨Z1957,(R (R Z5632 u96 96) u112 112),Z1957,Z1957⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6658,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4442 u96 96) u112 112),Z7307,(R u71 Z363 71)⟩,⟨Z1182,(R (R Z5320 u90 90) u112 112),Z1182,Z1182⟩,⟨Z2138,(R Z5736 u112 112),Z2138,Z2138⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6790,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u92 (R u76 Z592 76) 92),Z4698,Z7477,(R u92 (R u76 Z592 76) 92)⟩,⟨Z1485,(R Z5413 u90 90),Z1485,Z1485⟩,⟨Z2313,Z5866,Z2313,Z2313⟩,⟨Z3517,Z6890,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,Z7046,(R u65 Z27 65)⟩,⟨(R u76 Z795 76),Z5016,Z7701,(R u76 Z795 76)⟩,⟨Z1817,Z5555,Z1817,Z1817⟩,⟨(R Z2634 u55 55),Z6334,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨Z289,(R (R Z4263 u90 90) u96 96),Z7186,Z289⟩,⟨Z1067,(R Z5244 u96 96),Z1067,Z1067⟩,⟨(R u7 Z1992 7),(R Z5655 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u119 Z2863 119),Z6723,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4486 u100 100) u112 112),Z7337,(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5345 u90 90) u96 96) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,(R Z5768 u112 112),Z2180,Z2180⟩,⟨Z3341,Z6811,Z3341,Z3341⟩⟩,⟨⟨Z644,Z4934,Z7507,Z644⟩,⟨(R Z1577 u63 63),(R Z5440 u96 96),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2345 u125 125),Z6018,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3570,Z6911,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z7069,(R u1 Z43 1)⟩,⟨Z864,(R Z5039 u112 112),Z7769,Z864⟩,⟨Z1834,(R (R Z5595 u96 96) u100 100),Z1834,Z1834⟩,⟨Z2666,Z6422,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z314 7),(R Z4324 u100 100),Z7227,(R u7 Z314 7)⟩,⟨Z1103,Z5271,Z1103,Z1103⟩,⟨Z2041,(R (R Z5680 u100 100) u112 112),Z2041,Z2041⟩,⟨(R u57 Z2941 57),Z6746,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4562 u112 112),Z7395,(R u76 Z477 76)⟩,⟨Z1352,(R (R Z5366 u90 90) u112 112),Z1352,Z1352⟩,⟨Z2220,(R Z5797 u112 112),Z2220,Z2220⟩,⟨Z3388,Z6835,Z3388,Z3388⟩⟩,⟨⟨Z682,Z4955,Z7546,Z682⟩,⟨(R u1 Z1666 1),Z5462,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2439 127),Z6094,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3613,Z6933,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,Z7095,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z926 20),(R Z5198 u90 90),Z7809,(R u20 Z926 20)⟩,⟨Z1921,(R Z5613 u96 96),Z1921,Z1921⟩,⟨(R u20 Z2685 20),Z6526,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z331 71),Z4383,Z7274,(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5293 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z5705 u100 100),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u57 Z3021 57),Z6768,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4650 u112 112),Z7421,(R u76 Z529 76)⟩,⟨Z1384,(R Z5386 u90 90),Z1384,Z1384⟩,⟨Z2247,Z5824,Z2247,Z2247⟩,⟨Z3451,Z6866,Z3451,Z3451⟩⟩,⟨⟨Z704,(R Z4972 u112 112),Z7581,Z704⟩,⟨Z1724,Z5483,Z1724,Z1724⟩,⟨Z2507,Z6170,Z2507,Z2507⟩,⟨Z3677,Z6960,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,Z7016,(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z5002,Z7625,(R u71 Z751 71)⟩,⟨Z1771,(R Z5517 u96 96),Z1771,Z1771⟩,⟨(R (R Z2586 u54 54) u58 58),Z6266,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4116,Z7154,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u20 Z996 20) u28 28),Z5226,Z7849,(R (R u20 Z996 20) u28 28)⟩,⟨Z1965,(R (R Z5636 u96 96) u112 112),Z1965,Z1965⟩,⟨(R u119 Z2758 119),Z6690,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4450 u96 96),Z7316,(R u71 Z367 71)⟩,⟨Z1197,(R Z5324 u90 90),Z1197,Z1197⟩,⟨(R (R Z2157 u46 46) u58 58),Z5744,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6795,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z620,Z4724,Z7486,Z620⟩,⟨(R Z1496 u125 125),Z5426,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5966,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3527,Z6895,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,Z7053,(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z5022 u112 112),Z7707,(R u1 Z817 1)⟩,⟨Z1822,(R Z5568 u112 112),Z1822,Z1822⟩,⟨(R Z2639 u55 55),Z6358,(R Z2639 u55 55),(R Z2639 u55 55)⟩⟩,⟨⟨Z293,(R Z4279 u90 90),Z7198,Z293⟩,⟨Z1074,(R (R Z5251 u100 100) u112 112),Z1074,Z1074⟩,⟨(R u71 Z2012 71),(R Z5660 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6729,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4492 u100 100),Z7345,(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R (R Z5349 u90 90) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2187,(R Z5772 u112 112),Z2187,Z2187⟩,⟨Z3355,Z6815,Z3355,Z3355⟩⟩,⟨⟨Z650,(R (R Z4940 u90 90) u100 100),Z7514,Z650⟩,⟨Z1591,(R (R Z5447 u100 100) u112 112),Z1591,Z1591⟩,⟨(R u126 Z2382 126),Z6038,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3579,Z6917,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z7075,(R u65 Z63 65)⟩,⟨Z882,Z5044,Z7777,Z882⟩,⟨Z1838,(R Z5600 u96 96),Z1838,Z1838⟩,⟨(R u20 Z2670 20),Z6438,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4339,Z7243,(R u71 Z318 71)⟩,⟨Z1108,Z5275,Z1108,Z1108⟩,⟨Z2052,(R (R Z5688 u100 100) u112 112),Z2052,Z2052⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6752,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z491 u90 90),Z4584,Z7405,(R Z491 u90 90)⟩,⟨Z1359,(R Z5370 u90 90),Z1359,Z1359⟩,⟨Z2228,Z5803,Z2228,Z2228⟩,⟨Z3422,Z6851,Z3422,Z3422⟩⟩,⟨⟨Z686,(R Z4959 u112 112),Z7550,Z686⟩,⟨(R u65 Z1694 65),Z5467,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2444 127),Z6114,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3644,Z6939,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,Z7102,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R Z5205 u90 90),Z7815,(R Z966 u84 84)⟩,⟨Z1925,(R (R Z5618 u96 96) u112 112),Z1925,Z1925⟩,⟨Z2697,Z6594,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z335 7),Z4408,Z7288,(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5298,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z5713,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z6774,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R Z4660 u112 112),Z7440,(R u92 (R u76 Z575 76) 92)⟩,⟨Z1447,(R Z5392 u90 90),Z1447,Z1447⟩,⟨Z2254,(R Z5840 u112 112),Z2254,Z2254⟩,⟨Z3469,Z6872,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R Z4980 u96 96),Z7597,(R u7 Z713 7)⟩,⟨Z1743,(R Z5490 u112 112),Z1743,Z1743⟩,⟨(R u121 Z2535 121),Z6186,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3692,Z6969,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,Z7024,(R u65 Z19 65)⟩,⟨Z768,Z5007,Z7636,Z768⟩,⟨Z1788,(R (R Z5525 u100 100) u112 112),Z1788,Z1788⟩,⟨Z2602,Z6298,Z2602,Z2602⟩⟩,⟨⟨Z269,(R Z4228 u112 112),Z7163,Z269⟩,⟨Z1046,(R Z5236 u96 96),Z1046,Z1046⟩,⟨(R Z1974 u118 118),(R Z5641 u96 96),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u119 Z2852 119),Z6714,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z386,(R Z4459 u96 96),Z7324,Z386⟩,⟨Z1224,(R (R Z5333 u90 90) u112 112),Z1224,Z1224⟩,⟨Z2164,(R Z5754 u112 112),Z2164,Z2164⟩,⟨Z3321,Z6801,Z3321,Z3321⟩⟩,⟨⟨Z628,(R Z4925 u100 100),Z7495,Z628⟩,⟨(R u126 Z1535 126),(R Z5432 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2326,Z5982,Z2326,Z2326⟩,⟨Z3534,Z6899,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z7059,Z35⟩,⟨(R u65 Z845 65),Z5026,Z7713,(R u65 Z845 65)⟩,⟨Z1826,(R (R Z5587 u96 96) u100 100),Z1826,Z1826⟩,⟨(R u119 Z2645 119),Z6378,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨Z297,(R (R Z4288 u90 90) u112 112),Z7204,Z297⟩,⟨Z1079,(R Z5261 u112 112),Z1079,Z1079⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5666 u100 100),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R (R Z2901 u54 54) u55 55),Z6734,(R (R Z2901 u54 54) u55 55),(R (R Z2901 u54 54) u55 55)⟩⟩,⟨⟨Z446,(R Z4504 u100 100),Z7375,Z446⟩,⟨(R u121 Z1280 121),(R (R Z5354 u90 90) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z5779,Z2196,Z2196⟩,⟨Z3375,Z6824,Z3375,Z3375⟩⟩,⟨⟨Z654,(R Z4946 u90 90),Z7518,Z654⟩,⟨(R u127 Z1597 127),(R Z5451 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2394 126),Z6054,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3594,Z6923,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,Z7080,(R u65 Z67 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5049,Z7789,(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z5604 u96 96),Z1893,Z1893⟩,⟨(R u20 Z2675 20),Z6478,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4343 u112 112),Z7261,(R u71 Z322 71)⟩,⟨Z1116,Z5280,Z1116,Z1116⟩,⟨Z2056,(R Z5693 u100 100),Z2056,Z2056⟩,⟨(R u121 Z2961 121),Z6758,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4600,Z7409,(R Z517 u12 12)⟩,⟨(R u92 Z1368 92),(R Z5376 u90 90),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R Z2238 u123 123),Z5809,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3428,Z6857,Z3428,Z3428⟩⟩,⟨⟨Z693,Z4963,Z7562,Z693⟩,⟨(R u65 Z1701 65),Z5471,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u64 Z2460 64),Z6134,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3653,Z6944,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4060 u90 90),Z7121,(R u20 Z160 20)⟩,⟨(R u20 Z971 20),Z5211,Z7823,(R u20 Z971 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5622 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2715 u84 84) u100 100),Z6618,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4427 u96 96),Z7295,(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5304,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5723,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3118 u123 123) u128 128),Z6780,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4666 u112 112),Z7457,(R u76 Z581 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5399 u90 90) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2267 u12 12),(R Z5845 u112 112),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3475,Z6879,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z720 7),(R Z4985 u96 96),Z7605,(R u7 Z720 7)⟩,⟨Z1756,Z5496,Z1756,Z1756⟩,⟨(R u121 Z2544 121),Z6206,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3710,Z6980,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7034,(R u65 Z23 65)⟩,⟨(R Z780 u12 12),Z5012,Z7674,(R Z780 u12 12)⟩,⟨(R Z1813 u100 100),Z5543,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2611 u118 118),Z6318,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z285,Z4248,Z7170,Z285⟩,⟨Z1054,(R (R Z5240 u96 96) u112 112),Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z5647 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2858 119),Z6718,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4469 u100 100),Z7328,(R u1 Z398 1)⟩,⟨(R Z1232 u96 96),(R (R Z5341 u90 90) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2171,Z5763,Z2171,Z2171⟩,⟨Z3327,Z6806,Z3327,Z3327⟩⟩,⟨⟨Z635,(R Z4930 u112 112),Z7499,Z635⟩,⟨Z1553,(R (R Z5436 u96 96) u112 112),Z1553,Z1553⟩,⟨Z2334,Z6002,Z2334,Z2334⟩,⟨Z3564,Z6905,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,Z7063,(R u1 Z39 1)⟩,⟨(R u65 Z853 65),Z5034,Z7723,(R u65 Z853 65)⟩,⟨Z1830,(R (R (R Z5591 u96 96) u100 100) u112 112),Z1830,Z1830⟩,⟨(R u119 Z2652 119),Z6394,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4318 u96 96),Z7220,(R u7 Z308 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5266,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,(R Z5670 u100 100),Z2030,Z2030⟩,⟨Z2923,Z6740,Z2923,Z2923⟩⟩,⟨⟨(R Z462 u12 12),Z4548,Z7383,(R Z462 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5359 u90 90) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2210,(R Z5789 u112 112),Z2210,Z2210⟩,⟨Z3382,Z6831,Z3382,Z3382⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4950 u90 90),Z7540,(R (R Z676 u30 30) u46 46)⟩,⟨(R u64 Z1616 64),(R Z5457 u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2423,Z6078,Z2423,Z2423⟩,⟨Z3608,Z6927,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,Z7088,(R u65 Z71 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5193 u90 90),Z7801,(R (R Z916 u84 84) u90 90)⟩,⟨Z1903,(R Z5609 u96 96),Z1903,Z1903⟩,⟨Z2680,Z6510,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z327 71),Z4364,Z7267,(R u71 Z327 71)⟩,⟨(R Z1126 u118 118),(R Z5285 u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5699 u100 100),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6764,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4623 u112 112),Z7416,(R u76 Z522 76)⟩,⟨(R u92 Z1373 92),(R Z5380 u90 90),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2242,(R Z5818 u112 112),Z2242,Z2242⟩,⟨Z3445,Z6861,Z3445,Z3445⟩⟩,⟨⟨Z700,Z4968,Z7573,Z700⟩,⟨Z1712,Z5476,Z1712,Z1712⟩,⟨(R u64 Z2464 64),Z6150,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3670,Z6954,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z194,(R Z4072 u96 96),Z7138,Z194⟩,⟨(R u20 Z977 20),(R Z5215 u112 112),Z7828,(R u20 Z977 20)⟩,⟨Z1951,(R Z5627 u96 96),Z1951,Z1951⟩,⟨Z2719,Z6638,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),(R Z4434 u96 96),Z7301,(R u7 Z343 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5316 u90 90),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u121 Z2126 121),(R Z5732 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6786,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),Z4676,Z7466,(R u76 Z587 76)⟩,⟨Z1478,(R Z5405 u90 90),Z1478,Z1478⟩,⟨(R u76 Z2284 76),Z5854,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3509,Z6886,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z736 71),(R Z4989 u96 96),Z7610,(R u71 Z736 71)⟩,⟨(R Z1760 u100 100),Z5504,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2551 121),Z6226,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3716,Z6988,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3732,Z7007,(R u1 Z7 1)⟩,⟨(R u71 Z746 71),(R Z4998 u100 100),Z7621,(R u71 Z746 71)⟩,⟨Z1765,(R Z5513 u96 96),Z1765,Z1765⟩,⟨(R (R Z2582 u54 54) u58 58),Z6250,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4100,Z7148,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z989 20),(R Z5222 u96 96),Z7843,(R u20 Z989 20)⟩,⟨Z1959,(R (R Z5633 u96 96) u112 112),Z1959,Z1959⟩,⟨(R (R Z2744 u54 54) u61 61),Z6666,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4443 u96 96) u112 112),Z7309,(R u71 Z364 71)⟩,⟨Z1184,(R Z5321 u90 90),Z1184,Z1184⟩,⟨Z2140,Z5738,Z2140,Z2140⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6791,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4704,Z7479,(R u76 Z594 76)⟩,⟨Z1487,(R Z5418 u96 96),Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),Z5954,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,Z6892,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,Z7048,(R u65 Z28 65)⟩,⟨(R (R Z808 u96 96) u112 112),Z5017,Z7703,(R (R Z808 u96 96) u112 112)⟩,⟨Z1819,(R Z5559 u112 112),Z1819,Z1819⟩,⟨(R Z2635 u55 55),Z6342,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨Z290,(R (R Z4266 u90 90) u100 100),Z7189,Z290⟩,⟨Z1070,(R Z5245 u96 96),Z1070,Z1070⟩,⟨(R u7 Z1995 7),(R (R Z5656 u100 100) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6724,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4487 u100 100) u112 112),Z7338,(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R Z5346 u90 90) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,(R Z5769 u112 112),Z2183,Z2183⟩,⟨Z3351,Z6812,Z3351,Z3351⟩⟩,⟨⟨Z646,Z4935,Z7508,Z646⟩,⟨(R Z1578 u63 63),(R Z5441 u96 96),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2346 u125 125),Z6022,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3572,Z6912,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,Z7070,(R u1 Z44 1)⟩,⟨(R u20 Z875 20),(R Z5040 u112 112),Z7771,(R u20 Z875 20)⟩,⟨Z1835,(R (R Z5596 u96 96) u100 100),Z1835,Z1835⟩,⟨Z2667,Z6426,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z315 7),Z4330,Z7236,(R u7 Z315 7)⟩,⟨Z1104,Z5272,Z1104,Z1104⟩,⟨Z2042,(R Z5684 u100 100),Z2042,Z2042⟩,⟨(R u57 Z2945 57),Z6749,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4564 u112 112),Z7398,(R u76 Z479 76)⟩,⟨Z1353,(R Z5367 u90 90),Z1353,Z1353⟩,⟨Z2222,(R Z5798 u112 112),Z2222,Z2222⟩,⟨Z3390,Z6837,Z3390,Z3390⟩⟩,⟨⟨Z683,Z4956,Z7547,Z683⟩,⟨(R u1 Z1672 1),Z5464,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2440,Z6102,Z2440,Z2440⟩,⟨Z3620,Z6934,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,Z7096,(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R Z5200 u90 90),Z7810,Z943⟩,⟨Z1922,(R Z5614 u96 96),Z1922,Z1922⟩,⟨(R u20 Z2686 20),Z6574,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z332 71),Z4384,Z7278,(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z5294 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5709,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6771,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z531,(R Z4651 u112 112),Z7432,Z531⟩,⟨(R Z1393 u123 123),(R Z5388 u90 90),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2248,Z5828,Z2248,Z2248⟩,⟨Z3454,Z6867,Z3454,Z3454⟩⟩,⟨⟨Z705,Z4974,Z7583,Z705⟩,⟨Z1726,Z5486,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6174,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,Z6962,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,Z7017,(R u1 Z15 1)⟩,⟨Z758,Z5003,Z7628,Z758⟩,⟨Z1773,(R Z5518 u96 96),Z1773,Z1773⟩,⟨Z2589,Z6274,Z2589,Z2589⟩⟩,⟨⟨Z247,(R Z4201 u96 96),Z7156,Z247⟩,⟨Z1023,(R Z5228 u112 112),Z1023,Z1023⟩,⟨Z1968,(R Z5638 u96 96),Z1968,Z1968⟩,⟨(R u119 Z2761 119),Z6694,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4452 u96 96),Z7318,(R u71 Z368 71)⟩,⟨(R u20 Z1200 20),(R (R Z5327 u90 90) u96 96),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5745,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3317,Z6798,Z3317,Z3317⟩⟩,⟨⟨Z621,(R Z4921 u90 90),Z7490,Z621⟩,⟨(R Z1497 u125 125),Z5427,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2322,Z5970,Z2322,Z2322⟩,⟨Z3530,Z6896,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,Z7054,(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z5023,Z7708,(R u1 Z823 1)⟩,⟨Z1823,(R Z5569 u112 112),Z1823,Z1823⟩,⟨(R u119 Z2640 119),Z6366,(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨Z294,(R Z4283 u90 90),Z7200,Z294⟩,⟨Z1075,(R Z5253 u100 100),Z1075,Z1075⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5661 u100 100),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u119 Z2874 119),Z6731,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4494 u100 100),Z7347,(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5350 u90 90) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2188,Z5774,Z2188,Z2188⟩,⟨Z3359,Z6816,Z3359,Z3359⟩⟩,⟨⟨Z651,(R Z4942 u90 90),Z7515,Z651⟩,⟨(R u127 Z1592 127),(R Z5448 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2384 126),Z6042,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3589,Z6918,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,Z7076,(R u65 Z64 65)⟩,⟨Z897,Z5045,Z7778,Z897⟩,⟨Z1839,(R (R Z5601 u96 96) u112 112),Z1839,Z1839⟩,⟨Z2672,Z6442,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z319 71),Z4340,Z7244,(R u71 Z319 71)⟩,⟨Z1110,Z5277,Z1110,Z1110⟩,⟨Z2053,(R (R Z5689 u100 100) u112 112),Z2053,Z2053⟩,⟨(R u121 Z2951 121),Z6753,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,(R Z4594 u112 112),Z7406,Z493⟩,⟨(R Z1363 u28 28),(R Z5371 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2230,Z5804,Z2230,Z2230⟩,⟨Z3424,Z6852,Z3424,Z3424⟩⟩,⟨⟨Z687,Z4960,Z7557,Z687⟩,⟨(R u65 Z1695 65),Z5468,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2446 127),Z6118,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3645,Z6940,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,Z7103,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),(R Z5206 u90 90),Z7818,(R Z967 u84 84)⟩,⟨Z1928,(R Z5619 u96 96),Z1928,Z1928⟩,⟨Z2703,Z6602,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z336 7),Z4412,Z7290,(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z5300,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z5714,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z6775,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z576 76),(R Z4662 u112 112),Z7442,(R u76 Z576 76)⟩,⟨Z1461,(R Z5395 u90 90),Z1461,Z1461⟩,⟨Z2256,(R Z5841 u112 112),Z2256,Z2256⟩,⟨Z3470,Z6874,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),(R Z4982 u96 96),Z7598,(R u7 Z714 7)⟩,⟨Z1744,(R Z5491 u112 112),Z1744,Z1744⟩,⟨(R u121 Z2538 121),Z6190,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3696,Z6976,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,Z7027,(R u65 Z20 65)⟩,⟨Z773,Z5008,Z7639,Z773⟩,⟨Z1790,(R Z5527 u100 100),Z1790,Z1790⟩,⟨(R Z2607 u118 118),Z6302,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z270,Z4232,Z7164,Z270⟩,⟨Z1049,(R Z5237 u96 96),Z1049,Z1049⟩,⟨(R Z1975 u118 118),(R Z5643 u96 96),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6715,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z387,(R Z4462 u96 96),Z7325,Z387⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5335 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2166,Z5755,Z2166,Z2166⟩,⟨Z3323,Z6802,Z3323,Z3323⟩⟩,⟨⟨Z629,Z4926,Z7496,Z629⟩,⟨(R u126 Z1536 126),(R Z5433 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2328,Z5986,Z2328,Z2328⟩,⟨Z3545,Z6901,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,Z7060,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),Z5027,Z7714,(R u65 Z847 65)⟩,⟨Z1827,(R (R Z5588 u96 96) u100 100),Z1827,Z1827⟩,⟨(R u119 Z2646 119),Z6382,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨Z298,(R Z4294 u90 90),Z7215,Z298⟩,⟨Z1082,Z5262,Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5667 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u119 Z2910 119),Z6735,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨Z457,(R Z4506 u100 100),Z7377,Z457⟩,⟨(R Z1282 u90 90),(R (R (R Z5356 u90 90) u100 100) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2198,Z5780,Z2198,Z2198⟩,⟨Z3376,Z6826,Z3376,Z3376⟩⟩,⟨⟨Z657,(R Z4947 u90 90),Z7519,Z657⟩,⟨(R u127 Z1598 127),(R Z5452 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2396 u112 112),Z6058,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3595,Z6924,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,Z7082,(R u65 Z68 65)⟩,⟨(R Z913 u84 84),Z5051,Z7798,(R Z913 u84 84)⟩,⟨Z1897,(R Z5605 u96 96),Z1897,Z1897⟩,⟨(R u20 Z2676 20),Z6486,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4344 u112 112),Z7263,(R u71 Z324 71)⟩,⟨Z1119,Z5281,Z1119,Z1119⟩,⟨Z2059,(R Z5695 u100 100),Z2059,Z2059⟩,⟨(R u121 Z2962 121),Z6759,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4602,Z7411,(R Z518 u12 12)⟩,⟨(R u92 Z1369 92),(R Z5377 u90 90),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2239 u123 123),Z5812,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3430,Z6858,Z3430,Z3430⟩⟩,⟨⟨Z695,Z4964,Z7564,Z695⟩,⟨(R u65 Z1703 65),Z5473,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2461,Z6138,Z2461,Z2461⟩,⟨Z3658,Z6946,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4064,Z7123,(R Z163 u12 12)⟩,⟨(R u20 Z973 20),Z5212,Z7824,(R u20 Z973 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5623 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6622,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4430 u96 96),Z7298,(R u7 Z340 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5308,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u121 Z2121 121),(R Z5725 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3205 126),Z6781,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u92 (R u76 Z582 76) 92),(R Z4667 u112 112),Z7461,(R u92 (R u76 Z582 76) 92)⟩,⟨Z1474,(R (R Z5400 u90 90) u112 112),Z1474,Z1474⟩,⟨Z2271,(R Z5847 u112 112),Z2271,Z2271⟩,⟨Z3501,Z6881,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R Z4986 u96 96),Z7607,(R u7 Z722 7)⟩,⟨Z1757,Z5499,Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z6214,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,Z6985,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3757,Z7037,(R u65 Z24 65)⟩,⟨(R Z783 u12 12),Z5013,Z7678,(R Z783 u12 12)⟩,⟨(R Z1814 u100 100),(R Z5544 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2612 u118 118),Z6322,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z286,(R Z4254 u90 90),Z7173,Z286⟩,⟨Z1056,(R Z5241 u96 96),Z1056,Z1056⟩,⟨(R u7 Z1984 7),(R Z5648 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u119 Z2859 119) 127),Z6719,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4474 u100 100),Z7330,(R u65 Z415 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5342 u90 90) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2173,Z5764,Z2173,Z2173⟩,⟨Z3333,Z6807,Z3333,Z3333⟩⟩,⟨⟨Z637,Z4931,Z7501,Z637⟩,⟨Z1554,(R Z5437 u96 96),Z1554,Z1554⟩,⟨Z2336,Z6006,Z2336,Z2336⟩,⟨Z3566,Z6906,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,Z7064,(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z5036 u112 112),Z7724,(R u65 Z854 65)⟩,⟨Z1831,(R (R Z5592 u96 96) u100 100),Z1831,Z1831⟩,⟨Z2655,Z6402,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z309 7),(R Z4319 u96 96),Z7221,(R u7 Z309 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5268,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2031,(R (R Z5673 u100 100) u112 112),Z2031,Z2031⟩,⟨(R (R Z2930 u118 118) u128 128),Z6741,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),Z4555,Z7388,(R u76 Z467 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5360 u90 90) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2213,Z5792,Z2213,Z2213⟩,⟨Z3384,Z6832,Z3384,Z3384⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4952,Z7541,(R (R Z677 u30 30) u46 46)⟩,⟨(R u64 Z1626 64),Z5458,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2425 u63 63),Z6082,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3609,Z6928,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z87,Z3859,Z7090,Z87⟩,⟨Z917,(R (R Z5195 u90 90) u96 96),Z7804,Z917⟩,⟨Z1905,(R (R Z5610 u96 96) u112 112),Z1905,Z1905⟩,⟨(R u20 Z2681 20),Z6514,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4371 u96 96),Z7268,(R u71 Z328 71)⟩,⟨(R Z1127 u118 118),Z5287,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2079 u100 100),(R Z5700 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6765,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4624 u112 112),Z7418,(R u76 Z523 76)⟩,⟨(R u92 Z1375 92),(R Z5382 u90 90),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2243,(R Z5819 u112 112),Z2243,Z2243⟩,⟨Z3446,Z6863,Z3446,Z3446⟩⟩,⟨⟨Z701,Z4969,Z7576,Z701⟩,⟨Z1713,Z5477,Z1713,Z1713⟩,⟨(R u64 Z2471 64),Z6154,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3671,Z6955,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4076 u100 100),Z7141,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z980 20),Z5216,Z7830,(R u20 Z980 20)⟩,⟨Z1952,(R Z5628 u96 96),Z1952,Z1952⟩,⟨Z2738,Z6642,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z344 7),(R Z4435 u96 96),Z7302,(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5317 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z5733 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z6787,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨(R u92 (R u76 Z588 76) 92),Z4680,Z7469,(R u92 (R u76 Z588 76) 92)⟩,⟨Z1479,(R Z5406 u90 90),Z1479,Z1479⟩,⟨(R (R Z2289 u100 100) u112 112),Z5855,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3510,Z6887,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z739 71),(R Z4992 u100 100),Z7613,(R u71 Z739 71)⟩,⟨(R Z1761 u100 100),(R (R Z5509 u96 96) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2556,Z6234,Z2556,Z2556⟩,⟨Z3718,Z6990,Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40258 ok40258)
