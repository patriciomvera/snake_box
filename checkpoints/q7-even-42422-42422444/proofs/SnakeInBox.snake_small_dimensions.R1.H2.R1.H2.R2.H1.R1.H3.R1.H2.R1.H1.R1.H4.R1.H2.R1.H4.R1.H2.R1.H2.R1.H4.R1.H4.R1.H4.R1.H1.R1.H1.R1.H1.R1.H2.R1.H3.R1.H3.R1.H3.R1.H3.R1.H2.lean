import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s37869 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506535) (lf 999880487445118996) (lf 90117)) (node (lf 26941055131661) (lf 123155503644696) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 116555346772020) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 1103478675124649996) (lf 15906676941) (lf 15906676941))) (node (node (lf 109960357789828) (lf 1143997877296545816) (lf 972878684917268506) (lf 109960357789828)) (node (lf 12550824083) (lf 11543150636) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 9371972910223507357750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130791) (lf 1130494776941264932) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558434312338) (lf 126452897726516) (lf 116558434312338) (lf 116558434312338)) (node (lf 17114325175) (lf 123159530176596) (lf 17114325175) (lf 17114325175)) (node (lf 6510321755) (lf 1026930673317609544) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 138004682702958) (lf 3318163) (lf 3318163))) (node (node (lf 15100797081) (lf 112159515033676) (lf 15100797081) (lf 15100797081)) (node (lf 8412670172896167501956) (lf 8043699245025388494892) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678058756990325784612) (lf 9371981937213971415130) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424565) (lf 882806691161735176) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597573) (lf 3391859) (lf 101165002719252) (lf 1597573)) (node (lf 130303739076749) (lf 954846689523826712) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 1144039658134208564) (lf 14966972615) (lf 14966972615)) (node (lf 1958065) (lf 1103478675661520916) (lf 1958065) (lf 1958065))) (node (node (lf 5167751181) (lf 14228185172) (lf 7453277330577507614758) (lf 5167751181)) (node (lf 135802102669479) (lf 13690830900) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 8412634134196832010298) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905708437720) (lf 1103478676869480486) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1261056275853246472) (lf 981884780365135883) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12685090993) (lf 139653010145376) (lf 12685090993) (lf 12685090993)) (node (lf 1008927827197329612) (lf 8265123241897275113548) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3162383) (lf 138001863475268) (lf 3162383) (lf 3162383))) (node (node (lf 15235080355) (lf 1117009263874179083) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 8486484153190006341676) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808365607) (lf 1144040757645885542) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309887) (lf 8191327221019652587528) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 101165404733462) (lf 1409392645)) (node (lf 7449468967) (lf 7527172385566955733016) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 7822320307239519846454) (lf 6107586627) (lf 6107586627)) (node (lf 111830139851395718072385586) (lf 137999044263958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302663) (lf 16644137080) (lf 7453340383171314171946) (lf 1302663)) (node (lf 11585104751532957909034) (lf 126456051843126) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564270233) (lf 9371972912422530613306) (lf 14564270233) (lf 14564270233)) (node (lf 1711434936395595868) (lf 1130507971483648042) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 50031738740763) (lf 1026922976333217803) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 1026915279751774252) (lf 15235342531) (lf 15235342531)) (node (lf 17114587343) (lf 9371981929517390020684) (lf 17114587343) (lf 17114587343)) (node (lf 3277083) (lf 138003608305758) (lf 3277083) (lf 3277083))) (node (node (lf 1026915284114751620) (lf 123152416636939) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 900819985864507444) (lf 119310502109321) (lf 119310502109321)) (node (lf 1071983720075411622) (lf 1103472077786349576) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457357) (lf 8781316788803793485836) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 83572212269080) (lf 108858631045142) (lf 188423)) (node (lf 1369121227842879504) (lf 954846691000483864) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 51132995510293) (lf 8412670160794827784246) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 16845176854) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 100064618266676) (lf 107764488405060) (lf 10403094675)) (node (lf 1548461) (lf 119860189937736) (lf 1548461) (lf 1548461)) (node (lf 104576584825608357357961242) (lf 8486457146985404858440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529118) (lf 1130512369932877872) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1279072873453092876) (lf 1008916277022687304) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125907840311491) (lf 7527109346167288709164) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 1026937270387376212) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 891787497707847688) (lf 3195179) (lf 3195179))) (node (node (lf 1400875) (lf 1117019160485757030) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 1035937872303685684) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 58830516477995) (lf 1130514566271811592) (lf 58830516477995) (lf 58830516477995)) (node (lf 3277151) (lf 828755799320117260) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286727) (lf 3391851) (lf 7969732111551181389844) (lf 286727)) (node (lf 59926403964941) (lf 136349643374616) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 1026940568519524404) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324327) (lf 1130507969470382092) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 106507) (lf 1105972) (lf 828755800930730020) (lf 106507)) (node (lf 11363716796102272647188) (lf 112161729380396) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16577716441) (lf 1144014369366818870) (lf 16577716441) (lf 16577716441)) (node (lf 2089207) (lf 1130500274499485732) (lf 2089207) (lf 2089207))) (node (node (lf 30238247673875) (lf 136348770959412) (lf 30238247673875) (lf 30238247673875)) (node (lf 140200551866551) (lf 136353669906516) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321749) (lf 9150620998433449492552) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 1130514569895690302) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1144026464867303500) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 918828889097732140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820260036) (lf 1026943867457142880) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359031) (lf 999900281473581064) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3375481) (lf 7305793440084505690132) (lf 1204363)) (node (lf 8707709976289488486540) (lf 1035911484024455192) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695949) (lf 139646433312820) (lf 1695949) (lf 1695949)) (node (lf 958563) (lf 1103486372243030036) (lf 958563) (lf 958563))) (node (node (lf 112159649513604) (lf 15033171979) (lf 7969876236634862157862) (lf 112159649513604)) (node (lf 1107986675685277862) (lf 15301640244) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526963769417) (lf 8043735281518988918842) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056315) (lf 1130507971215212582) (lf 2056315) (lf 2056315))) (node (node (lf 101715094446217) (lf 1026920777309929483) (lf 101715094446217) (lf 101715094446217)) (node (lf 104466222612656) (lf 139653278580836) (lf 104466222612656) (lf 104466222612656)) (node (lf 69825364451359) (lf 9371927886321861476428) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293455) (lf 1130525565549002822) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 1008926172627337306) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 1008900881645305900) (lf 57730333745221) (lf 57730333745221)) (node (lf 65427854647335) (lf 138000521404464) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162439) (lf 6051198665889813790732) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 909818389160312854) (lf 10000343173)) (node (lf 12819243183) (lf 8486403077401597247512) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 8486403093894271664182) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 134701985955862) (lf 2007251) (lf 2007251))) (node (node (lf 1695903) (lf 837764092583575559) (lf 8191264189316566958122) (lf 1695903)) (node (lf 103916399648923) (lf 109963645616186) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762026697) (lf 9372062984415078187066) (lf 136903762026697) (lf 136903762026697)) (node (lf 2007277) (lf 1103500667370799146) (lf 2007277) (lf 2007277))) (node (node (lf 120409073901723) (lf 1116994971229945914) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 1144008871808237612) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 8265123246295321624660) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440925) (lf 7305541231908302716936) (lf 3440925) (lf 3440925))) (node (node (lf 56628540203047) (lf 1144037459715145824) (lf 56628540203047) (lf 56628540203047)) (node (lf 50032947060803) (lf 1026920777309929524) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500755045) (lf 1103475376321282056) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 6272586616372495335436) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 954846692946640920) (lf 7453223280784909303834) (lf 1368199)) (node (lf 1450159) (lf 9371927857734559154200) (lf 1450159) (lf 1450159)) (node (lf 102762974726246480931749908) (lf 8412697182392592056374) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958517) (lf 765696606900404250) (lf 958517) (lf 958517))) (node (node (lf 14161240211) (lf 109955995041803) (lf 118759604682840) (lf 14161240211)) (node (lf 69823216705591) (lf 13422641224) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350171) (lf 8265123239698251857992) (lf 122610379350171) (lf 122610379350171)) (node (lf 1148555360443678942) (lf 1130525564072607792) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 4228112411) (lf 109958276907019) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 9150422824656682041388) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 9371981933915436531796) (lf 15504023779) (lf 15504023779)) (node (lf 3326251) (lf 7305604282303086018568) (lf 3326251) (lf 3326251))) (node (node (lf 90068884478223274941366282) (lf 139646433312779) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 954875276826345524) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288167125515646877738) (lf 134699302060040) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408225) (lf 765688909446594572) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3539307) (lf 7010528441314304147476) (lf 286739)) (node (lf 11068532859376786292748) (lf 7822194189957278826520) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449862223) (lf 1026943867054456884) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538449985582) (lf 1103500665357533196) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1155211) (lf 12214951990) (lf 765702103586127908) (lf 1155211)) (node (lf 34638307680279) (lf 125355869110316) (lf 34638307680279) (lf 34638307680279)) (node (lf 122060287918278) (lf 8265042167208377647162) (lf 122060287918278) (lf 122060287918278)) (node (lf 2023607) (lf 1130507971080994852) (lf 2023607) (lf 2023607))) (node (node (lf 10256632915856673923078) (lf 837769595577647158) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200551833759) (lf 126458467762266) (lf 140200551833759) (lf 140200551833759)) (node (lf 761941) (lf 9372062992111659581512) (lf 761941) (lf 761941)) (node (lf 3227913) (lf 138001460822078) (lf 3227913) (lf 3227913))) (node (node (lf 3422904355) (lf 1008922874092453972) (lf 3422904355) (lf 3422904355)) (node (lf 13490512067) (lf 8265096202707324796972) (lf 13490512067) (lf 13490512067)) (node (lf 1099008066820014244) (lf 9371981940512506298464) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391803) (lf 7969849198544423469064) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3473785) (lf 7453376399873705295892) (lf 1597587)) (node (lf 3288719403) (lf 7379517368183718068248) (lf 3288719403) (lf 3288719403)) (node (lf 1679561) (lf 8043618185729653817398) (lf 1679561) (lf 1679561)) (node (lf 974931) (lf 1130514567077117972) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 15301959780) (lf 8191264187117543702566) (lf 647185)) (node (lf 16711622839) (lf 17046683700) (lf 16711622839) (lf 16711622839)) (node (lf 15101272277) (lf 8265123232001670463546) (lf 15101272277) (lf 15101272277)) (node (lf 1007675) (lf 1130514568285077542) (lf 1007675) (lf 1007675))) (node (node (lf 14563877001) (lf 100064887128118) (lf 14563877001) (lf 14563877001)) (node (lf 5570650179) (lf 16643981418) (lf 5570650179) (lf 5570650179)) (node (lf 140202833862875) (lf 9150593979034708475980) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 1130522267282505802) (lf 3227927) (lf 3227927))) (node (node (lf 10773132750418740527108) (lf 119853881704459) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512069) (lf 1026915280154820652) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526567) (lf 138004682154094) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 828743704692031500) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 909823886718533654) (lf 11074117765)) (node (lf 16040452267) (lf 8265060162915189489688) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 7822338321638029361206) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 138001460477974) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1008900883859898412) (lf 101166881767472) (lf 3288473613)) (node (lf 102816351084699) (lf 123157785346106) (lf 102816351084699) (lf 102816351084699)) (node (lf 9150593986187708924056) (lf 8412634141893413404744) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1941693) (lf 1130534359763107882) (lf 1941693) (lf 1941693))) (node (node (lf 981886983952621706) (lf 1144016569262653498) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 55530505183301) (lf 8043600165833586163756) (lf 55530505183301) (lf 55530505183301)) (node (lf 193520556802136) (lf 9150566961834990714964) (lf 193520556802136) (lf 193520556802136)) (node (lf 3227941) (lf 7231790284410349322248) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120685952352403462) (lf 125353386131556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 900822184887795764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621353597059760200) (lf 134702523547656) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539285) (lf 693631315408535564) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40133852274697) (lf 981868290979348504) (lf 828755800259641370) (lf 40133852274697)) (node (lf 3959857203) (lf 9150593950447406153752) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 8412724203990356328502) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 1130507970409906202) (lf 2023543) (lf 2023543))) (node (node (lf 3556974613) (lf 116553870114827) (lf 891817186803892286) (lf 3556974613)) (node (lf 11732696719070564040734) (lf 119860458373196) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 122610245001371) (lf 9150566955237920948296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 138001461477438) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 1144024265844047944) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 8043681230626878980140) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 8412724223781565628506) (lf 15504007331) (lf 15504007331)) (node (lf 3506477) (lf 828753600028393480) (lf 3506477) (lf 3506477))) (node (node (lf 102815948431523) (lf 94568200896536) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124504285601103884) (lf 1035940071326974004) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315742797) (lf 1130484879725854732) (lf 7315742797) (lf 7315742797)) (node (lf 3375461) (lf 909828289194442764) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 7969786154746709934100) (lf 1106053)) (node (lf 97318390292621) (lf 9371720692151699734552) (lf 97318390292621) (lf 97318390292621)) (node (lf 1958095) (lf 1144037459110920244) (lf 1958095) (lf 1958095)) (node (lf 16040911023) (lf 1103472078591655956) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 13422878792) (lf 101166076461092) (lf 1155085)) (node (lf 11437512784544503578662) (lf 139649520484396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254830104774) (lf 9150485882748046737466) (lf 135254830104774) (lf 135254830104774)) (node (lf 1693419988264583272) (lf 1130525563267301412) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 48929945346069) (lf 918834388870463542) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 125359358771296) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 8486457149184428113996) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 1130514570298343492) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 116557293109332) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 9150539918246993887276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616135) (lf 9371981942711529554020) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522875) (lf 7969885227341442498568) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3219847) (lf 7969903248337021779988) (lf 872488965)) (node (lf 3154468903) (lf 7379535382582227583000) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 837769593363054646) (lf 1728595) (lf 1728595)) (node (lf 1007667) (lf 134700107366420) (lf 1007667) (lf 1007667))) (node (node (lf 81605370723245044590002182) (lf 1106026) (lf 792726999885283370) (lf 81605370723245044590002182)) (node (lf 1531963) (lf 116560447045686) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 9371927876426256826426) (lf 15101272265) (lf 15101272265)) (node (lf 1007725) (lf 1130534359494672422) (lf 1007725) (lf 1007725))) (node (node (lf 1269787) (lf 954865384644313146) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 918828887084269612) (lf 14161584323) (lf 14161584323)) (node (lf 14967070927) (lf 9150611993433217990732) (lf 14967070927) (lf 14967070927)) (node (lf 3408153) (lf 1130534361910591562) (lf 3408153) (lf 3408153))) (node (node (lf 94569074278532) (lf 1144034161448697946) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512009) (lf 1116987273641803820) (lf 13490512009) (lf 13490512009)) (node (lf 131407143297191) (lf 1130484879457419272) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 7453151215494289850380) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221798021) (lf 10200743947) (lf 12348882966) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 8043735262827291246616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369429) (lf 918834386655871030) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056371) (lf 138002265882646) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 94567328989228) (lf 891809490222497840) (lf 1812111379)) (node (lf 9224218816401005428890) (lf 136351925076026) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909905947) (lf 9371864833728054919240) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826975227999) (lf 1130507971886301232) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6241345549) (lf 954873081225707592) (lf 6241345549) (lf 6241345549)) (node (lf 97926090784102505085681668) (lf 819749697295401004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321433) (lf 1008922871877861460) (lf 15101321433) (lf 15101321433)) (node (lf 3260711) (lf 8191020976244990836744) (lf 3260711) (lf 3260711))) (node (node (lf 1035923583015338118) (lf 1117018059967332363) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 954873077803057204) (lf 120410416455883) (lf 120410416455883)) (node (lf 59930564976683) (lf 1103489669972656136) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473755) (lf 7969732107153134878732) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740205143286557491204) (lf 83571944275992) (lf 7453277323980437848090) (lf 9740205143286557491204)) (node (lf 12550856883) (lf 1035911484293300248) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 9371954895824997842998) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800679) (lf 1130522264061280282) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108257235091) (lf 123154631229492) (lf 972886378143219782) (lf 117108257235091)) (node (lf 12819325087) (lf 13691076684) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 1008916274808094792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 138002266783818) (lf 3227907) (lf 3227907))) (node (node (lf 12819095707) (lf 1026932874287022156) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 900814490588217388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 1026940568922259546) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 828755799051681800) (lf 3244337) (lf 3244337))) (node (node (lf 837764100167843978) (lf 109961363914776) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121509793849485) (lf 981901273039798324) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315497005) (lf 1130493675819008012) (lf 7315497005) (lf 7315497005)) (node (lf 3506533) (lf 909804097522712588) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 81370839957524) (lf 155653)) (node (lf 59926672416811) (lf 125354526933016) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 1117009263874179124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1130500272888872972) (lf 15906676909) (lf 15906676909))) (node (node (lf 900803497552822404) (lf 1143997876691730443) (lf 7453340374375221149722) (lf 900803497552822404)) (node (lf 837769598262853778) (lf 100067101294636) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834291348) (lf 1035927976967716918) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2040055) (lf 1103475378200330276) (lf 2040055) (lf 2040055))) (node (node (lf 954846693886673028) (lf 7113965579) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325167) (lf 125358553464916) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 9150611991234194735176) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 1103489673596534846) (lf 3326211) (lf 3326211))) (node (node (lf 1843359) (lf 1117004866834595916) (lf 1843359) (lf 1843359)) (node (lf 1630279) (lf 8265060173910305767468) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 1117012562409242714) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473717) (lf 891813890416492552) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1204359) (lf 3424627) (lf 7305766418486741418004) (lf 1204359)) (node (lf 6936768500368374268044) (lf 981868287690702872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 126450951569460) (lf 16040714439) (lf 16040714439)) (node (lf 1941681) (lf 1130500273425743892) (lf 1941681) (lf 1941681))) (node (node (lf 81000834017446539126980612) (lf 14228217940) (lf 909828290939273254) (lf 81000834017446539126980612)) (node (lf 855785096552530086) (lf 14227767348) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526426865737) (lf 918836585679126586) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905708437688) (lf 1130500274633703462) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10268876937) (lf 981884783653765174) (lf 10268876937) (lf 10268876937)) (node (lf 1548473) (lf 126459138850916) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 8412697194487219961932) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 1130534361507938372) (lf 3211535) (lf 3211535))) (node (node (lf 12013887651) (lf 1144030862041055243) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 981879283881033772) (lf 57730333745223) (lf 57730333745223)) (node (lf 56631493189671) (lf 1144050653250650218) (lf 56631493189671) (lf 56631493189671)) (node (lf 3350935) (lf 972852293282758664) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 909811792090447894) (lf 2483134469)) (node (lf 7449600047) (lf 7822320290746845429784) (lf 7449600047) (lf 7449600047)) (node (lf 6107586579) (lf 8043681236124437119030) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 134701314785302) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 17046683659) (lf 7453367404769078444074) (lf 1433735)) (node (lf 11585104751532957909018) (lf 12214681654) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711884953) (lf 1035930175990972474) (lf 16711884953) (lf 16711884953)) (node (lf 2056429) (lf 1130512369530224682) (lf 2056429) (lf 2056429))) (node (node (lf 85232590957989897410068490) (lf 102263641948218) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 1035922479140732972) (lf 14161633475) (lf 14161633475)) (node (lf 17114587295) (lf 1117004865827848268) (lf 17114587295) (lf 17114587295)) (node (lf 3293467) (lf 1130534363252768862) (lf 3293467) (lf 3293467))) (node (node (lf 125355869642884) (lf 123154631311456) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270217) (lf 918834384642424884) (lf 14564270217) (lf 14564270217)) (node (lf 1108012517094375590) (lf 1130493675550572552) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490125) (lf 765688905285681164) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 819738704125280280) (lf 118754235842582) (lf 319495)) (node (lf 167129056133136) (lf 9150539907251877609496) (lf 167129056133136) (lf 167129056133136)) (node (lf 102762974726248130400632900) (lf 8486457137089800208438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991349) (lf 138004682096662) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 100059182432267) (lf 972886383511928902) (lf 12013707411)) (node (lf 1564735) (lf 123158724870216) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 954873079279550536) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529086) (lf 1130514568956166192) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 156136825323532) (lf 1026930675263766600) (lf 156136825323532) (lf 156136825323532)) (node (lf 125908377182403) (lf 8043618180232095678508) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 9150611997831264501844) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 909801896485765128) (lf 3244331) (lf 3244331))) (node (node (lf 58827831877675) (lf 1144040758250029158) (lf 58827831877675) (lf 58827831877675)) (node (lf 981896882577490058) (lf 109958276907060) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288176133265261609034) (lf 1103500665089097736) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 7010528436916257636364) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3441003) (lf 7010510426915794632724) (lf 155659)) (node (lf 26941055082509) (lf 139648178307096) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 119853881704500) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324303) (lf 1103490769752735756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 221195) (lf 425995) (lf 7010528450110397169700) (lf 221195)) (node (lf 1387172460461588500) (lf 116559775957036) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16577667271) (lf 7527172404258653405242) (lf 16577667271) (lf 16577667271)) (node (lf 17114783927) (lf 134702523777060) (lf 17114783927) (lf 17114783927))) (node (node (lf 84022336846697872777953286) (lf 139646432870411) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551866543) (lf 139652204838996) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321741) (lf 9371981927318366765128) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 1103500668712976446) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 981901276059746388) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 9150503889449974857772) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1099008066820260004) (lf 9150612004428334268512) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408183) (lf 101164197412872) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3408249) (lf 7453367392674450538516) (lf 1335435)) (node (lf 8707709974640019669132) (lf 1116976278525083672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695945) (lf 1144050653250650164) (lf 1695945) (lf 1695945)) (node (lf 958547) (lf 1130507970007253012) (lf 958547) (lf 958547))) (node (node (lf 918828891447050372) (lf 15033524320) (lf 7969885243834116915238) (lf 918828891447050372)) (node (lf 1107989974287311014) (lf 15435874356) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332287234073) (lf 8265096210403906191418) (lf 53332287234073) (lf 53332287234073)) (node (lf 1040507) (lf 1103489671985922086) (lf 1040507) (lf 1040507))) (node (node (lf 119307280490633) (lf 1035927978913873974) (lf 119307280490633) (lf 119307280490633)) (node (lf 1597507) (lf 15435907174) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756454942) (lf 8412724216084984234060) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326223) (lf 134703462809670) (lf 3326223) (lf 3326223))) (node (node (lf 29140078338083) (lf 1026940568519524363) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166948361) (lf 9150593961442522431532) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214782563847118798918) (lf 138001460928574) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 6124985642184786214924) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 101166478606358) (lf 11074084997)) (node (lf 16040468655) (lf 9150485864056349065240) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 900819988146356278) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 138000520839190) (lf 2007219) (lf 2007219))) (node (node (lf 1695919) (lf 900814488306286599) (lf 909820590197129258) (lf 1695919)) (node (lf 103916399583387) (lf 112162668904506) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311307448473) (lf 7822338331533634011208) (lf 119311307448473) (lf 119311307448473)) (node (lf 2007261) (lf 1130522265135022122) (lf 2007261) (lf 2007261))) (node (node (lf 120409073868947) (lf 1116994970222805003) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530505150531) (lf 7379517379178834346028) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401457348696) (lf 8412697198885266473044) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490077) (lf 7453115184498247565320) (lf 3490077) (lf 3490077))) (node (node (lf 10846928735012479320070) (lf 1144037459110920203) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979623499) (lf 1035927976698888244) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731273498697) (lf 1130496974085505032) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424597) (lf 6493947545257412608012) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1630343) (lf 954846689523597323) (lf 6272640667264605274138) (lf 1630343)) (node (lf 1450157) (lf 8412724187497681911832) (lf 1450157) (lf 1450157)) (node (lf 102762974726248130400518164) (lf 8486484158687564480566) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2040053) (lf 1130496975293464602) (lf 2040053) (lf 2040053))) (node (node (lf 945853788618653843) (lf 112159246352436) (lf 130854232637544) (lf 945853788618653843)) (node (lf 69823216705567) (lf 136352864600136) (lf 69823216705567) (lf 69823216705567)) (node (lf 121510733439179) (lf 8412697192288196706376) (lf 121510733439179) (lf 121510733439179)) (node (lf 1148555360443678910) (lf 134701986414640) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6375596059) (lf 109960491778120) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 9371783753541599313964) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 1117009263874359380) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 7453178234893030866952) (lf 3375405) (lf 3375405))) (node (node (lf 90068884532267570048622602) (lf 139647305891946) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12249124504285601153092) (lf 981896874993221684) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 109412288176132714901618730) (lf 137997836943368) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3440993) (lf 7969786150348663422988) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548883) (lf 3162479) (lf 7453250299084138692628) (lf 548883)) (node (lf 11068532857727317475340) (lf 8264916047727113371672) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695947) (lf 1035951066443415604) (lf 1695947) (lf 1695947)) (node (lf 13503584176538181550126) (lf 1130525561656688652) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269899) (lf 12482723847) (lf 7969786163542802956324) (lf 1269899)) (node (lf 34638307581975) (lf 126455380754476) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830153938) (lf 8412616119798322495546) (lf 135254830153938) (lf 135254830153938)) (node (lf 2039929) (lf 1103490771363348516) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 900819990092513334) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9371806279240076607646) (lf 14630600794) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 761933) (lf 8043735291414593568844) (lf 761933) (lf 761933)) (node (lf 3260681) (lf 1130534361105285182) (lf 3260681) (lf 3260681))) (node (node (lf 6644129827) (lf 1026937272333533268) (lf 6644129827) (lf 6644129827)) (node (lf 15503794375) (lf 8412670155297269645356) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 1117015860944126048) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 7305793433487435923464) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3506553) (lf 7969885233938512265236) (lf 1597603)) (node (lf 3288719399) (lf 7822239225953552613400) (lf 3288719399) (lf 3288719399)) (node (lf 1843405) (lf 8264979114614571089974) (lf 1843405) (lf 1843405)) (node (lf 974899) (lf 1103500665894404116) (lf 974899) (lf 974899))) (node (node (lf 385055) (lf 15436144742) (lf 972868785957175334) (lf 385055)) (node (lf 136901614297241) (lf 102266795671606) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368585) (lf 8412697184591615311930) (lf 14564368585) (lf 14564368585)) (node (lf 2089211) (lf 1103500667102363686) (lf 2089211) (lf 2089211))) (node (node (lf 14564139161) (lf 1116992772206690358) (lf 14564139161) (lf 14564139161)) (node (lf 6644392003) (lf 17046683754) (lf 6644392003) (lf 6644392003)) (node (lf 17114603743) (lf 9371954907919625748556) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 1130525565817438282) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414894044026257412) (lf 119856096428122) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 119310502125765) (lf 9150611975841031946284) (lf 119310502125765) (lf 119310502125765)) (node (lf 127008828350631) (lf 1103458883646619656) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342663) (lf 7010429357724455305228) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 96764002959382) (lf 13221601413)) (node (lf 12819226791) (lf 8412634115505134338072) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 8265060179407863906358) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 134703328296982) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 1026915282100977708) (lf 1071957878195994672) (lf 3288473609)) (node (lf 9224227824150620029098) (lf 125356808634426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 8486421118188385828936) (lf 1794139) (lf 1794139)) (node (lf 1810621) (lf 134702523875376) (lf 1810621) (lf 1810621))) (node (node (lf 981886983751221386) (lf 918844280247222279) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042054213) (lf 8264961094718503436332) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321437) (lf 9371927890719907987540) (lf 15101321437) (lf 15101321437)) (node (lf 3162407) (lf 7305577260705321746440) (lf 3162407) (lf 3162407))) (node (node (lf 127005875298467) (lf 125351439925259) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 1008908577555300404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621361843598295112) (lf 138001058430984) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3359067) (lf 6272631652368769122316) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9739988966106397196292) (lf 1008889888475185176) (lf 7010528444612839030810) (lf 9739988966106397196292)) (node (lf 3959873587) (lf 9371954879332323426328) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237829) (lf 8486511180285328752694) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523817079) (lf 1130511268944838682) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704458261) (lf 116557561364532) (lf 7969885260326791331908) (lf 5704458261)) (node (lf 96114251522628260181950494) (lf 123158993305676) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 120410684874907) (lf 9371927884122838220872) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 134703329247300) (lf 3187075) (lf 3187075))) (node (node (lf 1302683) (lf 954875280517398604) (lf 1302683) (lf 1302683)) (node (lf 125907840311429) (lf 8265042159511796252716) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 8486511200076538052698) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522861) (lf 7305658325498614562824) (lf 3522861) (lf 3522861))) (node (node (lf 102816082649251) (lf 10200973336) (lf 102816082649251) (lf 102816082649251)) (node (lf 13758980293) (lf 112157300195380) (lf 13758980293) (lf 13758980293)) (node (lf 7315742765) (lf 137998104707084) (lf 7315742765) (lf 7315742765)) (node (lf 3391845) (lf 101164465848332) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 891813891221798932) (lf 1138821)) (node (lf 103915460059301) (lf 819738698689445912) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 1035953265466703924) (lf 13893198023) (lf 13893198023)) (node (lf 17114718415) (lf 738671711003901972) (lf 17114718415) (lf 17114718415))) (node (node (lf 24740152582149) (lf 13422362635) (lf 1071957877390688292) (lf 24740152582149)) (node (lf 11437512784544503578646) (lf 12214255668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 9371846811632964010042) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 134701181108260) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48929945346057) (lf 954863185621057590) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819308721) (lf 126458870415456) (lf 12819308721) (lf 12819308721)) (node (lf 15101305045) (lf 954875278302806092) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 1103500669115629636) (lf 3195149) (lf 3195149))) (node (node (lf 15235063971) (lf 116555346771979) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 9371900847131911159852) (lf 1646665) (lf 1646665)) (node (lf 61029942616103) (lf 1117018059967381604) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211583) (lf 891787499989942280) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 972858890352525332) (lf 1409359877)) (node (lf 4228243499) (lf 7527109335172172431384) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 9150422830154240180278) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 137998642249748) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 1138794) (lf 909828291207708714) (lf 1302667)) (node (lf 34638576115739) (lf 119858981978166) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711950553) (lf 8412724206189379584058) (lf 16711950553) (lf 16711950553)) (node (lf 1007709) (lf 1103478677137915946) (lf 1007709) (lf 1007709))) (node (node (lf 3959644179) (lf 954865381221548043) (lf 3959644179) (lf 3959644179)) (node (lf 15235326147) (lf 954857684640104492) (lf 15235326147) (lf 15235326147)) (node (lf 17114587355) (lf 9371972922318135263308) (lf 17114587355) (lf 17114587355)) (node (lf 3490073) (lf 134704670769240) (lf 3490073) (lf 3490073))) (node (node (lf 125355869642914) (lf 1026943869403299936) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125705) (lf 1144008871808679980) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805189808295) (lf 134699301388296) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375437) (lf 7969660049559096819724) (lf 3375437) (lf 3375437)))) (node (node (node (lf 7231862348606289805445) (lf 10201686040) (lf 909831583300042774) (lf 7231862348606289805445)) (node (lf 1450033) (lf 8265096191712208519192) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 9150503894947532996662) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859795) (lf 134704670638102) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 909831590682116158) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 139650460008506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909840411) (lf 8043735289215570313288) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826975227967) (lf 1103489672657010736) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1279072873453092876) (lf 954873077803057163) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111478853827) (lf 9150404810258172526636) (lf 117111478853827) (lf 117111478853827)) (node (lf 1843423) (lf 9150593983432754987092) (lf 1843423) (lf 1843423)) (node (lf 3309863) (lf 666607518621007880) (lf 3309863) (lf 3309863))) (node (node (lf 1035927981061849222) (lf 1117018061242564708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 981894675969933364) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076801099) (lf 1130511267736879112) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490139) (lf 738667311682322444) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205143287027277830) (lf 83569997447179) (lf 882806692369694746) (lf 9740205143287027277830)) (node (lf 12282388643) (lf 9150620972045170425880) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406084) (lf 8486529194683838267446) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 1130525562596212762) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235077) (lf 125353386082356) (lf 972888577166475338) (lf 117108257235077)) (node (lf 17114325179) (lf 136353133035596) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 9150593976835685220424) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3252619) (lf 134704671424600) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 1026932871938015243) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 9150485875051465343020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930162274341) (lf 9150612001129799385178) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309873) (lf 7305676339897124077576) (lf 3309873) (lf 3309873))) (node (node (lf 837765199679471754) (lf 112160387203096) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832738501) (lf 1008922871206674484) (lf 14832738501) (lf 14832738501)) (node (lf 1941733) (lf 1130494775330652172) (lf 1941733) (lf 1941733)) (node (lf 3539301) (lf 101165002047508) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 7453178241490100633620) (lf 286725)) (node (lf 24741897609229) (lf 126454038577176) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 1144030862041055284) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 134702523580428) (lf 15906480301) (lf 15906480301))) (node (node (lf 109961364447366) (lf 11543085067) (lf 6272640672762163413028) (lf 109961364447366)) (node (lf 1387172460461703204) (lf 102266124582956) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14564352199) (lf 9371981917422762115126) (lf 14564352199) (lf 14564352199)) (node (lf 16712130743) (lf 1130496975964553252) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558232961156) (lf 136348502523956) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325151) (lf 126458065109076) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 9371972920119112007752) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 1130511271360757822) (lf 3350935) (lf 3350935))) (node (node (lf 1843353) (lf 1117004865827602443) (lf 1843353) (lf 1843353)) (node (lf 56629748359235) (lf 8412634126500250615852) (lf 56629748359235) (lf 56629748359235)) (node (lf 125909316706469) (lf 1144034160576118874) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506485) (lf 909828288926007304) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335431) (lf 3473779) (lf 7453340371076686266388) (lf 1335431)) (node (lf 8707709976289488486564) (lf 1008889885857579032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 1117019159478976564) (lf 16040845519) (lf 16040845519)) (node (lf 15973843120) (lf 134702523645972) (lf 15973843120) (lf 15973843120))) (node (node (lf 112711552835717) (lf 14630871130) (lf 101166210678822) (lf 112711552835717)) (node (lf 9076653869361651925158) (lf 14630469684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 9150503897146556252218) (lf 48933972287513) (lf 48933972287513)) (node (lf 1121531563521802424) (lf 138001058676774) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416393365) (lf 1008906381418037302) (lf 12416393365) (lf 12416393365)) (node (lf 1548465) (lf 15301689444) (lf 1548465) (lf 1548465)) (node (lf 69825498701915) (lf 8486484170782192386124) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 1130514570432561222) (lf 3244303) (lf 3244303))) (node (node (lf 15235113123) (lf 1144030862913814612) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 9371927868729675431980) (lf 48933166964745) (lf 48933166964745)) (node (lf 65428391780391) (lf 134700107522068) (lf 65428391780391) (lf 65428391780391)) (node (lf 3547567) (lf 666609712141336588) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 765702099425329174) (lf 4630814725)) (node (lf 11879702699) (lf 8265042148516679974936) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 8265042165009354391606) (lf 1745107) (lf 1745107)) (node (lf 2056437) (lf 137999849668630) (lf 2056437) (lf 2056437))) (node (node (lf 1695879) (lf 94561490010123) (lf 7453376411968333201450) (lf 1695879)) (node (lf 11585104749883086422042) (lf 136351656640566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709622493385) (lf 9371981919621785370682) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056413) (lf 1103492970789290026) (lf 2056413) (lf 2056413))) (node (node (lf 102815008776339) (lf 102261695397899) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235375299) (lf 94565113954348) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161129118) (lf 1144026463994724428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375389) (lf 5460866824533992112136) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 1117015861950873696) (lf 1368103) (lf 1368103)) (node (lf 972888033719779464) (lf 954863182198259764) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1108016365720617126) (lf 1103473177297993736) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539277) (lf 909804095509020684) (lf 3539277) (lf 3539277)))) (node (node (node (lf 581639) (lf 819738698689216523) (lf 6272631660065350516762) (lf 581639)) (node (lf 167129056116752) (lf 9371900836136794882072) (lf 167129056116752) (lf 167129056116752)) (node (lf 102762974726248130400632852) (lf 954863183674900534) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958565) (lf 1130493676758532122) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 102258474123275) (lf 108864000032838) (lf 14161191059)) (node (lf 34638576148527) (lf 125357748158536) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584816600607743361050) (lf 9150539933640156676168) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902398014) (lf 1103500667773452336) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302559) (lf 1026930675532202056) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 8264979109117012951084) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181475939) (lf 9371972926716181774420) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 972852292208476168) (lf 3260715) (lf 3260715))) (node (node (lf 58827831861283) (lf 1144040758518464614) (lf 58827831861283) (lf 58827831861283)) (node (lf 981897982089117834) (lf 1117002666804314164) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 109412288176133265261609002) (lf 1130522262853320712) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342687) (lf 7453250294686092181516) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 7453232284685629177876) (lf 286731)) (node (lf 59926672416805) (lf 774702702281457688) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 1117012562409111604) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324271) (lf 1130512367516958732) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 352267) (lf 1138740) (lf 7453250307880231714852) (lf 352267)) (node (lf 1499191) (lf 119858310889516) (lf 1499191) (lf 1499191)) (node (lf 14967005383) (lf 7822320309438543102010) (lf 14967005383) (lf 14967005383)) (node (lf 2023655) (lf 101166076616740) (lf 2023655) (lf 2023655))) (node (node (lf 10256524826167014998022) (lf 837769590141796359) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200551866527) (lf 123159932829786) (lf 140200551866527) (lf 140200551866527)) (node (lf 794717) (lf 1117002666804592712) (lf 794717) (lf 794717)) (node (lf 3178761) (lf 1130525565012131902) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 981901276328181844) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347334) (lf 9371864818334892130348) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1099004218327990436) (lf 9371972933313251541088) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522871) (lf 7305766411889671651336) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3424633) (lf 7969876226739257507860) (lf 1597579)) (node (lf 8707709976289488437388) (lf 1143997876691959832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843407) (lf 7379535399074901999670) (lf 1843407) (lf 1843407)) (node (lf 1007735) (lf 1103489670777962516) (lf 1007735) (lf 1007735))) (node (node (lf 112161729912970) (lf 15301927012) (lf 891803992664358950) (lf 112161729912970)) (node (lf 1107989974220161190) (lf 868404) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769369) (lf 8412670162993851039802) (lf 66526963769369) (lf 66526963769369)) (node (lf 1007723) (lf 1130511269750145062) (lf 1007723) (lf 1007723))) (node (node (lf 119309428007061) (lf 100064618692662) (lf 119309428007061) (lf 119309428007061)) (node (lf 4765294659) (lf 136354877866086) (lf 4765294659) (lf 4765294659)) (node (lf 12913288357382577569822) (lf 8486511192379956658252) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162391) (lf 138001997692998) (lf 3162391) (lf 3162391))) (node (node (lf 55528894275619) (lf 1035947770123173978) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259970569) (lf 9371954890327439704108) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798886) (lf 138002266234954) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 6272559594774731063308) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 909820588183601174) (lf 13221568645)) (node (lf 11745452199) (lf 9371846792941266337816) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 9150485880549023481910) (lf 1794259) (lf 1794259)) (node (lf 2056439) (lf 16443179030) (lf 2056439) (lf 2056439))) (node (node (lf 927837191354269830) (lf 900814492534374444) (lf 8781559999676346351658) (lf 927837191354269830)) (node (lf 105015911276715) (lf 116560715481146) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762026649) (lf 8043699260418551283784) (lf 136903762026649) (lf 136903762026649)) (node (lf 2007229) (lf 1130525563669954602) (lf 2007229) (lf 2007229))) (node (node (lf 837756402512576650) (lf 1116994971498381370) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55531042021443) (lf 7527091331768779194412) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556818524) (lf 8486484175180238897236) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522845) (lf 6124985639985762959368) (lf 3522845) (lf 3522845))) (node (node (lf 10847144907794593103878) (lf 1144037459983581280) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 1116992771199516724) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500755017) (lf 1103478674856214536) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473749) (lf 828747003226963980) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122313) (lf 954846693215076376) (lf 828753601236353050) (lf 1122313)) (node (lf 1466419) (lf 8486511163792654336024) (lf 1466419) (lf 1466419)) (node (lf 121510599237843) (lf 981884781439172662) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007269) (lf 1130500273828397082) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 112155286732811) (lf 7969876249829001691198) (lf 1220629)) (node (lf 11732412989545260630046) (lf 139651399532616) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 121510733373595) (lf 8486484168583169130568) (lf 121510733373595) (lf 121510733373595)) (node (lf 1148555360443547838) (lf 138000521297968) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 4228112407) (lf 1117002667811340360) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 7527172396562072010796) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 1144030862041235540) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 828752500516749320) (lf 3391789) (lf 3391789))) (node (node (lf 90068884532267569981440010) (lf 1144050653854679160) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124504285601153036) (lf 1008918473160097844) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941613) (lf 1130534357481406472) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 792710507210866700) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3244399) (lf 7969759133148945661972) (lf 548899)) (node (lf 11068532859376786243596) (lf 8486276976612030644248) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695943) (lf 123152416636980) (lf 1695943) (lf 1695943)) (node (lf 17114718439) (lf 1130534357749841932) (lf 17114718439) (lf 17114718439))) (node (node (lf 1400971) (lf 12482723851) (lf 792723701350400036) (lf 1400971)) (node (lf 65425170161703) (lf 11543593004) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254427451590) (lf 8486403096093294919738) (lf 135254427451590) (lf 135254427451590)) (node (lf 66528440295513) (lf 1130514568150859812) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1253401) (lf 900819990360948790) (lf 1253401) (lf 1253401)) (node (lf 12819341497) (lf 136354072559706) (lf 12819341497) (lf 12819341497)) (node (lf 15101305051) (lf 8265096220299510841420) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 1103490773510832196) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 1026937269984591883) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 8486457131592242069548) (lf 15503777987) (lf 15503777987)) (node (lf 57731273482279) (lf 1144037459111002208) (lf 57731273482279) (lf 57731273482279)) (node (lf 3473723) (lf 7969876220142187741192) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 8191246162823429537812) (lf 7158066364012550996100)) (node (lf 4228259887) (lf 8043600154838469885976) (lf 4228259887) (lf 4228259887)) (node (lf 1843401) (lf 8412553067204515938358) (lf 1843401) (lf 1843401)) (node (lf 1007715) (lf 1103503964429336596) (lf 1007715) (lf 1007715))) (node (node (lf 647199) (lf 15435874315) (lf 7453277332776530870314) (lf 647199)) (node (lf 16711622809) (lf 109963377180726) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 8486484160886587736122) (lf 16711885013) (lf 16711885013)) (node (lf 2056411) (lf 1130522264866586662) (lf 2056411) (lf 2056411))) (node (node (lf 119309428007049) (lf 1144014369366392843) (lf 119309428007049) (lf 119309428007049)) (node (lf 13356277955) (lf 139654620758136) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 8486529206778466173004) (lf 15101321375) (lf 15101321375)) (node (lf 3293463) (lf 134703731245130) (lf 3293463) (lf 3293463))) (node (node (lf 125905692565667) (lf 1144034160575987719) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 9371972904725949218860) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805726941383) (lf 1130480481410842632) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 7231790286609372577804) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 1105931) (lf 111063023042582) (lf 11074183301)) (node (lf 16040452263) (lf 918817893981454360) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 8412634131997808754742) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 138001863180310) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 1035922479140667399) (lf 7453340386469849055280) (lf 1204243)) (node (lf 9224227824150620029082) (lf 126456320278586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52233044189211) (lf 918844282260521032) (lf 52233044189211) (lf 52233044189211)) (node (lf 1126034063100707004) (lf 138001058758704) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 8043618172539877081226) (lf 918844280247222283) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 8412535047308448284716) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321437) (lf 8412724220483030745172) (lf 15101321437) (lf 15101321437)) (node (lf 3211559) (lf 7453151213295266594824) (lf 3211559) (lf 3211559))) (node (node (lf 127005875364007) (lf 125353654567012) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918090) (lf 1116994970222805044) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030211084363) (lf 1103486371437723656) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391835) (lf 828752500785184780) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760533807327459983364) (lf 1008889885857349643) (lf 7453250302382673575962) (lf 79791760533807327459983364)) (node (lf 3959840803) (lf 8486529178191163850776) (lf 3959840803) (lf 3959840803)) (node (lf 121510599237781) (lf 1008906379203444790) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147495) (lf 1130512368456482842) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801155093) (lf 119852807651339) (lf 891820485338775620) (lf 46732801155093)) (node (lf 12819325111) (lf 125358016593996) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 8412724213885960978504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 134703463465030) (lf 3195139) (lf 3195139))) (node (node (lf 1564831) (lf 981896878281670732) (lf 1564831) (lf 1564831)) (node (lf 125908377182341) (lf 8412616112101741101100) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 1008926170412744794) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 7453232278088559411208) (lf 3178801) (lf 3178801))) (node (node (lf 783720904639398026) (lf 100065759117336) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832738507) (lf 1117004865827602484) (lf 14832738507) (lf 14832738507)) (node (lf 7315693645) (lf 1130488178260787212) (lf 7315693645) (lf 7315693645)) (node (lf 3424613) (lf 1071957875780075532) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 909828289731313684) (lf 1204357)) (node (lf 95119232770189) (lf 837753097467363352) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 125351439925300) (lf 14966972619) (lf 14966972619)) (node (lf 17114718383) (lf 1130494775867523092) (lf 17114718383) (lf 17114718383))) (node (node (lf 3020038157) (lf 13422911560) (lf 7453340379872779288612) (lf 3020038157)) (node (lf 101717107957927) (lf 12482723892) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 8043699252721969889338) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988130267224) (lf 1130534359360454692) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 48929945329673) (lf 954863182198259723) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564857) (lf 15033253984) (lf 1564857) (lf 1564857)) (node (lf 15101305037) (lf 9150539935839179931724) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 1130525565414785092) (lf 3244301) (lf 3244301))) (node (node (lf 11476983971) (lf 116557561544788) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 8265123224305089069100) (lf 48933166964805) (lf 48933166964805)) (node (lf 65427989127207) (lf 1144039658134257764) (lf 65427989127207) (lf 65427989127207)) (node (lf 3244351) (lf 8781541966586139164680) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 999880488116797460) (lf 2483101701)) (node (lf 7449468971) (lf 8412553050711841521688) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 9371783759039157452854) (lf 5704933443) (lf 5704933443)) (node (lf 811059) (lf 1103512760522489876) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 16644104312) (lf 972878685991010346) (lf 1433739)) (node (lf 34638576050203) (lf 123157516910646) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272217) (lf 1026922976736215098) (lf 15101272217) (lf 15101272217)) (node (lf 958557) (lf 1130500274902138922) (lf 958557) (lf 958557))) (node (node (lf 6107127827) (lf 981886979388424203) (lf 6107127827) (lf 6107127827)) (node (lf 13624729795) (lf 981879282806980652) (lf 13624729795) (lf 13624729795)) (node (lf 14967070879) (lf 1035940071595622476) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 118755511042136) (lf 3195163) (lf 3195163))) (node (node (lf 1026915284114751620) (lf 1035951068658057312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 9372062976718496792620) (lf 14564270277) (lf 14564270277)) (node (lf 1108016365720846534) (lf 137997836271624) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391821) (lf 8191020978444014092300) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 774702701744422923) (lf 891820483057057814) (lf 1105927)) (node (lf 1369121227842879504) (lf 8412670144302153367576) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 51133264076821) (lf 9371864823832450269238) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 138003608223766) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 1116987274916986924) (lf 972881985465417790) (lf 3422773267)) (node (lf 1548475) (lf 112163608428616) (lf 1548475) (lf 1548475)) (node (lf 50033349713947) (lf 8265096218100487585864) (lf 50033349713947) (lf 50033349713947)) (node (lf 69826975096895) (lf 1130511270421233712) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 156136825372692) (lf 954873081494143048) (lf 156136825372692) (lf 156136825372692)) (node (lf 125907571876035) (lf 9371765739143089799212) (lf 125907571876035) (lf 125907571876035)) (node (lf 1843421) (lf 9371954912317672259668) (lf 1843421) (lf 1843421)) (node (lf 3326247) (lf 101164196741128) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981531652230) (lf 1144039658738401380) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 1008916274136809524) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076801067) (lf 1103490769484300296) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539291) (lf 6272640659568023879692) (lf 3539291) (lf 3539291)))) (node (node (node (lf 83572078723204) (lf 83572212711448) (lf 891813891624452122) (lf 83572078723204)) (node (lf 12282388627) (lf 9371981900930087698456) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1026920777712959542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798647) (lf 137999044902938) (lf 7986798647) (lf 7986798647))) (node (node (lf 83572884127876) (lf 125351036878859) (lf 999917871512141912) (lf 83572884127876)) (node (lf 12819292335) (lf 139651667968076) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 9371954905720602493000) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260675) (lf 138003608961118) (lf 3260675) (lf 3260675))) (node (node (lf 14966841503) (lf 1035940073541779532) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 9371846803936382615596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304280644) (lf 9371972930014716657754) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375413) (lf 7453250292487068925960) (lf 3375413) (lf 3375413))) (node (node (lf 1417261) (lf 116558433779736) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 1026937269984591924) (lf 13758931085) (lf 13758931085)) (node (lf 1941709) (lf 1103475376589717516) (lf 1941709) (lf 1941709)) (node (lf 3359079) (lf 891794094777614356) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 7453223277486374420500) (lf 548869)) (node (lf 59926403964965) (lf 10201415704) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214727) (lf 1008926169741606964) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 138001058463756) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 11543863340) (lf 7453232293481722200100) (lf 1138699)) (node (lf 1387172460461703188) (lf 109962706092076) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967054535) (lf 1116992771199942710) (lf 14967054535) (lf 14967054535)) (node (lf 17114783975) (lf 1103478676735262756) (lf 17114783975) (lf 17114783975))) (node (node (lf 116558434312324) (lf 136347495333899) (lf 116558434312324) (lf 116558434312324)) (node (lf 105015911309471) (lf 14227947604) (lf 105015911309471) (lf 105015911309471)) (node (lf 761947) (lf 1035937872572366920) (lf 761947) (lf 761947)) (node (lf 3514795) (lf 1130512370872401982) (lf 3514795) (lf 3514795))) (node (node (lf 15033680024) (lf 1117004867103031372) (lf 15033680024) (lf 15033680024)) (node (lf 12027628456416746422278) (lf 8486421102795223040044) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130307497435301) (lf 8486529217773582450784) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522869) (lf 972878683709308936) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3252619) (lf 855765300040679444) (lf 1597575)) (node (lf 8707655931444491223180) (lf 1026904284635496472) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101190349) (lf 136347495776308) (lf 15101190349) (lf 15101190349)) (node (lf 974965) (lf 138001058529300) (lf 974965) (lf 974965))) (node (node (lf 94567463469188) (lf 15033491552) (lf 7453340380972290916390) (lf 94567463469188)) (node (lf 1107989974287311026) (lf 15033172020) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 66526426865689) (lf 9371864826031473524794) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905573990584) (lf 1103486373450989606) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14563877013) (lf 1026920779659116598) (lf 14563877013) (lf 14563877013)) (node (lf 1515697) (lf 136354743648356) (lf 1515697) (lf 1515697)) (node (lf 69825364451407) (lf 9150566957436944203852) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 1103500669249847366) (lf 3260687) (lf 3260687))) (node (node (lf 8338730055520019054755) (lf 1008926169741606923) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 8412724198492798189612) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808136231) (lf 138000118751274) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 5682263784414951669772) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 909817289648668694) (lf 9463472261)) (node (lf 11879702695) (lf 8412616101106624823320) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 8412616117599299239990) (lf 14698586323) (lf 14698586323)) (node (lf 2007267) (lf 138000118136854) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 819749693805658123) (lf 7969903260431649685546) (lf 1433759)) (node (lf 105016045559963) (lf 139650191573046) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622493337) (lf 1144016568390074426) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056381) (lf 1130514568553513002) (lf 2056381) (lf 2056381))) (node (node (lf 120407194820755) (lf 102263910383674) (lf 120407194820755) (lf 120407194820755)) (node (lf 8338874188302428700867) (lf 1116987273641361452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 9372062994310682837068) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 828739306377019400) (lf 3391773) (lf 3391773))) (node (node (lf 56628540137507) (lf 1117015860944044043) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 1008906378532012084) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1130494775062216712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 6051225687487578062860) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122439) (lf 837753097467133963) (lf 6493992588950267789338) (lf 1122439)) (node (lf 11879702701) (lf 8412697165899917639704) (lf 11879702701) (lf 11879702701)) (node (lf 102762974708232082422267924) (lf 9150539923744552026166) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958549) (lf 1130494776270176282) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 109960223064116) (lf 111063023288394) (lf 12013756563)) (node (lf 34638576148511) (lf 126457259802696) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610379350219) (lf 9371900862525073948744) (lf 122610379350219) (lf 122610379350219)) (node (lf 140203773386943) (lf 1130522265537675312) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080595991) (lf 1035937874518523976) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 837764095804915756) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 1035944469642133588) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 828747002958528520) (lf 3309867) (lf 3309867))) (node (node (lf 90067113590792198824411146) (lf 136347495776267) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1144024264971190324) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 1130525561388253192) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375457) (lf 7969759128750899150860) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548875) (lf 3506539) (lf 828755799856988180) (lf 548875)) (node (lf 11068532859376786292772) (lf 7527046284777389129752) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 1144034160575987764) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 1130514566540247052) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 614411) (lf 12214919222) (lf 7969759141945038684196) (lf 614411)) (node (lf 34638307680295) (lf 123156845821996) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621060294) (lf 8043681238323460374586) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 16577781943) (lf 138001058660388) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632912558071889926) (lf 837769590141796363) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 140200551833775) (lf 125358956118106) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241820749) (lf 1144024264971468872) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 134702925938750) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 1008922873824018516) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 8043735273822407524396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074083391570215076) (lf 1035951066711900256) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 7453340364479616499720) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3449251) (lf 882786897804951572) (lf 1335443)) (node (lf 1433647) (lf 6863008534118911098904) (lf 1433647) (lf 1433647)) (node (lf 15101173961) (lf 7822257256844736544822) (lf 15101173961) (lf 15101173961)) (node (lf 974947) (lf 1130512368053829652) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 15301640203) (lf 7969903258232626429990) (lf 253969)) (node (lf 12416639129) (lf 16643981364) (lf 12416639129) (lf 12416639129)) (node (lf 66526426767385) (lf 954865382698156090) (lf 66526426767385) (lf 66526426767385)) (node (lf 1007707) (lf 1130512369261789222) (lf 1007707) (lf 1007707))) (node (node (lf 12416393353) (lf 100062672109579) (lf 12416393353) (lf 12416393353)) (node (lf 5033746499) (lf 139653412798566) (lf 5033746499) (lf 5033746499)) (node (lf 15101321435) (lf 1008918473831350348) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 1130534361642156102) (lf 3211543) (lf 3211543))) (node (node (lf 55528894341157) (lf 1035947770391609434) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745161) (lf 8486529189186280128556) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143526599) (lf 138003608412254) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 6493920523659648335884) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 891809487940616214) (lf 10000375941)) (node (lf 12819226795) (lf 7822338305145354944536) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 9371846809433940754486) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 16845832214) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 918828887084204043) (lf 909828291610361904) (lf 1140957193)) (node (lf 105015911276699) (lf 119859250413626) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930329) (lf 8265060189303468556360) (lf 136904298930329) (lf 136904298930329)) (node (lf 1941725) (lf 138000118644778) (lf 1941725) (lf 1941725))) (node (node (lf 981871590588432522) (lf 1144016568994218042) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412161093) (lf 7822239236948668891180) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818520) (lf 981901274113589332) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195173) (lf 828743704423596040) (lf 3195173) (lf 3195173))) (node (node (lf 10847144912193109417990) (lf 1035953267681312868) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979607107) (lf 1144014369366392884) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500738633) (lf 1130500272620437512) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490133) (lf 7453178237092054122508) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40133852209157) (lf 981868287690473483) (lf 7453232287984164061210) (lf 40133852209157)) (node (lf 3691421747) (lf 1008889886529028120) (lf 3691421747) (lf 3691421747)) (node (lf 121510330785989) (lf 9371927874227233570870) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007253) (lf 138001058578458) (lf 2007253) (lf 2007253))) (node (node (lf 29138736029715) (lf 116557292929076) (lf 7969885257028256448574) (lf 29138736029715)) (node (lf 11732696719070832476190) (lf 116561923440716) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 122610245066907) (lf 981894677043822664) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555359906676926) (lf 1130534360165761072) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6375596055) (lf 1117002668079775816) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 7822320301741961707564) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 9372062998708729348180) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 7453223270889304653832) (lf 3457325) (lf 3457325))) (node (node (lf 102816082665643) (lf 1144050653250650123) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939107644646129676) (lf 1026932871938015284) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742821) (lf 1103463281961631756) (lf 7315742821) (lf 7315742821)) (node (lf 3514795) (lf 891813890684928012) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 7231916391796985692180) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 774702705905336344) (lf 97318390292645) (lf 97318390292645)) (node (lf 1827023) (lf 1117015860944044084) (lf 1827023) (lf 1827023)) (node (lf 16040911055) (lf 137998641578004) (lf 16040911055) (lf 16040911055))) (node (node (lf 1663115) (lf 12483387450) (lf 909828290805055524) (lf 1663115)) (node (lf 65425170161687) (lf 136350985551916) (lf 65425170161687) (lf 65425170161687)) (node (lf 135254830153926) (lf 900822187169611834) (lf 135254830153926) (lf 135254830153926)) (node (lf 13872496543863466164312) (lf 1103500666968145956) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13745439023113) (lf 918834388602028086) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819341489) (lf 139652607492186) (lf 12819341489) (lf 12819341489)) (node (lf 14832853205) (lf 8412670172889455689804) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 1130512371275055172) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 1035944471588290644) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 954857686116761644) (lf 15503843527) (lf 15503843527)) (node (lf 65428391796839) (lf 9372063005305799114848) (lf 65428391796839) (lf 65428391796839)) (node (lf 3506491) (lf 882780300735184904) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3187075) (lf 891794097059708948) (lf 1089541)) (node (lf 7449485359) (lf 8412535036313332006936) (lf 7449485359) (lf 7449485359)) (node (lf 123159128408264) (lf 8486340043499488362550) (lf 123159128408264) (lf 123159128408264)) (node (lf 1007699) (lf 1130525562193559572) (lf 1007699) (lf 1007699))) (node (node (lf 647215) (lf 15436177510) (lf 7969786166841337839658) (lf 647215)) (node (lf 136351858475160) (lf 112162400469046) (lf 136351858475160) (lf 136351858475160)) (node (lf 14564368537) (lf 981886980462428218) (lf 14564368537) (lf 14564368537)) (node (lf 2056379) (lf 1130525563401519142) (lf 2056379) (lf 2056379))) (node (node (lf 972878684850651272) (lf 900822189384204346) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 13624713411) (lf 900814488306352172) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862863) (lf 1026932872340865100) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326231) (lf 138002266128458) (lf 3326231) (lf 3326231))) (node (node (lf 125905692565637) (lf 1144034161180262490) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270279) (lf 9371981911925203976236) (lf 14564270279) (lf 14564270279)) (node (lf 135805726941351) (lf 1103463281693196296) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 7305577262904345001996) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 10201653272) (lf 118759604551702) (lf 13221666949)) (node (lf 16040583343) (lf 9371864807339775852568) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 8486421108292781178934) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 138001997414422) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 94565113888779) (lf 7969885249331675054128) (lf 1543675923)) (node (lf 9224227824150619963546) (lf 12483117114) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398212635) (lf 9150503904843137646664) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089087) (lf 1103486374122078256) (lf 2089087) (lf 2089087))) (node (node (lf 1812111373) (lf 954873077803057159) (lf 1812111373) (lf 1812111373)) (node (lf 55530505150469) (lf 8486322023603420708908) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101321433) (lf 8486511196778003169364) (lf 15101321433) (lf 15101321433)) (node (lf 3227943) (lf 7969660047360073564168) (lf 3227943) (lf 3227943))) (node (node (lf 819750800901554310) (lf 1117018060974129252) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 1144016568389681204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030211084331) (lf 1130507969201946632) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440987) (lf 7453223273088327909388) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205138888510980100) (lf 1035911486239457304) (lf 7969759136447480545306) (lf 9740205138888510980100)) (node (lf 3959840787) (lf 9371972893730832941080) (lf 3959840787) (lf 3959840787)) (node (lf 119311307415701) (lf 9150593966940080570422) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 1130514567479771162) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704687637) (lf 119856096297012) (lf 972885278631592004) (lf 5704687637)) (node (lf 12819325103) (lf 126457528238156) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 8486511190180933402696) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 134703731900490) (lf 3219847) (lf 3219847))) (node (node (lf 1826975) (lf 1008918476045942860) (lf 1826975) (lf 1826975)) (node (lf 8412670172896167502018) (lf 8486403088396713525292) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930430971941) (lf 9371954915616207143002) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211569) (lf 7969741112153366380552) (lf 3211569) (lf 3211569))) (node (node (lf 837765199746654346) (lf 102264782405656) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13758980237) (lf 1144026463994478644) (lf 13758980237) (lf 13758980237)) (node (lf 7315693613) (lf 1103472078054785036) (lf 7315693613) (lf 7315693613)) (node (lf 3457381) (lf 7453340366678639755276) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 972878684514615316) (lf 1335429)) (node (lf 103915460010125) (lf 900803493190074392) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714443) (lf 1117018059967332404) (lf 16040714443) (lf 16040714443)) (node (lf 1144045712428351662) (lf 1130496974890811412) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5167489029) (lf 13691347020) (lf 7453250308979743342630) (lf 5167489029)) (node (lf 105015777091751) (lf 13422362676) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 8265060181606887161914) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775325369) (lf 1130496976098770982) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1261056275853262868) (lf 954863185889493046) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1564849) (lf 136354475212896) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 9371900864724097204300) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 134703328591940) (lf 3293453) (lf 3293453))) (node (node (lf 12013854883) (lf 1117009264881107028) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 8412697176895033917484) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 9372063007504822370404) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 7969903241739952013320) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 765696601867108374) (lf 4630585349)) (node (lf 4228243495) (lf 837753100688637976) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 7527172402059630149686) (lf 5704933395) (lf 5704933395)) (node (lf 679987) (lf 1130534358286712852) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 16643981323) (lf 101166479114282) (lf 1695883)) (node (lf 32439015923739) (lf 125356540198966) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 9150611983537613340730) (lf 16711885001) (lf 16711885001)) (node (lf 893021) (lf 138001058709546) (lf 893021) (lf 893021))) (node (node (lf 6107389979) (lf 981886982677020730) (lf 6107389979) (lf 6107389979)) (node (lf 14161600707) (lf 1008900880973856812) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612367) (lf 9150621000632472748108) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244315) (lf 1130534362850115672) (lf 3244315) (lf 3244315))) (node (node (lf 125355399856260) (lf 1035951068926492768) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490495625) (lf 837769590141796404) (lf 13490495625) (lf 13490495625)) (node (lf 1108016365720846502) (lf 1130488177992351752) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440973) (lf 666609717644263436) (lf 3440973) (lf 3440973)))) (node (node (node (lf 73735) (lf 83571943833624) (lf 972886377069330454) (lf 73735)) (node (lf 1369121227842879504) (lf 8486457120597125791768) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48933972254741) (lf 8265096208204882935862) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 16442523670) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 1144008872681259052) (lf 891820490707484740) (lf 5570256915)) (node (lf 12685107373) (lf 116561655005256) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961290) (lf 8412670170690432434248) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69826438225983) (lf 1103490772168654896) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 156136825372684) (lf 981894679258415176) (lf 156136825372684) (lf 156136825372684)) (node (lf 117111747289283) (lf 7379535393577343860780) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843417) (lf 8486529211176512684116) (lf 1843417) (lf 1843417)) (node (lf 3162411) (lf 882780298318888968) (lf 3162411) (lf 3162411))) (node (node (lf 8486322024707295297670) (lf 1144039658134208523) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927853687049044106) (lf 1026930672914726964) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076604459) (lf 1130512367248523272) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244383) (lf 7453232280287582666764) (lf 3244383) (lf 3244383)))) (node (node (node (lf 900803497552822404) (lf 1116976279532273688) (lf 909828290133966874) (lf 900803497552822404)) (node (lf 12550824099) (lf 1143997876692402200) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 9150611981338590085174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114800375) (lf 1130534358689366042) (lf 17114800375) (lf 17114800375))) (node (node (lf 954846693886673028) (lf 125353654517812) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819292319) (lf 119860995244116) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 8486529204579442917448) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 16443179112) (lf 3293443) (lf 3293443))) (node (node (lf 1302681) (lf 112157300195339) (lf 1302681) (lf 1302681)) (node (lf 8412670172895966150788) (lf 7822338316140471222316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304280612) (lf 1035947768177016922) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391797) (lf 828759097586614280) (lf 3391797) (lf 3391797))) (node (node (lf 26941055131685) (lf 119856968712216) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738445) (lf 1035944469373550644) (lf 14832738445) (lf 14832738445)) (node (lf 1941677) (lf 1130496974353940492) (lf 1941677) (lf 1941677)) (node (lf 3424615) (lf 972858889278242836) (lf 3424615) (lf 3424615)))))))
set_option maxRecDepth 524288 in
private def p37869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec03952778d6e1acc32c864d02ea0c741548312a4eb3ac42d38f248e3720e438d5273851a473a88cc6b51cce39dc2d391651ce91c2e32086c12232207a372c70b0dc9479e331870b234d1bee32091e70fe11bde0fe808f00c61adc35987230e4a1bdc37d87b70eae073c0e6828d002a0c4c1e880bd07ce02840568dfea4e307a4937c75524db20e43b0523da47a1d5a935c06324b149a67588de124b2034c8b052678e4220dc38c526581a2082c12f52238122488a8f1c41323c548ae205840f1e491c163d980b90e0a1caa380c7530eb61bcc380870d0f6248aa931c7250171498605c87210e4a1bcc37d870d0f5a48ae9158076a4bf209c3d6525d831207ea92dc31d1df949660c781cca3c7024435a91e2a4af0cbc1c75255805e07ea929c6b50816103c928cee322ca3b82927c08d04020344004521ba2ca3ca2703d21b2406479418e8e071d7d492e06a80db23e639aa922ce7522ca39da703d2450386486c18e920304a61adc359817506260a349258e06a49b01cc001810aa497393c034924b02ce036c03080d1040208f4046924d019a101491b524d812e23642ef8ef8a497474c73752498e36491e41c8776a48b0c7476a5243812e490620980cca43705d490d523f904e1cc291ec8270e49486e129921b032a024403480cd03b248ee32a864d247310542de523781721c9491ac6fb0e62044a919c26124631c043bd522fa45a39ec0b78e40a45b059c0b58e5ca457001c1c44009846e1ad412e91cd0eea002403080650de6391c72b875f22ca07a42ef8e58a44b022c0468e6aa43f01440dc521b84a6024490d806903861b1c36186b70d66196432b8225243e05d4189829f019a474c91380eb244a3afc7278ed51cde08f40b3808b080a024432b865500c247340698dd3008e104c20a80ab229a0ff41a352299cd6059c72352259daa4894747522781224722912c1ff1d7d1cb641b872ca447011c05351fb80c247ea910c11500f9472e03980b923961c3290fc01f0d8e1b0c1298091243608940534ad58d6e1acc0f18adb0c122b5290ec6b3152a2a643048a92a4371adc0ce81faa4330ec41bd52178b260e3a90ac28d240d484e119921180c647328f5d1eb0ea5483e35a86b3239a471c8ea520d82ce042a905c25305514826379872d0219481e12e915f0395481641b8752a4071b1c36186b7045208b404a824f23fd480611691ff832e07ea8fec8370f51470e32c864d00d20aa48e151fb81b647e605c872523ef1bec8fac731021947ce0bc91b6a3e3014405351ef8e66205c3ac51ed821601cc39691eb906e1c328f4c3b9091d479e425881ea3cb1adc8ebc09523ad478e1fb83e0a28b025c8a251e18e021d6a8efc12f23bb011c03e51db909a202641f8808a3b31d6c05c87010e51475e12781f6a3ab44947a141c3863a3c020ddc1bb003e070a8e9c6b70d6a47460498150a39f063c0e551cd84ba02e43ba91cb906e1c828e4c04f014d471e35a840d0812471679791651e71470e35b86b30182030c18951c19d3a46fe0ca81d68107019c04151bd88ee040a8ddc021006606e21dfc04d077d46e633c86e30e172124385883b90761b028dbc6b70d6a46d60498154a3671854375478d8d220abc13d82a686cb19bc1b2851f08f51c26384878ca32b46543c751b18cde12d435251af833e068433047078e0e20ca8d6c50d0a9546ae33a85cd0d2d46a609f815ca34f19cc8cc51a59056468e41f877ea3371b042a6919b107946868a38034a33f19ec372478990961e228cec7c9233720fc3f451998d561b928cbc849232b212c3be5149850e1e0636091490f01464e331869aa323146436a4823904619028c7c7490f9720bc3e5518d8d6619fc375473b8e0e1cea8c5c055037946263e387d390961f4a8c3c66b0d41461635b82d505ae09fc0fa5183a2f619828c0c74922ff20bc3c0517d84d203328bdc02f006215ca8bcc1a504a207d28bbc24d03e91bc621d844306b2005c3d388370de145d62a49173905a20bc3f551718cda1624367847aa2df00740188378a2db0b548ae8095032e093c0fa516b85f60b528b4c06700f9459e07180fca2cb025c20d833d07c9458e07e802f037d458612f915f8ea620dc3ba42d98d6e0b7c16c515d8d6e0b628adc6b322b30b8436a51578192061a8aac06b0d1a0e628a9c067024601fa8a8c7af229f205c399514d817e031401a514b8d821fd48a4c82f1081451e0cc819b0cc11246346849100d6106c1cc5145883a0f928a1c6830d41450609984d0a27f019c09883c300fd44f621280cca277193c32d8492a273019c89bc12f00f944d60338131078201fa353c66b0d4d44ce35986b7198d44c60338080a25f19342494497892e1944248512d8aba1b52895cde109b6379a2aac177030e155436a512989261244346912687bb025c19b83dca24f105403583b1066a0e621dfc067077e0202892c1770ab6448e20b8544a243019c20a83b90731447e03383bf00fd0f761f9841307b9447633b84ad0d35446e36087d32233212c41d511784a207da88ac6630d3215fc889c82b0fe720fc3f951118d821dbc40e8842a21f195c3248605221b147436a510b8d5e14141e584e4a21314042705107905244164258848a20703a40a751018cb619442e185bd04aa075a87fc6630cee1a6a225c449089600d234bc6630d2d) (ReplayFast.packedGroup 6 0x6040bb8e5d2606391461981731c82022c0b280c9018e017c359823906b2398c30f8593039a1d6c3f1872901721ea606987a78c42392a1acc1811c8a05dc72e930302e6390406386b50d660d6472c84db0bbe361436f92771ca10d6661981731c82022c06480bb00be1ad48b283e107ca395c1f3803100420cac19b85a71caa00fc1d083890f521eac41b88390f4e1bd41ac801708ae036470b8e4f024a03fa619c0c701761adc0c4818f03f6391a0c0c6590c9a4c9461982e3055a06048ff520f82ca4c9a8ffc293249e036c11f816500be05dc90791ff257b062c995520f9dfa0c9c7744181a64a30cc14986590c9a0b8c156924f047e017c06992bd030205dc7a1808b047e1adc9078ecd057a2aca907c1650192031c05d86b50d6e07ec0fb803303fa0f948e6840b1e65060602f823f0526034c95e924f011605cc0b280c70176060490786df08224c1a907c6b7241e4bfc0fe81f6a57b032406386b30c3e164c8af81cea49f08fc0b98165018e02ec51792bd0ea61d5c41b88270eea1e7417886df1cfe18849858e6ca3ff031c0c082bd23fe0c9c75f92ed1d1d060635a86b7030230c2619c173265e39c499280c702ee30cc994924f1de14b062ef8ec0a49f05cc738808b2582059406380bb00be1adc193930101a608cc9988f13082247340fe81f71d82493c0ff8e0923e23a42998c2330192031c359861f0b2607348afd15f04c54cbe0639276a65b0e641cd8076904320fc4108640a6534b0406d816500be4ca4995d32703954ca611982411db2188478953278eb61f8c39a8112986749dc7864a2f82ee39ea0c0c0db0116148c0b2864d0d661adc32b8c3d0a4e149491b8c330302124c25c8a2f00e230b2992c1771d6e4a0c06392771d5205cc733808b02ca02ec02f86b7264a3a7c0fb81fd04d63a8c069823523994c9606392771d5208ec0bb8eb725064c947518ea5864e3a92992c1731cce022c0b280bb00be034c8e681fd040207fc6fd91f11d014c8e1198262a643015498fc12d01f94c7615e82eca6374a243bc5209a4121c32960c0c701761adc0c4818f25814c6676892ed1d394c5e30f8eeea62b08ec1188ed8a627032406386b3080e102c7948f43262316e430f530f8bbe3cca941c6b525054c361218ed0a617034c1314e85a5de46fc74252178192031c06080bb0d6a3c248b283e51e0e00cc195921703bd46fe06380c1237d470614680c701824702926c6df0c2547b602f924d0fc61d6c0e58011000a47b2926c05f0e2a1cd492653098822471a91ed23d039d4c1e05c82f10e4e4c1640b879e9be708646f953038d6a10242068e5922ca395a980ced90526392a3b3c72903ce1f8c3b351ff8d6e3a2475e809523fd4bfe97f8e7ea5db065c97652ff857a3b4297ec3e51dc54bee0cb8228a5f3091474f47b38f461eca10cc0910d6e08640fb52f78f424bd63f18742a4cf499c05c52f3832e06e2978cebd057a3b62977c09525a94bb635b8095042e07e2975c13f14cd4ba60ab8e088e3b4a2438e52e781b6042a972c2bd03cd4b1603492c4a5c702340f351f78cc647da91dc61724754b8636386c30d6e08b411592df848a07ea96ac6b725a91e4641f8790a5bb205c3b252db8772125296cc05501f94b5e18f8e6ca5ab067412681fa94c303c407b8a60a5a70e8473952d181e230a237fc767002e1f8c37f52cf848e075a966c69925971b04415883f10794aae04992aaa5930e4c24c47078e0e1f3a962c247237d47de3398698905b47dc3b147d5907e1f5234dc6070c49054634d81511ce20c7473741518d6a22ec35b81508d371adc56b86b50d662ccc45d86590c9a0b8c1748ac3054e0abc158832716622ab40a8869a8eff20bc416469b8d6e2b5c13886b3166619cc33186c70d521b0c73692c50d3620ac41f877f0f220a1416281a903fe07841128a94a58b281c96288b90d8a191432b849b094e12bc08d8b0715d236fc23d836b00f94b1e39480b8a58b1adc45d86b51c8205460b981508f9320fc3e452c38cd209c414352c183f63b0295fc18f24e349c48e752bd80c61adc8e781cb24ba39aa95dc1ed0ec220e43bb8262a57309c414252b79e12102c78952b5875a00fc03b52b382e6474a958c563255f172488a52ad81261ad435b92ab81c2054a954c27305d20b0a424c84b1092469a90ec25b0caa193429481c31c0e4872953ce6b0bbe39da895d12b1b7d14a60ba864d0cb21acc12b86b706260c7495382a8828305042948e7aa54f095c35992a70832187a953c64d0cae16e4952c49925471ad43599124a5431064066529f846208cc74f529d884a1512925c0611d9a492c0b78112a50710342049282a3e703848f9529b832a06e28e4c0bb23914a063348271250149a62e3916524d14a2e41b875ea4f7096c93d4df9a51637e46ff52998d6a3b1c8b28ec2a52f018c11b86f381721c8437992958eea098a949c08f081602e439086f30eea4a42909c095049e1adc0fb81fd24254a4611b8262a51f209c3ab528d81a603446da521d8b7e4872945c20b04023a12944c8270e2149e60319278a50f0a3491b528580c20432941ceb122ca3aba91bc061246d4a06142919505851e3e425878ea4ff03241894e0d8d6a025c8b283e107ee383293ec669050a469434c425f8ec2491c12f527b8d8618926fcc1ff1bf1454e0249152a4f3)) (q (ReplayFast.packedGroup 6 0x17c35a864d0d6e195c249810d076e01c464747df82ee193432b849302ea031c06481810012034c742912f0a5a0af478980cf1c1a3c242ef8e091e0e1e9c35a83b70abe33bc21b83fd1e0a0eb4788452d818e03240c0800901a63a1489792ef1da205d476081771d9a1b7c72380db1d861e9c058816500be1ad432686b30cae124c29683b70fbe33cc413807123e944be93086211dc11e9e0bb864d0cae124c74281770192060400480d3019e1e9c99b8175266638348978f330dbe383c79292ef26620af435986b7076e157c64d843707fa3c641d68f36a25f3a140bb81810012034c06787a7266e4bbc998817526660af432b84db0bbe3ca4897800902ee033c70980c90d6e0edc2af8c97086e0ff478e83ad1e814bf68f18e1298673b346ff84db23c63b1a3d3c6211c063ba48f18c328523188475e4009830205cc06480c70d6a3a140048e7522ca498498b40099d0a00240b9818125de48940b280c9018e017c148817502ee4c2c98980b90e461c9c41c88170e7a1d843db87e1261e498435a930f22ca1aa435987a7238e394406d8143057a0afc6d58f0d1e12177c98683d51b0a005419883330a261b6497e81e8a38f398c8e38f128f4f3b0494c8ecd0f4e3b42987ce571d863c1c8e3c0db237f0af40a14e519ca23964899d21726191cae36f930e87a71cac05c42919d0a00240b9818125de48940b280c9018e030405d805f0d6a05d40bb933326164cc498980b90e461c9c41c88170e7a1d843db879f238e46fc8b2933726720af4354850703223ccc6d684d90dbe44cc14882f28323141c15e86a90d661adc2ef84db09ba485c66381eb03da0f4c6d786db03214ce672e84db1cb14cde7a184db238946fe9779331057a1ad47978f2909b61b7c79282f307ca0a348df530ba61608ec11e8f0724c23c4a985d2ef1d823b0c930930aa66b4a642058ed0a65b4c2c99653138d6a18849848f292626493a8e2c6b523894cce35a8f071e1a459426d8f08a6634a6426d8ecca65f177c784532d9d8208f4789532b8dbe14b2994c3e707c10a462eb85dd05214c9602f80b90e4e205c3cf8725104e1eb41d0832d0712164c0ee828d05d938de71b81571c254c5e0c092ef02e64c460a892a71cfd4c362ef83d6a61708ec98653078a460e0c981c64d25ff195c24c51c78c42002277ec3271de1064e18d8efc801300240c981751db1064e0c080090192031c0c992531dde4984770840d02ee3ba20c9c18125de002475e823b02e639b415e8da9244a059406480c700be1ad435486b30d6e02e439188390e7a1d843db91c71dc24594771921724c23bbc2ef8cc7196e07b40f583d30db6135c26e81918326064497ec5f90e1549863599310a42f08ec15e8013002a050c1e781eca38f05cc0c092ef244a002475e823b02ca017c05c8725104e1eb406480bb0d6a3bb41d391c707120cac19792fca38f032406386b30b26166498b51bf8066075a742c383052f193432b8177093100260b9818125de48940b280c9018e02ec02f86b50d66002430f85930b720a5c11a81771d0a02e439288270f5a46fc8e092571e6e0e3c19583e4a3830e9c38251bf82e606049779225046a059402f80b90e4620e439e80c91cea3ca47618e57057a036c0a191cd09b608047068f249d0b1b0c0c092ef02e6032405d86c70d6a1adc7428e751e523b0c7968409057a3c941f08e0d23c60f74218820104523c5c1d68b5e9d0b1b0c0c092ef02e6032405d86c70d6a1adc2068407145e3b347a08f33057a0e9c1f091e30862384c114820116bd1c1602f9260852f05dc00481810192031c359861f0b72164c0b992ef244a059402f817524363c447838f0d074e1034382838c801305cc0c092ef244a059402f86b50d521acc703921b242e06049778e0724364704004840b052d00260bb81811c0e4bbc90d91c102e648940b2805f01721c843938837102e1dd43cf80090dbe28bc76682bd05da0a348df92d31d3100260b9818125de4894703921b02ca017c05c8727102e1e7c17780091c8e0af4720400982e6060497792251c0e486c0b2805f01721c9c40b879f05e20a341778721106e1dd438691c10d8e1b0c0048e85237e00f4112825d00e637e408b92271c3d00260b9818125de48940b282bd02a2078c00451c182e60604977922502ca017c76892ff02ee3d0c8e380b90e421c9c41b88170eea1e7c17691c125a707fc12e528786560cdc9698386852f1ad4208928685230a5c148870aa50f103c0bb8df2a49f4594799521782ee39c46d58f131d823c347308e510172036c39188390e7a1d843db92170bbe136c1eb833107aa361400a81430666144c36c81e9057e080e101870aa42f059473080b90e4a209c3d69287242d48ae9158f2f080e3ce2922c72101711c4638888270ef2098a90dd315046a3b028ffd2251cd6063c70b51d98d6a102420692449cc31ad4204840d1e1239568b28f069c8b391412082431d51391675c823f1e2537ce90d8f329867136c77147a98e1a4cb23d3c6df09b614b214ac295051e1c2a1acc5df196d06060bb818102e60594063805f1c82391472e808b18664c0c1ac8e470f4e398c12087a91c2e034c0678df31c951ea62cd8e608f4f06040b98e4102ee397406480c71c8a4c0c619808b02ca017c359861f0b261ea470b82330f4d385e8ec81cc86b3) (q (ReplayFast.packedGroup 6 0xe0c14ac52d1d8d086606d8203852648da09ec203052a04f410c820d24b63c320c9cf43032608f4207808b00be063c147c5a71c2d0836147808b02d20832147c0cf25f908367a1823d0d6a4594794840f012e017c05c8721106e1c641068ee923c6104c6198e12841b1ad48b2820d1e863ca4207823d00be02e439288270f5a36b47a18f29081e017c75b85a70719086610182951e861ad409e91651e52103c04b808b1d9a4b5475b82410b4e0a3c0c88f0d02d20862147c2951d9a04f406985dd048a3ba210cc20d0d6a45943828f28841b1ad48b28f2907420f7478e413d84060a547a180090caa193435b8f33027a034c0678ee91c260c7c0488f0d02823b342ef82bd1286083412380cd082a3ca42de8f410b32330a106cf431d6e08342cd8f40841b195432686b70b7e330a0a0c245043104f610182951e863ccc205813d1e1a064476685df0282064e75b81931c0d050610182951e86022c09c86b30d6e064c7748b33252e050456b41918012017c35986b7012a4b5412791e51d6e07ec18981fd0482062414681cb0ea620dc3ba825d063e3ba209ec203052a3d0c205808b00be05a412180b90e4620e439e87610f6e04f497781911d9904f610182951e86102c045816900be090c05c872310721d8475b813d1d9a177c15e818f03d904f614a8eb704063d0c205808b02d2017c12180b909ae137409e8ee9012a090c05c8725104e1d5c6d786a90d6e47340fe81f90312065c70b81cb1d3216942d0828f041a1c2a09ec0950e4620e437a8721106e1c6414a808b00be1adc122821903ee07ec70981fd031200e426a83c9027930ce1008c329b5b0024662c247129d30ce99484d4929f025c35a84131d091dee0e18f128e531cc400486b30d6e0c4c146924b1c8d0a5632686b5052a459497f45dd812e002435b80cf186607ec012924089b3104c1f244d58072028a14ac4db04064c240b5808b1e720a5426a8f0904a6092478c85dc89ab136c26a8ec7052a08bc1018f39261205ac045805f057a1b7c26c82471dc6034c05c8727102e1e7c17744d98406136c79c86df09aa3b1c15e8295045e05ac758818f09b20a4c99c44d980be0bcc3ce88270eae072a26ac2032612022c0b58295045e017c26d82451dc6034c05e92d51d623ce41278f090dbe13542cd8f3689ab02e439487e31032184a14ac20309b63ce426a84d9261205ac045800900be1dec763823d198a253c7848f1901721c8c39287271072209c40b87610eae1e7c6d682949e33034c989494f9d8e1acc35b82bd0dbe25444a780cc998b080c26d8f390ef63b1c11e930902d6022c02f8f190172034c771831f1e120af436f84151e4a1acc35b923b1e6e16646624f198406136c79c877b1d8e08f400486b30d6e1c9441387570f523c24189828d1e323ac46d6c31f1c0d1ea639487e310323ce411e93090dbe10547928f390c26166479b477b8406136c79c930902d6022c6d6877b0f5136b606980cf1dc6086470745dd9d624a5c7714295847a002435986b71d620a547848313051a3c6214aceb1031e08f46d6816b01161aa415e86df03ce07b417985f30bba0a523d4c05f0d6e025496a81fb1d6200940198189032e090474a80b9007a1c8470b88370b261ea493a4f1980be473a3bdc0bf0406136c79c930902d6022c004805f0d661adc96a81fb1d62062412080b90e4a209c3ab81cb051a0c4c99c82931e11080e045800900be1ad409f82030ef6025c8b2841f0e7e0f947948ecd066e3c7401f83a123c6384c0678c9b045e092c12a8ee91d6e08040c781e700ee3c5e94487629937025c20f86b51d091dee101813f0116017c799877b045e092c12a825704a23ba475b8f0d1d9a034c0c7816919363ca478b83cd25753c5e02f80b91c2e1c842c98837224e1c3478e92b51e81326e2038e170b3e3d023bdc41904063ccc09f808b001218847748f051e823b34916823101a61acc30f859300be1d7c79492611d6e063c92c8e170eae0f34413876303d91d7e0698407238116768af91ce827b04f400b4203811605ac3bd822f0496095412b820326663b6475491f51e21080e3bd80cb017a135426c84db02d604fc04586b5040645941f083f3086610c464d859d1e2e0eb4796459d874e0e84790459581a6033c701420384a20954125822f00be1aa46d68ec71dc63ac4069818f0c323cdc8fa8f25224e3c6401f83ad00ee1c3441b87530ebe49640e581e70b3a16541478202a3eb034c206859f23811dee26d816b0116002402f86b30832187c31085931e0a47d47638ee301a608c413187790ef6209c3f187570e52496405c8eb1081a498479251f58d6a47d264dc6b30d6e326c2928c90a6270c7c77151f5812e3a161f280271d093c1635b809503f600946794e85812e0332679c09501991f7e00983868f4f07fc90e473f8d6e025412881fb00661ad420f83e4852308d4148452d8832195432686b3012a4b540c0c2510b86187a004c1730012034c06781811cda37d48f18621262d060600480cf01a6060406480c70d6a1adc0ba81771d0a38343d3912f0a5a1cfc7868f331e860af41ac473f8a5a1e9c00480cf01923a1470681750d6a1acc35b87df196e32e439f86df265d1cfe3ef816502e6060497792250f4e05d429680c7019200240698e85225e471c39f88270e62398c06d8f2f02ee) (ReplayFast.packedGroup 6 0x1ad4359825b02b201a4977824701ba10142f0912f0dba1dec06689b90c1626ca36ed309027a4a8c1ac45e1848e0e0c4a786212455037606e831f0bbb4a8c39540dd863e03740ac824725de01a412d813d0116002402f85a1225e4c2c05c8725104e1cc43d485dd0bc21b723d4c77b129e3a0406645e18d6a1adc2f046dd8d6a1acc7688ec10dbe26e406645a1882e106406f81930b420a541ac45a1882a3c1a14ac6b50d661adc15e86df1971064e20c84151e5d037e20a8ec281bb056497780090706037406f8621260e46f40c940df81ba056497780df260e105c0c940df8706193432b89b681bb056412392ef027a022c004805f0d6a1acc06e8621265a02e439187251072209c3db87ad01be0a546d5820d0a8a33142d08e99065e35fc74242958116017c0ac92ef048e0374310932d017201a409e80090d6a1adc14a85e1857a24fc06640dd82b24bbc045805f01ba106499680b90bc2105c78645e18e4620e43db841902b24bbc20b820c81bb056412392ef027a022c004805f08324cb405c872310721edc06e80df9d821dec4a78d7f1e110376045805f01721c8c41c87b70ec21cf40ac824700d204f435a86a90d661adc14a82bd196e32e499281430dbe1b7479180130022037c06e8db107ba079c3d485f30bc232d41e84e8197423c222eec24725de01a409e80090d6a1adc1ac8ead198a395415e8cb7127e177c2ee8f249cab017c74043598d6a1adc7948ecd1e86459415e83591e6536ae39288270f5a1c8c41c87b70e7a0564977813d0116002402f820d198a0e1c2d08013237d083609e808b1e863b341068f331aff0cbc986419383263b324dbc4250931168639288270f5a4bbc2d08ec6852b1c9c40b87e1027a4cac14a472b82d205ac78641598012196432686b30d6e47040ac419183223b3236cd23d01710cc611c91ce82b304f400486b502b20cc42028621256e26dc72a433182b20cc4199d2a31e190cc60ac8dab1d5204f4045800900be1ad435486b30d6e05ac39586211c8a1dec05c872310721d843db89b71e0e01ac8b28f09174203341228ec1031e177c9868cb71b0a07a41ea833106660afc36c85f9196b144c3854ba18d6a025496089b2936f1dec75486b50caa193435b83830b4e171c4d689af1afe32d406682451d82099c0f18ba08e570564754808b00be104c20a84191e123c1c722877b065e169c05c8725104e1eb41c483a71e21056609e800902b24a8c20286b50c424c247a1840f0816493c95a4159a54604f400486b50d661adc92e862102b23adc75c86df197226dc4dc80cd057a4be20acc1690116017c92e86211c8a02e439388170fc204f435a86b30d6e05641c19165238a4bfc15e8cb70e5632e297fc06b0012168c0b4813d265547160b4808b00be02e439188390f6e1d8439e813d0d6a1adc14a91c5057a063c90b83d1127e079c1f380a103fa02b470a41599c8a04f400486b50caa193435986b70b8e4ad40ac85a7135a32d46c082bd24eb1b7c2d1ccf31d99056639188390ec21cf40b4813d01161ad435486b30d6e3d0c6d88295057a063c65b8cb90286079c65a86dd01b2037c06e81fd0be6168c3858e3f02b2489c70a525d8832391492e841524b549760b4808b00be02e439388170fc204f432a864d0706171c93a81690116017c05c8725104e1d5c06580bf027a1ad435986b725fe169c65a8d81057a0ba436f8ecd24ba074297fc1690116017c05c872310721edc3b0873d027a1ad435486b30d6e3d0c6d8829508261ea415e85d9a42e32dc65c814307a217642f086dd0a26037c06e870aa5fb1eac96ac8390f6d0f8604b83e08fbf1f7c0a14f01864e3c0295ac6b50d661adc7948f2f0dbe32e44db82bd1d8633ce1228cf2a52f017c05c8721106e1c3403b80051c2d49d675b932b1d71496e09e86b50d663ca479792418dbe2c5a6fdce9f028237ea916ce0902823b028e1c6b30012196432686b723830924189831b055146f635a86b30a8a193432b915f8aae12526d7c40f07061ad435980090a8a017c6d7832b065e3cfc93a8e9907193cfe35a8f37812e0f92798d1c3019936be20786b50d6600242a2805f070e0e3c1d285a71b5d3cb611b82411d453c8635b8ec704d607da78ec069048e0332789ced102823852765c25519353ad612a92609d5b017c7978e63090e036c086811b1e7d08660b4808b04313a661d285571e613a16004805f0d6a1acc20b8545070e0e3c1d285930c3e155c79f413da54604f2740cec31c8e036c243810d02363b2a2d0d2ef065e105c004805f0d6a1acc2a28387074a168270ec05f26023b9c725811b022136be2ab8eb49b5b025439188390dea1c8441b870d0116017c35b81fb003e00bc0c481971d0200f400b807300ee036408a83a50742387475a91bd1d59177621080cc851f017c14743c9882e155c2a242958e4a209c3ab8ed1012a4b5475c82e31c8a017c98c818b03960a4c731429182d2022c02f84250bba4bbc12a92611d860a541e487ad104e1c9414880b88bbb002421281690c421c142ee8295090e169474f8ecb1c8e330e08d8943852647b214ac2950a5a3b0a14ac383080e0a52382c235047e3a8a2eec009084a05a404585a51d3e086472345a584a23c121e4c6b50d660024212854500be0f24197838f070e164c1d2861f04a216862ab8eca8793)))) (q (q (ReplayFast.packedGroup 6 0x4bbc2d180df0325168e06580c50c424bbc14786b50d6e02fc0048155005e076432a864d070616f22cac08d246d0a3e0098151001239fc4a792a68283004c20b80cb017e054400486b50d6e05040c9828f02aa00bc0fd80df81be177c4a784151e490a3e20a8e748283032c004894f01ba1884722800923a6101406580bf0026054435b8e7f1cce39dc953808f028207ec6fa8189019e0a3a296c5df1c8d0f2676885a71d3d0cce11f8e9e8523167c73e420d9d6a474c73a4191a3fa1c3209ec01300121ad435b8e711d82024c92a815481bb05b40b88e5c8027002435a813d0026034c06e81910b2a02448f18f19041a070c2ec8cb51dc1083612b8419063a3cc20c8c31f01b905ae35b86f681bb05ac09e8013019e037435a81911c121dec8f187df1e11064635b86b5027a1c640b5c13d0026034c06e86b50d6605ac9518ed91dde4904774416b827a004c06780dd0d6a1acc78992a3245a05ac97792411d9905ae00980cf1bf64a8c06e8f13001204f435a86b302d6064495a806b2482168a0c8c6b50caa193435983830b4e171c4d692751b0105ae09e80dd0d6a195432686b3082a171c92d85a71b0205ac36f83a71e8105ae35a842b19d9037600980d3027a002435a86b7083218840b587191db1004e09e800901ba004c20280b7052208340e18e070b4a103c36e8191266908361488013080a037409e80090d6a1acc35b825706260a341068c9b0de602dc95183330a5a4a0c75b43339dc61024774420d84ae00241068c9b1d8e10241e4429180260a4473083328e330af4567429185220af435b813d0def1ad456745e184022d8a148c0130d6a1acc14893090bc2103c20591250d6a37ca2f0c6b50d6647522d2d2531ddd0a460098009041a3b042d29299078e10241488ecc8b4b10341e4d2a31d99083620285a482d7169475e401381ba04f41e48013041a070c70385e102d6064602f806d0d6a195432686b30d6e2b3c58b8b130c12078c2ef9269162105ae06e8013041a381c2f081c3079204f404581390012017c35a86550c9a1acc0b586dd1d3e2c5c58986091622171c1c19299245202e437b91cc82d7004c06e820d1c0e17840e1808b00be105c38c80b902d6064238cc0090d66004c35b80cb06260a341e48415082e03741068e070bc21c94413872902b226dc757415980be0562106c013027a002435a825708320834379c069114a0332106c3c9041a08c438c808b00be4a8c75b816b0de51c661e4820d0462002435980130b431adc2cec25706260a34296c05f0b39083600486b300261adc12b8313051a017c20c8c9b0dba3b3c1069261237a3b0c1d3872a841b0f24004801304ae106436e86b30c3e164c35b8313051a022c09c805f1d3e4a8c94f922f0db1004e1e480dd027a022c02f86b50bba1dd4977921b01721c8c41c873d0ec21edc296820d002616843bd8f0722ca3c245d085df261a0f5400a83e703d207f410080ad1c1116862d0921b0bba022c35a86b7057a24fc0a1801101b2036c0f381fd040207fc7068e511b51004e106852d0bba022c02f83c901ba1dd4977921b01721c8c41c87b70e4220dc38c813d0d6a004c3bd8d7f1e12025c8f1841318663822009c20d0a5a1774045805f079203743ba92ef243602e439288270f5a1c8c41c87610e7a04f435a86b30d6e0af465b8cb9127e050c009801101b2079c0fe820103fe36a4304838e9b5338fc70a8e9d00aa029a106c52d0bba022c02f83c901ba1dd4977921b01721c9c40b87e10e4a209c3988ec1041a3b4409e8e5526560d62106c77525de3b042968ed10bba022c02f83c901ba486c05c8727102e1f8439188390f6e04f435a86b3224a4cac1064cc5831207e40fe91cc936f032c2098dad065e3ac23bac52d0bba022c02f8e4501721c8441b877504c60f22296c5dd01ba14b420c8009136e169476049b78bba0f2411a89b68a5b4c544db83c981ba04f400486b5079214b477785d91dc236ac65ac4150dba3af43efc5df16251b761278f048bb3381c7518eef0d6a195432683830b4e171c588452d87920374045800900be1acc35b841904ae3c14189861f1d7a0a342c9852d225e3a8c95182391dd205ac36c452d8012095c20c86b30c3e1adc18986550c9a0e0c2e1829f1da90f2606e813d0116017c76c81690a5a3bbc12180b90e461c943938839104e205c39e87610f6e1cc43f083c91dc236ac2ec92ef22663af22ecced91dde05a409e8ea3198a4cac77443c981ba3b640b4808b00be14b4777824301721c9441387ad0e4620e43db813d00121ad435985d925de3af43ef86dd074a08341e48ee68bb33bbc65a84171b5d14b606e8ed902d2106429692ef04aa44bc75e87df074e3bb2296c0dd08323b640b48da9027a022c004805f0d6a1aa435986b70e0a3a8c05c87230e4a20e4413873d0ec21edc398852d1dc236ac2d28cc51d7a4bc42ec8ee88a5b037476c8169027a022c1c1852d25e2050c06d8e4a9b630af41498c309b571ad49284cc5890e387265ac3830c9a19542e386b50d663b647518eef1dd21b7c2d38d808fbf022c02f80dd262a02e439288270f5a1c8c41c873d03c204f497887de936f022c3d4c05f0de51cae7638e47065e492c39b87b3070d1b7676c82951ddd17867228f2d0385056606580bf0d6e07ec0fb818903fa481a06ec13d0012) (q (ReplayFast.packedGroup 6 0x3b1c77186c70d6a1acc36186b70452383c10080d116c6079c5b5876110721c8c05c8527224a3cca0b5c0130d6a1acc892835900fe0a4414b86b50d664494004912b057a05aa148c2bd00261c140b4808b0d8e1ad436186b704520f24148820101a22d8c4648b6709b60f3475b80b9031e1d9a1e4c0090d6a1adc89585e11b6901fe15e86b50d66449400486c70d861adc32b8dcf1dd2019c26d81c3127e04bc14782251d122d8c1028e03008e02ac913807f223e44fc1b28e231dba3b9c22f8ca886b31ad435991250e0a05a40048dcb1d7a3a7c76680630812136c0e183590707011c89c43598012372c09786b50d664494766808b1bfe034405c8727102e1f840c385470a550cce39380b8852f011c033913703850a4636386c304521ad435b8e031c26136c5b18df903860a3e025913883871b1c194415583fa488a009c0090c9a1adc32b80130176031c0aa8dbf0c424c440fd801f145e148c0acd13f0925055677e8013018e02ec32c864d0c42055475882ad1cb20a4c7908f390caa193435986b7057a30f461c86090b7e30da0aac01302ee196432682ad0c42070c1c18013018e02ec32a86b702aa07ec01981410b7e44820a0c0090d6a1acc6e38dbd1bda44ac6f38293028105560aa82bd02b20a3a0aaced11d3e391c1498154851f1ad435b8c391862177c99b41938526036c11f8063031e064a0e1c29700271adc0098095048a07ec01281c3041b105406641c38d6e004c04a824503f6009498180df882e033204dd2670145004e00985dd0bb239c2009d2250c424c4406f8efd0cb2193415680130d661adc15e809b1d62396479c8063031e036c1498c3d187218240c9d32703a1026e32c864d055a004c04d8ea505260c9c727415982b20d6414a8f0082b3136c99c82931d6d026e15e86b50d6e24344888c3118720f3410685df079e036c75c818f0432044c39988170dfa1d9400b81e7006e026c0fe80a71c29037e31093110cb2193415686b50d663b047638e9f1c8e3b4414980df070644940aac6b50d663b3499881418dbe31ba06fced11b4e1ad432a864d0d521acc35b8ec30b8e0f2461b8c6b190a320c15d84dd09ae1b6c2ed85d50e1502ce32c864d055a002435a86b71b8e36f46eb912b1b61004e009823b04723aa2009c3331d8100262d180df0a5a168c0a0809702aa064c05780b301be004c00486b50d661adc7338e6d038639ac127831303f60a34019815907c9070e0aa80131cda399c35a814122ca0f1c06f81510caa193414781c30b8e446456a8a9323c6480a147c193015e02cc06f80090d6616820a0c5a302aa064c05780b301be004c004805f0d661adc7338e6d028202548f2824f03f607f41898189242905060098193015e02cc06f80090d661adc0a0859d1cd5064e00491d30012037c14784d90b46064c0aa86b522ca037c009805f0caa19347338e751cda08cc14881c30b8e103c2d391ff116a484a0c9c00923a6037c0c9852d8012136635986b704a60c4c14f80131cdd064e0c9828f8b46034c06f801325ad064e004819323a6037c0098e6704664b5a0c9c5a302aa004c7368e771cce064c20492a31cf5064e0098e77011e037c004805f0d661adc05c92130e4a0504735882704ae1d5c939831282ab470c06fc01301be168c73840df81be002435a819322ca0554977813d1d960a3c35a9165012e004c004864d0d6e195c26c85a51ce9136635a9165012e002432686b70cae1694009805f1cda489473f80d3081e02e439288270f5a104c9438f3e82ab1ad40c9916502aa0a3e06e841d051d055606f87050d6a064c8b28097078e004c00486b70a5a36ac73a8eaf01a6055407084d88a5b037c0c986b522ca025c004864d0d6e195c29685a582aa00c41f2841d093114b63828291078e004c02f8e7f1cda399c88c840f01a6104c79f83371ce60e8494b8701001a0732148c6b522ca004c004805f083e1cfc79f8031066e46dc7398e6d1cea399c735803f0742034c03b870d106e1d4c14892588327064c29681931c8a037c2d180131cfe05047368e771cce023c20585a50bb305b472045a581a60254009805f0d6e02e439288270eae39041498cc5039514b697785a3028108362968e628327004c0048419032608340c980df0012474c2d244d99cae136471745a58e0a004c7368e771cea399c06985a5090e390473c816d19851696009808f1cda034c06e8e7b23b21ea20c9c00923a6064a26cc293022e47b2147c0090d6a1934359865701ba457c2a241938832037c00986b50d6639b473b8235011e064c12a861f0b2639f43af912501b9064e06f80131cda4a8c0098e67011e08d406e8e7b23ea39f209ed31524363af206fc01302a2002435a86b70c42037c738877b01260554018813d0bbe1364784413d81be04f41228ec081bf188400480df25de091c8e9828e81bf037c00980090d6a1adc0c985a5012e45941f28e75006205522d2c1930c42037c00491d30026002473a814100d633ca0c9c6211c8a037c009800900be1ad435b8193078e025c1f2803300620cac8db8e7f1cce4464207838f0f621f8c3ad92df0026017c92c8e6a832700243108e4523a6064a2d1c00923a5064e1c1922b0026017c73f8e671cee05042d3832f25da0e3c73287b103161f8c3ad81cc8283004c98840df8026054400480cb0282) (ReplayFast.packedGroup 6 0x7fc8f8909c81730a4410c90a1213e3dd48379049011a0af40b480db0776050c02f808d046a0bc43b188270e6202e48588295021902e63b088390f361c8c05c42f1811a0bc21ddc2bd011a08d43a088170eca0bc60f681eb031206340fe921f210d0a5608a811b052a42ba10cc291047e0864149904320a23d8c826808b01a60af40c792ba85df013c07e4219847e018c10c8f6b20f241d482180d3011a063c0b691cf23da1d5c08b8827200a1d8c91381fd03d1086611f808b02d2086415e818f03da1d8441c879b263908660b4823f216a41347be80d323da42ec08a811b022e431c14a82190a590a560bb8559030d0a461f28291052a428484f8f7520de3f7c11a808d057a034c10081eb0ec220e43bb823504c102e6069805f046a02e429382ee852b0a4c1dd904285230f9414a83e50522022c0b482f12142427c7ba90491fbe08d415e805f01b6080426b81ea85e305a40458063047e0bc485a9051057a063c2cec0db09bb07b426bd2350ec50bc611f806301160bc415e818f03da1d8c4138757239d0bc611f8169209a3df406991ed2176045408d90c70433036c11f806302d2022c19182190b3a432210cc0db047e018c0b482f1047e149c10c43e5a14e435484190c11f1e3fdc119808b031e034c1e7c201079b097c0f4429187ca0a4414ad06f20f23f3c83a8063047e022410092be85230f94148808b02d20f3c0b4808b047e0a5485a9051057a063c06d8143079a07b214ac23f00c605a404584dd01a60a5426b80db23da045408d81170646431c296859d8b42167436b82f185e248d43ce459d8ab205dc2ce84d88b43018c2028421084a1b6486285a72199167676286cf0aa914b68098abb09fa1154223810089bb05a40458f7d1ec60af498e80db25ee050a26cc545089a13ea26bc23f00c6022c8268fc5057a473c100926f03d50f961f2906f0526410a1f2c08b02d20eec1e7d0a1213e41247ef8235057a036c100814303d60f3696e87408777022c11f829320a23d8c8268fc501a60af40c7820104be07b2148d07f21b60a441dd90a287931f8c3d04295847e018c0b4931d052a473a1ddc23f00c605a404590bb20aa0af406d91cf02864bd43ad43598da60ca214ac757104e1e72148d0a303cf0a4c82a41c3863e004a09ec7a30f7103760259168816701fc18d8013a566004a04dc6b725bd01fe0048dd28027004c97780b31cee4c4403f8e7500ca101c1488e6d1ce239bc0048dbf25de39ac11d922500d204bc147807d1cca00dc023804d03fe37d47398e4101a20fa40b6809a816702cc77880b3002600246eb8069025e01f4024804725d238aa059c0b30386004c9778291027a05a491280690d8e0ca4097808500fa007c024804701ba0a54146931d0f421f8c3a181e71c62055c70741e78d6a1acc89281e6852b01a432286550c9a0adc0ed86a1077616f20f3c1691c6e136c14a91c681bb02cc009806905221b1c194812f00fa011c024801f010a0e6c977828f03860af409e8169244a095403f81d903ae03742c9828d25464c743ce87a10f3e209c3f188170f5a1d0c3b28e3706b23a540c681e686b305a490b840909b60e2498740b380264bbc0598359002502ce00486b50d6637b489280b286b301fc32686572549070e00992ef00d23afc0048dcb025e070c03e429180260a4403486590c9a0f24193835887930c9c12380690cb2193403e82a702fe4b3c0ee802b24763c721acc01f054e4b3a14bc03306fd0a4600483271ba5070e02480471c3e055c6ff41938726125206ec6b7112501fe2118eb480274a8c03f8e77011e004c7388e670e0a39c406e8e6d00c639ec8ec80091b7e019c3638329051e399414891df1be9050604a911680ff004c35a86b300fe3c248928f0d09b63bc40048dd7051e050476c8e910d8e1ad43618ec1044a07fc546416b84a2187a040c0670096020203fc6b50d66449403f414180ce025435b812f051e064c03e40b38012372c89582951bcd01fe05980130e0a05a404580090d8e0ca403f8de11d623b8c7998067051e018c9848e950522477c707407f80261b1c19480b300121ad4359807f02d6070c6e38eb700ce136c36f89b523be05020e1c16b00c605041c180092256379c36f86b50d662c5a0a0c40b02820254382816901161b1c36186b702b2030c0e1812f051e08b40fc801f00f90a4610580d12399070e004912b1bce4a3405c8727102e1f84995416b82821c140b4808b001237b47a18067025e0a3c984816b23ba38520b5ce9d01a2082c0b54141812a002435b8dcf025e0a3c0a08193803e011c97081f8828300248b48dce80ff004c363832901661964326807f055a0e0c0a0416ba4223ae20acc0950d8e1b0c35b920103ed02ce0b580130166025412886b703f6062400f87050c9a1acc32b80c902ee187c2c981590012371c6de8063039a036c149920e82d702cc04a82510d6e07ec01292a0816705a4359816b018e032430f859301663ac476381931cb102ce359816b0192031c30f80130c9a195c0bb807f038602cc02381588387164c3828e9f1c8e018c06d8293241e073a03fc01303860a4403f41c38d8e1b0c11486590c9a0ab400486b51b963af474f8ecd1c8e136c14981c316a20a3c6fc416b80261c140b4808b001205ac6f08eb11d8e018c0c782bd03ce011c89c8ef883cf))) (q (ReplayFast.packedGroup 6 0x63c11d82bd051a1e6a024c123009245a2155c01300fa07ac177907505563f9486082a3209a0a34068823302d2036c1988f7d23da045c809881f0316423402a81890b460344146825d05e21de240fc1cb0a4f1d648a78112866308cc147852721190bbe0f5818f04660aac009807d051a0bbc7e7820103d21d8c947833085df063c11982ef03da07a415e82011fed0aae0f5801300fa0a3415590d520f242d411d82bd031e07b4177c763251e072a155c2ab03d6004c03e881f20ea3df4069823305dd209e02884d685df43040b4828d209a47b408a811720260bbc13e88258d220ab240fc1eb0556004c40f807c8f371cf40f6926d0f35208e34882a4903f063c119828d103e3e3c198875523c249b438a81e903fa489c812852d022e416a40fc28d031e08cc198875524da07b40f482bd03fa07fc834881d80a2029a178d23f02250aae023801300fa44e4151c2a30ca60aaa0f5c01300fa0a3483790a7213e428415e823b05e23f7c10081eb0eca4c1439e481b81b6044a178d06f214e05a484f823b057a004c03e828d05da1e6c93682f09033104492643cd84620f32378c0631c2d1b9635586e488831104378475f811e1d7a380c23323e901960328700892312442494817811a4b92409c08f261920360478d7e900f102492b48058d56479a401c66b22851ffe02a91628ffb1adc8b6420d80d6083226ac08909a91fde35892808feb1ac495447ef801244aa3f6c05503711f96355919e8fc71adc8b5407780be01da039c05f00e501e602f807880eb017c03a407b80be01ea2f5c6ad0bd5179e35685e68bd31ab42f445e58d5a17922f1c6ad0bc5138e35784e289bf1abc26f45818cca16022c1c6650b05072e03181ca8147022405141e9811a07a20a1c08b02850e2e032838a871301941c4438780ca0e1a1c7c065071d0e36032838c83a3018c0e841cd80c607320e7c063039d044e0308112821f0184087411180c20442085c06102150f4604783d087ab023c1ea42898cd20a22143c669050d0a2e334828a88cf199c233446b8cce11aa234c66708d111963338464850b19a414241ed811a07b21ebc08f07ad1a6633186988dc31aac37042c18d620b02272c6af09c9138635784e08fc31abc88442c58d620b12161c6b105851a76331869c88c7199c23146e38d561b8a0f5c08d03d515f6332857c8aff19942bf43bb8cd60eea3efc82f10451f6e41787fe8f9f20bc3fa4757907e1d5a3dec83f0f791db641f876c8e8f20fc3a346f9904e1be23a8c8270ea11f0e41b92448f6b20dc40947a5906e1ed23ccc7a50f311e1e3d287868ee71e943b9474d8f4a1d323e0c7ef0fd91ee63f787da8f6f1fbc3e747ad8fde1f0a3a5c7ef0e951ea640e880c8f4720743e047a1903a1fda381c84b0e051e7e42588068f3b212c3fe477b8f46206a3bac7a310091dbe3d187e48ecf1f8c40c47618fc6200a37ac8390de91d3e41c874e8d83211c360475b908a1b023abc83d0d811d4e42186c08e8321043604641904a1902381c81f0c81005e38180168df31be400b46f58dea005a39ec2bd02d208ec176433180c60cc2399c0db00c24832398c04722d11cae03492ce8e5319a495c47278d0646c2392c6b323651c8e04a91788e4302548bb471980aa459a055c0910155162e336858a83af01a40eb43df812e0f7a1f1c09707c5077e03481de83b701a40ed41d980d207620eec06903b907ee04a81fa83eb02540fa41f7812a07da0fcc09503f11bbe35986ee8dd71acc37542d58d6e0b52374c6b30dd11bb635986ec88fb19bc23e44f78d6a13da27cc6b509f113ee35a84fa89eb1ad427a439980d60e62042c067010902a604880a8814f024405340ad812202b22c4c66d0b11164633685908b1b19b42c6458f8cda163a241c66f090511fe337847e88f719bc23d44818cde1202351c66b0d451a9633586a485b71adc16d42d78d6e0b5a169c6b705a51c160499102829f024c0a7414d812605320a9c09302a513f635a84fc8137025404d46fd8d02461a37bc04d22691bce0048de48dbb00246ef46db8012376a36cc0091b9d1aa60048dca8d4300246e346458012370a2f0c0091b7917760048db88bb700246da45d9801236fa2eac0091bd5169630086d48b4707f40dc45a1903a1dba2cec23504c514b6069927889bb0b8411244d7812202a405381870c0a087c88643bb897e450a14ac2011fe1043610081ff1fad02e6923876080fb02e403e90a721aa420c860810d1fee08cc045818f09ad04360338047226e436a03ec07d20f2428485a9051011605a415e80db00c608fc0c7829309b901f611a810d00fa0a5483a904d02d2036c1498527211a012c1dd452780c64af214ac235011a063c14a90431f8a0af40f6876110721ddc10080d104b9135e06883ce852b0a4c0c7808d00c608d414a8fcf040249c214ac29302da063c0468063046a0af42ce407d80ce41bc7ef8157201a0124091807c821b043414a8047077744e485d4295852a0eea1f2c04700ce48821ddc04700ce44dc83f4295831e023411a82bd03da1d8c4138731008e019c910829107064152148c16900c60a4c973410da0de011c03392212092036c0308169213e0af411a882d05e102e614880b9214e435484190c11f1e034c0c7808b0466043210cc0db02ce034c031920924f104361e6809103fa) (q (ReplayFast.packedGroup 6 0x18248dc4f178be6078c41d878f05813c4e0d181a50cc13c460468231258d3c360ca81d887af101c197838f25fa0f5a784c40b065e169c1c74f0787be3cdc28c8dfe9e0b08fc0b892629e0319e43714efd82ea033277cc17701993bde02580829de31a342b785be909321244144eefa2261a62776c5650b053ba633192cb21fd3b9e7dd811b1f493b8e03584968b5f108c3744341890e0d0437485af07313b863e0875a9dbb025412780cc9db3035c06d8fa69dab1bd43874ed180c247e2767c05900693b360c6820525c53b2e2b7868f0cc102e6118825d01724b8a763c40f0b320e2274cc41b1d313b167ff9001090e3ff2761c5090a921fa43f587c90efe11ac232839f0c621a5a760c5e51d7f0b8c0f082d29d7b12c425c83789d730bd413c82d29d6f0ba487f910723313ad688286e09d63158c2bf4eaf8a361b52756c51b08f53aa634286a2820f03840a64101820e00740804ea58cb61622751c50908d53a7e22383649d3b111c23d4e99867a0e6274ac74d02c13a463e7880a9d130a2431e8582870317ec36a437786ee00841c04e85a30e193c2c54e8184de1e1c1424e7d8d5639ee3db875a9cf31494280854a9ce7145c223847c9ce317bc6e94e6f8f921fcc2be863b08c539b622284b108f9399622384809cc70dbc2404e618be6397641d879f0bcd396634884989caf0da472ac44508fd39463a987a90bd10ce632d858b0b12016419c83789c9f111423e476b8f3e1daa725c36f0b1d391e3c9917f2585391634882a69c830b8c16a4e3f8e961d6a71bc56b0b111eee3cf87ba9c630d2423d4e2f8d2212dc2494e2b86d245c2711c26d050d387e2b680349c3b14942714e178116023c6de8e158876384e3eb8e0f8f961192706c673232538263bf84650c62464a703c56d0ad600d2701c44709e937fe22684f69bf7099c0664df985be1b526dec5031b7937d630e80cc9be703dc0b04ded8f521d4a6f5c6c10c5a464a6f3c83b04e21e3c1624de58d120bec6f0c53b0dd9377e96586969bb709c41624dd784a2065c0fa4dd3811e02346df4dcf8efe202a6e5d2cb2325371e3eb8dc38efe464a6dfc5650bd136f621d84e49b73018c3d8925f23c2498c00681cc9b6b02440664db1803a06e26d7c51909f536b602980a89b570af41794da980aa06fa0c8c389032201da6d3c17701bd3606030880722a2044a6bfd053074e413a662c66d037d330e01f80d3075a01da65ac0470151326e011814e98df13bc3824c3d8d121baa085c16d0526042a619c44d0a2a14bc27a494f81c2224e0b9814c83cf05348e880e909e901f603e81e718651d961e180848b6b16bc2da866083cf01f44a7807d03ce224a176c5730cc1079e18f832721b6063c11c82bd03da1d94982816903ce0bb239ec2930e790cfe1a0833f0cc130de8f581cc98670c9c85d429185260a448f781ca98630cc41bc4ba1864a1b525b5c41507312d8e222847a96a31f7c3eb84de95ab186c3744acf8f020a22517c03900e526de19086d4936b1a2429986ec929f0c9c83f493f8a021d02488c6230da924362b185829193032c21b4893a1460c9c03e484b85f20332423c24902fa037a413c17d104d211625982ef888a0d9203ec2ef00fa433a421c05906f101f6177807d217520be119859b0c1d209e12b913c80fb0bbc03e907e8eab09c416043c18782020a2d1c51f08f9135e01981be87cb451c0df421f8442087c36a43cf87fe02a21e6c78f10750bc619a8378852b070412fc03306f5048e119859b22c2073206cc1cd0eba1ecc1c5407d85e2063c06c807d04be048c421425f81a608c404683ce8433147c36a412381b20bc403e8123063a04540ba80d300123bdc12f8827212d05568a381c08247034c091922703fa20ba091c2950432048c028818f046240740aa852c8433048c028818f0462049409982190eaa4784936871503d20f940fe882c8433063c118926b0b2608640aac70d251605540f4421981a614b403d83e520720e9489390308247048c84b8123024a401c10c9046852b05d418e83cd05290f96069852d00e600fc81543cd80a2002477b84d6852b0c7484b812381a608c40ff85a2821b1c0c3be40d985e201f406c8123108a063c046810d079a3d2a086c11501ba0432091c0d900fa0f9409140d980fa0a5406c884581a2210e18e8ff081b3036414a415583fa029a06cc07d01b2048e18e8f8481b301f40ba804701b2454c09180a9085e061a06cc15501b20bc240ec6890dd103660c7823103d21d8c91f80af0e6204bc80e905501b24a1214ac2f1103a0a521e6c20107990a560c78231052a3d2c10081e90ec648fc7b1884182ce036c9424295821a0a3c0c7808d052a0f32113c25708460332086c18f021a2102111c2270da2088a40ec2f1103a063c046922703fa0f3241cc3b90101097e0c7823103fe097a40ec2f11072210c0fe81ff103a3dba421c18f108308c412f483982aa20e241fd14b0b0520f601781c090730bc40c7823103d21d8c91f8383203a036482a8167250920de3e984de905f08c4046825d079a1de4002928900e520b61fe80aa903f0cd41be479ba4661c522d1c18d007a07a478b8072867702340ff818d0799097e12f81e886630cec19c866085e3428c177c31d00f90aae34485330dd107ae0d887510ec501f6009807d03d60aac83c90b521aa) (ReplayFast.packedGroup 6 0x3cc07888ee9fef01a40ec802b01993fc641587f30af93f862b285671a693f7635b82dd0da93f3630a86870dd13f2e33a86969d13111461bc6910cc11f462fa8c36899313241b2446786a61f44233863b0c7e160c80982868fa31f343e887a10f0e3a227e2c3531ec715942be4f338c6218cc81c4f318d160c043764f29889a13d474c8498986f0d442e7857c93d705d476e49d58ce61a5a4cec5690b1126363d687f8930317e405087530f460fc24b5c691091d248e280852509bd0d761ae836d0069247e02980aa923319a47ee49158ad20e4c2e148ab9fc60272451cc3700ed027604e889690fb198c254850d1b950b9e34186a2813b228c17380ff013921c633e85670e1521b617187258d0e1c92353c5090cce09cc1748f1685cf0b9c04ec09d11810fa62f89046879b158c332870a85cf228c05d8f29030d0826770854a81ff12ec353409d9146025c443809d01fe2494104886d123e14447b186630d6204fc360874d08660b9a104d01d124604fc04a809310fa41c207fc8a3110e027407f901d041226a41e685f9086641921e6d01d11ee0f342198974879b198c35886c10f0e4b0c0c288708413198c05e8091012a00ac0498507027e09cc35890711f9a410410486c10f320b0c14981d720d90b96222853304231a2424940ff910e027445182110cc60b9407f8991079a144c2198972879b078c2f982731e2e0f34174813f134a40944c640ff83c617cc13980910052006c04a8511079a0fa47f08157201e061407f43e984e617cc0f18511079a04fc3318f1705d227347c789a885cb02744e1899d110e228c10880970122024c2888433130217e40508fcd1f8a409427c89eb1fee0b92108c8a3110e027445585150a3a0fa4139866303c617cc27f86b11e2e1b041e682e30ee6084484043e9910e027445188ab0a3a14544c08fc507d122ae27f88ab0a3226a409f89c304e617cc83748ab914625dc0508091012a024c7f08fcb1f9920163db84628a9b17e4832409d910e198c35880950126143483f809d1ec6247c360901d0e9a248c09f84450a9a201425b907710fb078c49848058a8e02ec0c3454d8a1a126c254891506ca0b9e48c80a102bd027683f888711460272172c52310090276331850d0d6202742fb875710564474360879904e619dc2a382e5203a0b9c43e8fc5058612dc79884a911550b9e35885f710761e7c13981e30aca3c5c1e685e505c604fc3038c3d1fe10b9635885f70d821dcc41d8097012626740f185651e2e0f3438182e3027e10e44c68daf09f625cc108c3590142096c108409d8cee14342a386630d62025c0488087012a024c4ea875b0eae1f04415911d232612a445582730a1a078c78b907120963f8485d82e705ca02748fd84090a9922ae24d809101263ccc4b5901d088a3f141b288ab1f99275604b80910bda17e42f9906513aa267428f836f080541fe83f8886a107181c371507f8a1a127c33186b120fe1d5c41590ff112141fe2f988baa0f7130424950758a2a40921f4c097012200b400d80931f9a41fc1f4907b086a0de2839c82b23464b0a451c8a31fc6221a835c28720cf1e1c41a9192a0a317c446c49758a26141c4ba504d8122006c04a802b037e08aa822c4c508f540fe33b9114a0271e843c14fe385c2024404a826b20253f0e13780f1050d3dbe13782869147228c44b49478d5a251a7b5c68d032539b628d8e6c915702844c0487190c2407443880f111ed228e82888c11f86419c18e903f027e229428b8515209a3dac45188ab02663f8c24f8f6e9d2b3a543604fcb83c613fc358866312623f1433b85170a2a146479989810bf2372a7e1cfcb1f8540fe05e802b03ae0254049903f20d641cc1498890a023061415b4fe38122025480881571fc53f0e191831d017a00ac0eb889120ce3f0a7eec7810e513f0e0fe801b005606e40488095208a41d433686d50c02227c0508fdd1f860a4c7f15081827e25d283cc82b23461ca283ac88d035e22c2837c1e3079941a62b2857ea04b025c049853109f13f2e05e80bb012e1acc18980129f93024404a8093027e02848128fcb03fe3f22833c1e3117538262848663093e1d6c3a087b71c1141962f98980a08b422c82282932109416e250905588761192829c4b51005407604b80930a2e4072436cc3312452186829886101ee21b2829c0f301e223ca828c2b50176061c827c6830976461a826c0bb0a2a061a824c1e3079643048268293213d411e2b281e320870f2c2f4503988ca40c6143902b8f0e1f42812c091012a024c7e390650402419a80ec44709f539a600d802b03710f36358809501260b1473483cca02717fc114500d8be6078c16285e5200f1ea43ca500189860ad43534fff8ea61e842be4ffd8f5217927fbc93105d227aa7f8c9b905d2248a7efc5690cc13f3e00d802b037d3f1609f89b29f1f025c0498f7d889a14ec27e4f758d621d5a78bc6b11e2d1c2633b87089edf024404a82bd1fce055c80a4f3185c63cc2792c7871e491c2614d91930e1220d27b5c029003604127b1c5f312613d2e13891489e8714942704f41812e024c79cc44d09f53cce4ce849f13853cc604a8093210242f415e90dc8e0f1c1c2324f2f893e10ec707ce0f0e813cb673d84629e531a0c26186a49e4b20d434c4f23849a06740ec4f21848e3c3278cc6ab0be6))))) (q (q (q (ReplayFast.packedGroup 6 0xf463d583ad07a2040c89f806b219a01ac88f90369da31a3424c48078416028a3d5c06b02060f4486f913f223e40a21e8c10300d6433489f810307420e9c1e8812d205d0f4608183a1074e409c8174103a27e157c0819103227d040e03590dd0206406a093c7870515040e1cd90dd024e040c033802700320de41f98f8507ce3e2c197806700d23dc420680c100ba008c2cf88070f564b541e884d309b6053c7b34103824e10341cd8027003243741bc83fd07e644fc034805d074e436c8739059214a3fcc047816f019e040c8688ed1022a3e02081c069214a4164013801906f20fcc873805d0c4243ac08182411e1204547d050dd80ce44fc035847721ba3d3a80dd0c92035450e3298498a27f049c89ec5231dc544d634c90f9a34a0a1a768c0d304661f0c768870d000601ca87ac3a307523e4a879d0f921e60ebc87a50f987560eb487c50f787420e9c1d290f6a267063c378503da07a3c6a895c23924d521260b68942891321248fb4127824e12247cdc55b1dc51d3e3a787769f2f3e6c1ce8f96a18f111475650678cfe461a82acf251edd40f601380190cde19b41be47a78f4e1aa281dc50320a940d609690348913049c75a8488a06b12c40815033a0ce4b0a7cfc02700320df430083789f0311dc0814eb5896243224e4cf8b073e3e022d4c06f138a16a42d38697200620a475a89c89eb30e9c1d090f6824f049c4534f558a3e2d8a7a6c633050d3b0e41591a31edd26ee06284368913049c4dd806700d63d4c81a9037075e40cc2ab806f138a173424449bb93760e9c1d2903b204240f42ab91029377019c7ac89bb0ab601ba4ddc06700d23d347ac81270ab627147ad859f0913173c4de90c71375049e0338547024e01bc7cf8ec31eb23d5c7aa80671eae01a47a68f5900d63d4c2a3806f0736009c00c84b709123d6c1cf859f1ea20df485a91329f431ebc92f914f24c6002c9424f558736031421b83e700ce134428f8e63088a12041f98f5500ce01a47a6806b1ea63d6c82e859f22562782761cf9f0a8e049c03580671d863e0c88f8f989f3f151c0378f9e9d8701bc7618f9f895222f2761d027024e019c76191351f153b0e093839b00de03140348067025a3e847bb913d086e0e7c2cf83e71f2a0fcc7cf905d13c23b0c895836f132d44f609380671f4544de2b285ef0afd44d61cd8067024e3e1c0348f7100de009c00c839f0b3e3e0423b837d218e44ce4f08ec3132d44be2b4858a9167167c459512b8b9a173c4e751218cb6193c24a511f825a409a88cc5630af943f611f8942a1f70e6c06283a1074a43dc87e843707ce0fcc82e90faa22f3f740a645c5825a0722093c5c5024e04940e445c5824e17141d383a5220640ea889d1a3051541761978407018a03042c980ef0a8a134c82e838e8b8b0e6c037806b004e006481b83af075a40cc81485c51166431c1be84b7039117162e688bc8b83171432785c0a213147c727510382660722093c06b024e437680d90db874e4082093d0db024e072286dc06b219f433c1d790d5874a4392867d0e3074e43a2866d0cd075a0e8487250cda1be0e9c87050c98046006408243818cda0e02731c4450a3e398a863c68d2169428e33986e0862b0c5436a5073804e00642fe85fb06f503be34380eea0bb4bf41e84959818a009c4ac50278046006407e500f82ce47ea64dc0c11935400e34486f89d8b20ac751d1a3050935fe839869c92b317f41ef4191802a00140c848b98bf61622456c0f712b1220628086e490f3180c8ad48778d0a0ac435148738c061b5242ac0f508d521460358494821b04341424801a0260a122a7c0c5018201ac2a7854480df01bc40147e78d061be603584450929153e226849480df01bc08a81c88a4f149c0e84103804600640814385818a17f421b41c98182061a037c4c300dd071e75a87e680df0b9c037888110e61a7c24d82b110c619ec0e481c70dc1072603580690c0e171443b860910f1071e863885081df01ac03486150b8901be26183bb1112215c06280670046006421b90a30bfa189430a88b300de12d4450810301de03d47ad40ef9112215c035806900ce008c00c88a1020603d47a9859f1e9901be06283bb218210dc2fe849b0986428c3128615116622e42b386071132229c42b806f074e0eb42e588ad01de045c2a784b50fd222843e48ea281df222442b849b00d6008c00c905d06de228408180f51d8901be42b806f00e20ac4447867d1112215424d806b00ba008c00c88010392071c8078d7f20c2098c1c287790df212d407781032005403e158888f10ae008c00c8117052612d4081831d204d20062d690c7100121a68078868a18f1f042a750c5a0564b0a860c67f0d4542f600a838ea177180c2c850b580d601a4858c5690b8542be01281bea14f01a418082a2a14718848c6867f06361a8a850d169003e075a84fc691067d019603281cca13b07ec0fa8279212f0b7c16a508d8316422e12081cca10f011c04143c1809a0f02842c4230731420634586ea89df13bc8da507fa35e075a40dc167103541de22783450cc141c600f80fca0df08e40e8506d82da044a307c1e90ed21dec3075065883e0d141ef42e589620b92825c7530f52178a823c7a90fb141063cf877c9d730b7475c5025a04a03c407b8a5ca04b289c0798bfc90d321a407b885ea01f) (ReplayFast.packedGroup 6 0x23c73b91651cea023473592ef1cce1cfc73f86550c9a3e127cfc0c3004e1ad40628f3700d249dc0094f898cc64472277c17b09dd1f9e25a87e69eff17e482849478d62251a023c047226131be0bd8c6e901f013c1e7476b8ee2203c289876a8ee33dfc3b88089011e17fc2fd880f1f1206ec7eb4f898bf617fc7c447718ee23dfc044808d101e17fc2fd81bb1f123f4a7cec01f004225fe0fa80cb07bd1dc640785ff0e421dc43b583e71f3a032c12883df067a25fa7cec7210ed60f9c0fa803307be107c20d897f8d5a17b4047808d0b8222d44bf85670bd13dfe7bf880e9f3718ec2724f7f8ed60f9c2ff80ac92d313dc32f915c8ee31dac36785ed011e02240468f7f0bf6274c0d782130ee21eb41f7834906aa0d444cd89691f2712cc5b14f91811602346ed4f8d884a09440664f89915e06bc4424f858b4e171c45a4f7f8bfe235a7bdc6ab0ea53de632982d29eef06bc1094ded8efe1a626e9c19503ad25fe3348dec919f1d4c3d183ec8ed717ec3b585fd12f51dae2fe85ff0bda022404688cf035e25fc109876b1ba5240e13c82a4901f1b3c2f6808b011e02242fe85fb120623b447e8dd3101e1eb43dc8f7707de0d241a8835511d223c47bd88f509ca10e47bc4f7b8d9e17b448185fb11fa374c40787ad011e02242fe88ed1eee0fbc1a888e906aa23c41a484471ef312cc23d4f778bfa144c4764f73860242027b8c4c1092d3db6017801d037d3da614e81da9ecb197c1544191865a0e2a032c19100c93d86212817d0dce15127afc18f20dd3d6e344844d0a76123a7acc53b1bfd3d2602a81049e8f0d547764f158a3611f2770cbdf01ee337a277c0e909dd3ad65d383551721272622384f6938b05ec08349bd8a0e46a249cc661066223862b8803491670c4c16e915c8e430674390487f883a13c42a247ab804203f238dc68d0b790e9612381d8873b17d42be42c78cea158c7f88698820717d488a405d8ac6172434c882b0fe6208435c857c804b169c845400982060b1c004802500ba0e941d3906280bb019c0768f65073a3d7c7cd805c80130024012c7ab00491c3e28f84808dbb140c21d84628b531b848839192870b03b473642179dc215420e4c6490c861262037c1b90b1d010628c814e80133e6c89e82c7039201040818117004a01bc43f832300de0e6c1d283a1207a00240628437070a1b5403483fb063a0abc85490ed052624ca0e4c2c7039244f4020839b018a10dc1d28f5907f60e9c004802500d2009c00c90b321f626f42d4837d06460e020e4c2c700820e941d3869d10661f0406bc50d0aa1028e0358497018a0304051405d87360314060806b004e006424b805d06f2028e73990030a890106081804101da3e6c1cd80c5086e017603584972212148c0378eb5093a128c4e2404180ce378c0348f770de60094081839b018a3e6c21b8385063a0c8c7c881c90daa0a4c157851f123603dc47040258206019c012804100ba045c08c8f8680bb010416380671eba0e9482b4041804a045436e4025858e019c012870f1391009608180670e1e3d7406b80691ee20b1c78a8f4700823d241f383f31f0a0cbc7a980250e5e3d6c0b78f891f1641744594025811201a40338f7101860174012871b0dea24e40c58f791eda07d40fe8217014603447bf4f5b8e1e019c081852d1eb93d4e2af8f9a9e93040c076839b018a009c00c8f528e1f0b1c1cd80c500d60e9c38780cf219a433c7f983fd1093157c21b470f8e1e040c01d80728e1f0b1c1d3810300760e6c06280c300d601a402e80250e1e1c6c86690cf214a41642af80d7086e0f9c1f983fd21ce3fcc19780a3127207f40fa90be8a5b035c94242c780d60b1c29690cd1092040c035852d1dea0e6c06280c1004641cc2af843707f60ff47f78157222e41f2424c1030a5a019c07681371f360722296c2c700d60c9c3d5852d21ae0ebc86c452d8f56040c1638f4901ae045c035806910920ebc856852d0e1a1cb4085831d21e1212608b831d10913d4e21b8e6d06f13d26035905f075e418278ac01907fa02a2424c0d300d601a482f90ab21de08cc4244c9b82da43f24c5c3ad1e290b1e033806b02060b1c7c14939811a063c37a42c780d6019c1638f990f5704cc36ec0c105e7157c0c342c780ce01ac7b0839b0182009c00c81191272115c24e845f09463e4c1bc82c70a3a061c15a89c4858f3e7c033806b1bba1b7436a806700d63d8406b80691ee6031406180c100461eac942872f0e6a49b41e491e113163da40a682c705720b2c7c68f7b047e0a4c179818f03da074436b86090b26187c7ce498b80ce01ac013801906f2055c1fe8f489273019c03580ed0182008c7a98939029e3da249cc06700d603b47a98c9b1e92126c6ee86dd003202a405383ff0c0a44244c5813f1bf224e264dc06700d6326c0ab8f689ea7126c0358e73092e148c297806f1d6b263c254899e858f030401182c68f57019c0358f610182008c0b681671f1a3da4163c2c70299171632d848087a317cc6e5410380d6019c89f810307a21eac75a8f5300ce3d6c2e28f509eb7019c0118019073e4c7c7ad4f8189a23d9e28f844509013ad61e8810300d6019c4e48f828f570f4489f80670f563ad47a747ab87a244fc03580670f563d4e88f8f528f57040c1e8913f0f56019c1cf8eb51ea11eae03390351eb5)) (q (ReplayFast.packedGroup 6 0xd542fa80f724423dbc64486ab058e1d6c64187b708d627442344dc383e207bc16f82f5213a0ca409c84ed055e37e40ae81010e9a369436049d18872126c8bc481185be48948a9826b0436481c35b881113a235846ce8d3701ee38a463e867b1b86366c86c84eb1ede1e143db915121db1a0c876515188d60d3c8a88d009b8703dc7b78787106a464c251849f1a0210d46c4481185be48948a9866904d6078410d83c71022345c2f8869b1cb9204616f922522a607c40f7821b0d6e0f1c6e190d909da458c0c091b91a7634d407b88108303481c0c04dc385be48948a9826b03e207bc10d91b91b8538a60f881ef05be025c17a909d065213b41578df902024094714841f205146e62f886ad0cd209ac1e3875b0f5a104c1f683df013246e26e1cd391a7619cc07b8dc318aa09bc1438787106a464c2519211247710d46684dc385ea42741948139055e05745298749094e370a408c1e1217e202c408917f0e9a05747b7813922c63152912c6b705f6439c37684ed0fc7194c3f1515383c2086c1e38fc524490606340818122a548d620983dea4670fbc0d48099045948be2e486988303107c83281d7030148b6312841302d548968318667244a41845f98355245717d4914c75b0f5a0faa912c66704d6307434d91faa4470d5416352218f0a1e1c3db86c10c6e11a290fc5f5058d486e184868b0dd9485e5f78c1d223e306a90ad01b08d1484e6a1849f1a5d484669c849f1a55483e07b916aa41b19a46e5511f8be2447a73dce7b08d545ae799916aa4131adc13c8ecaa3f747ec72e5207867a106c1ef5201a3f639428ffc4f70cbe425a8fdc5f120c22fba8a1c097083e095c066421b843647ec10f4f799ef21bb21fcd14307f147f6303904aa28705e48a1915c87f3450c169421f85be1adc1358225045210a41fc821f1e6e192c01882d905a605e40a751fb8a3247ec3368df8a3f7086c85751f98d5a15942f791f5a29615fa8f8c26f1d8947b62f789d4a15f14641ec82df0d6e025c8ac826b0c92192c112822909ee0b4c052814905ee42bc066504b8d5a15942f7904aa3d719b48ac51e7a0c223f28e1d1c31e6d477e2b491dd8d1a19826fcc6b71bf1471635991c4a3b34b0c143826f186947562e68b22a3a744748c951cfa34a1a728e6d1c719ea12bc53551c7895212b452351c58d1219828e1c3450b11470617090d89c63126c71851bf8cc6199460f496d801225b28dec13f1bb546e6875822ca36f459424b51b381da0a1a8d8c2e3053146a61378288a32b009c8ca4d87889e00d238dcd8709361a34247865b0e3536fe2f78dbea33f04e46de51998c7e0a128cbc6770d3146560628f36a2f31a3424751738d1a171a877c683091d3d2e35886691e953e6e3db87f88c574b0c8d291f6843743bc10d91728c533e6c314862b0bd2411c2724f9b907639443e98f9aa2ef0d1419b8588834b06940cb858aa2e745cc82dc24520b545ce0fd8033214310a479b4dc78ce6127c6e39116909f42844275171893e128c67c516d9ede465c371516ba326459e41591a30f92409a81cc49b20713fbe3558feea2c70bd484e4d839b46360c355911a9c27445c21d849f1c2537b66f6880a9e9b1d5c3a0882b22fe3d3434c51618ad244fa70ac49d1c2a445a8afce7b08d1446e88d9116a2a721dc0eb85c0a2a31a0c25f848ea27f1a042de511f8ace394288ed1131055445e21d8922a20700d414090fd88a2198287dc67f15a943de32d80eaa1e7114407550f180b206fa877c21b21bd0c3635b830d21cd43b624d848ea1d700840df50e78dda190c36a50df83de025c2148f37004e00c486e83f50d6e4564325884b212d43760b9814ea1b7127c23550d98cd61b5286bd1730d39433e6ed91950e5143366fd822c8437146410d8dfea17f159c30485eaa1671e1c1434ec39d8643fa856cda31b2a322424f90ab84de03dc87c90fea1530dcc852c1b70b1d42863bf91f69c7b1b0472887870c7a0a1a71ad17f050d38a671a8e290dbe38f2822c7df101540de3318667180540d60b980cc9fdf1d5c41591f684370fdc28c86b51fde40d433686d504360fcc21890370b1d40d682290349ca31ab472850378c9e40da4eac6ab0eae20ac4ea48e78012239a6e7cdcf1f95422e24e849f1a0541f64158696a0e703dc837c46b20560a2a831cbfd180241863329002a0bf19a4801505d89363d6a82dc2510c4940d61359034a0b3067412681faa0a30edc2e0503585c240d2822c01f003a07ec063814ca07b19fc37650378ad23ca281ac22d205f065c0df4fef89e614641ec86b5012e0b7c36a90290c863fba814c1ef02920332801c6ad0bde400a813c465203718fc1434de78d62379a801c5651ca13a5633380f71d293fc635586731b953fbe03584989faf4b2c34e4bcf8ce619dc5e74e5d8d5a39727e9c49d093e2f927e2c6ab0d5a30a27d0c49f094228aa4c0c51313010d0624583409d6f19ec75b42c78b920b1a782c0631e0936060b78d809b5708ec6d54291847e0a427a3c5ef1e8d201e02188069f0b091c8504f69a1ee43ca776c50320b53a262f78fc49cff19bc7444e7784923bf270ec5011c39205e11d88169027102c409480d880e203273ac51b208939ae0cf8f6890ff05ec43f40a39cda028a733c5ef1dd9385e2818e1689ab033c26a47e385ba1f8a39fc08b0d6a) (q (ReplayFast.packedGroup 6 0x2e245d88bbb06aa1aac910875b1ede1edc5ac846b08d2126c21c896a9a8f0f1c7e28e81132507ae0c08e8103d534fe3568b8b1a8e34fc2f989998ea61ea46d241eb83d613ac0c089989d6b1adc5d98e2385ba43623e2c0f707de1efc3e287cb0e9a11a46f98439027213da4ccd08301ee1ab433386c10f0e3ad44cc86d309da388c8ae499993321ab484180f722f2028474a813905ba25a28bcc6670d5a420c3a987a90eb61edc3608787078e45346d2911f22e734e48138d34a29b1ab484186c10f0e45324ccc0f70cce1ab484187530f521d6c3db86c10f0e0f1c8b98999176a2ecc6d29027175d26663338998a2e71ab484187530f52481c1e38b85171a2e2c8258da50c0e2e1c89f90e7868a48d275ac6670d5a420c3ad87ad0d821e1c07b83c71ede3ad436984ed22ba09e4873911f07da3152873d0830cce439a75ad083078e3ad433386ad0d821e1c3ad87ad078e45cc3398f19014229865308e949e33199c360878701ee3c64906828b094606bc91d517381ee0fb48a65151861a36328a6cd3b223f06bc1454f1981ee0c3414581af1a553ad675a8f18a1cf2d544cc8b4c9d6b19cc356866721061d5c415875b0f6e1b043c380f71d6a439c876c6670eb61edc3608787241a0a1c251863f08d210d41aa8b74a1cf2e148fb828b050e15e48bc4eb5a1063ad41868b829d6b199c356875b0f6e1b043c380f7061a0a1c75a9178a10717bc8734f198cce2ed45c685ef133107ae0c081eb1d0348d4037c033004201ba71ec66d1fb936962b386090bc51af62f985f1167107ae275920703020f1c0f586bd0da613b416b915d05c6194c32e82792466199c71e8da513330d544cc4e3d8d5a308460f8b4117923c6433d875718362134841913e93331ab4914497f81420fba0f5c4eb240e060415c83c70d7a1b4c27682d722ba0b8c329865d246625fc6d2866703d6400a4bfc6ad0cce30845a086730eae3c644268c1b13321b8a35ed20703020ae41e3897f1fba1af43238643246607ac6d2c66717ee454482589998c0e16f235ed2330d5a199c35e41eb86aa1ab4333875b0e82412c3d687cf047a0fbc7a380a1013e06340f58ecc92ff48cc356866720061af63ad8bef16821eb41f6c0a107d913ae0c083c703c225fc35e84eb09fe265c4cc86bf0a2649549268b7f17d2345c68e85651b7e06bc40587cf0afe173c92349998a2213aa4cbc66b1fb913ae275818112fe1af40f08da50cd2265c334872103c2481c1e389989b4b0f1c0c081e112fe1af42759062932f2e5c6b68d1b1ac239740d7899693331ab48308d171726447c7308d5f0c0e170238dce810d8113ae0c0897f0d7a3e740f081050e36369471e8e5d01ee0b7433392070d6e0f1c4cc914d21b213ac27691eb21b60d549108e7d0d561d6c3db90ed08d539f65dd8e7d1911436e5c48d4518b206bc857c6ab04de2b3a71ec1e1078e38f273ec1af235138f635680f70cce400c8738e3c9b4b0f1c7e289930cce481c1e391fb2402400c3038561242e44fc60f471b8e42078490383c7215e1c6c72e80f70cce0f1c8a68da50a2a13b48b9835524423dbc8f58c75191239f486d51eb85ba09e417a82d4a2e71a4c909916a9b4b3f743248da509ee1b0409c874d02b9453672e8bb11b3a34dc35591118142233a72ece5d0bee17d45c44e5d976217e469b471b81ee078435686672006439c3ad8e511cba1edc31d85670c0e119425184a7093e1c6c21a8185148d439e2f985f1170942be7e289930cce47ec90090030c0e15848b99216a0b7194427b5029a0b607d24cccbb91b46350c6cd81af0bf2265e35580a10427444410949938cce264a4bfc02f006225fa4c9cb45183a2fcc2fc8355131f02843ad87ad07dd1af67ce86bd006601be1a2833700dd1af61ef81a522990c3624f920e83031adc1e382df03021afc27f90d90d7a3f3490d90e7061a37e4321866d0dd2181c8a18511132626644cf891b132e159433b85c91bda178a35ed253030213fc35e86b723d642ba35ec1810a1a4964929818109fe1aec35e90290866263a814c6b705be43642198d5a931f07c40f781e107b20f6c4088097078e35744c78bfb1ab219cc0668035205247fc27b83070872196c62f90a904de35542b290451b7d49662888180a4af144492ac50d0a263452929c18124a31444925524f8a263472926c5131a35492e2898aeea48f10d46654c8384de320a922c7f90ff61e1c3db91790511417682e916aa483181c40e523d893e45aa7e5c5c91f9548ce2f885ef17dd060616f821b030248b6135922b844a484611491b980a202a28d2c75b24420a1c3db91798c7e11a28b1c5f10bde34aa8a9c5f10bde34e28a8cbef17e2417e304904aa04f1bf424d90269c53469434b4dc381ee3ccc8e94c8383520a12530c1391bfd06060c0821b13a3104c8bb83de902311540a584f6830307c40f7821b05be1adc135922503020f1c10d89d110220b7c91291530cd209ac6418d6d1ad6346c35586730bea48ac36087570f0e20ac5308c6504de1a642bc828494c319a416f82f51b860ca41578a60990719a40f083c72005274616f922504d607c40f7821b0d6e27440c0d0d909da458c0c0922c93a3204416f821b04d648948a983c7240e078482f8af90bea0d5433480f71b8648844e88da3190e1aac137875b05121eb491949d18cd2) (ReplayFast.packedGroup 6 0x17fc5c38b8d0c1214448254f9d8d5a199c2fe85fb0bfe17b45c28bb51f3a2eba70fc6ad030217f42fd85ed078e387c83190130bfa2a82831cbef0142143c33388ce9f3b143c4cc44f38d1e1adc04b91eb1d7213cc7ce8f13241200d270fce1f03010fae3e687a307d5417e2e085710e55404e2878d469e5b17f490385ff0b821c8475c4e1f8bfe2a02611c1a9069241ba0c0cc230301304e137867d0e052d068258c1a92d317bc2f98b4083d7127c609418183d6146471e818090fb17cc43e45e78b22162c1b98e1e830307ac21981eb0a32265c0c043d19726417c5ca4181830207ac2f38b0b20260f4435f850d1ab235546ad8b91035e159433984311e5a44521e8c6690a320f6404b83c715160f4483189691ad5418e24d86690d5614641e390631ac217dc0d78fdd0d821924935878723fe3192831c6690d5617cc36087530f0e1ea46d290ad035e400c8fc81e10b9e0a14137843120c542b624d8d5f1aaa3f7425486490c8649a466f43d1960e19a428c83d9012e0f1c1e889699ac6267c801904b05ba0784303925912d10f4633486ab07a1418e75c8c40a0270f1c0f585e70a320f6404b88ef17f60b747ee850d20c6192432581e109ee0b4c0a482f701993f7e809828a9e5b35542e78cdc8bcf07ac28c8e3d0bcd3ad63488fde9d1b199c7964e23835e386e8f890fe990f464c41587f32346399c230828a87a319cc1e845e783d606042f38eb501ee14443338519215a386c7468e23035e17dc4cb8da3215e321a70dc0f70a22199c28c8e8d1c4606bc2fb8e1b2352368a711c6b71c462ee2746c6b71c46366a70dc1bb05161e1c3608e8d1c360acc08050ada4b649c42198511061a1a4c07b8667215a31d45d486ab1ede1e062fb8780a4e303dc288916b093649be226926b8d22124a92dc0f70a2245ac25184311a0141ee35b8e231b3d3ad6356818103d6179c07b85110cce0f1c83d925b1d6a17bc3a0875322fe1f2c3d4911f242f03dc288926b08623dbc2f78b5d169636941a98b57242e11aa75ad25b0d5a03dc28886670a320f1c75a85f30e821d4c8bf87cb0f5249867b78c7f190236948138c7aa4b7144433383c724c2496a935c43116f60d4c235849d08662eaa92dc6ad01ee144433385191d6a17cc360874d23d604e40ae507b8d5a06040f585e701ee1444333925b20f617bc3a0917f0f9e3dbc744911f24bb10c45a5507b886641ea92dc18103d6179c35680f70a22199c92d85ef0e8245fc3bf87cb05160a1c31f863308d215e434c525b830207ac2f3843317c541ee35680f70a22199c8b5849f18e22e9c7b785f30f012f8e07b8511061a45ac25184a719ea29ac226869120f5179e28c85e7168a30742fb925b1852144475f843117c5496e4cb8c269d7f199c25185cf13a9179e7e2925d0bce1444333851907b21adc04b83c71d7e400c82581e10c0e0b7486c8969120a49660a4917d0c4930964cb8c249d7f14442f786670a320f1c82587410efe1f3c5e584311d122f047ee864321fe127c219925a97972f2c24f843324b12f2e7e590ff1795179e1e385110cce14641ec8097184223ec5a08bc90be619ec16e8fdd0c92192c27b81490eae1d4c8be884d0f52189430385e71d7e1b8a612cc2b0c123092934c393091d49762888519078e4974933c66724c3400c0f08eb89d13173c744525d9f8a144433386b718422d042f98eb905ba0bd486c8fdd0e42307c32189030ce60abc6e584a7144d496e60c925b0b9e10c45ee525b8bde199c4ea8e8909362f741c9844d091d496660c86091825494e33f86e883d7308c0f552478a261ab4334904b0e82181c8bf86e90cfe319c9008b98a467420c35686691a2e2e4c917c5132221489633e86650b924b324c6c3ef131a160a909c0a12425488e1aa80a10f8947f67b78b54a0bb3dbc62a4e8181ee144482e4c2385ba48923dfc51117e62d1472e8c1d18460d54050856307de1efc3e7839d0b92172c61383bb17c5306e3568c1b183e159c3a9867f0f521ba430385e297e32fd45f7867f23fa1ba21f6d0830d5a144433382150eb61d5c3d6882b07da2d0e5f88bef167319d4917421596822ce49118b4283d749440c081eb042a2e5c68d80a11ada30041e385f90d5613ae33488ce842b060474081eb09d6060410a50e780a202aa10ac3c7240e491c84186ad24a619a491986c10eb61d4c3b987ad0f5236948738eb924b206bc82586070c4a104c12d83df042a00cc050872b0b82346292cc3c707da345a873d207078e2e4c5cc8b9520961a0430390e70b79494e84186ad16762fa45fe80a10cca233a923d083151648ee35686630eb61eb41f68aeea4671ab4841875b0f5a347c1f68b9aa42f126c37e5201835e47fe13782849a8f0d542f886670eb61d0480187ad0f9e0fbc1028f4683d70604740818109d607ac6a39207078e47fa5c4ce5d01ee199c90383c71712480405092131b3a366c355875b0f5a0fbc1a783bb1a01484e33381af06aa48841f782890f4618e43a952019cba34dc75c90da971339743338b8917622eec5dc83550d561d6c3db846b08d2126c21c90eea3ff397407b866722f247ec05091ff0d561b043ad8e950f0e1eb409c8f6f07de0d5463e827922ba1b4c6ff51ff81ee199c6ce81af06aa488414551fb9cba34dc6a281af23531aac093c1270d8145e672e80f70cce)))) (q (q (ReplayFast.packedGroup 6 0x1b823d8c43b1d191e0631982848ed7140c28785091a410f4607a916a8303027c4888181057301bc79b842907c506064888181013e144433383c70ed603dc15c869320c60f443558b4f08661ec43c085f7035e1d0441d917f0fa60a241378c75222e31b23c0c3c717462ea470a878116f11ec63d88d88969f14441f083e31712032c3e2c03303e91ec66bc83c71c2a34043c0c4bf236d0f466c28d9d177639f4357878085731dac07b85110cce45941e382b90d560f4421983e107c639743d880cb00661d040fa917f23f63ae47b787c518f90f4633383d1169e2ee46c985f71b050f461e88d9a85731dac07b85110cce36146ce82b91776368c357843b086617dc5e58d948ed7144433383c718163f146148c1d168a1dac2fb8433107630543e99116976310cc1f04b4f8d56199c5a78ba31c262ea25a7c1af0bee049a488c09f04360b3a1e8cd791c26362215cc5110cce36146ce8c291a8a1abc21d80f70bea0d548af41818302027c467821b086624441e882dd01ee1ab42888667232a025c1e382b9176217cc3a0917f169e400c82581af03c2181c144826d0c4a0b4c20982f922f92d3e1e382b9176217cc28886ad0cce20ec3cf87410f9645fc07b8b4f20c649825d8c0f70a220f1c5d883c70a22199c80181e11d721ab42f7883b0f3e1d043e5917f242d2ec65d88b4e85730b7435b8be305ba1adc1fa843121b241ec68881af06a60ae25f1cbbd174b0fd486c491188660f444884b41805e07d2488c0f70d5a144433383c7174a2d042f98741107645fc3e5879f1ede447c48886071cc2178c0f0863b1d7211945dac49f18e1244616e91950d6e025c31283f5082609a48be89111e6e0be4325803303ea0b4a5a0c0f70d5a14443338b410bde400c75f874103c245fc75c8f6f24b92e9607b86ad0a22199c5d285f30e8220ec8bf87d31ede447c6408d7d233e47aa5d2c6ad0cce2ed45d28bad0bde3cba5e5c49f1c1d2ec65cf8ba71c2a0eec5ba4b4f8d5a199c6c58bb31af617cc88d4b43835e47e25a0cb9f1c262e9a530c51122a1233e04f82ce8c1b03cc51641818a22027c8b2860d059e060433383c72096181c1fa8fdd184a190c32385bc8c1b144404f9165078e0b74167821b0c1a060435686672006412c93387411076078430387cf0fa63a244678431042a2f6c8cf915c919f199c35687410efe2f2a0c0c09f059e144410d860d0d5a199c1e3883b0fa60f440c0460d92d20f4633683f51fb90b3e20983e0842b194c32e85bc8303302461091170866304204fc3c7030217b436486cf0bfe17ec2fe809f042a3f3490d82cf07a213ae5cb8c011ac2359c6328d6b035e19f495843d19f9a1ab41e884eb1a3a491c6b144eb8d5a3f3491984eb0a2648ec5ca9225169d13ae5bf8d1918a219f446743d197d22ff45ff8bc51806144c9124215813e06042fe85ff0bda0f1c10a83d11ada346c92686ab172e028427543d18c1a08543568669030217fc2fe809f0bf617b41e38a6107a248bc2fe8aee87a31ab433485fd240e17ec2ff86d10bda0f1c5cd8b7f1732144c3ab900320960f443c581e10c0e44fc2e08f2d0cba07145a782d304de19ec8d84a618d5a19a46b28d171ac6144c3a0883b22fe1e7c6d28d5f0d021a8c83182b518c21efe8128f6e8c1b085404f81810d5a19a42fe85fb0bfe17b41e387bf245e18341e38d1f0ce6233a4c9c80b0f9e3ac2467c1af0aca44542e78ccb247610d492a47bf8bfe2a2a306c3c71a2e2e4c289923a842b06042ff85fd013e2cec7e28be90a2602842fd8bfd0cca17f45f485ed087d027e0c085fd240e17ec2ff86cf0d9217b41e3809f1f9a0b3c10a87bf1d02350c6cd88cf17710fb64ac80970dde107c6fa42cf8d6e19fc81e90fb0dd20f7c832834309ee0b3c33042158a221ab40c0809f2436199c2fe85fb0bfe17b41e3821501ee1d048bf83ed0c1a235688f905c8ec309bc62d43ed81ee144490d866723fa490482542158a221ab47e686670bfa17ec2ff85ed042a1d5c41583ed1a8e2d0c5f843ed8a22199c1f68c1a842b14447e686670bf617fc2f68215168e19fc3748607168108562ff85fb0bfa3f342f68214813f06042fe9207078e027c2fe85fb0bfe1b3c2f68760919f144491147618a22199c3b0876b01ee1ec40d787c5235235123e2c0f70a22484a3d8c51122f11dae2888fc513251d862888d371b3a30745d880a10d5629820d6d03108d5027e0d6809f030217b430646ff8ec21ec2306c0a10a1e1ab4333843f878e233a0d6ce1f013e06042fe85fb0bda06b421f81af01ee14443568667024d10fe07b85110d5a199c1e387530eb61d043d487b722fe36948b986731e3106b62fe85fb0bfe06b215cc0f70a22491473341ad81ee1444333914c813f06b404f81811c3e17b407b83550a1e1ab433391a4813f06042ff85fd1c3e027c4ac86cf0d9217b407b85110d5a199c408874122fe13cc7b78b4c835b06042ff85fd1c3e027c35685fb0bda2ed45c286670a1e1d048bf875b0f6e03dc0d69027176506b607b86670a1e1d048bf91fd17c619cc876409f8ed60f1c7ce901306aa143c2ff86cf0bda0ae41e380f70f8a027c85683550a1e1ab4333904b0ea6400c3ad860d0c121e843db88d51e8e11a40d68ecd087a10fc37f50ad8bfe2a62831c2791d720bd434282b10e420a92809c6670bfa) (q (ReplayFast.packedGroup 6 0xfb41f78bf309d62d148df8fc517490fbe3348517088e13dc0a4866f1fba0fb42ff85ed02720f1c5a683ef1a86368c5dc89230d562e921f7c6690a2e111c27b81490cde3f741f685fb0bfe17b4903813910220f1c28684f3093639cc23d80ed06921f141f786ab24511f163348d3712d6436a279c6690cde145c7ee85fb12b217fc2f68447078e13cc7f883ef8cd22eec6ce80a1035e1f14076848106920fbc4c687a30c6a1d4a3e2c66902c21d243a6917f0d8218e414444f38cd2145c223866f1a6e351435589d50f8a172462c84f31a79354e2ff8df8969b36546978ba90d562d3246ac5fb0b211f9e2fb871a887f1adc46a4343887e027c3f3916518020f8c1a18d528fcf027c223843f0fce35469038d52927312d437e47e7813e10fc223851709ee19bc35b85fd0daa0b2426488111aa20dc4223866f012e1f9c6b386811271359e2238d5f9d32354e25a90ee9aa3145c2238d4d896a11ea69fc2470c491c6e0d7871a9a6b1a3c2b886609a6306bc54b443f887e0b3c695cc01013d315e8ae82d5049e07d2603c50d0a0e301a602c6631a552ebe5d785010a1634a2600c66f0bfa147c7ee4be38cc6372a5d7cd330a0a35da5cac5f3173d2e1e3318dde970b126c5b14b57a2ea464a46ac2791cfd10fe356809f0cde0f1c223851709ee04e47ee85ed0bfe17ec2fe88d5087e46fc5fa8b47169b144c5d247619fba17ec2fe8b56887f235404f85170cde3f742ff8a97013e235428b88110cde3f742f685ff0bfa111c27b814907da10fc5c2866912b20f1c0d78b4d0aca19a428b84470d5a19bc1e387411a7e2e1c2798760970f45fc3e78289172a160a21fcb850cd2145c3378fdd0bfa17ec2ff85ed0d5a2ecc69c80a1087e34e25c2c66f0a2e3f742fe85fb12462d5e21a84b1132523565ab809f0a2e19bc7ee85ff15020f1c04f86ad088e145c27b81390cde3f742f685fd11aa198c3a986c10f461d345f18aa096af235404f8b850cc619bc28b8fdd0bfa25642ff85ed088e13dc09c88110d5a0f1c3e28b5709e62adc5a68a8296af1ab43378fdd0bda1f1433187530f523694360874d0f461d048bf85fd0bf617fc5d7906103c23ae45c38b4d16ad1f16331874122fe19cc7b787c51b952e1e62b9201170d2ebe69a8be3175d2e16223851709ee05243378fdd07da17f42ff85ed0cc60f1c57e8a99169b1ab488848d58a26027c28b866f1fba17f446a8aa09327145c223847b1ce60cdc02b837a91ab027c223851709ee05243378fdd07da17f42fd89590bfe17b44088513132610d460084f3180a19cc46a8b8516da2d342e791f7182a20ac1a491a30902314e0768f6e91ab145c22388d5066e0dec02b8e6c91ab144c23d8481093603b48c9882b23462352602cd3b171a336462e8565035e173c81f4c018bda145c2238fe118b630046028d35170e06bc66985cf222930162f683c71b4a202c3bf8c0518170cdc91a4c0588f639d424d8c0b23563342600cc5b1fc234ec5c68d41035e4aba4c9c50d0a26264c69943ed85f60fb24c9c8cf0a1a144c5c181af0cde0f1c33989931a5a13cc629826f050a30143c1882b0f42464c24d8c00932717244c98da49a5748343a086331c6934668c981a92239345e2fd899c98b719cc33a8d40984b15b40da858a980b145c2238c0498373f7c7334c058fe6468c7338b9505152e963ad80a10e961eb45d24c018a2e111c23d83491cce2fb60d78a8e97c702845d2c3ef02c22e561a480ed09012e262868c169247144c2868d30919f14342898d2a8f8b03b424d847c8c5314342898d3289d714342898bec8573144c5f7421f8a2e111c0c0c05900aa120204fc09f119e17f40c086290571086e8d381391c81060646785fd0302087c6008669013e353c3578d6109d6141c10d8b97035e17dc83187c489d7060410f8d610c522e5c2fb8c011ad6233c04f89231ada3f3490d84ea92472e5c2fb8d4f0d5e248c2808b891ab1248e33986690e821dfc34c85cf0862338a037c5fb00dd1c6e334871a8f8b1c6c632421f919e17f410f86b705ba2e92314cbe3119d0fe66a685051a310fd62f885ef1a2d087e04f8c25043d0d162fd8c1c843f1f1416e86ad0302027c8ca9165012e0f1c46785fd180a19a4219821f1aa235bc6b18d5b0bde15942808e510eb6412c0f087b90c0e248c312843908260fe48be421f813e17f410f9195012e0d1420f8f37006600c431483f51aa6192c7ee462985ba031c17b8251029e0b5a1a2c09f0bfa087c21987c505ba1ab40c0919522ca025c1e3841307ea3cdc7ee8033068a192c3218d5305ee0b4c16a81e10e4204e42e38b9518b617cc31485011aba355460d8d569aa70b7406681f505f20b4a10fc5fd21be087a602c8cf0f8a060404f8bf9206e300c6028bfd08662fec280843117b212a42e791ec9a8f06bc5814b9597262e6c60d8b9498b7352c6a98c1b1a992fc62928bf09853141c2868d48984b17ec20983dd238530768bb83e2983719cc2f785c91bda369260ac5ef1dde3d8a605c5ef1b4a17246e74bf19b4a476c48841818f8a0602402c5f70ead1f1604f82fb0f8a1bbc5f18bf08ff320143fc4bf1883e0f823e2c2dd05f61bbc7bc841f0c3a1f1479b4be38bfa086a5e5d14b1ec5060604f81810bfa0b3a5d8c0f508c91e063c387809713104c5d84b4f80b20df2488c6090cf2) (ReplayFast.packedGroup 6 0x1982633c68f0b8529c65388c66a4a7416492685be834b06940fd524d8c3207ea923c3e1002549162b68d129fa71a447e95241845608b413381faa47706e40ca8d6ea3cb14bc6ff50b7953e12a45535041a08217922edc6d923ca176a658c6b10d5a331a64fd0b71962141464f51f18bf217cc65150b78a02142c64e5093812602548ae508f812e47c27f5c17d05a930de35a8c369fcf3f9c85b8feb040a424a7f3d08f03fe082c7f3508f9fb2080484747a78db2004c3d38644986f46dc2268c3689b3136427c523380b2162290ece81093e128c57151e5a3ca487410086a8a07f065c0fc41998cba066481f522f83c6433a6d8c02f1b6147c619b8034995747c464884a3195547c624f91f093ab198c4ea522984d608b28ebc24f03f5309e6138b468f4f475c3d351fd9e7e004a538ca71095247f22a7c54f1dc5488e6b78e452437094c0ec521784ae187a909c4210731482626884969f330e7c7cc50b59e3213ea6f5c653216a37aa8fecc41188a127c62651c3a38618928fdcaeb1612127458f51f98d1e46dc33051f189523232613cbd503c6309a87ec69121f947b65b9849f16dd46de13d91b6905b014c41651db96f62eac24e8b98a387106421b51b784fa00d281bc417086d22660048898a06309540ec4a45948a290c2568cdc948b129c24f8a449ab719cc81b45a98ce616a267dc50b0aa1292e67d8a4b2062356a8d9cd33079635da1f5c5f107d546c66d38496a3531a44228827d0cc135762e68a9e9a2334448d48d5c9bcf49ac24b844f0731365e7b088249adf1a441544c778cd2379a633cc7718cd34466888d6f093a365a8d4c4a3093e33f28d2c2830661038e07180e50cc10d1e2278346a14741e48fb484f8a6a1262425c84f21450bde17b884a821b19dc086519f8d1a16fa8cac5650fa113ce0d784f2a2f315942f151778d1e16fa8bac6ab0d5a35b28a5c355229545ce2998fcca2a306bc545514d85f626d27cecf9d1075452e1a98cd6a2930c2c30e86ea9acf0c2c6b382d2884f109c066513f84de248c24d913f08f9411e2f1904709c544fe0768dde87df0fbc2bf511d8d1a1984470c56f11c143ee2f786ad0cca06bc3a0917f0f9e43ea88dc1af08b5445e1af8480852b016414a4ff18c7e1382733c5f7222d38c62e48eb0843720ac41487d5220a086c27047838bde19947f8410d835e17dc332810d087206bc33b826f050a1e0c3c387a1106a160c71891929003200473351178cca06bc85787409ddf148c77750af8f9e45fc145828501da18f48578480a22312cc727415580b20552883c26f0cf61f7a6d7c44d1b5d2ee62fb85ef1771321e30a8fcd108e189260dc5c91635116e643845b08ba306a87dce6708be0a2a877c5f70bde2e5a41bc8370fe10436137810ca1db06bc54c50df896a393a86dc50901ea049a857c3490b05071e0e3854aa15b15942f24bcb8d5a2f2a834c1af100241a2841c6af0d5a35e27fec7530aca3ff239cd1a30e713e6e82385e288d311a47cd8f62968719945a14e5da1063972850c66523f141fe24984950842151283dc0f520dd418e12a907e9ddb09bc776505d81ea06b281fc58900b206e26afc6b71abd40de8c991070dc540c62558ce4a04f032421b50138c0e148c9295003889e47127f0c6631fe13f5e20e83e09fa7113c3304f9d8fa61382776c0f520623bb2352c5230bc6181c92942b385661a927a1c7211e5f0a7c1694f2d8eae21343704d8385f6360a6d1c6ab0d5a368a78cc41d07bd3b362918ecc9ddf181c3744ecd907644148514ec184aa075a75fc26f1bbd3ad625383d09d1b15a42c64e898bf644ba6a4c1a91a2717ec2c5476b8ed6344a5f9c6891aa10fae21d83cb093a0d3c1f5846296ff148c7e64b45968a17e42f88b96968b346c2f98b7e8d7b1af45f98b4492073ae439082f51205345600f803306f1344e68a850b0a02344a68acd150a0a35226e7c66d1d69371e1e58dc692d71ab44b54dcb9b9e1e1c14286390c66372a697c43b1e852e0e69785f10be62e0a697cd2f0bf22ea2740cb050b9a2b7a67dccfb149539f624f84a3094e2912730c6770cea318a67dc4a1094a33ea6aecd5d0952339a720cd5d095a299263bcc77093a313260bce4117ca305c24e8c029c8339047e984a917b139065ee84a317f529c662f84a31889292e5388a4b093a298a71acdeb05a5321633986770cea321270fc6631fad2fce2fc8bf29c2b0b5416b80951bd5384e049809505ad37b622291c49bd709fc14080349b070b5c16a80950ca6360a6efc66922911f8e3f18d509b9f20d46f54da5a142100a6c1c2fb230a0b5c6b3c2510dd5357e16987230cc1354617d86ec9a9b0dbc19b83de9a6f19cc8354bbb8cda1adc13f856d0cc12e365dd85f10be62e325ddcbbb0bf23512695c5670c123b047804c05980a17c42f98b8a980b2ee42fc8d4292071a444814ba58936120a4c6c4390c7e26325a6c4451a9926368d9848092d71aac3578d8492b309e418482d2924719dc90647b18d5e1ec2408c33707c51f16339867719111d86602862d0c7241aa279d1f709934454415863d1d450fbe3198800813f34ac04f82ce87db03b424d8343a23a1a7204fc09f0cde145c3b0809f0686111c6a88343013e111c25a84c90dfa357a1a1c09f0a2e111c27b814902720d0c33783c71a563f742f685ff0bf6))) (q (ReplayFast.packedGroup 6 0x190c324891301994c46335866f182e19b48ed81af2117358c8458d8aa61b128c986530f99ea422c66f4f418d9619b433786c9003600b404880bf1e820df46d28436a61b12a46aa530b809a207a984c66d0cde207a6abc6430c9205dc2494a5f9aae12b452f53078cd619bc60180f114c529b624f84a714d92186337886090a3190c3248850a5fb126c97e930709464bf4336930901ee2aa498185c915554c2607b8a9ea60f126c97e866b01ee2aba981c6430726192424a53018c324a8297fc6190c494bf633686430cd619bc3248b031612173c2e48adf03262c1297cc68f0559411e2f883cb0a0a411a842c499092612cc84252f784e2078c16252f582ee05cc3f142d185a231bc6af52f18a22377a976c0ed2586126c8e752e985f60ca2973c9c509e941f60d783ee9cdf39bc83e52e58c0e3dca12fc01f04bd4ac69588e4e8b83121c2e052e186021c9296fc6030b154b7628f836f08f543f687e80349df3109477c4feb8d12150c376474f82f63faa12ec51909e906c60698231031a00f40ff825d0e9e06c296bc1951b5113ce33985f709e54b3e0bf83010c364202960c445257f1a4424a52bd8cde1ad428b86d4a57714540a752b98d9e1b4c11452b7a3fa0cdc0094e2f888a38ba41bc503087615941aa839d079620da95ace6d0a3612c4958c05708f54a8e174827305814a6e3008590a47b025412892a0a43f08fc0e751a5819e01da87cc25103f5432682b86eca14f147c241508f8cce14443ab508d964e34c455749db93b623740d78908854307740ec82a1235d408e016837aa017451c6d44ffda56617624c9c99309f53d9e00e8f669f3f09cc16140b9831a07fc05c4f6780620dea771c033006246926a1c23104c534de0ce824d03ad27b62cd908d0eba1dd42e843899b720e24378c00f002a1bc226ec5ff09b9278e28a853109ed278612a81dc8993145c7ac43ef899218bc1f744c989921a624eec51122d51e6e069879b00ed275e25691d2939f01640e049c987261a342b48d171d120db494d85c293771434104499f8a2203cc235456f8ade0e542e146e18cea182437049838cbe194c249497d92fa284c24f8a1092fb12b42538b9092f332ec1748c7092db114424a496385ba0b5c0b992a0929316e41e249338cc6144c7f7492b8aca1e843d492a30afd249e02c908e923719947fe49179b3617d46a149139b4e10542474905812a02441118886865f101c197838686330c6436a490182de044a47dc2af214d23be28b89c891d717fc8ad48e781a601da469c509247923361388d36915b142c3ab486381ee3dba1e8c26f0185031613882c2818712b46fa40c186d222e2051c68301860f4448286830d2224cc13788a70d1227b435580c5018225b425988451dc6028c4c1854501da142c74e836913ae17d46ef43d181861a2434686910ca2229c06280c107a2002443189e31256259c35584b3108a3b8c4be85450a163a7428b8369139e17d489f48638ca21a44346868901860f44004867110c6244c13788ad119a3d9c28f80ed08f6126c83548cd81861a3434483d110c626ea456c8630c86031421b834900123e7c1b7851f12c60b1c2fb85ed22b22332431c8a70d121a4406280c10966211477180a30a8a03b474e834906d2218c13788ad12f243e459c48ad8a2e190c3288f9f0a16487c4ee86ab227e17b42fc915911a5218e48b921f124d0f4606280c112020f4425b8ee30a8a3a741a488e7108a0da4475921f11f50f46011801911ce12cc07e80a281871a0c33888a707a23b8c29180c3120a218c47740c387a2229c0618ee30a4619c445088638a12127c5ab40c3818a1a2406083d11dc6151434188a7133e142486481870d061a44499826f0d1227b4355868d13c23b8c32186531f3e019c09b831d064603dc6ef80c30bda0b5427486d487a31a0c1e880c112da13040c340c3926627b406180c100d601a44a4831325860ba43be900b204644142d38f0087a3126c33883d1232620cc3e088a711de14242a843d1914e126c3488009115a244c48d84c10a120f4443148ad8ce2126c8c9882b234600247b78869098222b2957c44d0a761262954c51108d54a9e35882710e054a968d186b104e21c0c3ab84ff13193b5676a80768e0f1c1c34b52a3a15a06a40f08224a53f17fc135862498cf1a3c63392998cba0ab2946c5fb250f0da44ce52838b7240c26d5c1691b5545e62f79178a15b17bc8564c298a2230a2854c60521513d8e2f78f629c971804725480781a2201a8f2c51523c930963018c2499631aac6584e9d8a2e3a728dfc669237d21c635688709033090c40c405d8cca0172940c7590e2601cc00281cca01f022c807527988660f7a402c665100939ee3338e7a926314143a0492d926249e44da892d20ad49e620c82aaa4ef415c4da52758bf6321c392527381ee4b0a938c05706f1359e37582511ace0b5c073814e9e2b131c78a526984e237d6078906a8c37186c6fa518f87b213d229bc53715a945c6283843b01e611948c789bc9df3092c77c5057860a0c0c0664d598a5e45c467184a91ab1407e80f8f87022e415a933c5250fc9498602680829f47024404b84029f33024c04b84fa9f2b3da47ca8f991f4543f68db90fca4bb197c722525b8ca2194c07552598ad60d8c2c452558b22162c2b583788f63140c3d845b78b6e) (q (ReplayFast.packedGroup 6 0x34dc7c281db1d1a36ba06ec3271f5d03667d8812f07720212006cfab1f7e00347e0860f01ba02148b48fa9073601344dc89ec801b3eac7df86ff1f5e03647db800d0c1e021406e83b5137223546d740d98c1e3efc1138fbb077e3ed419683a30b3e08cc06e8fa903160362113c1310ec900362118067012a27ac1288fb3019a08fc0b98fa51f4e0a4c40d873523c200340c581ca83a302fc2cf859b1f6e089c7e0400d94b63ea2005c16d00c20a4c0059263246e4a3c00881d08017002c00685268c1708bc12382491f563ecc0c78293093b07448f7881a88173f04207841108163edc7de8fb9090e3eec2438393240e4594884852f0a761bf4688860b1ab234346c9849d1ad53e3e11892d29d9f0e341d38fbe9d8f3c4c0fd423b811a08ec9314e7d846608e47d78cf31f59391e1988ece9c7f167c7df4daf9f5a3ea47d7822303fe2a426a3cfaf0dff0c9c7d8460f825e3ec2276c251083e0f7c1f0803309da07ec6a981f48ba316647da89b9073e3b1c37f85d0847b08f43074c17853e3ec2605c08d2265296e1478fb091f304d47d848a387e6302a41cc827083702fc7df40018b36000447c4123883601ac2cd8edd1f5a063c8958123240a07fc3868fa9240e0fcc7da8cc310723d12000c001001a228a4a1cfa51dce250a525c6e7242d291618e8fb294230c6c7d94a0d8b4e0cb4207838e93c3391c06249758d5a25d24d2ca4b148a39f425784a914b525ce4b985b904aa108c4d283110c3d273e22290849387129c2568d548917122c2428660934b16e44f04991a1fe320216cc2df05b126268db8e4492ef25dc07880f3167525de50880f7141925d635786b1196d25ce12a85b908463fac30f49479d2e002470c410580ae041214bc66d0cde007c14b48f984824a5a479cadf093e2b8a46fc9f301ee27f246cc17901d523461d68efe9183014c98442d985b205e416948bb8aba10da45bc17b09d24742306c0f70c1922960cc81ba913f0ffc81b44d98a8a1364066489781ce0532448c6691301221e5ee92c319211dd602691308a970df401989ce817f3f8c05f854b003600ac0dc8e89116d152e05f85fb003600ac7f1854b1a8e1dd22a5c8c11fc6221c45d854b0b9a2274218889f079617c42b388d10cc6469444b488d888a477238dc3b10b1102fe7f18887017e152c45888d11fc62294357801b012a00ac44681af038222ec448871b1d72305c44b4891855e1c6e38d889091a3134c4ba48a58bde17dc46c454b9182198c04b8093114a40746d78fc91fc615344d48f8f089a13f4291854b11e623e47e2849f12e5152e04b8093089a13f42918f8f0a9a230433188d10a96127c4a3919a91a3153480e88c10cc6270c4c8897711a21ab471f454ba03a152c98387e90d56251c3a389892606237a4a3d01d0d56251c97e89a49c7f38fc98153078cc625ce104850b0a1225ca6d7c093012e36ba981c0a101ee058a97ec2fb012e025404982d705b61b4c32f84faa5e303dc97850a58c0242928d2c1e31ca126a628885130a1a25cc219899092eb14342838975086626a2866c4a722d5308e68b8c231d1142ce0788760a14b147c1b78fa2817f02ec05f81869eff12b47f040bf817e230421a889d0b9e22c205fc0bf005a19b42fd8fe31efe027438b90a5063e0c948fe912ca14b17ec05f80bd003600ac312861f03723a227bfc6b705ba44b22a6c54d1efe2a22849c5231e61422605f8436a0970da47c94f9b879617c47cd84de89b31ad405f80bb012e024c26c4fc9812647923bac2dd21251c5e18089b48ba7199482540398072174c8d287750e2d3e8605083f09183230443b88ab017602f443b8095012628cc17d88b30ca60c743514f4184f2424a6bbc095012609e416c4d579d12006c0158fe30371351e0dc865d0b1526e67d485791f6925464a889b913123f2446f4c1783c642220abc15705112fb605e80bf0c3d298e23b837c9467025404982dd05ad28b622684fc8bcf18042f34a2b806600c41414a298c021622513c5ff21b1171628f836f0b8a392a512c6ad0be2144c3ab4a239ec630543fd86332165288635986d4943b14346bb4a1b8c060dd4852471d815208aa31ec53b1039160628687568a5b0d547b144e18e3a135222fca1b01ee28ca004d2fd1dfe0c9c00440758fe63a8c31e858080bb17d41f7400980ba04bc004811525fa37a472f8eeb0076034c03a870d0e5a14b418e8f0e8013287402e92fd0936191c321866b0cde1b24324839b0012305c6ab84950926108422f812f1bd20eac78f8f41224e4c043128f1d0b7d117e24d80ed0d9a1b2409b8047010244c4745801b009a3bcc22f90cd09c1287e33b8f2523fd28760c2805c89af016426b837c90c32fb458c485f8c7a0a12270c4e10cde2a2a270c66d0cde351a22ed07d17210aee1da849480bb017415d84a70cde03c455142bb81e64c1a02ec05d0cd619bc10dca6301ee28aa02ec86125fa126c336864b0d9a19ac337931d14423e8442f8a27144a117c22c845d09464c5c50f8a2d263219cc291852f14464c0c51491f709120174415821b0faa287415d84e0a63b03dc33789fca633190c3249313091d4b2e9658b38a0fb17dc83e5317936a0aac12b8d5725411bee37d857ca62b0ff46d6531387623c7a296c16d0a592f2e2f78bca95ab186c15549138a822b52428cd5710a2) (ReplayFast.packedGroup 6 0xa4c0e7890082233e941218188816f043c7d7824b016d03662d380d8821f06847d2816f01ba3edc0038e3f01b336e4378838e804b03640128fc1004600a4000824b019a009420c8fc081b300947e0841900023ebc06c80290046033206cc1a1004a3f040878fab1f4a059c06e8fb701aa00c4065825704a23ecc7d68293057a044406c8142804b043c7d58fa502ce03747db80070b4e103c01282911f5e0684120829303a23eca148c02501ba3edc0878fab0b4e3e94122860b1f59009606e8fb7021e3eac2d38fa5004a06840c482431f5d009606e8fb7081e043c7d585a71f4a059c0458061000e4b1c1e991e10f660092121cfb105262842120c0dd04823eda0c4c0dd1f6e3e9406a802300520004066841708263ef46c08fb8821f00bc087818903420e947d741898272043c121802f0312050a121c0dd1f6e00bc2078fc104aa05940ef4241881e050e7d2808b02ce03540039236821f037409c810f04aa02da087d25b042a43dc2de40dd821e3eac7d280dd02863ec20e8c249049e3ebc7d681a11815043e08780dd051a3e94030802f0e5634dc0eb8faf1f5a094c0d08fb302da3c449188d42821f043c0e88fb2821f043c06e8fa505263eac2dc840a83a3101408780230052000406682570815067e7d28023005200044238fb31e3a0a4c7d5410f81ba0a347d28fb1021e3eac0a1c2931489043e01781da81bb105400e814301ba44c47a240dd833e3ebc018814308a20e647d280d5000203742438fbd02de044c8a7810f022a0bca087c1a10b263e940038df11bde4a047d580710b72039c7e08fa70822403a06ec19f1f5e0684018814308a245547dd84931dce03740874143873607448a7871307723d140cf8faf04823b9c1d981431f6909060d0807a83a33e940e8816f1f7a00347a2810f9f4a03542438ee7021d07467d280d50225067e7d280d50062067c1258247049209147e08fab1f663eb40e883b71f7e166c7af91e107721cd47a28ee7021507461cc859320da073e8f78f5e833f00a4000820c8323001c06a802f246e062614681da82cb09f4879414399863efa088c74307921cf2012d0bd004903660a1840709a63cdc7dc40b7804600a400092a0816307ec84b81f480e316cc2dd8660800f001c117802f03ae001c0388fc104860362038c419045e008c01480010199018e2d885b6806f425c39082da800f3eac01182411f82000420c8e7c800b47847af4001833e3efc0038fab02e605d47d28fa71f660a4c000818905221cd48a7800523c21c4c0c88593243d000600080d31f5e01c40884001806e001c7d5816500023edc2cf83a7071208fc1994001800e3eac0bb8fbd006e05940008fb9011e05d47d98f05251e3e9411f82930396004491b4001800e3eac01b816501620e6c1db83b11f6a00fc0008fc100c608cc0e840639dce001c7d5806302ca472c0458fa702f2073a000c241000102c619e80071f5605dc06480c71be237bc74c91550b2602c47da803f075a01dc386920522563eb48b28f07089a052476340b187e6481a01bc0c902ee3ef420684091f6e3ee419e803707360eb47da83f324f2409a01bc0b102ee3ef42068fb7016e1c342048fb9067a01ec03b8ee7006e00fc1db8fb507e63af481341cf92863eca05bd205016e001c7d5832d0b26073c7d28293066705d47d9432d82ea3ecc19681771f790cb605880b7000e3eac0b284091f723a641db89428343034c0cfc00d1e89064603c83ad074e3ed48938fb6831305cc7d287331f4d04463108fc0800f003400340d9982e3eca003c0d91f823e947a28071000d03768a7871300f60ebc7df40d99f4a031c06e81d7051a00347a28fb102e605dc0ba8fa71db23ef47d980d9120103760ca819d1f5a067c0b981751f4e0b6c7d982bd0c423eb47d48faf044607fc54240d98e5e1cdc93687b301b206240ca819d1f523eb440b81ff01b903660ec92830b263edc7df840d074e0e32003c1751f6605dc7de81731f4e031c06c81d903ae001c2c9828d1f821ccc39a8767103103660ba8fb302e63e9c0cf819d1f5a0b6c15e817f13ed001e06381d91f7e4a0c7db81d7051a164c0b28191000e04447a283a702ee3ef42068fa501b20e32088cfbf22d20f040258e8d1372280a003c0c703ae3e947df828d03b2164c0b281110e6e453c3d9871311f23d141d38079000e0e2a0c8c0c703b23efc9418fb703ae0a342c981651f760e8c7d281110e6e453c3d98713071606440038fb500f20efc7a240719f7e06847d580711f49077620784111f6e121c7de41a18b363e94120817702ea3ef47d98293039e1d743bd881880e305d47d981771f7a1b7c2088fb11dce181c03081dd00e23efc37781a1065a205492f838d15da0edc7db41dd82ea3ecc12181771f7a1b7c20881731f4e022c0b280c706660f4c982877b0c26164c0ee8f23051a36ac7d6432d82ea3ecc12181771f7a1b7c20886130343031c6f88def0b2616640ec8e6b1f6e06842454227801e3eb41c785931e4507463108fae839b0a340eb412380d602fc0668edd045e094c1248fad1f563ebc0c781d1039a034c3ae877b105e177c0918fb881b31ebc8a78110801b03647db800d1f7e02fc0338227077e3ed41968fb1051e44e400f83b5084640c42e88fc0884707548d843b59f6244e400f8fbf077e0a3c4dc812f001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ec68b821318b61a5c41987c10aa1089e28f847309fe126c1138d3b0b9e126c70f42278a3e145c694866309fe1b3c109875b170e1ee4318867718b6139462e8569027e10fc65342138b9a16242b48d4083db198c28b896b09fe126c2f8821703d9080e25b8a6883db146c59041938982064a0e3c525038d077e2fc85f5173d077624f8b8683b71ac45f141d1a57628820e7c5fd221907362f7891a83973ae417a8f23055906861b8870e833f18d488a4189961a059e0c4816705550646318862d0a22383a025c055009604da0b3c167031319cc58b41678c2a059a0b8c3371e6d055e288815682d31c8497c41678cea35cc33a867718d626d418889ad135e2b520abc0f31c1d050e01887aa824729b452f4007800e3fb47ed81ff1fd1047636883288233407c0898ffb023a3d72089c11b02323d3a088c26b0651043e0b98186800701a400140dd84e217bc0d792f703c6055c7bb40d984de37d206ac44525b902d625b8e4e80f717e44c740658bf202842898212804f193c3288e2a804b078c95140158cba193c152400f8146153a006c2571df9002e070814e800f001c85c82052129001e10582012121001614981ca800706547234001800e000c7db806b1a8e00147d58233001a3d140d0805f000210540058fbf017e03341288fad011a003c9318c0b2512164c66191271f69003e00580031f6e01ac20a80011f7e02fc0668257001d002e7df800b1f723f040018fb7082a001c6a380051f5608cc0068f450342017c00081232526003e7d9816d1f49002e7e080031f6e351c0028fab046600347a281a1002a3ecc0058e99076e003a005c593000a351c7e080151f66001c7d582330342002c7d2401580063edc20a8007001a3d1400081231f7d001e0018fb700d6351c0028fab046600347a281a100021014003800f1dce3ecc76e8fad002a00947e091271f6a00fc039870d1f7e48142cd912a804b102c00ac0151f7a351c0028fab046606840068f45000e003c7d980031f6e01ac41c40159a8e00147d58233034200347a28007001e3ecc0018fb700d6000420884091f82450c7dc400780063edc035800103ba3f040038fbd08123ee41db92430c323a62003c003090e3eda001c007016a000a003c00d1e8a351c0d080051f5608cc71f80651f7d000e6a380051f5600347a28fa51f62001c2c98fbf074e2914149921f0eb248148a7870d20da000c47340079a8e00147d582330342001c7e0840f01b1001e6a380051f5608cc0068f45034200047df84190b3e0e9c45a875f0e023ee47de855b000e3eb489592050e1a01ec6618ee71f6a0ef41f98436800f48f4013896708623c62002c0251a8e001411782551f8209347d682531f66001c06581a101aa4a5404681a1001a3d1402f800125161e943da87c30c2205c40b486d705d63ef47d3855b0a8a07b443f84d3002a204c7dc40d5845e09547e0800d1e8a06842078fb707623efc7da87111985001e0068f4503420e6c046805f0bbe3ee44518fb5007e01dc3868fa502da1f0c2078fb70862481a002c025049a3eb412a8fc11a8e06840068f451f7e00147d4833b1f1e177c3bc8fb92512228c6618fb4800b351c01282551f823efc0068f4500d206840028195000e249c7da8cc30e2a48c49484007832a351c0068f45004a09347d682551f82032c05e8069000a3ee42ef800719863ed402c8035066a3edc1d38ae8816f155c7c09036804b01a400092431f7202dc0128fb6816f01a40008415016d00960348001004a3ef420b80b788360332012c0691f7e351c0068f45000202fc06684191f82166411b80250ebd02be8d781d880cb0e9c032402582de3e92007cfa502da250a003c00100d21c5491880bf019a3c7412a8faf1f8206849484005806203747db80251f4e0014202840d080e3ef47dc84f11e6d00160078fbd016e043c7d580dd1f6e3e940038111000a050c7e085a700163ecc1278fad22561d743d98f09141a3ee41ee8fb4800b032c0878fab001e3ef406e8fb71f4a035405781a11f5e067c125824502263f047d687350b4e00120a1c10f1f563e9400380d504ae09447d98fad02da0a4c2ca4111821e3eac0078fbd004a3e9c7d2800701aa13c47dc808f0222050c7e082571f6605b41014143822200947d3800f1f7a13c47dc84d3021e3eac06e8fb71f4a001c2d3800b07ae3ecc2ef824f1f590446065800f1f7a3e9406a80af03423ebc0cf824b048a044c7e08fad0e5e4b540a1410f801a3d1408885931f4a018408782471f5e0684003824d1f5a02341298fb302da498c92f80dd1d9e3eda0a1c0251f4e03747db84d309e220347dc4111821e091c7d781a11f4a094c7d9816d049a3eb40468190821f003c7de80b7804600a46d3400f805e02dc7d5800f04a6073405b8fab001e094c0178110801f02dc7d5802f021e003c0d08faf048e04460c4859303b1003e7d9811101ba3edc06a8fa5021e240439b87b3247e02dc7d5816f004a3e9c0738061000e00bc91b823b001e3eb41c7824d0b2639140ef411181ba3edc06a8fa5021e240439b87b3247e02dc7d5816f00c2001c08892370476089a088c0251f4e03a46f88def03423ebc12382a10b260622087c0b71f560a3406e8523004a3e9c074802f1da2076a05bc10f1f5e03747db80b71f82169c0888fa501aa09141248fad1f66) (ReplayFast.packedGroup 6 0x30be3448c2f092938fe2b681950b150c461888fea85d70bac82b8c3c9c573d8c714ce9122f1047608e86249c1f17f4312486190c22a9a701c093206937ce23e86c500e137c61be83790c0244ba4d6c57d01ee26b216dc2db236937be16f82d29b970234044808f1fc9370e7e990fc9b73227c23f4cc980a206fa11cc6ab0d623322096c12d081d07a60c7823903d136be334851101ee049a16dc14f05b5107e20f83de9b5744ec8cf4da1812a3e326cdd0790d2d086633782189b270b741694d87813e20ba52dca5b2275360e251849f16e5051e0a3853d1bfd36060d789189ae743b45584d6b8a2633426b3c44d09253576288924e9ab31bac77c86ec9a8f204c1434d45957a2b1424f8ab8948b06bc15249c58c062914612835c89df13bc4e288b708f9350e329865d0b7d35066a08d390bf22eca6a0c5f70bea2e2a5dccbb9176617cc6cd4d358bee34ce2fa8a889a5f06a43944d29a5ba196c7254cd9a05640ea653c4a122e103a60a991d101d200c4064839909311f863328bca85871e443ea82c30c7e1f82643c17b23a131ae07680b4981b111425b8c0c98bb19dc89a4c5b9c524b0a617c689066a16bc1cc4c0d88f6211c6068e2e900f201c9249264982f198c7a64c0d866a484a605c445016a12dc423889f066a11ea601c4b3020105d60ba8fea91f3054c074803111f12fde6ae8aaa91f31a4447c91d1019205ec72c817913da0e625dfc01b20452b5624d8e4f134929b6292824c84474c541114a698a6a49aa531c1d50c32467a522ca450b11298632e90f694bf062489a4a5ba4264482522ce07036e1642126c13f0a0e093205ec0bd236e291252bcbbf01ee30ba082d16f02092916348920b131128be0678a2e9443431481d421b843603cc0788c02924f249c736415781e214440ab863f1bbd284644b9183029912462268490941b36543af8d6c93db1b3436380710559275e3af8b028923124427a4211889a14ec10849b990c632b237ccf670901028e05186f88923113424849af877a449c89049ada0560a224c7c44d0a763d6434486ed238a05e444b496794c235924a7cbdf1a061d7c67a49438ebe3582480c0f71201249e4a791e49237481c24c48418ca6192c32c865f1d8d0b067cf82c1108247bc89545af8a8216ba489c65d0ca6196432f8f1324a52406174916c8497092c27d48f981ce054a44fc0f901f600d22efce13230908fe28b85de83271a340c941cb84fa072a002c23f00092236337888c8f871aac3e140ef81de1c92439c5111be518d6265863482cf151c0b345538aa6227a427c51f222d176e90185da89bb09ac26e4847896e4b022b7c68d0add20e62598e568f5f17fc3d7482f8a2e380a40cc6891225205e22292b486170c2c6b348158cd2372a409c667244120362888dc28fd7144474a47d18be641a23e1c669220d1ed62fb8f7681df03bc64347a78d6e1e9a3d7c2e124511eae348884e8f4b0b746c143eb8a060faa3bdc5031a5d1d9e13d8d348ebf1444186475d8b9e47523acc1bb037e065c95c47438cc619a4606473d80aa468239cc0fd0202015c74e4317862e1b5239bc4f122891cd63288f648e670cd490c472b8a160d5424f8e6e8e2712b486b91ac8e0314ec28b8f5b240e380a159c4cd05651bfe0ec8f210ada162a19dc5ff04d60cec91446818d024584858912f04aa374a378c50d0e811b7e09c84fa8c6b03ec1b5847e8c27074c0d346118a0e04fc7ce460f8ad2392a0abc66702ad182e07987068bcb198c7f745df9d3a228c70145d18c0a37e22ddc66d10e5003620c800c8b6f107c15545b1a2523ab22d3c42d24ed166e3378eae8b331af45f1459586de345a088c2e1022115f607b92a88a9701642a542c7858e0d2459c882b254a20a22a7c68d0929152609780848a4f19943338cde844708b411182df21f1136e2fc858088db147c23d446980ae298a211cdb11e91106e1388288882b1e1c80d440f88ee0402129c2a70552094c057440b9ede2cda204c6671c1d0a4614886ec880b0bd413c8e4487bb19dc1ebc66325990f4e17d82911aa10f2629d926e87830ba45b4404ba376012c8db923a876b0b7497443a585461e34818438f8bee06bc3f991a310be15fa1c6c67313ad0e2e33490da871341e4706433d802a16fa19dc1bb037e17fc97d43338a161522196c65d04fa09ec1ae88b885e7050c2b9917b20e10bae82b8feb0c350af61b3929a854b172433a927c85230ca477c86ea849b469c42687910faa3fc41614171883a05c2125c14d02a605ec27a42498a2241ca122c7410c6a15f2121c35508d103960728d868483179480382c0847717d42f88d9c846f0b842ff92bc844f4b9c79c4213809e02a20f6c1ed096a2cd208fc0f1023e1ce47b741ed8a2e11b428f851b09fe1b1424d81ed1b2a35146c284b714fe080c3f487eb09661fcc3a3877f1a1e3e248d58c891b42084c66392d11379084e13c843f1b9e15843e88d9c8407126c2a841ed8a2e11cc28f851b0d9e126c0f691b3040634a425b8a5709663364109869d105620cc3a387c1235a136c28f84ff02ba03c45fb42138b9e084c69d42038a2e0f2c10183cb0be2145c27f849b2166303a0f6c1ed044e12cc25b8a4c844f147c11384b3093613fc2f890b317cd089e2598cd883db145c4b584730a3e146c27f86cf093607b469982270bde)) (q (ReplayFast.packedGroup 6 0x1f7e0078e468fb7003c4c447d9801e47e23ebc00f1c0d136600784d88f9b003c88147b9801e4b3a3d9c00f24e91e7600793008e17003c91e4703801e38d237dc00f20ad1a9600792a08c37003c30d467d801e258a320c00f186d0bde00782f6884f003c21345e7801e46da2f1c00f1c29174e00785e686bb003c1ae45ad801e27aa2d5c00f19e5169e0078edc8b2f003c73b4527801e37ea27ec00f1b69137e0078da68973003c41340df801e037a225c00f22f9033600780cc806b003c01a4443801e112a20dc00f220110362ff80ee870f0d545204017802e0e1c33f866b0d66103428c844d0a7640f47e6841b123613f2206c40d002d106e0bc814d08aa28421c3c017070e1464206c53b08190e1e0078017070e2574344853b103243221c3c0170a22106c4a7853b1f9a01a429383e90e821dfc1c3852710ae34347578bca870f01a42218387243a0f72221cfcb15cd106e00b85310a2a10367e683cc87d317d42f78cd4879b1a2479443c9a4e62f720f3c1e709f10e76302915a870f126c1e48a70869714ec79842a58c0a47020e6c50f06aa1cac31786310ff20e7200bcadf1592005c0e6887715c210cc1528a9f15c63bb480089f8854b31146539001146107361a681cd19b6323466f8ce516de2f6409f81af04e20a943fb886d19c107360078017039a20641a5849f12de0baa1a5c00f086620644b082ea839b0d342938069079a30a40e68ceb19e22dc42fb87410efe3f2c67686151ee643fc62141cd869a2b240e68527069a2b241e68c2908760e1c13a834a879b10cc00b41cd9a062dec5f287e3035e07321c3cbdf1dc228821abccf725c231121a6c00f1fc60e1a1a5c0690696424c308434b80d21d04308877f0a463f2c7e68c491a0e15941ab432f96fe184215fc1fb21f2093c375427781de33b213ac5f70bde2de20fbc0690e8226ec3bf85231f9612e20e6ccd90835005e56e8adf002e149c0e68ae1057e2ba20e6c50f0cfe01a46758c931a0210ec2f883cb03ee148c26f87d70f9609d42b381cd1f364b94623427599fe1a8c37e82b5111d07de0348fcd1e6233fc62381cd8ace09cc33e87df16a2202c35240178a4e07dc6658ccd087633446458069002e3f342918cd50bde184200bccd70876140c668895512a601a466985630b9219d466a85ef21422f2c3ad883b079a22640e68045069a1ee43ce827704ea181c00b84e50b561ecc19741f786ee149c2e985e3069618547e687251ee60b8c7eb81f719de336c621850f04e64a7c78b8b7083ef003c0fb895d070f206417541f78a0a3f342918615087607dc68683cb09be1f6494f87a90f9907de21d83550a0a1c941818fcd0a4618547b98069253e07dc57483cb0aca137c86187d703c62d2c1abc2730cee1f7a1a5c00f0bc60d2c4af8cdb19e233b42e486750e56169c674434b8bc6149c28283e919c6339467085c90cea0d2c7b98c4104e630f41718f17253e2dba1a5cce30aca0f2c4ab895b0bea181c3d8917906960d5c40587cf0fb63ac42d585ad0316165c22180170f660e1c206813f208d165e28280690e163e6a1f4c069087619046868d090aca1bec38186070b2e3dcc94f8c4d16f609cc82283e88e0715941e5850500d23e6c8bc852310163cc462682730cfa1f7a37dc56508760d540348f63106e1fc4338868b0e0609cc62646418bd210ec3208689106d19061aa85f500d2341c2b186750df61cac1398cf90e2e312a2f4c5c915cd178e2938ceb19be141468085e319fe18543928f7305c6311c139929f1d29178e1e585f10876340c03485670cea178c3038f73188e09cc32087a90bd2078c94f8b748bc70f2c2f8850500d23e6c2f1852310163cc43ef8273188d1f361f48b7a8f630f2c71545d3992632646478c8d06aa143c2fa8c9707961ec445085d28e171f7c29182731e62310215fc3cb0a0a0d5421d906709361b743e687c70f521f4c8bc901309bd07362b2806911321c2c30382bf039920de1e58355106e3bbc71548a18c0e2282453c13f01423f1a450c2ab1955226603481dd0556333a447cbdf09362ec452348898cea0f5a034c6ab00d21ab46874869867213d242bcce52296340a3f1c0f719c91c1e079815c89db14c437440698d5e01a43568cee80d314ec5f9806883a33544321865105f61bbc16e8f790fc6052c0a4851509ea07442fe84ec89733f3464a40a38a7640f2034c6b10d5a325a033c51718d5008e0e99176801f003c1dd8898803318b431b8706801f006445e800f09822262007cf53114e003c47d80a3111e228433b849f0a1244f45ab401980ce008c00c889900d222f442b84b901fa046225cc4b310d101a644c88bd1112215c15b80690966228407a84b911a6229a434c8691112228442b851121991cd62fe821880d703d481940698d2201ac03484950cbe3bf439a40a3896e028a77ec31d0559399628b8e649df30ffc36a49318d5e24c262ec26f18b93b9e13786af1bbd3b66302822c8e5717d43954ed18a0e3dd2767c7f10ff61e3c3b9878701b93af6223870487a70b7417d8e1307a53abe5758b270b962cb2756c6750cee2b0210ac65d0ca6196432f85c320c6085274acd011e2e2dd2746c24f108139f621484d89027204c14386390c7e457a737c6bf20dd0ace34282b2977719b435b8bbb220539ae2658e5681c719bc07184710e79) (q (ReplayFast.packedGroup 6 0x1b7c03e81c50936076c564823d04ee08dc1f48e730efa03b47b782991076143444342998bee2cda13bcae105d2198c034813f14da0cbc2fa85ef0bee333c0a88b73049b0b8439a423d85d2126c67a8a6d19d62f7c1f48e730efa314a0f4c52504de19dc33192670882122442685771d45076e55a86df00fa071456481e903b6249c219898883b7126c331806903b608dc1f48e730efa20ec07685f70815076e57082e903b507a6174892719d6076e126852302750716706882b10521e440e282e91f3e0fa409f84c91441071664981c5046e254a0e2c9610f06325a0c7c34902df12c4863413b888a12c42d8407d8dbe2ad403e8ac902764c3c09e827305d2126c33b866302de07a43c5882b109a0a6459c87e50dc607140c78ce082df09cc174849b0cee127c0b7878b1056213414c8b390fca1b8c0e28cf7031f148c168416fa3460f2209dcac9027605bc2898511031d05be13982e9093619dc331816f03b6336c28a81e90f1620ac426829916721f9437181c519c2148c3038ef1092107a67ba85ef19c5076e3318069065e17d40c7c433199505be3318069094e05bc8d18f7510c617bc556416f84e60ba433b86630f1620ac426829b05322ce43718607058210cc94f87991a6a1b0209dccdf0c221fd43c9917f0ea901f636f8ab50cee383441588290f221e2437c82e904e63adc6ad870905321fd49518139027604fc13b852b00fa04f6288850d19b901f60c781e1038a10440b785230cee01a40ed88050bea17bc0f4823d0ec61da42c9923f027a0f5403e92851d320454904452b8f224a8c0348cdf211e175c68042779c1a20ac3c892a30fea04fc09c827310521e2433b82e905323adc6ad84110e1205bc29185470fa609dc28a8dfe84ef19dc034827703b620142f781e90a561dbc3b447d3a346337c3aac86317bd1be655a86df1c1a20ac8d18c8d10c62f4236fc01715d91a1e22389928c2304e48f28a208aff1b3c31244c985d23834415879117b60e247118755035213245b845538bde24aa264c1e109b901ae253806a87d30ba4882878f0fca148c1f48f9e8883149444043e9827223ba197c13f0a0e0cba1abc0f722690cbe41d878f0fe90b463038daa84ef14442838cda806f09e40bd8037055907963328ffe802f005c0f281f7896a419a0f2caeb002e19bc0f282dd05f607dc13b868b1e623dcc8f582d11d7109de0f2801718020b745af82fb0e4a07dc1978ae512be01a433187410efe2ce43fb8276865f300428d80e30f4a4bd4382814f00161be20fbc1f703c909de3318069259631220fbc0170cde354c6008819117507964b281e504ea25940f286b3002e0b8439a83e883cb259433180691236079413b828d1e621a1c197850d10761d4c3a0878f0b4245fc0fb83570a762f6c06e8cee86af3cc429d8b7083ef0a34197850d126e1ee40fb432f99222dcc1ab8bdd19f2158c2e481af1d9e15fa13bc1e512362594331801700d209dc264832f0a1a20ec3c7855304e611043f38bdb088e145c556856503c6394416283c70dbd11065b885170881154e0348c4317822d2c22385171ccd0cbe674832f188913260348c8f185a2f444b78447058f145c89f41f78cc6324451c84ad03ed09de4558017046e17fc6478bdb058e09da220c069166e2dc4223913e865f13242a941e592ca198c0348ac9065e0c047988f730e4a148c3038687027e141c41d87530c221f4c3c787a10c7618fc27182c5011e07948068aad1a0e06bc71841e58c76232c5bc8b7703ca411c2e49119088201142bf46879ee618747988fe309bd0cbe56489650cc601a4197813f0a0e1a1c41d878f1f3e0b8c39292250fef01a45f087e716ed154e1398b7317ba06bc2a9886d0fed1a1e0348bc11b022d2a2a9cb7319ee29145ee432f9592259433180170cde1acc03485ff05c223ac10c84ff027e154c33b868711d609ac17085ff0d660cba343c0690bd20f5a2a9c26b05c217fc5bd8bc0865f1a1c7e68725065e0c0c21c855312b525964b289bb16a32dd42f98d0093771acc00b89650bda0b845a8496599262594331801700d22f7c48d8cf516fe2dd4286883b0f1e26ec5d28ceb088e1ee428b913f188d2e9609f92f71a0126ee67a850d148e26ec8594b7f802e19bc35982370bfe0b8413588eb19d6086427f813f16f731dc0f0922a96bf17b400b86b304320fa400b85ed0d662d4610c8cd10be23402520c50d07ad0b1e2b18675058d28c61a480ed1ca90b1e33182c6944304fc6754a118d123782086c565021927ae1a480ed17491fc63f8879f2159271622287e29377340c8e38cf49313141c2898ccc899304e4264496f8a1a32424b1c0eb034200d24b0c507191d257e289850d199d0f3629d83cc92bb43e4114495b9d8e08a22a0c541019920de18f883692af0c0404e86fa92ab3b8c1bd4953985a2d7c7118bd0929f451c878491b85ca005a47dc17b0a76074200bc01711c30bec175ca330503206417541d198de053c1408d5e81c714c40e8400f801e038a469c00f1b4122f60078e029143003c73e43d3801e0f4a44fc00f1b8522660078db8911f003c5dd4857801e302a39ec00f0e7920de0078d58904f003c44f480b801e271205ec00f0179012e007804a801b003c0064291801e0a42196c00f0659039600780e48ff3003c47047e3801e4472175c00f05d5) (ReplayFast.packedGroup 6 0xe962e48c1b093e2c120dec033004206f2160cf231e1a0892087c4191179037e06f810f05ea3ae479182791049083613c82f51049043e08780df086a03820d3c1a71651075635882c0821f075406f80e1021e111425983a5041a08dc892926a874b02fc30e83111195083606f80e1108a0e941068b2915ea280c58c84ad0a1622ea106c5c91836069c2e0820d1efe28120eac0df074a038405f84310502075492b857f165219cc70688330f82154460884111aa915fe2e48c1b160a1d7c55543a5817e15fc49b810f01be0e922e0c5c90bee2a4a1d2c2af074915fe06f80e08aef111424c441d9a0a17346cc410f821e037c05f893701c10cf6477841d0b7d08362e4851315ed069e2e48b2e821f043c1578187021e037c0708431055e3dcc10686250afe17b40d38177096611148948f92841b043c94f8f73055e0c8410641a7a4ae07540d38fe10d6218b431c8a0b1bea2f5a106c62301be03842188cb11cba069c33792bd059e004c36a84ff041a15dc24d80df01c210c416780131cba198c3ab884d0cde031c34884450542125493582ad0762148c136847f01da377c19e8aac8aef2c842568a0a867b2444555420d8cc63f8410b8b20834f495c0ea8fe1034d075609185c9023b270c501410f81be047413480bf0546076400f80330fb503863ae85e90eba2b9206fc0e1030a038405f854f021e0bf417f81d50d1e16f432d8e59017e037a0eac0bf0419043e07082af017e0cf40ea810f06bf05fc066414782fe232a087d29f021e4b84215842906bd043e0a382ff05fa02fc08780cc828f038405f810f028e153e30c817f0d49051e15780bf067a074c479879310ad043e07084171c5d038608780e1028e3ae421a842d105e1c842b787830201051e0a38101021d051e9708cb101c2043c2198435085a1dbc417867302861a1c24d860a81c3043c080814723d605cc08781470d6e19bc8f580e11d7209e43478ebd0016198411b87391b0e1c8c39085c0828f043c080814708621a3c21485fd07c20bfc08787630a3e03b405f91c9028647f439a84450aee369423b80570a9e179c4f64577888a1a3c17f92e10ede19cc65886630a7a183411f89ed093609b4706906b0efe2ab42bb89690de11d8e17f82e10e6a050c8fe4147821e04040a388f3204d1a1e72e814312b60f7c2dfc4470a2e089a0a3c10f020211142df8763021e4b8434781070d0e126c0a3907e8d0f043c0a19235020e4b842df876f0ce63974658868712b611d427d46878b7e39749708cb10d0e043a2dfc42b0b7e17fc1f047558c2e48e2343c95b020e051e28b8686821f043c2fe842907c210c421981470d2613440bb85b985fe17f4347926b1306125c92e82ad0b720c9c31243e1817e112c97f80cc828317bc54a410f8282043c216882f02d1043e0a0810f02d10d7e3b787550d560f8212cc7210559043e16e8eb905ea09e42ff81f1021d05061af842d105e06ec216882f017e060c066844b0f3a0bf40ea82591a8605040fc482f817e4a7c30c87e5830603321afd2e11962051c1af876f0eaa1d8c1f0c6731cba1f921afc35f25c20e4c1f085bf0c1a449424b47e5a4ae2f8a3b1d02712c916fe05f893708561a3c465844b0f3a075412c85bf0ae207e21f0c0bf126e09ac17085ff12a6192c13d89130f150d7e0a392e10d2602fc26883b7078610ac49b83bd06be232c30683e118ce004c82c912518ce074c34780bf0932221c3b186490b7a227c310886d037602b402d460d889a14f472c435f83aa186482841a796162c843068e08828f1a4c0d3814706be429c2198f8086bf39b40d3902712ca0d7a237c26b0bfe470a1afc1471caa051c7328e5d25c2069c3b786730d56126c0b4895a828f069c97080bf08de300428f843308520dc41af83f307fa179c19d81bb028207e4221803511f21f9441781471142112c17e81d50c3209620a0c571028123e62f389628fcb4acc47c873486770b8419d446f834e11bc736903688df39b4237416984f20bd40b4446f834e4b84347902712c21f94727846f20fd259605f879d253d1f960d3825f0cde126c23987e504d64a7c2ff886d1bf249324b0c8a3105d256e5f189890b9e2aa4501926915a51f9672e92e10ede1f947f041a7834e24ae222892a834f0ef41d884450a9d05a60b48eb88283074c0118141034d254e08781d325f124de17f82fd1195043e135929f0f16186408780b0925712cc23f447d8cde1984362847c923719bc35a84470cc1176e05985da867b1a3c19e48f3888a12cc7b548cb88560332436c5ff10d91b463688624917739747f048878cbe1262440c2e1045521b6170878a8fcb233c2e7895e8fa72bd42878b028f2702fc28f857f204e3c723c5c225199208a23c1c8170962431c219837a891b196c24685bc8edf2bb42e78b288ed325a455647638cb616cc24c460b902e182a3aac8f30e13173c2518b028df319cc36fc5010a4a2d5a308c8170962182e1bd90c68baf1cf424045b18a223ad22bbcbdd0b9e3042295cbe70b9e3082264cce70b9e3592244ca770b9e2932208ca6b00d632ea205c51324190f5679884251ee50a9e13c82f5054d0f26358880485a3127c58142c38d561ab46ce42c18d5a32f214cc2ff019909de1c98846847b147c05a41db894e182a0e2c2e924ce149409f82c3109901f63318069156a)))) (q (q (ReplayFast.packedGroup 6 0x3ba1dfc4450a2e13d427d891b0a7a225a0ebc20f1a2e0d240208569133202fc3d985b119620efc2548af303ae2a3a30ace890bf615a48cf8e3f037116c668b83750bf649642b480bf0a9d0efe1df820e8a9f1adc6f5888c877f01047448d170bf615a43468445096e0efc0cc847c877f17ec92c80bf001e0efc379425b8a0e348a107c5cf041e0ea4331825b086613265488b2515ea0be6356898084b712a42e78b18841f173c1078a91164a2aa435685f31246144c2868af508662c62107c5cf14b9075e3318980834b2b1c70d8ab081df3f847068ec50d7901060778e89035202fc3d985fb0cda000c33181a503ae01046738c4119c62dbc1078c4123fe2f62107c5f300d21df43c3878f0d82009427f8fdd1919075e0778e891a2e01642fd800303ad01060778e891a2e01642b48041034a03bc7448d1700b202fc3d98569000646ec0dc8843032a467c30384c90d2a127c2198cfd17ba31144808c90834b03bc7448d1700b217ec00181a503af3094170826b253e075c30c931504520564011856f06f1069607782f9034a03bc7448d17017e1ecc001903f0352198c58583bf15722c1c5458acd0ce60ba401285f303c609cc3ca87990d523c5c2d0885309fe083c371838104b6181c36841a58946069217cce891a2e01642b480418bf619b47ee82dd1b624bcc0cc91bb0ffa364c42182f90081075e96292ff03ad06960778e891a2e016405f85fb0ad219b4001868d0a9e3094170826b253e186498a8dd3045215bc0d281590f99153e0778e891a2e17ec264805905ba1adc33680bf1b624bcc0cc87e322ba364c226852b82f21c12264c0ef0ad23a2468b8349017e1ecc00184c90a5646ec21988428a5702fc07787b31d1206a429541c596662c7456b81c5162514ae70d8aad15022ac454e86a7154d13266588ac3150617cc2888e7b01ee2a6a244c003156903be24480170b9e03bc25184a922e635521f5c0bf081903be24480170b9e000c05f80ef0c2a45cc2f685fd0c7a1dac8418ee918c231f46388c5507d631a2244c54f0e12132429585b109111c262a787090a9e2914706882b23461efa4c1c26f25e1153e2a7898294bb000c55f454f817e153c94f4a458d56000c2e78a9f156a2b7c574826f0bde4bc251ccec3190128a625784a314b9260e3b786730d56260c2e78a2115522c0c5928a9104de17cc9784983953e28845728adf150e2ba488d87e68e131c244c189f88f7f28843df8aa893db27b41944a2180062ad42e78abe93db05fc22549379e4624da4ddc5110a1a2fea188c311103226ea4e1c45112a526ee066830f861e1874840499986de28a24c9c0d52536126c68c49898c0645624c1c4a7095e2b7a4b7c585113d25a63568b3292b72cbc5958af716222c6c6e38b04926f076412382248d1f13ac5d78389193d037e25b8b628007000c21a80df00061a3c2fd893712b522ee4138f148baf00741ba85d71175259668385f316ed175e92c866d017e162432d86550c9e175a4add259088a12c44a94937885a02fc2b48a63019a11142588a68922b1ab43ab8a250be62a22111cc25044616423d5c6630b9a2a4c4c08af68bb7176c009468f81be000c34786910bf610cc216833912b6155c72c8399224e38da347c56914c61a443aa85fb017e10cc19c8843019a0e543d546419f2612cc28b891509250db60be854486bb07648188d3e865b17ec05f8591248a0d72001c69106da037c0018431017e0cb42fd89650c82309434789370559190606f800306da259434891bb017e24dc32049658bf616444d7858a922b05f483f468f9e4640c479086d124210db606f856914c6000c2fd899d085610c405f832d07c236b417f836d0bf64a7c13582e1184a043c058822886db17ec4ce836d1d121a3c0dc8e3f1229258e5c1849f168925862f88aac92b717ec19c8687092a22e419a88438bf622e4421858a92a749ac90992be922712a42dc48f99e32027a417c5e71cfd03ae348844508f9000e00180eb0de3455c21b4641817e190445c80590bce20bc15646418bf6197437840038006037c2fd82af0f26190245ed259017e162432d856d113122ee05f85910b160dd43eb4641855e1904436c65d10d922864fc85cd1409221e1b78ea525b920be2fd8e3f20624a7c0dc46f18ada0ab48188f210c49066e1b088b881d7066c41780df01aa000c08088870d2217ec33680bf0d0e22e41b083730bce1bc40754887817e0bf417f862290db06642c5482f83361a4c06f85fb017e13441b78e632536162402a86550fae17ec10c82e11b611e4e05f8783a53e00340884763817e49641b78e630b121ce62b688268e4712dc06a419b81be000c0cd46f19c7e0ab2343c56b14b503ae2f38035113e114495980ea8c83488c71f8d6e8543091c1504623885203322dcc5cd1635066e0cd837306c20abc2fd80bf0bce1f6c6b78e3f2435066e15785fb253616240cd82998cba488a001c6930006037a011c2e107f60e02001c0030d1e15a43aa843680071a3c2b487551a2e3a2402c836f06c20a6426889a500063bdc3794003817e345c744805906c2179c33685690c821a3c3aa91a9113e000c0118d970c3216e40664299817e179c1578e45017a0a62306c5f107962662305ce991cb117a62fa85ef1a7917068bd91a88aff17d445645518a2a1b52208c5f117c5) (q (ReplayFast.packedGroup 6 0x495c2cac003190a1c14599452b8006037464282c724ae132e7f0870515f217e454a41c58a560714186cb21093e2c2a0e2c003001e037429583a5093610c44b192571962198c1868757109a0712186c00f085617ec6588663017e1134186844b0c4a181c766913b225222e2186c53d0b2a44ec45c41c5a4ae1a4c6a281c512b6182478082e9153a2b341868ad0874b0e9416884ca8a570374163852a8b2b113429e91288a57495c6588003190a198c8c9882b0eae495c35e8b45061a2e0a265cc1b16311316310905f0b79122628885131a3d116e288850d18bd110e346853d0982359a21cc5130a1a2bca20ec41d16aa17bc5ac441d8be617dc63e4411a3fe1e1c3318e1b12c61b02205c4cb1d390f468778b930be6358206ec00f1392037209ec5110a263142086c5f315f1037606e810d0a1a144c547843315110436007813d021a144428685070a262c0c58c8b0f15ea131474f410d801e102c1e88411021a144c550410d8cee13fc35d81af021a116c92544118a262be2205c49b1c4614442868aa3098a2a9a1e8c43305de09b6288850d160104f600780030a221434289813d157a2adc26282ee81bb03741368141152109b62f985f71649037606e8285001e198c1368a810e8209bc8bf92f11f862a2c20889f0850b000c54140dd81ba0a14007866304da1d041e8917f15523f0c50143d18cc61d5c3f3882b13e63e241e84285858e0a1406e800f0816104622281928817003c2058b25155a2be4583826f01ee0d546a3440b8cc61ab43a0917f08162a8c3f38b028817102c4318aa88817127c87d83d1886a2a9a142c0dd1dd209b635886ad04ea2b5c17d872481bb0b1c007813b000601941e88a9b216627d2032c6ad0cc61b043cc87730e821f3c8bf80030936102c09e86ad15362afc55b81af0aca037403282850b060a2c55981e104da0d2407682dd22ba0b4c23f8e9d0a55102e0018a9b21f62afa1e8c6ad0cc61d043e581bb00060f4409e84cb015a2a6c55f8ab7035e02847ec43d180062a6c55f8ab706aa15f2163c431001d09d63558968827b000c55c413b80062b0a077cc4b0be62d2a03dc52f0275003e0078bf7081603bc007807b0b6204f456e8ae90be2144c24480690cc6248c3a0849b22fe47fc0d4868725bd04f62ff8763086622842448ae30cee0f4203dc07b027a144c2058adc827b01ec09e80ef058e146c13a840b0d1e01a43318741227e45fc32d8d4923fd0b1e205807b12be09d4347813d00d2003c33189230e82126c8bf91ff03521a1c68942758816122203dc13d00f619d4371413d80f61724205806901de003c00186930cc6005c03e82751a02311c20e826f180235ac66888710c1a10e41638cea80f7102c03480ef001e000c3318c491a0e2ddc4b2826f027a17ec2088cd30a26110c24d8ddf01da03c47398a4919da22f41e5834900f5110e205800f0822334c28980031892259403489228823000c00780ef0816341c09e8c490cee1b8a09ecb77189201a467f813d09fe0432205c00f17ee1734077800f000602fc20585ff0822146c2d88c2524b210cc2eb844316562b0457b88bb0d5a19dc2f88513114212bc5f14411801e03842ca89130b9a000c2dc8b2b15822bdc28686ad0cee10422cac5ff0b9a000c4438e63093603b47618ac08817003c36f843308160ea42e68b2b0d5a1eaa205c00f0dbe165421986770b9a003c5958a9315ee1ab42f9840a8dbf003c2ca86770dbd1c163319193122a20aa371c0ef06de398c07689928dbf17342dc8b2b15261ab443e45958b9a000c56040ef801e16540778e808b2b003c5fb40ef8b2a01a4077848915d209bc21992f10be22b72368c16b245503be2ca800f01dd1a9e28880f703591a5637d92168b63003c0704595801e2fdc0078e81001e000c2e684a321562b0209ecc490fee33fa077cbf71d0204f41868ae2808319bc6a9400f817e000c020800f01de180c612856925be496450d84430b2a19bc349851b1176456415b8ef700fd1656020800f01de16542a7c603062709ac8e140ef81de003c00186930bfe010403e82df0d6e166c94f8c010625003e2a780411d1217ec33780030b62146c00746158b7e39ca2d8c0bf0a9e1ecc07780410b2a1a3c74481a91a2e0dd41a485fb24b2000c331895f0c2a16c2347c68f16da17c45bc468f8be617e466a46158ad201a4331883b0d821e3c3c391ff155a2cdc5f380250d1a11144478bd08b6301a45a58981187d153e0778a210082000c349807d1802153c2898adc8a9f01a45728a870fce2a7a13ac27516a10fae3028218877f0e1476141d182f607420ebc2b70f2503be07781d70bfe4a7c30b818307c1075e0eb80410ad22664077929f0627185c21b42f98cde2712107d0e3074e3e1a0ebc0ef008208dc1f585cf14ba2c643b78b0f0cee12a436f41a5896e0ada077c04101de146c10785fb1d1219bc001800f9fba40fc33785fb0a363f7468b837524b23a2405f87b30ad21a34736813b124e18543aa800f255614d430c865911664ada077c20f1a2e0d2402085691332198c0eb80ef095e12a45098a5105f229ba077c20f0082345c1ba85fb24b215a405f854f041e02fc3d980ef1d1206a400181a481df010405f87b3000615a44cc90271d1206a468b83750bf6496434686150eaa18646a683bf062647f4446868f04da) (ReplayFast.packedGroup 6 0x120a53dc185001e1a4c15b816f123e29ec2af90e89523060c30d4a7b9fe64264868820b13e212bc54348fb85f61a245f988fb187928be8e7886289c3138451746dd82f603322bec6dd0afa2a924bfc51312fd260624f898094df3c8c7974a4d971a387a2d8c5b119ce129c5264a1786ba0ab23dfc7bf142d29b625186dc94d3149438947098ce61aac8fb83d7105629a44028d328b5f16bc8f8870894d32a442fc8af48247048c70f4905975217bc5d34007812a02fc0488006824722240914007800e2412532c68b0559298e25b8e5494bb106420b86ee94a7280c3898b1885db451c176472b959a2b443958aca922f454c48b42bf8d663c4c15f4a518a26141c6934a4981da398a523c5070a222bfa522c3050299290e064814c85b3143416c4a3f889a471241fc665107d0cc612f83310ae5039607284928a67489c6d244bd8a6612f46f34a33805a3e8c218837c87f30fe4281850f1a49264e3178992944b14442838b8e8a5719d433b852a944717d43604a2183be348a1c3ca43070e291a50ec3dd10f9284e987930d2115283e3558f2c939327245078d62892312f42978490941f0d3c1a98d3893930d441a98d1c8323048c53d4019803206422a8c6b50aa12716283850d1a41264e33291f483d71aac0f54981894e29ca32fc6b11981194e329865f25910cfe19f849491b31894214825711b2033248acf951ed243d448a496980620df24b2c1772539257e4af8a09095228024afc4af09562c7a006c00d0651256e28988049227244c87444038a3e100a4abc4dd21f24a7a493c05706f9248e89681868f073f8c3c1426387f630c2039c263263601ca48dc0c7030d24667149136922b3da47cb4913a1aa3e2a10cc60104312406065927e917b04fc0a8482f8fae20ba2ebc5130bad22ee2838c0e916714442838bf8914714442838d4a8ff3111c3e7833709f51f6676587f90fb1228600b8be6832306445c3488f870a305a446d0a50b8a392c07c80fb0fad221e076883890fb2ed463048718bde17c462a485381ee2e5a427c0f7160d210e4318b06848b1a64415877f0fe609123fec6b107b91fde023822c84bb027c226825c86af19dc1ab422b812a024411547e7896e3d523f1c5f31c3d1bae2ff904c859b194c87c82cd0dd51c262f88b6085b3141c6b8400b85be002a13fc6ad0e1109969188264801709fc0f8915d05b2002a3e7c447216a23ba3e6ce731d3a03b41a48a228f7f17cc2f88a0e86af09bc1ab418f831e30523d5caf912622c4a3cfc56911191e4e8a2809e8edf17c4544476b8a1a387a2a0c5430a811d8e1d08f8a8eab142c1ee47098be616022d7d1f116cd0d062d78340828b00a40a246878ad21a1a183c669144900de18380368e0b19a4953448d8d1a123203ec69300f91c0e17d8956839b127c0e640e181c23aba0cfc62d033d174e0cd85d28b5f1a242d7419b8ad6066a166c2cd1d191126224884e81371b1c361822d013608aa37fc669254919f633492ca848b1994122405f80be472a313c05f1da91426519867c848717d412141918c4e06420e3c501038d077628481dc8617031c1854247848e1bfa0cfc6b9033d036633b80d88a0b14147cd46e38cd2304a36fc6b1123117362e691da8da3384c381460d82e613f22f1c0f1146d175e2838bea8b9b47b46c184a9172117262ff859a867b16fc1ef80c9020e0cf22dec35306a2293a238c661066211c493845b99f9a0c0c26f45b1894612bc53245958a0e32e2293c507143905c6009916502e21262265ccb11c3d13262838c68898b14345a941db801e1ac431686370d5a32bc0ed8a3e8887144c69d425b8a26096a20dcaa7093e2a8a208c0ed1cc90f865e3849f17890f16288851317d10ece28b904a874b143463842858a262bd20ebc51318a901962898a52801f075c032800f00061a4c218842b04d64a7c3c982c7056e05ac0bf8284842b0da446a41d7842a003c21881d700ca17fc94382e104d64a7c1d2801f01520cea10ac065001e000c1d982df086217fc05f922b03de085446543b38d1a0e4c26243a5a1f21e2a10ac39304290cb633b867518f5075e0eb842b001d0c368b18d888293052417784f90cbe1d3a177c14909f50b1e17085ff2455051616f8031003a1c0c2f181ef028a03320ebc0bf0502075a142c5ff017e149c30d862483af01940018693050a075a10ac2c70c960852163c68d0e9e0b640f8841b09310a1603282e1001e17fc135929f086a10c436884c107c2110c7b585210c92195c36a41a789260ecc24c41999fd6186c61e406580ca02fc140413b8d621ab456b40dda40e228c1e2406580ca10d400740658332003c0d3813b0936003c0cc806501ba21143148594834f019406e81a680cb066406e800f058e126c1778065027703041b48e570ada1fb446a40658936198c21c8065050a0d2409d85c909910a1633186ab1d3a04ec2e48b2515ea1834587413b8d562aac59187e71525019672e813b00ca0a12163c00f01ba10c421c8003190a132a0f5c6ad22ea127c6ca41c59ad2127c6c84199858e0c3416381c505ba1adc06e800f074a17ec1c084ff0862148419681a90332258c35580030d26198c3ab883b109a1e7c0f58d2b1a8a104455641eb8a5610440f5432d9a264914196865d0296315a0f5c1eb17fd14ae639849f18c50b1e06e852b058e))) (q (ReplayFast.packedGroup 6 0x20c417085ff036709ac34d8552821b003c00a8bef12c224ca032c065021a06cc0ed800320fa2a620f5c19f13260f5a0edcab10367043403281b3000613cc54485f5126506ce032810d1502000c55091f710561aac4ad410d802a2ca40328015000619cc3558e5d050a0f5a032c00f00ca005433181b31cba076c35591f7105604343558a8f15121d5454141b38366076a032c015030a01940ed410d89e6043455341db95322ca483e8ab083672c6457a850b0e1104f6254833280cb39748fb882b23461aac032813d071e256c550413d93e22a047e18a8280cb47dc41591a30bca075c0328fc30571048e515907681df0b7422582f70651025e049809709f1016e22284b71131005600a831f01de005402d82fd05fe001c465401580b60854744833d01de048c1a585210d6619b42fd8281002a26dc0034123867a06cc1a281eb24ae003c09e87af12c6048a0d9c33d24ae03bc1ac81b30ad244bc96f85ed02d2076c2be41b381de06cc34585fb1a26491432e8a1683670d6419e925701de003c33685fb027a1ebc12c81b286b30d64260805a86b30cf492b800f068a44bc79e85ed1c3d0d1607782af002b17ec689924506ba005219ec43500b50c862548320866f11141b18952864312bc53942a186ea0d8c41742698c2a39cc74e83370679098605d82ff13d9016e02d849b048f1a1c68941fb8d1e2e0a0fcc7211049016e744805b04d6016c07785fb03f20c043458d13048e4a620fcc1fb00b602142fd81f901de003c3368261120606cc27f8ab28367132c5c68673036509862fd866d06360c8495e834512d6004c36a84ff04c209a43398a4c84d306cc5c3426186421a4413041fb81de0abc134924503f50a66157840484d303bc0fc83c502fe11aa0fcc26903f203bc2fd92450532163a134c1f901de1634327805b06361954336865b05424a620fdc3011ee640c40fd41f983f2345402d80ef04d2076418f82a283f30c9c02d41b3836607e20fdc0151a25016e744805a836309ec309405b83f61bc4077805b036207ee0fd805b01de0d64077817f00b60f14235cc0d0a2e0d5a1e2c51b18190d66180835918190d5e22284b70d2241fa130c27905ea29bc1564105888a041472741fb81de0abc0fd86f084b31adc16e91eb041b05cc49141fb81de0abc0d8805a83f31af42d792690f7d06ce2f985f915f106c67368445096204160a1895281a30bd48eb405b80b603bc08280d10c060b8411281b1055e491448d81fa81a303bc08280d103634914911865d1a2503462fd869300b603bc15784d1248a07e4068891f0b210346080800f0aea3f9c4bb80012012405480c8043031a08c406882610ef21ddc3a8926d036635fc97141058d2202e475c81f10c060b7417a8279126e0ab205cc6911d720bd413c825880b717ec05c866d0b1e195402d855d22b1016e33680ef0172163c32e864f0caa196c12981b1017203bc2c7865d020a0abc080805b0c9e29848e8853501d1016e0d880b901de163c32e81050e2e04042c7856b0ada003c056808500b600d44d4854d13aa25420d8c3c501dd041616e82f506520b74537820c817336b43d780ef0e2e19b42fd810522de3454056835703f20614930855f001e3f9c4bb90191eae402480a80d3036202e43158a98878b1a4428a852f1e510d5e7ee91eb03064aea148c3010d160a42086c8ad154103be1ab8e89021a03bc730800f0d3220ac5778307160d0d5e1ab810d01de2fa41e28e891cc2003c59d85f915ed03be07783578f5e04f66d688d481df11ac24f84a3021a0d5c09e9245001e1a4c07785e50d2e10d44928281156d1a5e5388a7b189d03be0778435170511ae235810d06ae04f4907449181ee3ccc8b3869688d70d5c23584a3093e2f0421a8bc688d70d5c5e18aad0be2043409e849086af0d5c2358aad0be22a822bec00f1c3d1246007876e88d70d5c007810d08d612441e2876e8923127c553446b821a0d5c1e286770bf6003c3368ac10d2e20ac3e4843515422a7c1a7846b0afa03cc35a8515186627cc8ac806f09212b062518435153d2ade2f28b2094f74534155861d103207ec26e4819936a20643814357801e0d5a35cc0f7182d120e07b875f182e1ab463a410d842a003c53d84831d123ab434c882b0f7a12a408686b88f7b2b741838ae8821b3a24756800f0d3229ec41591a3021a1ebc7b780ed0f7a3f0c4fd931514c51ef653d8483001e3a2475687bd0d31120e241800f157a2bcc33b869910560c1c58e4a7b8906003c85b8aa715421a743dec8330f8233ea086c483021a003c2fd8e891d5a10e4331869910561ef4254806916091ef65c18b1b0ead0436560800f1d123ab434b882b021a2a241838a94821b003c7448ead0d2e20ac560810d0d732adc1838ac2821b120c560800f1d123ab434b882b021a468c7b780ed0f7a17ec21c8a7b0d5e1ac435686b906923e845788b1115952c6e35886af161a2b44588c2dd25792b06007848309d61af43b7c6630d3a20ac56087568d1f12a434746b99cca2c4a086c663170604343b78a94821b1ae426d810c960b2b8c54384db15b92bde1eb8ac18d5a2ab253dce1f07ba2af42548ab4898f136c5504483842a146c24182e10c0616ec32a858a890729ec28d80850eea44c4263848294f729ec0c285fb0cda146c34982b7156701fc5d0448381f6) (q (ReplayFast.packedGroup 6 0x51c2b285ef0d5a30541a486991056468c1f7851f0cca0f144c6852710423a74137849b0ed631e20a3c3ef00ca18140a8851f0cde456c0b3807d0bde1ab4012818e80cb05441f78c01028e059c1f781510a3e01f42f786ad20fa019433b84c50789019603e814702ce41f40a885ef0d5a01945208b64828f059c0a8866f00fa17bc3568025031e051c16e88fb0f49051e0b3815100fa17bc356802507de15d40a38677108a2f1c45084a90ed5051e03e85ef02ce05441f781470a3e17bc35683d70d323054603882b0692111c404870f1b7e0f1c11341478d5a29040a38b3e831f30645e78a4082cf0fbc0a8851f0cde01f42f786ad004a063c30282e122b617442a883e107de147c2f786ad078a1654032850702cd01962b285ef00ca1a621f0cbcf11760f5a0c7c15105ca14b40a882e502a2063c03e406b89ba01ac3d7415180fa17bc356848907c2103433b8a4102a22c02206c3e1091201f42f786ad0d26116c2068c5f1a8a1daa206c5ef09050f86244807d0bde1ab44dd83dd07c21dac5e341518cee17bc35683dd20aa118460a407d804a0fbc29a860500fa19bc28f8aad1fba19bc8ad8c8904de1f1466381511b2a415406180ed016a29fa0a8d15b05c245642a88151027e361203ec535155a01f417080250996283417d8e13081a1174415407d8a6a2ab4265857507de009403e8fe3081a154c415440d8d3a1a64206852a8aa714d455684cb08bb0fbc8d1884308b9132e01284cb0cee213c82a407d9ada14443af813b1b2a10bc03e4535955a41f454a452d804a14b48768a1e8a5b41f45ae44cb925a3222012d1f70996009417083ef0c0a06cc41844cb89122ab41f7802523ee20ac3c891a308ba218c50f81a909ba07849518b0718022b5a22ec2e118ea1d7c6328c01046e0fac61c88bd18d907a68088110804b47dc41591a307de1224296845d0aea132c012846b0bca17bc3b4841d120a2e8c17481e88a5b12241f791f71056468c296845d980214d48fb882b0d56199484787570a1a11744dd45358aea1da420e886321dd14b68fb882b234620a4355866509960094296908f0eae13141f4850d172114b62ba8769083a218c1f490ee804b47dc41587910d5619942fb84f30b022ab40128bc6899747dc41586ab0cca132c5b38b650bde1602265d1f710561aac33285f709e616045e9448988660fba235c5070a1a2e72225c35314d910e6018814e87df003c2258439006e06a41f785ef143e3162225caa10873003c21c44438902015441e80fc8873144c2fa8037035207aa20ac6ab0cbd101662e8c7087eb084c92043c59c3e09144f58332870f03dc145857b2429091633182450c5e18b47ff435992c22fba1abcc1114d63f0c638434582fe0d5a00cc0f700310cf62de83868667305c316863922690b362ad86ee8347068c166432f8a2e1fe2186c5170f9d0b1e01889c2836315c40d842b98d6a45940e14259888a1902121c6b1065d088e3018222847719bc6f941db84d60b1a01bc00f006d073650e8e1e827b416c374413b89461242020c66f1bd900de020834d006d04367f18a91253d01ae17d81ef25ea297427e403780820054086806b027a4b8472e8037087204ec0e6907d0cfa2a4a0e6c8891555051e0f18bd2806f3cc47b9868b05ba3d0401b861a827b010438b806b80d60434020801511c2051c72e84390279051e020801500d623842758e5d153a1ff454d413da0fa2a143fe8a82821b010400a806b021a3cc429188b10f72294a086c01500d6233c02088e11cba2b4c3fe8abe80d72064020c00f008201ac08680150c522ca457e827516422ccc0a3823b0ed61f8460b84ad069203b45318a0a80cb3054415882906921bfa020c13d00d6043403281cd008232c457e85f503b5010628d804083b7144c44741cd827a01ac086814789122bf45858b3301ee14b412184150ff504f6035810d002a34ec11d82c30886223c16186b91ac901ae03591f710561e440868065002a1a4c26e87af03c204f419982b7061a09640e68237028e17d40ed41cd8572073212cc259046e47dc415879123460cf49618ddb01e24baa19eca3d197629a4659430d83de0c32199c11122ae16b2186d1eb22ae183209ec06b027a051e21c85e4827b051c09e806509ba078403591f710561e4408685f5039a08dc0edcacb237a2bc20e6d1f71056468c3398aef24e61caa0a3c13d00ca13740f0806b23ee20ac3c8810d002a233c2f281db046e051c65091bd1a45051e2f88b24827b019403586730d5604340e6866f1aa613fc09e83d70bde17d457c413d80ca043403584dd039a19bc6a984ff046e07bc8fb88330f8219cc35583d7002a0c3457a8fe30be235e4292813d028e34020e6c6730d56495c19983d70bde0732199d2570ce61aac00a81db07ad0a1615782f50221076e18689430ebe0fd2035d1f71056468c086806505c217fc26e87af196a06140ed828500d6166c11b8ffd159604fc578406b8ce60ccc577806b15950cce51d9273149d0a161428065021a47dc3bf882b0cc617d415c8237060e1eaa15cc5f524a21792142c065021a13743d7818503b632d42ff82e1002a09642cd82371ffa2b4c09f8b0e84b31f4c812862b147a3ad465641db83de060c21684fc821b0434558418f979e063a0e6cb1d15f20734583410d801e01940868aad23ee) (ReplayFast.packedGroup 6 0x3f8c4058219077a449c94f84b9092d086694f8419184a1e0c7f1860311720adc32a91c10d2a051600e841904d60b840a283cf12b9008e94f84190f0609ac7f182e10c0619b4296819b0432183401182b70202470445c83ff0cb61974327822911b209440a28ec686f31e0c3018d170ad2104c15b86810e3624e41bc44138f06104c15a8b1e88a74a7c20c8fe30d29104e553841308a60d7c218800f02762b8a1afd29f08323f8c0ed825106bd114e1358fe30c0616042be91c28883003c8fb413b84da04ec58044138d260fb615b8782876b0ac414843a18be2410a18fc9391601079e336887883870bd407741799d3a0fb4732413d9e560e8478f40e381c604f40e140e3819214c407185150b6e079a09ec53101c6145409e831f09ea104c0bc4325801e2cb20bcd075064a14540bc839c864b145429880e3027a0c7c27a83df0062224a18fc65108aa2914376413d85c214c428a89e309f204f4229910f083d0c667258014859b05243c9423f8a3a17420e1c7031369060e919858a823317cc39540ef84f20ab2066caad0c1230aa065c55f0ab617ec2ae866d0866274406686c70632032a066c5fb0cda44b4077852903861892065c185064617ec21986d3086a08fc2168709019619b477b8183064a1e0c7ee8625207e0b3445580cd04aa36c432f92d902310b363c185fb114a208c0ca90311aae1e7211fc23f0599032e06585fb0abe3a12166c9d110d1032e0c280cb063e0c9407740cb859a032c2198014859b0c7419180ef8cda17ec2a88433085a157422040cb886a02147448b2d059a032c219855d00fe1eec0568b31166a2a5c304876a81973a241668b2d0306181c5f683b50196094407784dd16622abc5048a9715b2159c0788738876b3a241668bed03061a92166c3b5059a2a4438b88aa859b1acc2fd866d059a157418c43db8a2617e43a041f38cf215fa0a4c51903e605242fe8e3d03750f6633691de8703065c81441f383e60e040f9861311a90e060a580930ba50b2e54d8a83035e2afa164cd73165107ce2fe851903e60b2404f83db0e6e0b2c7ee42c9859217f428c838085931ad428c85fd1e720f6432582c90da90f861f08a0287b307cc21482f71b250e0600d901d14650b2e366864b22b90976288849083e7052412e85fd013e40a40f980950a7909762fe85190d6a097436a82cb1e710bbe0048e9684bb192428c84f505de10a42d588d31c1d052612e85fd0a320b7c35a86d507021bac0a483d903de188a1ecc64b05be1bac6f7842905ed097612e82df0bfa146435a84f107b21b5416f864b0e9e425c2d3915c8a7b14f431147c5a2ae21223dfc0f301e22f123ddc66d13111ba60d486e888bb003c60a42f1933a44bc340805905e10de6897868100b20cd4011837887ab04fc3fa40238a5a008a0d1c26b0bfe0b8418083d51e621a2c187817703461172120ca9716622b64846922f155d078e2f981e304e609023d5c8d51d1226bc6894425884a292a3c6c433006d1e0621280cc8ef7112429941519f9e05423bcce3f1d811dde71d8e390da90ca606883288ccf2a8c07889fc822f045c270452d8caa42a4301858906ce0ff489883f30bb513de33388128883491c36a42e98cf60ba422044ed8a1a03c42968fc2834741640d182ac88cf03d4737846682f314c428e86490c8613dc27686ed02f2095c213477589fa2d1a3b5d09b21a6082c7fa459b8d821e041eb44a18942166a3aac4870d011cf68d187c90e790e1e3e491a3211e14441c34751835200da120c2e904811cf6143863f17611ce62f981e320824b0a279c00309e51cae00785e48e1f06dc0da8034829b36c40a643c187822d6a384c5fb13a11c1e50489f71b3627ca378c2e124551bbe02c80532481185e30b85c68dd3000c0f546bd9a961c1c53343f1801e19cc1eb40998bea0d547a381a9253e13743d7860703c2026485687bb07e11ae60d7890c824f19a4093469ba1460af60d482bc8d2f19dc8ff8787106a1a3e0078698857b0af401b467da21236b232fc9f113ee27d44fd89ff2092281a320c01d12d118a628889fc8c37005430ac36f253507c62e28014836307c40d846138a320fcc79c460d984a00d40db85d284a71a442f382528b7b0aa405e81d88b5b180c2b681b50b1d0a9635a85190549166e73c919d20750aa634882a88b2b0da473a45918a36215a2c6cdb125b116062fd80c11cd6496439c457f8c1217cc507457d8afa15b44cc406581ee01948c4903a8afb066c4138e628af7223400a45538d561abc6be453f8a7e30821b0c36106e6179a29fc0f71ac914d6332857e8a5b46040b1452b8a1a2c7a293c0f7161113f607b8b98871706bc1c5429185c20a42265c4450ece215a262caad035e2a52244c9fd135a27ca241c9fb06aa27f21f0c3e113e10aa613e82a88893050c22440d1845208b40cb80d088c3158c41f445d89fa08a222dcf130e39100e0538402881b144c4e243ef8a0e27fa1f0c1af13e50a8e7b983010f1a0a8c92e9283257d0f1604a8091045104de3ba8136805b006c016837d1f45089e06380c90c3d063e4c08e4082cf14fc8c741518e7a051e01990ea80fb06ec01b4065827e1dea012c00f004a0fbc03e86ad0bde0544337851f02ce0194302915b028e063c33b8c790a1a0f120c7c16707de019430281510a3e19bc8ad802500fa))))) (q (q (q (ReplayFast.packedGroup 6 0x15521f7c2e1144d0f7e27f847b04d90ed61ef824a86cb1ab427c433fa5862b4219bc35308cd0cce360883f06331e1c42f43098e522b42166caad001e44da14ec0030d310a263bf868e84d3052428f84491cc60dbc2994259888e0d94134424da3ae0ab2124c5ef07e1090e694801482af03cc33340d581aa414c12640d582ae18a4121849b141209245058e0d10561fcc414867302ae1afc4f980d5140612cc01c85cf140e15948ca8f6313f60d2437f83ef029227da126c62902ad090e504815701aa280c503800f0486282c3398c15069218a40ab8e9d07dd090e06a89f3140628240078a0704861f341f781568487055c4fe826d0a0609620abc24d02ae03545018289090627f44fd85f513e613dc06a8a0302ae27ec2fa82430936419c50586ab0cca20ec14489fd13e6116437e9187140a1a142b186e313e90a26829824d94120354501815713f617d401286e9006d090e126824320a6237a126ca0902ae27cc06a8a0313f617d43a888148487090c06a8a0302ae27ec2fa89f30ec2414c504424381aa280c0ab89fb0bea27cc4fe848309ed055e06a8a0310b60934504824314161acc0ab89f105c20ed415283eb13ea27fc4fe829d0d5e0a220abc24d1412090c505867f059a27dc33581fd05f6463416e8d51229205240ab85de859b27cc06a8a03035e17dc36f42438d56093450489f301aa280c332824313e217dc360878710ee48044fa42438d56093450480d51406199417082a513fe281c2f785650e82090c43b89f4848727cc06a8a030cca090c3e189f708761adc1f589fc849b035450180250006093450585e5053b17bc503424d81aa280c0128a070bde1acc00189f316860ccc4f8824d11bd035606580d485371abc6d74289930627ca06ac0d51416092642d828081ab0a2406a829b077600e424d89fd0d56092446a8a0703520a7431f843b13fe27cc2448daf069e17cc4fd82a513e10a7614e829b0512126c13689fd11be119214ec0d50bf609244ce83bb0b1215ac5b5865b140e281434182cc8493035414d83bb0d060a2424d826d13fa0d24124865b0ad615a45028b6b140e0a7423182cd8f8e4414488852309310a761a482890536126c4fe863f0d4e27ca124c5fb0b1606a4144829b093609244fe429b90060352124c24913e50a2682980d59402282414d82890936257c06a803913f6003c41c850b01da28244f98a070be20cca144c29b14120a7450589f3059a20ac8d18289061227d415b8e1b0352003c18c83370c9e0f4a184ca0905360a7450589f3059a20ac8d1828910b6000c19b830903310cde4f98a0913ee1c1c81981a901da07c2144c6770cea27d45028569063210fc14442cda3261a7433b800313e90a765048673053628047068829220a27cc14e8015001e183c2e28a0501da281c3708c5b0a4a27dc0a489fe853b2824706882b13e606a48d1829b051603b414e89fb060e281a14ec36f214e12cc7c0429b941227f4500875f13e50a2669789f684b3038c4ff41ab9fbe06aa011c87705ce185473180231b624c82101ccd91edd074616688f8835717dc35c41098a2604220b3c5f912fd057628c816682af0744643412186d20cda02fc03d00bd047e227833e822705bc12c40e9990e03a2084c5f91f4103fe14e8a6e80d32e144d2404381e214340ae40398206010c25d8a9f05122b7c07b8043093600e4576810300d22b8c26189f909422b840ab80ff054a2b742f88ae881ff044c54340439006040a01cc10320ce040c860849b002e2a7c22a8ae30a1a00e4081889b00d20ac415a80ff156a114c4fc8fc309da2b9c0788ae90efa1e14021811f0ace1b8c39d87b7096a04240908adf019e215421e8627069206ac85d8a8681ff143407f8ab523fe1e143e081030406419a01cc03915be0a26829810280732a7c0d4806900722a1c6d781138be62ba201cc039020606a454f80ff056a01a46d78ae90be217bc56e802315c903fe15881028073040c8608aed022603fc01c411382061c9c56f40ff9d52040a01cc511153e03dc22b810303521a4c55a826f05121e143a580ff05c604440dd84230aea0204810816300723d3a07fca9f01ee06a413782890f0a1f043be87890cf6115c081841313f23bdc080829b022603fc06b8ae288274004081ca9f15d6104c01b81a902062b24394917f15ba198c574800f0be2428c36f893115da142c57080e315c5040e575810315ca19b42098a9f006e06a456e806909222bb4574800f0be213c4301915b09fe13e6331859a89e3003c16e81a9153e287c55a8f731bae2562248caeb001e2bac8fb882b08261ef454f410395d6104c01b81a915ba15d4012801700062bb433981030aca2ba222ac0cb002d104e575800f153e2bac44e845515da005c3d980cb15ce2b8c33a875f0d322b7c41588291802147c1b791a30825115654f8aeb0ce647dc41588292346115457280cb15c61d7c56f8c010a3e0dbc209cac9131a104a22acaeb0ce601a42198ae315d217bc52044539d1206a48278d170dfa24e48008349093609b456f89f920f62a7a209c7290e0a06a42b0831886f3000c8fb435f9eda053a10ccfe305c2180c94f8c2506f208641af846f0a5a066c30685bb08a605121afc43106bd08661bc929f083230947f182e10c06008c237880b0432104c95b81450b75104e1bc802308de) (q (ReplayFast.packedGroup 6 0x3a434883e50015014e2228033014a19bc0304033808a002c0748691088a195436280530066185c04d92d7090100ce0058045088a1b140748ef700fe00cc96b829f256e1202019c00b008a014c05280e900e200cc35a86550d22171c6d48e6d1b2e15da038c4450106026c03884b1257d026e35a86550d223bdc03f8617053e05c2041c6c50caa1a44222816f090201c496b861680e31ad4359869123fa0db42bb4053808a002c1ca839723fa3bdc027c31d00fd011600580e9014a111442384b71c5e1084022804f072a014c35986b50d8a0ae48fe836d08f6480c1fe861080a7211c1ca8691088a19bc8a38fcf1eda1f7c02d404f9c5e211c210866f181a0e64362909e808b38bc4238421096e002c07480a50d221114337884503260e441768655057247f413d847c8017002c42380450762013a022c045001612dc052869105c211143378e5508f603ec36786c504561c7408f8f13104d013e022800b1c5e211c21084b701d20294170844504be3d9c5df833510ae209c01a92130d9e08ec02988250b2e08b2022c00b096e111442286050fce168c1b880bc8017011402784b3088a002c23d92b1037d002e022804f0966211407480a50d220b84222866f0d9e1b1428b8e7f025a002c479811f0ae5018e2228f6a809f12cc42280e9014a1a4417084450cde4444095892b01d61b3c362836b01ca08ac17c8142808b0294222866f008a013c03184810d8a1d9c34880610386255a031c04f014a1114337806303a6018435b895680c7013c0748045088a15bc03181a107fa0cea031c37b00a61eba027c2e100c60fac02280e920a6013a031c2e1014a011473680e90d22111433785ff00c6120473286c51cfe17040a180211192409c38e814f23d63b1a031c04501d2414c0528063009f038402740638d2219bc1988e7e809f111436285d524c21202022c5ff01d2029434882e1088a19bc022801f0042013c4409241013610fc2b9806300e20592031c045003e0b84027809b0d2202ca030c063253d011604180a5008a39fc07484450cde036c03085730b6a4a7a030c0a5008a39fc04182e10cde15c40308a5a81b71a4402282e10167111433780610929020e052804505c21a44337811f00c311d436a4045810602f40b7828d088a1b1432286db0bc211ec022806101660cac956873f0bb2206c06d872f0dea062c0c686a125de1aa2059c6b50d66111412680b3228a004c20b836c81671ad434884450932273c8b2927b01661b62126c5e100fe1ad4348828d0b26093424c916500260a7c8f986a1016617640c586d904661272126c6b50caa1a44243914500260a7c7b085c6817b0b8411580e9014a1a442228477092a49ac19a842124260dec05e86b30d6a0ae48fe8225049e0db40be8426817b111433780bd0fb1072e02b81be825b04b41fa40e9814a111413e83d91cfe03a417086030ada1a4449b84dd02cb070c12640e9814a09f473f8585052215ac22283d9054239940748fe30e1d03a634881cb01d20592150c291014a09f473f82e10d0e11d42dd4291888a1a441b484b31cea10f41d9907f02ee49aa13ec27d096e1b14825865514360a840418290854314b435a860318390a4603f831d002509f636286550a5a1ad4052844501d611ec4088013257e0ae413dc2132405094e898807e837f02f407e41438ae60bb4096c01f08b5029613c827b025a02940a184b7102e197450d85ff04d6094a052c2e1088a181405281a100aa49020a1c02100360b8422292b10d9e1bbc02d8e550e320fd2096c27d04f63f8c01a812d1cda16440a1412d9fc6196417083eb04f609e409682a1052217fc95e8345123621040df871c854304b415783270bfe094e13d82790cb21a4417084450cde1e2c48d8ec6825b3f8c32c82e107d609f413c865d0c060a842c791b9025a0abc193891b089104b632e86031fc609f432c82a10b1e0b841f591b904d60ca2095c35b125504168518c9c81cb0ef43488452817b02f43488453017a04ac60140bd8256103c05e845104fa0074348896d058e4c2407282b90209039605e82c70d2200a400e802f01ca25b42109309025a3db46d8858705c24c54068412d88a209f4018869123fa04161ec900a817b04ac018801d005200bc3488083017a249c7b3846912da039421081050d6e1b0c36382b923fa3cfc8eb878b0f4d041600e866f0d2225b428f8105005200bc072845104fa01c4156817d05fa00a431140bd82560074041845104fa00c4348866d025a02f4154807f07b202ba096c66d02560074041827d0d220404096836f12da1a1c903847125be0ae43d3412b806200a40178827025611548b7864106c2113c0968252889f114413e802f1d1e113a1b0c01d005200bc1b0852d1b61115634884c108a70ec44b6412b855e04aa129c031003a37c4163412b835204ac129444f87b2488a129c27d006200740178029104e1a444b69223072637c2095c27d005200c4228801d098211a4095866d00fe0f6412943618cda0d844b7431183b20c421a3c56b068d1126420822883b33f8c9708301005617ec18781d91cd2162c32e8a64887b0c4421dcfe31cd21eaa211cddf04e22b621bece251c4e1b5217bc1770f010b5617b82d4835b09bc1aa81ac84430ddc1be80531db1029e11080512372029c1ff91c088271efc22f43f18646) (ReplayFast.packedGroup 6 0x3db486e40eb90121f543c880eb01d239c407040e991fa3e444a040e58faa1e44045808f01ca03cc7c880e881e71f543c8893b1f220392075c0430116023c35b82dd01d639c44d880371b7a1cd44cd40eb85ba1adc021808b011e26ac6de89950e6a00da043c0eb01e603e408f8087029204ae065854e810f010c0a4800f002a021c0458089101646e40a58fd0823f20ac3ea866d0bf63f7427f80cb01f20864096804305ba1adc08f8735002a06a4095412d8116023c47a84e30a4a148c5f9890a82571f548d1808b011e47fc490919909c9047e41580f90cda17ec7ee80cb0faa468c3a380e50a42047c641866d0bf63f741ff87ae81f3010c2fd806f01f204ac1c08014825719b42fd8fdd008601bc007808f01120ffc7fc411f81160224439891c81f3010c007808f011a432a037c06f03a103ce17a8eb904f207e433691eb0bf60b7435b8285041903ae44a80cb10561e447c88aa70e8e022c044850d02bd03a66de893c81cb022c04788f11b7a23d2070caad1f222512068d1371d2239c205ec6651445029e6de8994814705f426c40438086413c45f40438146029c45f8803200202f40708043096a21aa021c0e101a21404047808b0086138c272863b1c3a148c401808f011a12d434189a31aa2207449d86071f221e543d485eb1335010e04587dd0e9a010a070c8030936385c07080f313e50386401849b01ee385a05ed001011223d4437887709da2482053c0a3138e269c401849b096a40045538b0110ea03d470b40a3814602f4053900101a9036e80089f2814f029c401849b0116022406d845704da1dc44cb8519097e03cc0ad874922fe1f2c4cf84650c7e0a1c474834f11d9036e40180db10ee200c25a808911e213b448e40db896a2c02068c803096a23c2053c08b011e022404680a7154e272c56889c11f221e543cb87a90e9642fc439831f1169029e04480a711ca21dc48784ed2002219a053c0a701a21434047808d01b6479c55640db8116023463b40d1814e200c045808910ee036c070890b126a3e44276879711061d2c26680d081c3143443b808b011a31dc045808911c613ac3fa87970e96057a06dc0a71006022c0469001004609b463b888a81a321cc4d140a781a2200c35a808b0112029c15287691f221e5c3a5887300860f44266885d0be621ea053c5ed1cba09ac8e082e1253e029c87c801f079e0182053c26b05c21374053822881a317b435a80d1054a09ac94f8c2513a2088c87c80a71b95034643b808901a217cc556892f09da400443d40d190ee022446288c709da400442e40bd920e271c28680a313de1aac04580890cd2034446d80db0d821d6c3f5874d0ee61eb44d08161017a104206dc8db0be6279a068c0a313de1aac068823713410346045808910e61fac3a2878f1f22252c0a489850be2279a051c08b011222a405189071bca252c7c887950f2e16843d1874b0a1a21cc0b08771134203b473280bd0cde145c8ad88da817b0d240478089011a1ed44ec816706de2612051c0bd0a1a022c044808d02be1d143c780a311ca0b14139834b11c502f633f808b011e14343b880bd20020344829810101b621dc6a88997082613a4273900481b70d2c48740d1817a40040458f910f2e1d2c021887710c902f604484ed20022162051c2fb014502ce24d84ad13e6029615782a281371c946c74083804a000c2fb907d0136020c1228349000606a40418037014a106c70f86af0d622a940a48a9c814b029455286af1c3e126c7aa40a59d3a126c3b7409b804a000c83e85f703d6020e2868aa680e319bc26889a51df501063348216806b0cfc553402983ee00a434482e117e60bec29d8e1306161502014c071096e1a24359805100160b84222866f07d60afc041915b0136220495c9147005203ec07c8151115600d2014c66f0d121acc222914714c601644aa858500820a0c0148836813712dc35982e107d6084c33e8a6281071a2435980510016111433786cf0c064ac44aa847a806b19bc01a82830fae400a038c00b056e01c203fc6d108720b5a038c6b305c20fac34484450cde0f4c15f85ff24590146028804500160fb2030d2fb0459014e005802480a312cc4014045908a0b842228635008a3e4c495840b0d9e0b3c13583c500a2016c2d686cf00a646e43ac405385c2084c11640518d9e0b841c88347028e203c1164045908a01146d687ae808b01441ad8369088a18d41708045205e1b42022c04506d2111431a866f07ca12cc12c805301f2496c0b991d080a71a0c3388845096609644ba82e10016014402981a906b60da42228635006a065c8df8061122e1a343418b2d108a294434483690692002c0c2846118fe362c6bd8d9f05d232fa030c975004a003c12d83d70bda09ac37840539c2622aa028c445032612cc0288497084a4a7a028c84506d2111431a8732808b12cc00586b30d6e211435a86c51f2620440098901088a3dac90b929e8017111434880a501d2002c02280330966014432a87ff08f90146005866f014a03a4022803300a21a44222894e80a33e4c49586c51cfe23cc1794033808a19bc2228691014a03a4005803320a601440708ef70ba901460a382ec8067011400580e90d220b84222866f0066451c0298061003a205c10f818100a21b3c0e1815304d603443c5891b21390186222866f0066))) (q (ReplayFast.packedGroup 6 0x287c4388c7c812f14641ce80970299048e04e8f31004a023c47f81230a320e740a6c6490c86057437d86ec82473cc4012808f1bca2f2433b81d501c62a9c5f7850b06b2003c0ee8b8717fa126c38040c583aa198c3608799001e0f740628c348193003c3b4841d145e0f4204ecf311bca0272047c211011e19b41a58de5098218f450883050246032428c83cd0ad2263a091c6891efa4abc44b8341147d0326344866d0d66048c20f408f8192023c33680e30d2608442688de50a7611340a6898f0d9e05f20a6c43103222844182863d1bca41940a68f7c82fb1a240d385888193005404780e30d2603241b384d10421032694d8014811f145c0f3805e8117145c22391bb1b62022c521830c804700a402f402190ee0eec01185fb02560084436805f0cda200c173869f0eaa414c0478193019205f411391fd030618940c389b706e6066a0c9c0230196448a0c3c0230bf60b9c15a866d0b1219541f8408f80460b9c33686b50a72060c191808e8307032c21b4023a0020eec0c3802306360b9a011c2e7032610a42fd88030256008443681930046061c34f866d23fa26dc0d0865b0306066c2c441a1900617ec095802110da068434f849883432dac1cb848523fa0f620c9c5fb0256008443b880303262dac25a82f0832717ec401869f096a0ce424c418790060eec43b85fb096a061c1788192830f400417385fb0c4a1de434f812b10da1d943368187133a15a42e1882d07e6176c24541878bf6032c80086250256017c113818683371b1413141938256017c2fd86250832032c464861e804300848dd9259033649520c6d1a324e505661848aa6815348ac87c801f01520182095c18d253e09441a6826b05c23f8c301866d044608740ac86d502560fec3118d17044d04ae0c9812a832f011c3d7418d8326180c170826b0452032c336818d0625064e21881db069a4a7c20c8fe3101600740c8826b05c2180c1288431019619b405481590daa1484943861e83230b8435a866d011e076c7f18709253e094408782f71459063e17086030cda00dc3d7818d8a5a3be20b2c6af127d018e0b2856904f235dc35b866d00c6227a0c5cddf0c7e1022096c5fb0102162a02fc05f0259027604e8280831316646cd85af1c3d05c6181861d1879059e0a4803682cb06d40d841618a3a14b43dd40e5809620ac00186630eae17943578b168167211403e409b89522c02031c1b721520052025c0030d3a47dc02580630136061421a85b08137002c0b0804a80c7012c06580030d3a0a7433a86710c5a18bc29b80e322e610d417284bd002e10cc51484af07f20cf42f481e48097000c34e849b053a19d4318862f00960c047988f7325c20c441a585230c0e018c00b80e5013612b405980a5053a19d431980030d3a1a4c0c88a7914ea002c3e88a148137026c28284311a59018e02592e1053a19d4001869d095212bc4df87b91401012e001869d093647dc0b281710016018c0b3804b064203542568cfc80c705c40b280030d3a126c14e867523ee0e6c0318d91095a29f468589e50b0105c60b2800b00061a7424d829d0cea47dc0b884a90312018c5db80831b310626572808316f905c66c680831759059e4e684a912e10596001869d09360a7433a91f70d2634440c781c507263dac7b8844d12ca12320b0c433019601f2025c2af0096090a0afc6a5253d053e337914702aa462c23f407f95b22b4c0418a8480bf1a2416e8bf30f4a0bec6f2830b0a86053c5a0807e8087010c02f415b9cda205c0df4151801613420a5d0e10ec643920a2c2dd114a0b4a0a1c4a520b9040e252833681df2c5c08180ef002e0eec58a411f8c3a099c31240ef807203bc08f812d8502076404e411f88561c0c17541038d26040c072800f023e10c401b840d035203bc14088f7136615341b240ef8bf610ac0f38fe3253e309437d81451015039608f801701ca00943458301061e4b8409682e104d6068c07785ff058104b60418a8c81cb30246b8875f1a9621140078037035210346048d231af2420c072411f819610d400b40f99a961d7c07b8a5e81e735d43af8d4e81d31a6441591a301d20a2c52480f281d31a6441591a30e5203a465440f3801e1a6441591a30e5232dc1838c9c81d70d7c8f540e981ee1d7c14581891e4903962f884f881c303d439e40d181a208141058eba81a33a0c1008e86811f14642d2408d8a4e2aba045d1bb1b620ed2044c4170db901fe8e8814f003a01fa043c26d0dbd01ae5fa80a1168d010e02180870116003c035808d232e24a2035c043001e01ac043802501a20de404489e880d7022c021806b004a24a433b80870d1d01ae043804306f20234035890b01134b84044408d8086021c1bc80030116277c970808e80d706a40d78043010e0de4461888500d6068a045c0870086022c0078e89011d022e0d480870086022c22088c28117022c046888b11c2433c44a40a7835215ea047c6990cea22d2044cb391169021e4158087011e029c11b88af10121db4044808d1ce2235c3da888a814f20243a380a71ce2022c0448aad10e6266a053c08b011223f44398994811f20ac3ea80430116023c07580e101ca03cc01280a71355038641587910faa202402180e901c20092074c08b011a26ac07489d3180225ec885863b0741038607588090f2239c407080f3a3d6) (q (ReplayFast.packedGroup 6 0x1c3358071007200140068ef3075204c477d400d800a19b4337930a800f19b4335866f086a10cc01c8eff06ee3bcc00789c8800b0014016806103261b2c3648625082e10d405140058c96001401686430086064c365866b0d9219243128431000e3e6427d80dd09820ab415b800c800f018489281930cda06647e78006800b01840028093005a10d4044817110fd0016002809300c2064c364862504a20222002c06102f6001432386430086170c365866d0c961b34335864900ae181c21282d3007637746e2807300da018429181930d9a1b246e08225002100ee366864b000a191c32180430b86018402b842505a600fc0498061005a02241178431052e0ef421a817b0736064c33686cd0cd619bc36480590f1600ec41680d10f362a3c5458a97093e3b9201dc03b007a041c70c406d9eda092c16d403f80c205ec366864b000a191c32180430b86015c21282d3007e024c0c9866b011208bc0368edf1dd63a84039c59f064900fe01d803f020e38b2036c0d3005a0e6c38888e680af064c36486248087064c3648625005a10d403084170d96192c12a80a3008602540ce80890161010e03082550c0e148c0c986cd0d9204f41128043017e137a021ce9b002319b4335908d002e010a002c193000a0184210802d0d96190c325866b0cde1b243128435076e028c6f18dbb1baa01cc6e282ad05263512002c061084200b40c986cb0d9210d41db83b10c4a015c05180051e063b6c729931301a6046c05f8c9b1d56095426f4005805a0edc1d88057032601b4724811b0d96018421084350d9218940518ed7007e0e6c03c870d0e5a481403b8ea1021600440024077805a064c77580bf0d92189412a8973119501b601f86cb00c21084016843503261b2431280a30736034c036807681471b9c12b80a280db1c5401683b70762015c036807383261b24016862504aa0ec41db894900c210844b98ff680db00fc0368e431d4e046c11a807280db48c4069932280af064c364862500c23c6c7728f3b1986034c05f8715097248c42ce8f0a8087212c164402d8c8600b424d86490072010c24a83af00ad010e01c802d0936010c6ec81b51bd1010e016849b0cda190c3378649001212540c38db6805b00b46f1806d00720684021866d0cde0ff41bb40438cde19b41bb83e7005a135c6d981931b9a1b343648dc1045a201c11982311b8a1c846e4402d832619b4337802d008601b47728f1b06ee230419a83e71c22249c5a78e5b1c66045c74b406d890e0182021c039075a018401684871e7500b601680390cda19bc1bb806c805b00e403683e700c2064c336866b0cde00b47938edf0aae0ff42688e0b022a13840fe820b0a963a4a016c4330cd619bc33686c90d9600b401c83a71e76134408a806103260fcc1fe80cf0c4a3bac72f8f350972101c787823502da010c02c8e9a80c3190c32481b1091e06c40df81b700c210cc01c866d0cde0ddc08f4061836e06fc01c81b100c2047e0d381a280c306ec0d881bf03261b2c33686cd0cde1b241bb83fd066a0f9c0168927169e047c4a380611c22201c1178850837706c40df8039036e064c77283af1dd506c60df81b1037506fe0df83b7039106fe3218649092501ce06980728377190c324849303920edc01c81b711a2190c324849303920edc0db81930d9619b4366866f0d9239347698ef311820cd41bb8b4f1c0a249c1f38e8b06fa045e1058116836f190c3248493039237441db81b0834306846f44195886a00e209ec1930cda1b343648195027906d61d483ad1bc503460c980d11c0237dc0ff8dfc836319ac337855f2281018601c866f01364c4202bc6cb0d9a1b2401c81a700c2015c0048776819f064c06980cf1c01051e2cf8b2c827b1e2c0dd40618cda19bc1d8881e80b301640c9866d0d9a19bc36481bb028e33141bf83fd00c100360c986cd001901b603681a10279069e1d783ab1e3d068e78d83ad1e7506860d0898b1bb906861cf83a71bb1066e00182b6832719b413581bb0cd60c9c77f8e8b001e423208ec66d0cde0474041897c8323423470c418780ae207a0c1c5f7071505f6580927315a105d64dc8a5682cb009413681cc8137128c04d415d944a22cc83e88a2803303c45534017803204ac00b4123955a17cc54040ef8c02223428f81f106de1dea00cc05f002f005c00c80510166005a00cc15d001e048c00c86d7002e0e6c07786af0cc609b40b2804b034620ac8d181590eae1da41e8849f04b90566430815882cb048c0afc8ab0501057621a801682470bec16e80190d120c2c04e8c3c823f2d3c1104017802e03162ff811f05c21bac0ba815e813b0bec28492f50e15005e00b843300f9005e00c809d018a0094091814d065a198c8c9877f002e30243b48164802f0274062802502460cb400b814d23261dfc3ae815d003200943318c69083a05920aec0c5004a02740a68a1f035200dc62e80ed04de0cb4061875f07c208f4581414d804a2c62091c6930d66126c5098689088a053c01b8c2f08d903161408f730056006c0e08621000d0276970872505f622ac2dc40979f8630d2047ca291cda473200cc53b013a025c7988025011e038c09180c5027223bc136800f006e06a450f8c7d10fa31844388018818b1a240918de5013a025c7988025011e038c37682e3001e00dc46780c50352) (ReplayFast.packedGroup 6 0x1c403788291c1901be03785e307d201c2037c09701a901b62238517006e0a542214057830a005c012807700da01bc02b8519001a018c05a80ed1d86320420e83a5001e0b0c3398b8680ef01b4037802500c600e424d84a91ce603b4007807b080901be01c806f030a026a037c06d001a015c00780c9002e00940a4841508660592036c039002e0094031806f00ee259c04d807300d901de219805680df015c21980570a3e018c01c80b501da00240128017180201bc2548ad11b1a25e409f89e080df30040768025002e3b0c64088cd1869015e03e800d80c6009401c800d00ae00dc0d4806f09521a5c638406f806e06a400b802500de386c640406f806e06a40128e0d1056468c40691ff18e201bc63040738df20022038cc8101b229da037c6f900e101b60128c7121562c0202bc017004a2ca401c806d00c6003402b806f00e308dc004406f89521be2036c00d0299015e0128b19000a026c00b802512ce181417086f900121ad48c8400d85c2018c0128017001e015c640826f0cee287c89a81a901da03c429f8037001a29da02bc005001e0b84031802500da181402b910f0aa2002403791f718ba20ac07891a30f220f5407681751e2a0352037c00500c60b8403686050aa2002428e915900ae00940078c35027e3ff485181a9032d01b601280170586003c01b81a9143e31f40eb887109f1018e0128aa880c32ff47b78c6080bb00e424d80cb0136020412140599226083c1d183af1f0501361b183750bcd01262558038808717d4355883f063202f201fc353007100f6095806f0bf609a41b78e6301f6100a008c00f04864bb42e24009807a2c340658043154a00fc0088b15002e2c5c339800900060124072815d02de0d2422e804d173d010e552803f00222c540048017162e032c021404d89e62c3a021cba309e635e201fc03f0086013402bc005047d01360048043007e47ac0088b15006e05cc06580ea8087004458a8017162e0024001804d0086015c01b81a900ba0412021c04d008600fc0088b15002e2c5c0048003196618ac0c280f114cd015e219803e809b00fc0958c090866004458a80170012175c5f585f501c9010e0088b15007e058401b81a9002e2c5c3398009000603a201fc03d154e00240088b150096005c58b86ab105604ac6b8838700162c0201ec54700222c5400b8b170ce61aac0048003007a301c5568a41049217cc604812b167900f62a38011162a005c58b8009007a0394136840d00163004235804309e60b6201ec54700222c5400b8b170012012c41586bf007e00f40058043009232dc5d183c91af1012635f86ab04922e52021c011162a005c58b86730012000c07481a901de00da01ec6bf0a8e004458a8017162e1aac07982490be600f4095875f171d00f60088b150012000c01e8cb2807f00243488011162a012c4158747002e2c5c355827905ea47ac16e8299054e04e415680ff1e86002c03180f304921af201ec27101f100ee07087e8802321dc004400da21e3c52004c0110012003455280251a96144407b916b0ebe128c0ca8d70801300345528011004a31a401e8d71001e005c58b8a1f23ee00240d4882b006e13743c88c0103c200ea01ecaa5002200340128c69001e287c0d4878c80132e7c00b8b170ce6154c50f91f7148220ac00482070f22300401dd2a319650036006801180222c52006c017162e00443a1812b001e47dc006882a8023200c25d9001100612d4136803b154a00441dd803915762bfc1378353028500ee40184b5077600e424d89f314b228d413786a706a60084533401180422c3a006ca8d1626032c13f8b0c801328840ef85f71701001e065852a800b015c0028007051e004400283c30076003400381930cda1b34335866f0d9200f40048e9700862c24557908d01ea089406a82af1a6d0026004803a807b00441dc800480770034003803d007600fa021ceb31e76191c321866b1e4e170c0a3403b800a04d401d403f800a064c33686cd0cd619bc3648731020208b40c8403d8cde00f408086c903261b3401f822d001a19b43358190807f00f43988004807b126c008800d000e0014365866d0c861b3433586c90c9204a470c8777164e15e415d8e2c802300140c986cd0d9200f43fb8010807b02040024011800a011c0028007002204a409a800d007a00fc177800d0cda19ac846403f83263864710820b000100f601c80050cda190c335866f0c922ecc5cc877506a638b4026881f092900460068007000a064c33686cd0cd619bc3648ef7210e08b410d801103210036002800d007a00fc1e18f3a807f001c002812f0cd6066a01ec0070a920012006c00d000e0014097808509360014321864923d100360038005051e04bc30381930d9a1b24291817711a6089400685a90ab60472006c1930d9a1b240038005051e05dc4698225025e19bc006803d0706034201ec0171432129c5cd400d807a001400680491c650036003800d000900f60038005051e05dc4698523025e00fc01e800d8ab20f0c006403f8c0e00242d4403d83261b3436482250cde005c0048ee51d2e3b240ff8a19173603d45a4403b825238ca016cb0101ee2a9a008c0050cde04a4080400d800a19ac337813509a1001e002800707860014321864925b5001e77f8039000a001c77a83a3073e3bec37b8ef2800f)))) (q (q (ReplayFast.packedGroup 6 0x5c0088003001e0034331827516662a642f9827f148220ac33b804b158d0036011812b001900460958022801b19cc35580230006198c0128035002a06a4006803900ae12a4025882b106600dc3e0875f23a62d1400880f100ce0352006c023006a00540d480250d56000c331800d001e47dc415803d168a0da40bc8036807b003c8fb882b006a000c35586630ebe00de2638a80801b003c00180090a4a009401a854d0bda008c00685470e2603542c0852100ed00d601a8431007100d6001800d095205240394025800614343954023801e009401a8abf002e2ca40118037035247dc41591a323fe2aa201ac02500462bd4025882b164a0c1c5544023804a008c00b8b28804700d40118e0c806b000c01284a9093e014c01c4023801a000c0128c0105a220cc3e0800d00060524008ce79001100360018025001a00444eb800d004a004456982710006005c59486730186280c011804b0089008e0128011000600345698271002e2ca433980c3140620ac8d18729258606a4076823d006d004600680350046015c025882b2346004401e801715b500f600680350046015c025882b234600f40d4828b01da000c00886630d56398c56584db02562a1201ec003001a008c01a8057009620ac8d180110a8e1a4c33182430af6054456b827f1509004639481a90021008e011800d007a01741c481a90006383441586630ebe2c1c13f818f1515017600b80030ebe2c2a01ac023001a00d401e800f0d3a20ac8d182bd0e5100f600680030ebe2b3201ac023001a211400780150352221c1a14023800612a4256803901aa008c21d85808047000c24f800d159a003c00b8003093e2c2c254869b00710036001850d006a0034558812b15020464556400d806a008c0064035804a2aa2006c0251552005c55880031546127c3318e0d105604ac02e4003800601d4006804b1056468c01e807d154e00d456880f10e52029c06a407d819601d201ec00300ea0034025882b2346032c0be8aa6800701d4006804b1056468c00180cb154e00f409d8b01007203dc14581a90f5500f600682790d6e01d43cf807501960034553804b1056468c01e803703520a2c07680f101aa12dc0908e54807b00f403ac00d004a2aa458c80750a3a01f456986b705ba033a03ec04b1056468c012927325860e145814075804a2aa4006804b10562bd41838b248023004400a400d80ea00940068219163100360658435001901d603a80cb001a10bc03e4075802e198c5478abd164219dc355828907b62bcc218805680a721145814025804a03ac0128053006e020c17085ff009620ac3f9800300a606a489b8075011217d404d80950165026e025882b0352000c3f9913700ea02240cf8535160102260298d1a80eb06a404180530006012c415807506aa1fcc89b91a3059a1ca488980f519460a1452a40758fe644dc03a8aac80a7020c012804b10561f24218803901a21adc16f8053002e02240a4809b0012112c58086f91615034607285190d6a034404140e580a60094025882b0f9210c401c80090896005c5858025009620ac07280ef12ea092407440ef80a6291a075c00b0105014e029808281d30e1c58340e5804a012c41880030106181455681b305c2020e0418025009620ac00180e5071e2ab2072c083004a012c41591a30aea01f455684c50e52444c5b38c0110a5020e012804b10561fcc00180170aea44dc16480250006012c41587f3226e06a401b80e50866020a072c025009620ac2f78829220a202407282dd04f234ac0b48a9281cb19cc0728009004a012c41585ef0cc63b4454240e5804a000c025882b0fe644dc0d480370bde1ab48d18575029229043c6815881c313d400440b3802e0024025877f0cc624c4072850315dd01160068045016503761978e6481b30abc12940d185c2033e2fe806c8193147403b40bf8d56082205ec15711bd02c625d9066815f06bc0d54005800a0552051c0050995025e00280ae812b00142a8408f800a0c52045c00511d5022600281ce80f300148d44077800a3f72038c0051e2501be002914680db001436a4063800a1982030c1271d7e0b2a02ccaad183e309c5c4906080af003401c80cb00ae005c04d826d001e04ac0308fc500b2387a030c00f002e026c136825d22ea2c1c3f18a8a80bf1464004405d955a09fc54040598256048a02bc00d00b217ec43680570ad2003c09685d50f3d015e00685fb24b21a4c01c861b001e2dac02b80810b0a24540d2814a80af00342fd805900be186c1c0925916d6003c0d48c85019600e44cc8589025a17548e18057028a022c658840d031212a40fd8ab680af001418d831700ae11cc87440598256003202bc00d0072126c02e8058801b00e40318057001a0094514801700ee20ac8d1902513ba0182006c05700c6009401c800d095e023c51b80ed001e3172006c06d004a005c031800d070a28e2006c06d001a015c0318e0d10560efc8d18025002e154c331806f09921d5a037c0050a3617b47ee85e323b101b6012806300ae003400491cd002e01dc41591a306ae005c01286f900e10036012805700c6005c03d91cd00ee20ac8d1800d258628e47618a3718e230d41c681a902cd003602b800d00da015c03d8017004a473403b882b029201ba03bce0d132101be031802500ae01ec8e680172346) (q (ReplayFast.packedGroup 6 0x4400280fd08ea08541634009888a002c03d80150d5a120407680770011006e6d881b901fa01bc362848080230014008800506ea345c08b800b102e007c021804f01ca035422281810fda037472a80390033147c06e804f00f6005406881ed0012005404a8019008e2fc2008c37511a9002601885f3023e0092002d053000a00bc00f844500121b14005851f01561a44037807101ba3ae4071801a800b002428f800b01de46fc00886c50d22111401581a9037a439c002814f2316016c24d80d500160374357851f0a3613fc3ad811b0f82035c00c402b8012002c06e851b088a00ac01cc6c50d2200e402188b701c603cc72c80e700f20ab406385b3012d010e14c8eb9123607d201cc2f505fe03ca015c0090a3e002c056800b00370454004851f001603bc00180dd0d5e13fc00d80350136049c08780ed0071006e001801b23d6022402e8fd500560abc06a402b81e204a48c0911e803703bc09f8fc70dbe01aa008c0090a3e0374369800b012600ac00d80911e82070482980630096030c07488a6801301640048b4d0566072a007c25301150026008807b001e01640e5816f002201a4004804f01ee01ec0058003088a010c4028e670fd2035c553404380f603b401a805701fe3d2a007c009009e03dc00180590016111406f8e2f108e03ec1578523066a003c733806301b2022a007c04f237e02cc022800f02210046004804f01ee000c02c8f93039609dc08b85630692002c42280ef00f60202004c00300b2002c22280110ac201ec021816f0692072c71780090d5e10cc07780808087002c03d91bf00060164076804f009221147c98349039609dc71781170a4601fc057806701360414021407f801601ec01a804503e60052024c6b7237e111404f809d01662a9c04580d5009201fa04fc04f001601ec35b91bf013e018c039806701161aac06a8049008217b403b409f809e01ec00184450bee06bc85780a080b3002c2228e6d21be444405a8481000646fc06a8ad50692013c08485f700f60164008856100fe06bc2c187fb0f421e1c88f8f7b024901fe03d804f154e011405f85230a4a027c070405980f6000c2fb804f237e03dc095807f008a201405f87e91cf2148c07083c700b101fe02780f700fd04ae0018aa715a206bc13888010029042686f844509020d24005804f00ce1aac03d8e6d00e6000c3328109222202d456a80ff042d042602780670d5600d4001851f01de04140844039869224ac01c4111813a00d4372863302220052029c66900a62b3a01bc039006d04a64de805d02c50286072874080bb015c050805c81d70e14075808d099e200a075c385209e03aa04ac0f1012904960788044823701ec000812700d504468df8f170079042603d86650ea6043c3d18095021200d2087c6650665043600a85650bde013c03e86ab00f620fa085c0370062224401240118d220042081c4d30a8903e626983e281e7134c8e840e389a6054a004c52f0011037628b8008818b113400440b18d6a0022054c3ef0065029e79c85448133143c04c40a381ae46744cf409d802a17cc01980348117028c6064017802e034203fce67000501ee03f810b00f6141c004407f81e610cc085406d87764004042403986a200e2027c8e102be0c44470815f10ee0314470806d0012013c03f813f0235020608a883e80db14ec4708f3102bd014e138826f00a5013e21982e50162032c001804f012a043404d81af0162038c0538095002a17bc14d8008809f02c40718009002a0f2c05880150196000c21a9173055600e402781170c0e172c48c404f802a00e42ba80e3055645cc17280090c0e045c2e58033086603e43d88095035e026a023c3e7078e0f2c00485bf01b900ce2ff82e100663f8c135929f086648ac21682510fc900ce04e846f0bfe0b8404e804704d6004c019822902fe1c2c94f401388520b842ff83f707fe022c03686b52566004c004836d0fdd011e0408196806700a404e80390256000c17085ff01aa13444d280850de601b40758101004a00740818353035240b43d7840106ed00a604e803305c200a42e4809d03d209ac9018047009d00a6135809d05c217fc11b80a90052043c60091c2821f0024480836d086e0fac959920323c6011c3f740a982220b8415b8125026602a41f586570b4502a6237809d88624a7c08782e104d617fc215922b015207bc04e816a821f17fc94f86191fc610ac135843105c202a408784df0ca60b52001c003164d01660018058800f000c0034123800647ea035c00300d50236001808c823f000c21140cd8006033208ec0030ee9046e00182408233000c1e0411780062cb208ac0032119042e001852a820f000c27e4105800634c207fc003177103e600189c881ef000c11c40f380063572077c0031a8103ae001821a81d3000c4ed40e58006368a068c0031809030e00189868167000c48440a78006347204dc003171502560018bf48113000c5ea408380062f3203ec003166901d60018b9880e7000c5d5406780062ef2031c00311b901760018ca480af000c5b44053800630ea025c003129901160018c2a807b000c56c403780062bea01ac003168d00c60018a96804b000c557402380062b1200ec0031611005e001812b122d00560018b3080231adc13c8062801f0b8c3ed400d805e007401885bc8007) (ReplayFast.packedGroup 5 0x143c1f380211006126c008401b8006003c287800b001a0ad406a80f500420ac4401849b158606b4592400f800a006c007826c8037000c002804f1616003c5808021160617d435588030016126c02040098012003200cc003000a003401682b11006002c24d8abd0406017c004401780061aec31c8637001640e440140158006002c401849b0076035a008ce5d0315003e82780028017000c0028aa3100612ec55380db0776126c010800a801b0b9c001400b955200fc05140098006001c19190d8800f000c1dd80030c9a1a8c15a8085000a040400280bd0bb9000e002803300060094004803d0016001c0468f4a801700cc004803d004a000c08a80870066000c075807b004a013c03e86ab022a049a001c0170016000c2f78014801700cc04e80cb0d7e10c4004800d0016017c00a85f300ea015c08e85cd031a21340078c23022d003e3048593018a00244888f010a46046430580e080170024007800b00ad003e0068431013a032c005807500e61734032400d809e002c0334009801200342fe80c880130024006c017000a009402780b90046007407289828013009400280b90046002416e86b7019e017c046807b1dcd002601280050012002c0834009800a002403a800b8be60052004c6b705ba033c02f80250172008c7b780050f0a1edc81d843102450016002905300490016002804f0a3e414c0048003088a01ec00580f71cce00cc018400b980200168298005001200a40058003022a0432005c037000500262fd8009000a414c92c800b1caa298c68b88b90c9e2dac05b8576801700140048e631cda002c25b87c48017002472790531cc6037435783490066042a004d05300160024019858c8013013c005800901be161c1a4872320a600cc03b80f70215002e00288d508ee091a004c475000a1a1c23c86cf0b1100168298005088a211402884b3009e002c2ca83691072412c06082150bf64a341ef80ed0da6009c2b0856b035201541c0811701a2039408986d100a60022005d053009e0014422805101de000c08a807b004a01f435584b3021e28c40304009802a020c01a8045011203340f14005800a00840048e2f108e108415784b7030a029400580df0da6037413081028017002425b80a5000a0614717884708420a6427782af0e460da41ba8363026e3c6423c800f0176029a004c00500160044004836906de0d8c9308019123e422400680b101f2176a006c0050bf60d8c3488445009a20bc6e7802f001a0484239835d011e0ab200cc15b001300142fd844500161a440028011003605bc00a86ad01aa163c2b68569022e002406e80430072007c00c8e54803f))) (q (ReplayFast.packedGroup 3 0x4003800f15e617f400c40118006003415a80d51006126c0058005017a005c0c581830281001e001800504da0084027800b161645441e886ab024d0006001800f001a013c40180070562126c002929f0152181c0008ab916162bbc580867b038e017a000c003001a0014136800f056a0354000801515e50006001800d04d601b400380a903fa0ad400280bd0202003c218801307f600fc00090171ea2135406982650e3d003e1f3800f00360044170929f0bfe09ac915860703c200743f88098803b000c00d85f1001e002c00682b501aa03d400b850f00420ac475f8abe8023000c007800b001a0ad406a80f5002e) (q (ReplayFast.packedGroup 1 0x354158800b000a00045818b19157e002457a400180060014136800d056a02f400080070022004a004ceed0bfa017c00440138006003415a8005017a) (ReplayFast.packedGroup 0 0x1904f0006003c0068021056a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37869 : (runProg 6 (evenMask 217) (s37869,get4 s37869 0) p37869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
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
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h75 h78 h80 h84 h90 h96 h104 h107 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have good : Claims4 f s37869 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3791,(R Z7050 u75 75),(R u1 Z4 1)⟩,⟨Z1079,(R (R Z4761 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1968,(R (R Z5378 u90 90) u117 117),Z1968,Z1968⟩,⟨(R u126 Z2815 126),Z6058,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4046,(R Z7358 u28 28),(R (R Z190 u72 72) u84 84)⟩,⟨(R u121 Z1280 121),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,Z5498,Z2187,Z2187⟩,⟨(R u121 Z3046 121),Z6352,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4294 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u96 Z1586 96),(R (R Z5150 u20 20) u84 84),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u62 Z2351 62),(R Z5694 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,(R Z6568 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z791 80),(R Z4540 u117 117),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1764,Z5260,Z1764,Z1764⟩,⟨Z2584,Z5831,Z2584,Z2584⟩,⟨Z3566,(R Z6840 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3835,(R (R Z7135 u28 28) u116 116),(R u65 Z23 65)⟩,⟨Z1121,(R Z4789 u90 90),Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R Z5407 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6126,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4150 u20 20) u84 84),Z7582,(R u14 Z267 14)⟩,⟨Z1376,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1376,Z1376⟩,⟨Z2255,Z5536,Z2255,Z2255⟩,⟨(R (R Z3118 u116 116) u128 128),Z6406,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4339,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u96 Z1643 96),(R (R Z5177 u20 20) u84 84),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2396 u78 78),Z5725,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3382,(R Z6624 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z853 65),Z4583,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,Z5287,Z1822,Z1822⟩,⟨Z2626,(R Z5865 u117 117),Z2626,Z2626⟩,⟨Z3611,Z6878,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R (R Z7178 u28 28) u75 75),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),Z4838,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),Z5444,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2948 57),(R Z6172 u75 75),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4184 u20 20) u84 84),Z7654,(R u71 Z327 71)⟩,⟨(R Z1469 u30 30),(R (R Z5097 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2277 107),Z5576,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6460,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z615,Z4399,Z615,Z615⟩,⟨(R u65 Z1701 65),(R Z5202 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2444 107),Z5746,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3446,(R Z6704 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z915 u90 90),(R Z4659 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1859,(R Z5315 u90 90),Z1859,Z1859⟩,⟨(R Z2662 u116 116),Z5974,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3675,Z6900,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3988 u90 90),(R (R Z7276 u75 75) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z4864 u117 117),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2154,Z5467,Z2154,Z2154⟩,⟨(R u121 Z2964 121),(R (R Z6228 u75 75) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4254 u90 90),(R (R Z7746 u28 28) u116 116),(R u65 Z418 65)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5130 u20 20) u84 84),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2318,Z5667,Z2318,Z2318⟩,⟨(R Z3232 u64 64),Z6508,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4488,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1744,Z5224,Z1744,Z1744⟩,⟨Z2507,(R Z5775 u117 117),Z2507,Z2507⟩,⟨Z3519,(R Z6757 u75 75),Z3519,Z3519⟩⟩,⟨⟨Z1023,Z4702,Z1023,Z1023⟩,⟨(R Z1921 u117 117),(R Z5358 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2738,Z6008,Z2738,Z2738⟩,⟨Z3754,(R Z6972 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3803,Z7091,(R u1 Z10 1)⟩,⟨Z1086,(R (R Z4766 u20 20) u84 84),Z1086,Z1086⟩,⟨(R u7 Z1992 7),(R Z5391 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2836,Z6068,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7502 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1312 u28 28),(R (R Z5062 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2221 107),(R Z5505 u117 117),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6360,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z496,(R Z4308 u90 90),Z496,Z496⟩,⟨Z1592,(R (R Z5155 u20 20) u84 84),Z1592,Z1592⟩,⟨(R u62 Z2360 62),Z5700,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3339,Z6580,Z3339,Z3339⟩⟩,⟨⟨Z811,Z4552,Z811,Z811⟩,⟨Z1788,(R Z5264 u117 117),Z1788,Z1788⟩,⟨(R Z2607 u116 116),(R Z5839 u117 117),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3572,(R Z6845 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3858,Z7145,(R u65 Z28 65)⟩,⟨Z1126,(R Z4794 u90 90),Z1126,Z1126⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R Z5414 u90 90) u117 117),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z2935 57),Z6134,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4163 u20 20) u84 84),Z7608,(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1391 u75 75),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2259,Z5543,Z2259,Z2259⟩,⟨Z3124,Z6416,Z3124,Z3124⟩⟩,⟨⟨Z586,Z4347,Z586,Z586⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5182 u20 20) u84 84),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2417,Z5731,Z2417,Z2417⟩,⟨Z3388,Z6644,Z3388,Z3388⟩⟩,⟨⟨Z864,Z4624,Z864,Z864⟩,⟨Z1832,(R Z5294 u117 117),Z1832,Z1832⟩,⟨Z2633,Z5910,Z2633,Z2633⟩,⟨Z3642,Z6887,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R Z7221 u75 75),(R u65 Z63 65)⟩,⟨(R u71 Z1163 71),Z4844,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z5449,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2952 121),(R Z6190 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4197,Z7675,(R u71 Z331 71)⟩,⟨Z1479,(R (R Z5103 u20 20) u84 84),Z1479,Z1479⟩,⟨Z2282,Z5586,Z2282,Z2282⟩,⟨(R u126 Z3204 126),Z6478,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z641,Z4414,Z641,Z641⟩,⟨Z1712,(R Z5207 u90 90),Z1712,Z1712⟩,⟨(R (R Z2475 u40 40) u64 64),Z5761,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3454,Z6724,Z3454,Z3454⟩⟩,⟨⟨Z935,Z4670,Z935,Z935⟩,⟨Z1876,(R Z5321 u90 90),Z1876,Z1876⟩,⟨Z2668,Z5982,Z2668,Z2668⟩,⟨Z3708,Z6920,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,Z7314,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z4882,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2161,Z5482,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6245,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4267 u90 90),(R (R Z7764 u28 28) u116 116),(R u65 Z431 65)⟩,⟨Z1566,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1566,Z1566⟩,⟨Z2325,Z5680,Z2325,Z2325⟩,⟨(R Z3258 u128 128),Z6524,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4499 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,Z5233,Z1752,Z1752⟩,⟨(R u121 Z2535 121),Z5782,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3525,Z6772,Z3525,Z3525⟩⟩,⟨⟨Z1046,(R Z4719 u117 117),Z1046,Z1046⟩,⟨Z1931,(R Z5363 u90 90),Z1931,Z1931⟩,⟨Z2744,(R Z6022 u116 116),Z2744,Z2744⟩,⟨Z3759,(R Z6980 u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3809,Z7109,(R u1 Z15 1)⟩,⟨(R Z1100 u30 30),Z4774,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1997 7),(R Z5397 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2849 u56 56),Z6086,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4132 u20 20) u84 84),(R Z7510 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1353,(R (R Z5067 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u107 (R Z2237 u75 75) 107),Z5525,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6368,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4316,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1598,(R (R Z5167 u20 20) u84 84),Z1598,Z1598⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5707,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3353,(R Z6596 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z828 1),Z4564,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1793 107),Z5270,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2612 u116 116),Z5846,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3591,Z6852,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,Z7152,(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),Z4801,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5423,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z2940 57),Z6148,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4168 u20 20) u84 84),Z7620,(R u7 Z306 7)⟩,⟨(R u96 Z1427 96),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u107 Z2269 107),Z5559,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6428,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 Z590 80),(R Z4356 u117 117),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u1 Z1677 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2430,Z5736,Z2430,Z2430⟩,⟨Z3425,Z6660,Z3425,Z3425⟩⟩,⟨⟨(R Z885 u20 20),(R Z4635 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1845 104),(R Z5299 u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2652,Z5950,Z2652,Z2652⟩,⟨Z3649,(R Z6891 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R Z7242 u75 75),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),Z4852,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5454,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2956 121),(R Z6200 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4228,(R (R Z7695 u28 28) u116 116),(R u7 Z337 7)⟩,⟨Z1490,(R (R Z5108 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2294,Z5657,Z2294,Z2294⟩,⟨(R u126 Z3208 126),Z6492,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z649 u78 78),Z4420,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1724,Z5214,Z1724,Z1724⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),Z5766,(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,⟨Z3491,Z6740,Z3491,Z3491⟩⟩,⟨⟨Z943,(R Z4678 u117 117),Z943,Z943⟩,⟨Z1893,(R Z5328 u90 90),Z1893,Z1893⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z5990 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3715,(R Z6930 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z159,Z4020,(R Z7333 u28 28),Z159⟩,⟨(R u57 Z1242 57),Z4887,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z5488,Z2171,Z2171⟩,⟨Z3018,Z6260,Z3018,Z3018⟩⟩,⟨⟨(R u14 Z452 14),(R Z4275 u90 90),(R Z7780 u116 116),(R u14 Z452 14)⟩,⟨(R Z1578 u32 32),(R (R Z5140 u20 20) u84 84),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2336,Z5685,Z2336,Z2336⟩,⟨Z3317,(R Z6536 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),Z4512,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,Z5250,Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z5817,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3533,(R Z6808 u28 28),Z3533,Z3533⟩⟩,⟨⟨Z1054,(R (R Z4751 u20 20) u84 84),Z1054,Z1054⟩,⟨(R Z1950 u40 40),(R Z5368 u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 Z2780 62),Z6032,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3775,(R Z6995 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,Z7124,(R u65 Z19 65)⟩,⟨Z1105,Z4783,Z1105,Z1105⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5402 u90 90),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u120 Z2858 120),Z6114,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z247,(R (R Z4142 u20 20) u84 84),(R (R Z7529 u28 28) u116 116),Z247⟩,⟨(R Z1363 u28 28),(R (R Z5072 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5530,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6392,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z550,Z4328,Z550,Z550⟩,⟨(R u96 (R u80 Z1635 80) 96),(R (R Z5172 u20 20) u84 84),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u126 Z2382 126),Z5712,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z6608,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R Z4574 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z5275,Z1814,Z1814⟩,⟨Z2619,Z5856,Z2619,Z2619⟩,⟨Z3596,Z6865,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,Z7159,(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),Z4814,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5427 u117 117),Z2083,Z2083⟩,⟨(R u57 Z2944 57),(R Z6162 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7641 u116 116),(R u7 Z317 7)⟩,⟨Z1447,(R (R Z5092 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u107 Z2273 107),Z5565,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u62 Z3181 62),Z6448,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z599,Z4382,Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5197 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2438 107),Z5741,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3433,Z6672,Z3433,Z3433⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4648,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1851 104),(R Z5308 u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2658,Z5960,Z2658,Z2658⟩,⟨Z3670,Z6895,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3979 u20 20) u84 84),(R (R (R Z7255 u28 28) u75 75) u116 116),(R u65 Z71 65)⟩,⟨Z1177,Z4860,Z1177,Z1177⟩,⟨Z2140,(R Z5460 u117 117),Z2140,Z2140⟩,⟨(R u121 Z2960 121),(R Z6212 u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4240 u117 117),(R Z7716 u116 116),(R u1 Z392 1)⟩,⟨Z1498,(R (R Z5113 u20 20) u84 84),Z1498,Z1498⟩,⟨Z2308,Z5662,Z2308,Z2308⟩,⟨Z3228,Z6500,Z3228,Z3228⟩⟩,⟨⟨(R u14 Z661 14),Z4474,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1734,(R Z5218 u117 117),Z1734,Z1734⟩,⟨(R u80 Z2487 80),(R Z5770 u117 117),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3503,Z6745,Z3503,Z3503⟩⟩,⟨⟨(R Z966 u84 84),Z4687,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,(R Z5353 u90 90),Z1899,Z1899⟩,⟨Z2729,Z5998,Z2729,Z2729⟩,⟨Z3738,Z6955,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4034 u117 117),Z7347,(R Z165 u20 20)⟩,⟨(R u121 Z1274 121),(R Z4894 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,Z5493,Z2180,Z2180⟩,⟨(R u57 Z3029 57),Z6280,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z470,(R Z4288 u90 90),(R Z7828 u116 116),Z470⟩,⟨(R u96 Z1582 96),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2345,(R Z5689 u117 117),Z2345,Z2345⟩,⟨Z3321,(R Z6548 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z745 71),Z4530,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,(R Z5254 u117 117),Z1760,Z1760⟩,⟨Z2576,(R Z5824 u117 117),Z2576,Z2576⟩,⟨Z3547,(R Z6819 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z1074 u117 117),(R (R Z4756 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1959,(R Z5374 u90 90),Z1959,Z1959⟩,⟨(R u62 Z2792 62),Z6048,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3782,(R Z7025 u116 116),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R (R Z7051 u75 75) u116 116),(R u1 Z5 1)⟩,⟨Z1080,(R (R Z4762 u20 20) u84 84),Z1080,Z1080⟩,⟨Z1975,(R Z5380 u90 90),Z1975,Z1975⟩,⟨(R u126 Z2816 126),Z6060,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z191 u84 84),Z4047,Z7364,(R Z191 u84 84)⟩,⟨(R Z1282 u90 90),(R (R Z5058 u20 20) u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2188,(R Z5499 u117 117),Z2188,Z2188⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6354,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4299 u90 90) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u96 Z1588 96),(R (R Z5151 u20 20) u84 84),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u62 Z2354 62),Z5696,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3327,Z6570,Z3327,Z3327⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4546,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1765,Z5261,Z1765,Z1765⟩,⟨Z2585,(R Z5833 u117 117),Z2585,Z2585⟩,⟨Z3568,(R Z6841 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3837,Z7138,(R u65 Z25 65)⟩,⟨Z1123,(R Z4791 u90 90),Z1123,Z1123⟩,⟨(R u71 Z2022 71),(R (R Z5408 u90 90) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6128,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨Z270,(R (R Z4152 u20 20) u84 84),(R Z7591 u28 28),Z270⟩,⟨(R Z1388 u75 75),(R (R (R Z5078 u20 20) u84 84) u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2256,(R Z5538 u117 117),Z2256,Z2256⟩,⟨(R (R Z3119 u116 116) u128 128),Z6408,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z583 80),Z4340,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z5178 u20 20) u84 84),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2401,Z5726,Z2401,Z2401⟩,⟨Z3384,Z6628,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z854 65),Z4587,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,(R Z5288 u117 117),Z1826,Z1826⟩,⟨Z2629,(R Z5871 u117 117),Z2629,Z2629⟩,⟨Z3613,(R Z6879 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R Z7182 u75 75),(R u1 Z41 1)⟩,⟨(R u7 Z1149 7),Z4839,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2102 57),Z5446,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2949 121),(R Z6182 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4187 u20 20) u84 84),Z7661,(R u71 Z328 71)⟩,⟨(R Z1470 u30 30),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2278 107),(R Z5577 u117 117),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3197 126),Z6468,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z625,(R Z4406 u117 117),Z625,Z625⟩,⟨(R u65 Z1703 65),(R Z5203 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2446 107),(R Z5748 u117 117),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3447,Z6708,Z3447,Z3447⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4660 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1862 104),(R Z5316 u90 90),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2663 u116 116),Z5976,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3677,(R Z6905 u75 75),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3990,(R (R Z7288 u75 75) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z4866,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2157,Z5468,Z2157,Z2157⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6232 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4255 u90 90),(R Z7750 u28 28),(R u65 Z421 65)⟩,⟨Z1553,(R (R Z5131 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2319,(R Z5668 u117 117),Z2319,Z2319⟩,⟨(R Z3233 u64 64),Z6512,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4490,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1746,Z5227,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z5777,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R Z6758 u75 75),Z3521,Z3521⟩⟩,⟨⟨Z1032,Z4706,Z1032,Z1032⟩,⟨(R Z1922 u117 117),(R (R Z5359 u90 90) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2740,Z6014,Z2740,Z2740⟩,⟨Z3756,Z6973,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,Z7098,(R u1 Z12 1)⟩,⟨Z1088,(R (R Z4767 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2839,Z6074,Z2839,Z2839⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7503,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5063 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2223 107),Z5521,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3057 121),(R Z6362 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z514,(R Z4311 u90 90),Z514,Z514⟩,⟨Z1594,(R (R Z5156 u20 20) u84 84),Z1594,Z1594⟩,⟨(R u62 Z2362 62),Z5701,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3341,Z6586,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),Z4558,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1789 u43 43),Z5266,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2608 u116 116),Z5841,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3574,(R (R Z6846 u28 28) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,Z7146,(R u65 Z29 65)⟩,⟨Z1127,(R Z4797 u90 90),Z1127,Z1127⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5417 u90 90),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z2936 57),Z6136,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4164 u20 20) u84 84),Z7614,(R Z296 u72 72)⟩,⟨(R Z1392 u75 75),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2260,Z5544,Z2260,Z2260⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6418,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z587,Z4350,Z587,Z587⟩,⟨Z1659,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1659,Z1659⟩,⟨(R Z2423 u43 43),Z5732,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3390,(R Z6646 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z869,Z4627,Z869,Z869⟩,⟨Z1833,Z5296,Z1833,Z1833⟩,⟨Z2634,Z5918,Z2634,Z2634⟩,⟨Z3644,Z6888,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R (R Z7228 u28 28) u75 75),(R u65 Z64 65)⟩,⟨(R u71 Z1165 71),Z4847,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),(R Z5450 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2953 121),(R Z6192 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4205,(R Z7676 u116 116),(R u71 Z332 71)⟩,⟨Z1481,(R (R Z5104 u20 20) u84 84),Z1481,Z1481⟩,⟨Z2283,Z5653,Z2283,Z2283⟩,⟨(R u126 Z3205 126),Z6480,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z644,Z4415,Z644,Z644⟩,⟨Z1718,Z5210,Z1718,Z1718⟩,⟨(R (R Z2477 u16 16) u64 64),Z5762,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3456,Z6725,Z3456,Z3456⟩⟩,⟨⟨(R Z938 u20 20),Z4671,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1879,(R Z5322 u90 90),Z1879,Z1879⟩,⟨Z2669,Z5984,Z2669,Z2669⟩,⟨Z3710,Z6921,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4011,Z7320,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z4883,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2162,Z5483,Z2162,Z2162⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6248,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4270 u90 90),(R (R Z7768 u28 28) u116 116),(R Z436 u75 75)⟩,⟨Z1569,(R (R Z5136 u20 20) u84 84),Z1569,Z1569⟩,⟨Z2326,Z5681,Z2326,Z2326⟩,⟨(R Z3259 u128 128),(R Z6526 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4500 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,Z5234,Z1753,Z1753⟩,⟨(R u121 Z2541 121),(R Z5784 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,Z6773,Z3527,Z3527⟩⟩,⟨⟨Z1047,(R Z4720 u117 117),Z1047,Z1047⟩,⟨(R Z1945 u40 40),(R Z5365 u90 90),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2745,(R Z6024 u116 116),Z2745,Z2745⟩,⟨Z3760,Z6988,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,Z7112,(R u1 Z16 1)⟩,⟨(R Z1101 u30 30),Z4777,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5398 u90 90),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z2850 u56 56),Z6092,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4133 u20 20) u84 84),Z7518,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1358,(R (R Z5068 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u107 (R Z2238 u75 75) 107),Z5526,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨Z3071,Z6374,Z3071,Z3071⟩⟩,⟨⟨(R Z519 u43 43),Z4322,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1605,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1605,Z1605⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5709,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3355,Z6600,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z830 1),Z4566,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 Z1799 107),Z5271,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2613,(R Z5848 u117 117),Z2613,Z2613⟩,⟨Z3593,Z6856,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,Z7154,(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z4803,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5424,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z2941 57),Z6154,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4170 u20 20) u84 84),(R Z7628 u116 116),(R u7 Z314 7)⟩,⟨Z1430,(R (R Z5088 u20 20) u84 84),Z1430,Z1430⟩,⟨(R u107 Z2270 107),Z5560,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6434,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u80 Z591 80),Z4362,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u1 Z1678 1),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2433 107),Z5737,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3427,Z6664,Z3427,Z3427⟩⟩,⟨⟨Z889,(R Z4636 u117 117),Z889,Z889⟩,⟨Z1846,Z5301,Z1846,Z1846⟩,⟨Z2655,Z5954,Z2655,Z2655⟩,⟨Z3651,Z6892,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R (R Z7246 u75 75) u116 116),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),Z4853,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5457,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),(R Z6202 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4230,(R Z7696 u28 28),(R u7 Z340 7)⟩,⟨Z1495,(R (R Z5109 u20 20) u84 84),Z1495,Z1495⟩,⟨Z2295,Z5658,Z2295,Z2295⟩,⟨(R u126 Z3209 126),(R Z6494 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z650 u78 78),Z4469,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1726,Z5215,Z1726,Z1726⟩,⟨(R u104 Z2482 104),Z5767,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3498,Z6741,Z3498,Z3498⟩⟩,⟨⟨Z958,(R Z4679 u117 117),Z958,Z958⟩,⟨Z1894,(R Z5333 u90 90),Z1894,Z1894⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z5992 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3733,Z6947,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4022,Z7334,(R Z162 u20 20)⟩,⟨(R u57 Z1248 57),Z4888,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2173,Z5489,Z2173,Z2173⟩,⟨(R u57 Z3019 57),Z6264,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4276 u90 90),Z7799,(R u14 Z453 14)⟩,⟨Z1579,(R (R Z5141 u20 20) u84 84),Z1579,Z1579⟩,⟨Z2339,Z5686,Z2339,Z2339⟩,⟨Z3318,(R Z6538 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4516,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1757,Z5251,Z1757,Z1757⟩,⟨(R Z2556 u117 117),Z5818,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3534,Z6811,Z3534,Z3534⟩⟩,⟨⟨Z1060,(R (R (R Z4752 u20 20) u84 84) u90 90),Z1060,Z1060⟩,⟨(R u104 Z1951 104),(R (R Z5369 u90 90) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u62 Z2781 62),(R Z6036 u75 75),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3776,(R (R Z6999 u28 28) u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R Z7130 u28 28),(R u65 Z20 65)⟩,⟨Z1107,(R Z4784 u90 90),Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R Z5403 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2859 120),Z6115,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z259,(R (R Z4143 u20 20) u84 84),(R Z7530 u28 28),Z259⟩,⟨(R Z1364 u28 28),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z5531,Z2242,Z2242⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6394 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z555,Z4330,Z555,Z555⟩,⟨(R u96 Z1637 96),(R (R Z5173 u20 20) u84 84),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 Z2386 126),(R Z5713 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,Z6614,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z847 65),(R Z4575 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z5276,Z1818,Z1818⟩,⟨Z2620,(R Z5858 u117 117),Z2620,Z2620⟩,⟨Z3608,(R Z6867 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R Z7168 u116 116),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),Z4815,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5429,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),(R Z6164 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7646 u28 28),(R u71 Z324 71)⟩,⟨Z1459,(R (R Z5094 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u107 Z2274 107),Z5566,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u62 Z3182 62),Z6450,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u14 Z605 14),Z4383,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1695 65),(R Z5198 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2439 107),Z5742,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3437,(R Z6694 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4650,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1853,(R Z5309 u117 117),Z1853,Z1853⟩,⟨Z2659,(R Z5962 u75 75),Z2659,Z2659⟩,⟨Z3671,Z6897,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3980 u20 20) u84 84),(R Z7259 u75 75),Z87⟩,⟨Z1182,Z4861,Z1182,Z1182⟩,⟨Z2147,Z5462,Z2147,Z2147⟩,⟨(R u121 Z2961 121),(R Z6218 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4247,(R Z7735 u28 28),(R u1 Z398 1)⟩,⟨Z1499,(R (R Z5114 u20 20) u84 84),Z1499,Z1499⟩,⟨Z2310,Z5664,Z2310,Z2310⟩,⟨Z3229,Z6502,Z3229,Z3229⟩⟩,⟨⟨(R (R u14 Z674 14) u16 16),Z4475,(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,⟨Z1740,Z5220,Z1740,Z1740⟩,⟨(R u104 (R u80 Z2489 80) 104),Z5772,(R u104 (R u80 Z2489 80) 104),(R u104 (R u80 Z2489 80) 104)⟩,⟨Z3505,(R Z6746 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z967 u84 84),Z4688,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,(R Z5355 u90 90),Z1902,Z1902⟩,⟨Z2731,Z6000,Z2731,Z2731⟩,⟨Z3739,(R Z6957 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4035 u117 117),(R Z7354 u28 28),(R Z166 u20 20)⟩,⟨(R u121 Z1276 121),Z4896,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2183,Z5494,Z2183,Z2183⟩,⟨(R u57 Z3031 57),Z6284,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z481,(R Z4290 u90 90),(R Z7838 u116 116),Z481⟩,⟨(R u96 Z1583 96),(R (R Z5146 u20 20) u84 84),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2346,Z5691,Z2346,Z2346⟩,⟨Z3322,(R Z6554 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z746 71),Z4531,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,Z5256,Z1761,Z1761⟩,⟨Z2579,Z5826,Z2579,Z2579⟩,⟨Z3550,Z6822,Z3550,Z3550⟩⟩,⟨⟨(R Z1075 u117 117),(R (R Z4757 u20 20) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z1961 104),(R Z5375 u90 90),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6052,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3783,(R (R Z7043 u28 28) u75 75),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,Z7062,(R u1 Z6 1)⟩,⟨Z1082,(R (R Z4763 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1977,(R Z5381 u90 90),Z1977,Z1977⟩,⟨(R u126 Z2818 126),(R Z6062 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4123 u20 20) u84 84),Z7489,(R (R Z192 u72 72) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5059 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2217 107),Z5502,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3048 121),Z6356,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4306 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 Z1589 96),(R (R Z5152 u20 20) u84 84),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u62 Z2356 62),Z5697,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3328,Z6572,Z3328,Z3328⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4547,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1768,Z5262,Z1768,Z1768⟩,⟨Z2596,(R Z5834 u117 117),Z2596,Z2596⟩,⟨Z3569,(R Z6842 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3839,Z7139,(R u65 Z26 65)⟩,⟨Z1124,(R Z4792 u90 90),Z1124,Z1124⟩,⟨(R u71 Z2023 71),(R Z5410 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6130 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z292,(R (R Z4160 u20 20) u84 84),(R (R Z7595 u28 28) u116 116),Z292⟩,⟨Z1389,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1389,Z1389⟩,⟨Z2257,Z5540,Z2257,Z2257⟩,⟨(R Z3120 u128 128),(R Z6412 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 Z584 80),Z4344,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2404,Z5727,Z2404,Z2404⟩,⟨Z3385,Z6632,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z856 65),Z4588,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,Z5291,Z1827,Z1827⟩,⟨Z2631,Z5883,Z2631,Z2631⟩,⟨Z3620,(R Z6884 u75 75),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R Z7203 u75 75),(R u1 Z45 1)⟩,⟨(R u71 Z1158 71),Z4842,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5447,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2950 121),(R Z6184 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4191 u90 90),Z7667,(R u71 Z329 71)⟩,⟨(R Z1472 u30 30),(R (R Z5100 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2279,Z5580,Z2279,Z2279⟩,⟨(R u126 Z3198 126),Z6470,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z637,(R Z4407 u117 117),Z637,Z637⟩,⟨(R u65 Z1704 65),(R (R Z5204 u90 90) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2451,(R Z5749 u117 117),Z2451,Z2451⟩,⟨Z3451,Z6713,Z3451,Z3451⟩⟩,⟨⟨Z917,Z4666,Z917,Z917⟩,⟨(R Z1868 u116 116),(R Z5317 u90 90),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2664 u116 116),Z5978,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3679,(R Z6911 u75 75),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3991,Z7308,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z4867,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨Z2159,(R Z5469 u117 117),Z2159,Z2159⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6240,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4259 u90 90),(R (R Z7752 u28 28) u116 116),(R u65 Z422 65)⟩,⟨Z1564,(R (R Z5132 u20 20) u84 84),Z1564,Z1564⟩,⟨Z2320,Z5670,Z2320,Z2320⟩,⟨(R Z3234 u64 64),Z6518,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z705,Z4492,Z705,Z705⟩,⟨Z1749,Z5228,Z1749,Z1749⟩,⟨(R u57 Z2512 57),Z5778,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,(R Z6760 u75 75),Z3522,Z3522⟩⟩,⟨⟨Z1041,Z4708,Z1041,Z1041⟩,⟨(R Z1923 u117 117),(R Z5361 u90 90),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2741,Z6016,Z2741,Z2741⟩,⟨Z3757,Z6976,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,Z7101,(R u1 Z13 1)⟩,⟨Z1089,(R Z4768 u90 90),Z1089,Z1089⟩,⟨(R u7 Z1995 7),(R Z5395 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2840,Z6076,Z2840,Z2840⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7506,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,(R (R Z5065 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u107 Z2226 107),Z5522,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6363 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4313,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1595,(R (R Z5165 u20 20) u84 84),Z1595,Z1595⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5703 u117 117),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3351,Z6592,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z817 1),Z4560,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u43 43),Z5267,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2610 u116 116),Z5842,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3579,Z6849,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,Z7148,(R u65 Z30 65)⟩,⟨Z1128,(R Z4798 u90 90),Z1128,Z1128⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5419,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z2938 57),Z6138,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4166 u20 20) u84 84),(R Z7616 u116 116),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1393 u75 75),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2261,Z5545,Z2261,Z2261⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6420,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z588,(R Z4354 u117 117),Z588,Z588⟩,⟨(R u1 Z1663 1),(R (R Z5185 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2427 u43 43),Z5733,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3422,(R Z6648 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z873,Z4630,Z873,Z873⟩,⟨Z1834,Z5297,Z1834,Z1834⟩,⟨Z2635,Z5930,Z2635,Z2635⟩,⟨Z3645,Z6889,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R Z7232 u75 75),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),Z4848,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5452,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2954 121),(R (R Z6194 u28 28) u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z4206,Z7677,(R (R u71 Z333 71) u72 72)⟩,⟨Z1484,(R (R Z5105 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2284,Z5655,Z2284,Z2284⟩,⟨(R u126 Z3206 126),Z6484,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z646 u78 78),Z4416,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1720,Z5211,Z1720,Z1720⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),Z5763,(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,⟨Z3458,Z6735,Z3458,Z3458⟩⟩,⟨⟨(R Z940 u20 20),Z4672,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R Z5325 u90 90),Z1885,Z1885⟩,⟨Z2674,Z5986,Z2674,Z2674⟩,⟨Z3712,(R Z6922 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z141,Z4012,(R Z7322 u28 28),Z141⟩,⟨Z1235,Z4884,Z1235,Z1235⟩,⟨Z2163,(R Z5484 u117 117),Z2163,Z2163⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6252,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z440,(R Z4271 u90 90),Z7772,Z440⟩,⟨(R Z1574 u32 32),(R (R Z5137 u20 20) u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2330,Z5682,Z2330,Z2330⟩,⟨(R Z3260 u128 128),(R Z6528 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4506,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,Z5247,Z1754,Z1754⟩,⟨(R u121 Z2542 121),(R Z5785 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,(R Z6796 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z1049,Z4730,Z1049,Z1049⟩,⟨(R Z1948 u40 40),(R Z5366 u90 90),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2772,Z6028,Z2772,Z2772⟩,⟨Z3762,(R Z6990 u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,Z7114,(R u1 Z17 1)⟩,⟨(R Z1102 u30 30),Z4779,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5399 u90 90) u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u120 Z2856 120),Z6100,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4135 u20 20) u84 84),(R Z7520 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1359,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1359,Z1359⟩,⟨(R u107 (R Z2239 u75 75) 107),Z5527,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨Z3079,Z6380,Z3079,Z3079⟩⟩,⟨⟨Z546,Z4324,Z546,Z546⟩,⟨(R u96 Z1633 96),(R (R Z5170 u20 20) u84 84),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u126 Z2377 126),Z5710,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,Z6602,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),Z4567,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),Z5272,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2617,(R Z5849 u117 117),Z2617,Z2617⟩,⟨Z3594,Z6859,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,Z7155,(R u65 Z34 65)⟩,⟨(R u7 Z1137 7),Z4805,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5425,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u57 Z2942 57),Z6158,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4171 u20 20) u84 84),Z7637,(R u7 Z315 7)⟩,⟨(R u96 Z1439 96),(R (R Z5090 u20 20) u84 84),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u107 Z2271 107),Z5561,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6436,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z592,Z4367,Z592,Z592⟩,⟨(R u65 Z1689 65),(R (R Z5192 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2434 107),Z5738,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3428,(R Z6666 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z897,Z4645,Z897,Z897⟩,⟨Z1848,Z5302,Z1848,Z1848⟩,⟨Z2656,Z5956,Z2656,Z2656⟩,⟨Z3661,Z6893,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3903 u20 20) u84 84),(R (R Z7251 u28 28) u75 75),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),(R Z4855 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5458,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2958 121),(R Z6204 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,Z4233,Z7699,Z387⟩,⟨Z1496,(R (R Z5110 u20 20) u84 84),Z1496,Z1496⟩,⟨Z2299,(R Z5659 u117 117),Z2299,Z2299⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6496 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z651,Z4471,Z651,Z651⟩,⟨Z1729,Z5216,Z1729,Z1729⟩,⟨(R u80 Z2484 80),Z5768,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3500,Z6742,Z3500,Z3500⟩⟩,⟨⟨Z961,(R Z4680 u117 117),Z961,Z961⟩,⟨Z1895,(R Z5338 u90 90),Z1895,Z1895⟩,⟨Z2722,Z5994,Z2722,Z2722⟩,⟨Z3735,(R Z6949 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z163,Z4023,Z7337,Z163⟩,⟨(R u57 Z1253 57),Z4889,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2175,(R Z5490 u117 117),Z2175,Z2175⟩,⟨(R u57 Z3020 57),Z6268,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z456,(R Z4283 u90 90),(R Z7801 u116 116),Z456⟩,⟨(R u96 Z1580 96),(R (R Z5142 u20 20) u84 84),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2342,Z5687,Z2342,Z2342⟩,⟨Z3319,(R Z6542 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4524,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1758,Z5252,Z1758,Z1758⟩,⟨Z2560,(R Z5819 u117 117),Z2560,Z2560⟩,⟨Z3545,Z6812,Z3545,Z3545⟩⟩,⟨⟨(R Z1072 u117 117),(R (R Z4753 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1952 104),(R Z5371 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u62 Z2789 62),Z6040,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3778,(R Z7000 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7131 u28 28),(R u65 Z21 65)⟩,⟨Z1108,(R Z4785 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R (R Z5404 u90 90) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2860 120),Z6120,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4144 u20 20) u84 84),Z7533,(R u14 Z261 14)⟩,⟨Z1369,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1369,Z1369⟩,⟨Z2253,Z5534,Z2253,Z2253⟩,⟨(R (R Z3097 u28 28) u64 64),Z6400,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z561,Z4331,Z561,Z561⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u126 Z2388 126),Z5715,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,Z6620,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z849 65),(R Z4576 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z5285,Z1820,Z1820⟩,⟨Z2622,(R Z5859 u117 117),Z2622,Z2622⟩,⟨Z3609,Z6868,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R Z7170 u116 116),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),Z4820,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),Z5430,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2946 57),Z6166,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4182 u20 20) u84 84),(R Z7648 u28 28),(R u71 Z325 71)⟩,⟨Z1461,(R (R Z5095 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u107 Z2275 107),(R Z5573 u117 117),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u62 Z3189 62),Z6452,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u14 Z606 14),Z4391,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u65 Z1698 65),(R Z5200 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2440 107),(R Z5743 u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3443,(R Z6695 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R Z913 u84 84),Z4654,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1855 104),Z5312,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2660 u116 116),(R Z5964 u75 75),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3672,Z6898,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z3983,(R Z7265 u75 75),Z88⟩,⟨(R (R Z1203 u20 20) u32 32),Z4862,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2149,Z5463,Z2149,Z2149⟩,⟨(R u121 Z2962 121),(R Z6224 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4248,(R Z7737 u28 28),(R u1 Z404 1)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5127 u20 20) u84 84),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2313,Z5665,Z2313,Z2313⟩,⟨Z3230,Z6504,Z3230,Z3230⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4476,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1741,Z5221,Z1741,Z1741⟩,⟨(R u104 (R u80 Z2495 80) 104),Z5773,(R u104 (R u80 Z2495 80) 104),(R u104 (R u80 Z2495 80) 104)⟩,⟨Z3506,(R (R Z6754 u28 28) u75 75),Z3506,Z3506⟩⟩,⟨⟨(R Z968 u84 84),Z4690,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,(R Z5356 u90 90),Z1919,Z1919⟩,⟨Z2732,Z6002,Z2732,Z2732⟩,⟨Z3741,Z6959,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z4036 u117 117),(R Z7355 u28 28),(R (R Z188 u72 72) u84 84)⟩,⟨(R u121 Z1277 121),Z4897,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2185,(R Z5495 u117 117),Z2185,Z2185⟩,⟨(R u57 Z3033 57),(R Z6288 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4291 u90 90),(R Z7849 u116 116),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1584 96),(R (R Z5147 u20 20) u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2347,Z5692,Z2347,Z2347⟩,⟨Z3323,(R Z6560 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z751 71),Z4534,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,Z5257,Z1762,Z1762⟩,⟨Z2581,Z5827,Z2581,Z2581⟩,⟨Z3563,Z6823,Z3563,Z3563⟩⟩,⟨⟨Z1076,(R (R Z4758 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u104 Z1963 104),(R Z5376 u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6054,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3784,(R Z7046 u75 75),Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,Z7089,(R u1 Z7 1)⟩,⟨Z1083,(R (R (R Z4764 u20 20) u84 84) u117 117),Z1083,Z1083⟩,⟨(R u7 Z1990 7),(R Z5390 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,(R Z6064 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z194,(R (R Z4124 u20 20) u84 84),Z7495,Z194⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5061 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2220 107),(R Z5504 u117 117),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3055 121),Z6358,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4307 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1591,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1591,Z1591⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5698 u117 117),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3337,Z6576,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R (R Z806 u72 72) u78 78) 80),Z4548,(R u80 (R (R Z806 u72 72) u78 78) 80),(R u80 (R (R Z806 u72 72) u78 78) 80)⟩,⟨(R Z1787 u43 43),Z5263,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2605,Z5838,Z2605,Z2605⟩,⟨Z3570,(R Z6844 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R Z7143 u116 116),(R u65 Z27 65)⟩,⟨Z1125,(R Z4793 u90 90),Z1125,Z1125⟩,⟨(R u104 Z2058 104),(R (R Z5413 u90 90) u117 117),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z2933 57),(R Z6132 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4162 u20 20) u84 84),Z7599,(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1390 u75 75),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2258,Z5541,Z2258,Z2258⟩,⟨(R (R Z3123 u116 116) u128 128),Z6414,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z585 80),Z4346,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R Z5181 u20 20) u84 84),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2415,Z5730,Z2415,Z2415⟩,⟨Z3386,Z6638,Z3386,Z3386⟩⟩,⟨⟨Z859,Z4623,Z859,Z859⟩,⟨Z1828,Z5292,Z1828,Z1828⟩,⟨Z2632,Z5906,Z2632,Z2632⟩,⟨Z3632,Z6885,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R Z7209 u75 75),(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),Z4843,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5448,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2951 121),(R Z6188 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4195,Z7674,(R u71 Z330 71)⟩,⟨Z1476,(R (R Z5101 u20 20) u84 84),Z1476,Z1476⟩,⟨Z2281,(R Z5583 u117 117),Z2281,Z2281⟩,⟨(R u126 Z3199 126),Z6472,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z638,(R Z4408 u117 117),Z638,Z638⟩,⟨Z1706,(R Z5206 u90 90),Z1706,Z1706⟩,⟨Z2454,Z5752,Z2454,Z2454⟩,⟨Z3452,(R Z6721 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z932,Z4667,Z932,Z932⟩,⟨Z1871,(R Z5320 u90 90),Z1871,Z1871⟩,⟨Z2665,Z5980,Z2665,Z2665⟩,⟨Z3707,Z6918,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3995,Z7309,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1212 120),Z4877,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2160,Z5471,Z2160,Z2160⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6244,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4266 u90 90),(R (R Z7757 u28 28) u116 116),(R u65 Z430 65)⟩,⟨Z1565,(R (R Z5133 u20 20) u84 84),Z1565,Z1565⟩,⟨Z2323,Z5671,Z2323,Z2323⟩,⟨Z3257,Z6520,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z716 7),Z4494,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,(R Z5231 u117 117),Z1750,Z1750⟩,⟨(R u57 Z2518 57),(R Z5779 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,(R Z6769 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z1044,(R Z4715 u117 117),Z1044,Z1044⟩,⟨Z1924,(R Z5362 u90 90),Z1924,Z1924⟩,⟨Z2743,Z6020,Z2743,Z2743⟩,⟨Z3758,Z6978,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,(R Z7108 u28 28),(R u1 Z14 1)⟩,⟨(R Z1098 u30 30),Z4773,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),(R Z5396 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2848 u56 56),Z6080,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4130 u20 20) u84 84),Z7508,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1352,(R (R Z5066 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u107 Z2236 107),Z5524,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z3059 121),(R Z6364 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4315,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1597,(R (R Z5166 u20 20) u84 84),Z1597,Z1597⟩,⟨(R u62 Z2365 62),(R Z5704 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3352,(R Z6594 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),Z4562,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),Z5269,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2611,(R Z5843 u117 117),Z2611,Z2611⟩,⟨Z3589,Z6850,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7150 u116 116),(R u65 Z31 65)⟩,⟨Z1129,Z4799,Z1129,Z1129⟩,⟨(R u104 Z2067 104),Z5421,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2939 57),Z6144,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4167 u20 20) u84 84),Z7619,(R u7 Z304 7)⟩,⟨(R u96 Z1426 96),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2262,(R Z5547 u117 117),Z2262,Z2262⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6424,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4355 u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u1 Z1672 1),(R (R Z5186 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2428 107),(R Z5734 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3424,Z6652,Z3424,Z3424⟩⟩,⟨⟨Z882,Z4632,Z882,Z882⟩,⟨Z1838,Z5298,Z1838,Z1838⟩,⟨Z2651,Z5942,Z2651,Z2651⟩,⟨Z3647,Z6890,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R Z7241 u75 75),(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),Z4849,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5453,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2955 121),(R (R Z6196 u28 28) u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4211,(R Z7691 u28 28),(R u7 Z335 7)⟩,⟨Z1485,(R (R Z5107 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2287,Z5656,Z2287,Z2287⟩,⟨(R u126 Z3207 126),(R Z6488 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4418,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1723,Z5212,Z1723,Z1723⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R Z5764 u117 117),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3489,(R Z6738 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z942 u20 20),Z4674,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1888,(R Z5326 u90 90),Z1888,Z1888⟩,⟨Z2680,Z5988,Z2680,Z2680⟩,⟨Z3713,Z6926,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z156,Z4019,Z7326,Z156⟩,⟨(R u57 Z1239 57),(R Z4885 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2167,Z5487,Z2167,Z2167⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6256 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z443,(R Z4274 u90 90),Z7778,Z443⟩,⟨(R Z1577 u32 32),(R (R Z5138 u20 20) u84 84),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2334,(R Z5683 u117 117),Z2334,Z2334⟩,⟨(R Z3261 u128 128),Z6532,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4508,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z5248,Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z5788,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,Z6800,Z3531,Z3531⟩⟩,⟨⟨Z1051,Z4731,Z1051,Z1051⟩,⟨Z1949,(R Z5367 u90 90),Z1949,Z1949⟩,⟨(R u62 Z2777 62),Z6030,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3763,(R Z6994 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7120,(R u1 Z18 1)⟩,⟨Z1103,(R Z4780 u117 117),Z1103,Z1103⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5401 u90 90),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u120 Z2857 120),(R Z6104 u75 75),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4136 u20 20) u84 84),(R Z7525 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1360,(R (R Z5071 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u107 (R Z2240 u75 75) 107),(R Z5528 u117 117),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨(R Z3092 u64 64),Z6386,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z548,Z4326,Z548,Z548⟩,⟨(R u96 Z1634 96),(R (R Z5171 u20 20) u84 84),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u126 Z2380 126),Z5711,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3359,Z6604,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),Z4570,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),(R Z5273 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2618,Z5852,Z2618,Z2618⟩,⟨Z3595,(R Z6861 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3866,(R Z7156 u116 116),Z35⟩,⟨(R u7 Z1139 7),Z4807,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z5426,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨(R u57 Z2943 57),Z6160,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4172 u20 20) u84 84),Z7639,(R u7 Z316 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5091 u20 20) u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2272 107),(R Z5562 u117 117),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6440,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z596 u75 75),Z4376,(R Z596 u75 75),(R Z596 u75 75)⟩,⟨(R u65 Z1692 65),(R Z5196 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2435,(R Z5739 u117 117),Z2435,Z2435⟩,⟨Z3430,(R Z6668 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z909,Z4646,Z909,Z909⟩,⟨(R u104 Z1849 104),Z5306,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2657,Z5958,Z2657,Z2657⟩,⟨Z3663,Z6894,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3978 u20 20) u84 84),(R (R Z7253 u28 28) u75 75),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),Z4858,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z5459,Z2136,Z2136⟩,⟨(R u121 Z2959 121),(R Z6208 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4239 u117 117),Z7714,(R u1 Z389 1)⟩,⟨Z1497,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1497,Z1497⟩,⟨Z2304,Z5661,Z2304,Z2304⟩,⟨Z3211,Z6498,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z657 14),Z4473,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1731,Z5217,Z1731,Z1731⟩,⟨(R u104 Z2485 104),Z5769,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3501,Z6744,Z3501,Z3501⟩⟩,⟨⟨(R Z964 u84 84),Z4686,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,(R Z5339 u90 90),Z1897,Z1897⟩,⟨Z2723,Z5996,Z2723,Z2723⟩,⟨Z3737,Z6953,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4030,Z7339,(R Z164 u20 20)⟩,⟨(R u57 Z1254 57),Z4893,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2177,Z5492,Z2177,Z2177⟩,⟨(R u57 Z3022 57),Z6272,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4284 u90 90),(R Z7813 u116 116),(R u14 Z459 14)⟩,⟨(R u96 Z1581 96),(R (R Z5143 u20 20) u84 84),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2344,Z5688,Z2344,Z2344⟩,⟨Z3320,(R Z6546 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4528,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1759,Z5253,Z1759,Z1759⟩,⟨Z2573,Z5822,Z2573,Z2573⟩,⟨Z3546,Z6814,Z3546,Z3546⟩⟩,⟨⟨(R Z1073 u117 117),(R (R Z4754 u20 20) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z1954 104),(R Z5372 u90 90),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 Z2790 62),Z6046,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3780,Z7003,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R Z7133 u28 28),(R u65 Z22 65)⟩,⟨Z1119,(R Z4787 u90 90),Z1119,Z1119⟩,⟨(R u71 Z2019 71),(R Z5406 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2877 u117 117),Z6124,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4148 u20 20) u84 84),Z7572,(R u14 Z265 14)⟩,⟨Z1372,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1372,Z1372⟩,⟨Z2254,Z5535,Z2254,Z2254⟩,⟨Z3107,Z6404,Z3107,Z3107⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4332,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5176 u20 20) u84 84),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u126 Z2391 126),Z5716,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,(R Z6622 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z851 65),Z4582,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,Z5286,Z1821,Z1821⟩,⟨Z2623,Z5862,Z2623,Z2623⟩,⟨Z3610,Z6870,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R Z7176 u75 75),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),(R Z4822 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z5443,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2947 57),Z6168,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4183 u20 20) u84 84),(R (R Z7650 u28 28) u116 116),(R u71 Z326 71)⟩,⟨Z1464,(R (R Z5096 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u107 Z2276 107),Z5575,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u62 Z3191 62),(R Z6456 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z609 14),Z4392,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1700 65),(R Z5201 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2441,Z5745,Z2441,Z2441⟩,⟨Z3445,Z6700,Z3445,Z3445⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4656,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1857 104),(R Z5313 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2661 u116 116),Z5968,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3674,(R Z6899 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3986 u90 90),(R Z7274 u75 75),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4863,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2151,Z5466,Z2151,Z2151⟩,⟨(R u121 Z2963 121),(R (R Z6226 u75 75) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4252,(R Z7741 u28 28),(R u1 Z405 1)⟩,⟨(R u126 Z1535 126),(R (R Z5128 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2316,Z5666,Z2316,Z2316⟩,⟨Z3231,Z6506,Z3231,Z3231⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4484,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1743,Z5223,Z1743,Z1743⟩,⟨(R u104 (R u80 Z2498 80) 104),Z5774,(R u104 (R u80 Z2498 80) 104),(R u104 (R u80 Z2498 80) 104)⟩,⟨Z3517,(R Z6756 u75 75),Z3517,Z3517⟩⟩,⟨⟨Z969,Z4691,Z969,Z969⟩,⟨(R Z1920 u117 117),(R Z5357 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2735,Z6004,Z2735,Z2735⟩,⟨Z3753,Z6965,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4042,(R Z7356 u28 28),(R Z189 u72 72)⟩,⟨(R u121 Z1279 121),(R Z4900 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,Z5497,Z2186,Z2186⟩,⟨(R u121 Z3045 121),Z6292,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4292 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1585 96),(R (R Z5149 u20 20) u84 84),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2348,Z5693,Z2348,Z2348⟩,⟨Z3325,(R (R Z6562 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4539 u117 117),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1763,Z5258,Z1763,Z1763⟩,⟨Z2582,(R Z5828 u117 117),Z2582,Z2582⟩,⟨Z3564,(R Z6829 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z1077,(R (R Z4760 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u104 Z1965 104),(R Z5377 u90 90),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6056,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3787,(R Z7049 u75 75),Z3787,Z3787⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37869 ok37869)
