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
private def s20951 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102259413696564) (lf 90117) (lf 90117)) (node (lf 1369121227842879504) (lf 1103490772168654896) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 59930162274341) (lf 3449251)) (node (node (lf 647215) (lf 102261695512634) (lf 647215) (lf 647215)) (node (lf 12819292319) (lf 6051198665889813790732) (lf 12819292319) (lf 12819292319)) (lf 1007715) (lf 1144016569262653498)) (node (node (lf 50031738740763) (lf 125351439925344) (lf 50031738740763) (lf 50031738740763)) (node (lf 12175328513094792527882) (lf 7010483408616565243930) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1007709) (lf 1143997876692402200)) (node (node (lf 10847144912193109417990) (lf 138001058529300) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 66526963769369) (lf 3473717) (lf 15301640288))) (node (node (node (lf 1335443) (lf 116555346772020) (lf 1335443) (lf 1335443)) (node (lf 12550824083) (lf 138004682702958) (lf 12550824083) (lf 12550824083)) (lf 56631493189671) (lf 3441023)) (node (node (lf 1220755) (lf 1026937269984591944) (lf 1220755) (lf 1220755)) (node (lf 104466222612656) (lf 7231817308207136849932) (lf 104466222612656) (lf 104466222612656)) (lf 2056403) (lf 126453166162016)) (node (node (lf 2214846491) (lf 1130488177992351752) (lf 2214846491) (lf 2214846491)) (node (lf 6375989323) (lf 765702103586127908) (lf 6375989323) (lf 6375989323)) (lf 1148555360443547838) (lf 14227767348)) (node (node (lf 783720904639398026) (lf 1130512368456482842) (lf 783720904639398026) (lf 783720904639398026)) (lf 104576584816600607743361050) (lf 3547567) (lf 1116987273641361452))) (node (node (node (lf 11074117765) (lf 136347495776308) (lf 11074117765) (lf 11074117765)) (node (lf 16711622839) (lf 1130514570432561222) (lf 16711622839) (lf 16711622839)) (lf 57731273498697) (lf 14630871130)) (node (node (lf 954846693886673028) (lf 1117018059967332424) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11953868501719538221060) (lf 972854492306014220) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8523800679) (lf 10201415704)) (node (node (lf 1318945) (lf 1130512367248523272) (lf 1318945) (lf 1318945)) (node (lf 51133264076821) (lf 972886378143219782) (lf 51133264076821) (lf 51133264076821)) (lf 3293453) (lf 136351656640566)) (node (node (lf 97318390292621) (lf 134700912672800) (lf 97318390292621) (lf 97318390292621)) (lf 14832853205) (lf 3473755) (lf 94564443029548))) (node (node (node (lf 1245321) (lf 981884781439172662) (lf 1245321) (lf 1245321)) (node (lf 9224218816401005428890) (lf 5682227753418909384712) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 69826438324327) (lf 100064886702132)) (node (node (lf 14563877013) (lf 9150611997831264501844) (lf 14563877013) (lf 14563877013)) (node (lf 15503777987) (lf 7969714097152671875092) (lf 15503777987) (lf 15503777987)) (lf 1693419988264583272) (lf 83569326751768)) (node (node (lf 12013887651) (lf 1130507969470382092) (lf 12013887651) (lf 12013887651)) (lf 1827033) (lf 3260711) (lf 868424)) (node (node (lf 7449468971) (lf 1130511269750145062) (lf 7449468971) (lf 7449468971)) (lf 1585320401457348696) (lf 3391851) (lf 9371927868729675431980)))) (node (node (node (node (lf 548875) (lf 116553870278708) (lf 548875) (lf 548875)) (node (lf 167129056116752) (lf 1130522265537675312) (lf 167129056116752) (lf 167129056116752)) (lf 125909316706469) (lf 3187075)) (node (node (lf 1433759) (lf 8486484160886587736122) (lf 1433759) (lf 1433759)) (node (lf 140200551866551) (lf 828743704692031500) (lf 140200551866551) (lf 140200551866551)) (lf 811059) (lf 136348770959432)) (node (node (lf 120409073868947) (lf 139646433312864) (lf 120409073868947) (lf 120409073868947)) (node (lf 119860392116362) (lf 828752501724708890) (lf 119860392116362) (lf 119860392116362)) (lf 2056381) (lf 11543314476)) (node (node (lf 126456052375714) (lf 1130514567077117972) (lf 126456052375714) (lf 126456052375714)) (lf 16711884953) (lf 3408183) (lf 15301689444))) (node (node (node (lf 1089541) (lf 1026940568519524404) (lf 1089541) (lf 1089541)) (node (lf 1387172460461588500) (lf 1130525565012131902) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 131407143526567) (lf 83572212269080)) (node (node (lf 1728659) (lf 1144030862041055304) (lf 1728659) (lf 1728659)) (node (lf 103366442483872) (lf 7010483400919983849484) (lf 103366442483872) (lf 103366442483872)) (lf 1728691) (lf 139647305891946)) (node (node (lf 6375596059) (lf 1103473177297993736) (lf 6375596059) (lf 6375596059)) (node (lf 7449862223) (lf 972868785957175334) (lf 7449862223) (lf 7449862223)) (lf 3219847) (lf 15435874356)) (node (node (lf 1417261) (lf 137999044902938) (lf 1417261) (lf 1417261)) (lf 9224371956933029675210) (lf 3293511) (lf 8486322023603420708908))) (node (node (node (lf 13221798021) (lf 8412553067204515938358) (lf 13221798021) (lf 13221798021)) (node (lf 1531963) (lf 138001997692998) (lf 1531963) (lf 1531963)) (lf 59930564976683) (lf 15436177510)) (node (node (lf 1499289) (lf 981901273442500692) (lf 1499289) (lf 1499289)) (node (lf 125908377182403) (lf 7010456383720266088468) (lf 125908377182403) (lf 125908377182403)) (lf 16712130791) (lf 774702705234247704)) (node (node (lf 10805821592) (lf 1130525561388253192) (lf 10805821592) (lf 10805821592)) (lf 102762974708232082422267924) (lf 3244303) (lf 119859250413626)) (node (node (lf 846773498580123812) (lf 101166076616740) (lf 846773498580123812) (lf 846773498580123812)) (lf 69825498701915) (lf 3375457) (lf 1116987273641525292))) (node (node (node (lf 352267) (lf 1144014369366736950) (lf 352267) (lf 352267)) (node (lf 1548461) (lf 7231790284410349322248) (lf 1548461) (lf 1548461)) (lf 17114718439) (lf 9329000500)) (node (node (lf 12416393353) (lf 1144030862041235540) (lf 12416393353) (lf 12416393353)) (node (lf 40136939708425) (lf 6272631656766815633428) (lf 40136939708425) (lf 40136939708425)) (lf 136905708437720) (lf 8043735262827291246616)) (node (node (lf 10773348923200854310916) (lf 1130514566540247052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1728711) (lf 3195179) (lf 14227865684)) (node (node (lf 11879702699) (lf 1130534359494672422) (lf 11879702699) (lf 11879702699)) (lf 6913040483) (lf 3211631) (lf 1144008871808598060)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682888244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 1130534360165761072) (lf 1466419) (lf 1466419)) (lf 134155788124324) (lf 3416479)) (node (node (lf 3288473613) (lf 1026922976736215098) (lf 3288473613) (lf 3288473613)) (node (lf 9371806279240076607646) (lf 7453151215494289850380) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 2056437) (lf 116557561544788)) (node (node (lf 8043618172539877081226) (lf 1144050653250650218) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624713357) (lf 909828290133966874) (lf 13624713357) (lf 13624713357)) (lf 137455329837244) (lf 125355869110316)) (node (node (lf 58827831861283) (lf 1130491477735243802) (lf 58827831861283) (lf 58827831861283)) (lf 52233044189211) (lf 3391803) (lf 139653412798566))) (node (node (node (lf 4630585349) (lf 126450683084852) (lf 4630585349) (lf 4630585349)) (node (lf 1396180759832092722) (lf 1130512371275055172) (lf 1396180759832092722) (lf 1396180759832092722)) (lf 135805189808295) (lf 83572212711448)) (node (node (lf 3556974613) (lf 119853881704520) (lf 3556974613) (lf 3556974613)) (node (lf 13356277955) (lf 7969714092754625363980) (lf 13356277955) (lf 13356277955)) (lf 958549) (lf 100065759117336)) (node (node (lf 12819112095) (lf 1103478674856214536) (lf 12819112095) (lf 12819112095)) (node (lf 6107586579) (lf 972881985465417790) (lf 6107586579) (lf 6107586579)) (lf 3547567) (lf 102266795671606)) (node (node (lf 24741897609229) (lf 1130500274231050272) (lf 24741897609229) (lf 24741897609229)) (lf 9224371956382669815962) (lf 3391829) (lf 837764093523214380))) (node (node (node (lf 1122313) (lf 100062001168438) (lf 1122313) (lf 1122313)) (node (lf 11585104751532957843482) (lf 138002266128458) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 109412288176133265261609002) (lf 94567328546860)) (node (node (lf 100066162573458) (lf 9150566961834990714964) (lf 100066162573458) (lf 100066162573458)) (node (lf 125908377182341) (lf 7969687075554907602964) (lf 125908377182341) (lf 125908377182341)) (lf 2089207) (lf 1026904284635496472)) (node (node (lf 2886000675) (lf 1103463281961631756) (lf 2886000675) (lf 2886000675)) (lf 9003002018649834406084) (lf 3195163) (lf 12483117114)) (node (node (lf 846773498580074636) (lf 1130514568150859812) (lf 846773498580074636) (lf 846773498580074636)) (lf 12913288357932668928030) (lf 3514795) (lf 8486457131592242069548))) (node (node (node (lf 1400971) (lf 9371972910223507357750) (lf 1400971) (lf 1400971)) (node (lf 69823216705591) (lf 7305793433487435923464) (lf 69823216705591) (lf 69823216705591)) (lf 1958065) (lf 100064887046198)) (node (node (lf 101715094446217) (lf 1026940568922259546) (lf 101715094446217) (lf 101715094446217)) (node (lf 57730333745221) (lf 7231916391796985692180) (lf 57730333745221) (lf 57730333745221)) (lf 2056315) (lf 9150539907251877609496)) (node (node (lf 125355869642914) (lf 1130488178797658132) (lf 125355869642914) (lf 125355869642914)) (lf 53332287332425) (lf 3522861) (lf 136353669906516)) (node (node (lf 11745452199) (lf 1130511270018580522) (lf 11745452199) (lf 11745452199)) (lf 15369789635) (lf 3482023) (lf 1144008871808679980)))) (node (node (node (node (lf 1597573) (lf 981901273039798324) (lf 1597573) (lf 1597573)) (node (lf 12550856883) (lf 138002266783818) (lf 12550856883) (lf 12550856883)) (lf 61029942616103) (lf 3539325)) (node (node (lf 1204243) (lf 1144016568390074426) (lf 1204243) (lf 1204243)) (node (lf 12819243169) (lf 8781316788803793485836) (lf 12819243169) (lf 12819243169)) (lf 2056439) (lf 119856096428122)) (node (node (lf 6241345549) (lf 1103458883646619656) (lf 6241345549) (lf 6241345549)) (node (lf 1810573) (lf 972862188887408666) (lf 1810573) (lf 1810573)) (lf 14093884496544902529086) (lf 139649520484396)) (node (node (lf 90068884532267569981440010) (lf 1130500273828397082) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 50033349713947) (lf 3522875) (lf 981879282806980652))) (node (node (node (lf 10000343173) (lf 125351439925300) (lf 10000343173) (lf 10000343173)) (node (lf 12282388647) (lf 1130525565414785092) (lf 12282388647) (lf 12282388647)) (lf 1108012517094375590) (lf 12214951990)) (node (node (lf 117108257235091) (lf 7114326088) (lf 117108257235091) (lf 117108257235091)) (node (lf 13624729795) (lf 792710507210866700) (lf 13624729795) (lf 13624729795)) (lf 2007253) (lf 119856968712216)) (node (node (lf 14966579355) (lf 1130507969201946632) (lf 14966579355) (lf 14966579355)) (node (lf 1794259) (lf 972881980096708670) (lf 1794259) (lf 1794259)) (lf 3293449) (lf 12214599734)) (node (node (lf 59926672416805) (lf 1130512368859136032) (lf 59926672416805) (lf 59926672416805)) (lf 761947) (lf 3539285) (lf 9150422824656682041388))) (node (node (node (lf 9740205143287027277830) (lf 8412670160794827784246) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 105015911211163) (lf 138003608305758) (lf 105015911211163) (lf 105015911211163)) (lf 7315742765) (lf 954857688331354156)) (node (node (lf 1261056276323049492) (lf 116555346870356) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 98531217785703672605851654) (lf 7010483405318030360596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023607) (lf 8412535036313332006936)) (node (node (lf 15235063971) (lf 1130493675819008012) (lf 15235063971) (lf 15235063971)) (lf 9003002018649834291348) (lf 3178789) (lf 14630469704)) (node (node (lf 4228259887) (lf 1130496976098770982) (lf 4228259887) (lf 4228259887)) (lf 140202699612319) (lf 3457381) (lf 981879283209945132))) (node (node (node (lf 94567463469188) (lf 981886979388538938) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819325111) (lf 891787499989942280) (lf 12819325111) (lf 12819325111)) (lf 1007735) (lf 954865384912748602)) (node (node (lf 119309428007049) (lf 9371981937213971415130) (lf 119309428007049) (lf 119309428007049)) (node (lf 1663051) (lf 7969876226739257507860) (lf 1663051) (lf 1663051)) (lf 1007675) (lf 83569998037016)) (node (node (lf 125355869642884) (lf 1130494775867523092) (lf 125355869642884) (lf 125355869642884)) (lf 48933972287513) (lf 3309873) (lf 126458467762266)) (node (node (lf 16040452263) (lf 1130534359763107882) (lf 16040452263) (lf 16040452263)) (lf 1035953273856082082) (lf 3252619) (lf 100062001020980))))) (node (node (node (node (node (lf 286725) (lf 954865381221548084) (lf 286725) (lf 286725)) (node (lf 1369121227842879504) (lf 1130512369932877872) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 107598678076773038304280644) (lf 3473785)) (node (node (lf 81605370723245044590002182) (lf 1144016568389795898) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 17114325175) (lf 6124985642184786214924) (lf 17114325175) (lf 17114325175)) (lf 1007699) (lf 119856096297032)) (node (node (lf 85232590957989897410068490) (lf 1117018059967332448) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12175328519692063694858) (lf 7231844337501482516506) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 893021) (lf 11543150636)) (node (node (lf 127005875298467) (lf 1130507970007253012) (lf 127005875298467) (lf 127005875298467)) (lf 66526426767385) (lf 3506485) (lf 868448))) (node (node (node (lf 1597587) (lf 1117009263874179124) (lf 1597587) (lf 1597587)) (node (lf 1387172460461703204) (lf 1130511271360757822) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 65428391780391) (lf 3539327)) (node (node (lf 10403094675) (lf 1035944469373550664) (lf 10403094675) (lf 10403094675)) (node (lf 104466222612640) (lf 7305604284502109274124) (lf 104466222612640) (lf 104466222612640)) (lf 2056371) (lf 9329000544)) (node (node (lf 4228128799) (lf 1130491476527284232) (lf 4228128799) (lf 4228128799)) (node (lf 7449731147) (lf 792723701350400036) (lf 7449731147) (lf 7449731147)) (lf 1148555359906676926) (lf 14630469684)) (node (node (lf 837765199746654346) (lf 1130514567479771162) (lf 837765199746654346) (lf 837765199746654346)) (lf 121510733373595) (lf 3178821) (lf 819749695013699628))) (node (node (node (lf 13221601413) (lf 139646433312820) (lf 13221601413) (lf 13221601413)) (node (lf 136901614297241) (lf 1103500669249847366) (lf 136901614297241) (lf 136901614297241)) (lf 66527500755017) (lf 1138784)) (node (node (lf 116558232961156) (lf 126450951569480) (lf 116558232961156) (lf 116558232961156)) (node (lf 11953940559313576148996) (lf 5903651739295679725588) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8523800631) (lf 136349643374616)) (node (node (lf 6509830169) (lf 1130514566271811592) (lf 6509830169) (lf 6509830169)) (lf 51132995510293) (lf 3326221) (lf 139650191573046)) (node (node (lf 95119232770189) (lf 1130534359092019232) (lf 95119232770189) (lf 95119232770189)) (lf 1810651) (lf 3490139) (lf 1026915279751938092))) (node (node (node (lf 1138699) (lf 1026920777310273590) (lf 1138699) (lf 1138699)) (node (lf 9224227823600260169882) (lf 5903588682303826657288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 69826438324303) (lf 9328721972)) (node (node (lf 10805780617) (lf 9371972926716181774420) (lf 10805780617) (lf 10805780617)) (node (lf 15436669122) (lf 8191075026037589147668) (lf 15436669122) (lf 15436669122)) (lf 1693419988264583256) (lf 1026904284635660312)) (node (node (lf 15235113123) (lf 1130511268005314572) (lf 15235113123) (lf 15235113123)) (lf 16577667271) (lf 3309863) (lf 16643981384)) (node (node (lf 4228243495) (lf 1130512369261789222) (lf 4228243495) (lf 4228243495)) (lf 12986944728738600517664) (lf 3441003) (lf 1026915279752134700)))) (node (node (node (node (lf 286739) (lf 119852807815220) (lf 286739) (lf 286739)) (node (lf 11879702701) (lf 1130525564072607792) (lf 11879702701) (lf 11879702701)) (lf 134155788370116) (lf 3219847)) (node (node (lf 11678236810) (lf 981886980462428218) (lf 11678236810) (lf 11678236810)) (node (lf 140200551866543) (lf 7010429357724455305228) (lf 140200551866543) (lf 140200551866543)) (lf 679987) (lf 981901276328181844)) (node (node (lf 837756402512576650) (lf 1117018059967381604) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1663173) (lf 828755800259641370) (lf 1663173) (lf 1663173)) (lf 2007261) (lf 116559775957036)) (node (node (lf 126456052433063) (lf 1103500665894404116) (lf 126456052433063) (lf 126456052433063)) (lf 136903762026649) (lf 3424567) (lf 136354743648356))) (node (node (node (lf 872488965) (lf 119853881704500) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 138001460822078) (lf 1499191) (lf 1499191)) (lf 127008828350631) (lf 83572212432920)) (node (node (lf 12013756563) (lf 119853210615880) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 7231844329804901122060) (lf 1597507) (lf 1597507)) (lf 9224480056518695862450) (lf 1144050654123114616)) (node (node (lf 6375858207) (lf 1130494775062216712) (lf 6375858207) (lf 6375858207)) (node (lf 1728595) (lf 792726999885283370) (lf 1728595) (lf 1728595)) (lf 3252619) (lf 868404)) (node (node (lf 26941055131685) (lf 1130534358689366042) (lf 26941055131685) (lf 26941055131685)) (lf 9224371956933029675162) (lf 3342663) (lf 819749697295401004))) (node (node (node (lf 73735) (lf 837769593363054646) (lf 73735) (lf 73735)) (node (lf 34638576050203) (lf 1130534361642156102) (lf 34638576050203) (lf 34638576050203)) (lf 61030076801067) (lf 1138794)) (node (node (lf 12282224787) (lf 8412697198885266473044) (lf 12282224787) (lf 12282224787)) (node (lf 15369674949) (lf 7231817312605183361044) (lf 15369674949) (lf 15369674949)) (lf 2040055) (lf 9150359763266782461976)) (node (node (lf 1335331) (lf 134699302060040) (lf 1335331) (lf 1335331)) (lf 102762974726246480931749908) (lf 3260687) (lf 12483035194)) (node (node (lf 792728653582860428) (lf 1130507971080994852) (lf 792728653582860428) (lf 792728653582860428)) (lf 69825364451407) (lf 3408225) (lf 8043735273822407524396))) (node (node (node (lf 614411) (lf 8486529194683838267446) (lf 614411) (lf 614411)) (node (lf 1564735) (lf 5903651732698609958920) (lf 1564735) (lf 1564735)) (lf 16040911023) (lf 100064886849590)) (node (node (lf 14563877001) (lf 1026940568519573594) (lf 14563877001) (lf 14563877001)) (node (lf 57730333745223) (lf 6493992585651732906004) (lf 57730333745223) (lf 57730333745223)) (lf 136905708437688) (lf 954846690329395224)) (node (node (lf 125905692565667) (lf 1103500665357533196) (lf 125905692565667) (lf 125905692565667)) (lf 1827015) (lf 3244331) (lf 125358553464916)) (node (node (lf 11879702695) (lf 1130500274902138922) (lf 11879702695) (lf 11879702695)) (lf 7181475939) (lf 3285391) (lf 9150611975841031946284)))) (node (node (node (node (lf 1138821) (lf 7114129460) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 138001461477438) (lf 3691421747) (lf 3691421747)) (lf 1892455) (lf 3441021)) (node (node (lf 2214731785) (lf 9371972912422530613306) (lf 2214731785) (lf 2214731785)) (node (lf 12819341497) (lf 7969660049559096819724) (lf 12819341497) (lf 12819341497)) (lf 2007267) (lf 1144030862913814612)) (node (node (lf 2214813717) (lf 138002266234954) (lf 2214813717) (lf 2214813717)) (node (lf 14832722061) (lf 972878684917268506) (lf 14832722061) (lf 14832722061)) (lf 69826975096895) (lf 126455380754476)) (node (node (lf 90067113590792198824411146) (lf 1130493676758532122) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 51133398212635) (lf 3440955) (lf 16643981418))) (node (node (node (lf 2483134469) (lf 7114326068) (lf 2483134469) (lf 2483134469)) (node (lf 105015777091751) (lf 1130514570298343492) (lf 105015777091751) (lf 105015777091751)) (lf 1108016365720846534) (lf 11543085067)) (node (node (lf 5704458261) (lf 1117012562409111624) (lf 5704458261) (lf 5704458261)) (node (lf 13624713411) (lf 738667311682322444) (lf 13624713411) (lf 13624713411)) (lf 958517) (lf 102264782405656)) (node (node (lf 14966595743) (lf 1130500272620437512) (lf 14966595743) (lf 14966595743)) (node (lf 1745107) (lf 107764488405060) (lf 1745107) (lf 1745107)) (lf 3383707) (lf 12214403126)) (node (node (lf 59926403964965) (lf 138001058627616) (lf 59926403964965) (lf 59926403964965)) (lf 1810525) (lf 3424597) (lf 8043618180232095678508))) (node (node (node (lf 9739988966106397196292) (lf 1026920777310076982) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11585104749883086422042) (lf 1130534361910591562) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 109412288176133265261412394) (lf 819749699509993516)) (node (node (lf 1253401) (lf 9371927890719907987540) (lf 1253401) (lf 1253401)) (node (lf 1026937276495052932) (lf 8781343814799604269076) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 17114783927) (lf 1116976278525083672)) (node (node (lf 11208532131) (lf 1130484879725854732) (lf 11208532131) (lf 11208532131)) (lf 9003002018649834406036) (lf 3440925) (lf 136351925076026)) (node (node (lf 1433647) (lf 1103500666968145956) (lf 1433647) (lf 1433647)) (lf 12913288357382577569822) (lf 3375461) (lf 954857686116761644))) (node (node (node (lf 1663115) (lf 1116992771199942710) (lf 1663115) (lf 1663115)) (node (lf 11732412989545260630046) (lf 7969876220142187741192) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1949872) (lf 100064887128118)) (node (node (lf 119309428007061) (lf 9150612001129799385178) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933166948361) (lf 855785094202769428) (lf 48933166948361) (lf 48933166948361)) (lf 1040507) (lf 8412697165899917639704)) (node (node (lf 1026915284114751620) (lf 1130491477332590612) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 66526963769429) (lf 3178801) (lf 139652204838996)) (node (node (lf 12819226795) (lf 1130512369530224682) (lf 12819226795) (lf 12819226795)) (lf 15369789603) (lf 3359091) (lf 9372062976718496792620)))) (node (node (node (node (lf 1204363) (lf 116554675683380) (lf 1204363) (lf 1204363)) (node (lf 12282388643) (lf 134704671424600) (lf 12282388643) (lf 12282388643)) (lf 65427989127207) (lf 3359103)) (node (node (lf 1812111379) (lf 9372062984415078187066) (lf 1812111379) (lf 1812111379)) (node (lf 12685090993) (lf 6272586616372495335436) (lf 12685090993) (lf 12685090993)) (lf 2023651) (lf 1117012563684425818)) (node (node (lf 2214764557) (lf 1130480481410842632) (lf 2214764557) (lf 2214764557)) (node (lf 14832672909) (lf 855785095008075808) (lf 14832672909) (lf 14832672909)) (lf 14093884496544902398014) (lf 12214255668)) (node (node (lf 102816082665643) (lf 138001058578458) (lf 102816082665643) (lf 102816082665643)) (lf 104576584825608357357961290) (lf 3244351) (lf 94564442865708))) (node (node (node (lf 11074084997) (lf 1117018059967332404) (lf 11074084997) (lf 11074084997)) (node (lf 12819292327) (lf 134703328591940) (lf 12819292327) (lf 12819292327)) (lf 1108016365720617126) (lf 12483387450)) (node (node (lf 117108257235077) (lf 136347495694408) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235375299) (lf 855785093665898508) (lf 15235375299) (lf 15235375299)) (lf 8523817079) (lf 10201333784)) (node (node (lf 1564831) (lf 1103489669972656136) (lf 1564831) (lf 1564831)) (node (lf 1728707) (lf 7969885260326791331908) (lf 1728707) (lf 1728707)) (lf 3178765) (lf 125356540198966)) (node (node (lf 11068532859376786292772) (lf 1130514567882424352) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 6510321749) (lf 3359067) (lf 9371783753541599313964))) (node (node (node (lf 10201669764) (lf 8486457137089800208438) (lf 10201669764) (lf 10201669764)) (node (lf 9224227824150620029098) (lf 1130534363252768862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7315693613) (lf 981879286095626284)) (node (node (lf 10805780629) (lf 1117009263874277460) (lf 10805780629) (lf 10805780629)) (node (lf 12027736542807803314182) (lf 7231844334202947633172) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2039929) (lf 837753098406936600)) (node (node (lf 11476983971) (lf 1130494775330652172) (lf 11476983971) (lf 11476983971)) (lf 14564352199) (lf 3162407) (lf 786504)) (node (node (lf 7449485359) (lf 1130500274633703462) (lf 7449485359) (lf 7449485359)) (lf 17114587295) (lf 3506533) (lf 8412697176895033917484))) (node (node (node (lf 253969) (lf 102261024423994) (lf 253969) (lf 253969)) (node (lf 12819325103) (lf 972852293282758664) (lf 12819325103) (lf 12819325103)) (lf 974947) (lf 981886982677020730)) (node (node (lf 1269787) (lf 1117012562409242714) (lf 1269787) (lf 1269787)) (node (lf 58829979639883) (lf 972858890352525332) (lf 58829979639883) (lf 58829979639883)) (lf 2089211) (lf 1116976278525444120)) (node (node (lf 1368103) (lf 1130496974890811412) (lf 1368103) (lf 1368103)) (lf 66526426865689) (lf 3375413) (lf 14630600794)) (node (node (lf 16040583343) (lf 138001058758704) (lf 16040583343) (lf 16040583343)) (lf 1876069) (lf 3375481) (lf 1026920777309929524))))) (node (node (node (node (node (lf 548869) (lf 102261024309300) (lf 548869) (lf 548869)) (node (lf 1369121227842879504) (lf 1130514568956166192) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 107598678076773038304280612) (lf 3506553)) (node (node (lf 1302667) (lf 8043735281518988918842) (lf 1302667) (lf 1302667)) (node (lf 17114325167) (lf 6272559594774731063308) (lf 17114325167) (lf 17114325167)) (lf 1007667) (lf 9328918600)) (node (node (lf 102815008776339) (lf 1144039658134208608) (lf 102815008776339) (lf 102815008776339)) (node (lf 99740291233317385788735498) (lf 7305631313796454940698) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1711434936395595868) (lf 100067101294636)) (node (node (lf 100067236438178) (lf 1103490770289606676) (lf 100067236438178) (lf 100067236438178)) (lf 16711885013) (lf 3522869) (lf 16643981408))) (node (node (node (lf 1597603) (lf 1144030862041055284) (lf 1597603) (lf 1597603)) (node (lf 1387172460461703188) (lf 1130512370872401982) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 61029808136231) (lf 116557561364487)) (node (node (lf 1269907) (lf 116555346772040) (lf 1269907) (lf 1269907)) (node (lf 104466222547104) (lf 7969687071156861091852) (lf 104466222547104) (lf 104466222547104)) (lf 1859795) (lf 139647305891936)) (node (node (lf 6375612447) (lf 1103472077786349576) (lf 6375612447) (lf 6375612447)) (node (lf 6375989319) (lf 972867686445547556) (lf 6375989319) (lf 6375989319)) (lf 3162371) (lf 786484)) (node (node (lf 837764100167843978) (lf 1130522264061280282) (lf 837764100167843978) (lf 837764100167843978)) (lf 122610245066907) (lf 3162439) (lf 819749696624312364))) (node (node (node (lf 11074183301) (lf 1144050653250650164) (lf 11074183301) (lf 11074183301)) (node (lf 16711622809) (lf 1130525565549002822) (lf 16711622809) (lf 16711622809)) (lf 66527500738633) (lf 15301959780)) (node (node (lf 116558434312324) (lf 139646433312840) (lf 116558434312324) (lf 116558434312324)) (node (lf 14295802051) (lf 6272586620770541846548) (lf 14295802051) (lf 14295802051)) (lf 7986798647) (lf 139648178307096)) (node (node (lf 10625756950164884619280) (lf 1103500665089097736) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 102762974726248130400632900) (lf 3162383) (lf 12482838586)) (node (node (lf 97318390243469) (lf 1130496975964553252) (lf 97318390243469) (lf 97318390243469)) (lf 1810645) (lf 3277151) (lf 1035922479140896812))) (node (node (node (lf 106507) (lf 1035927976699232310) (lf 106507) (lf 106507)) (node (lf 1548475) (lf 5682263782215928414216) (lf 1548475) (lf 1548475)) (lf 13503516619794991923246) (lf 116557561364532)) (node (node (lf 12416458905) (lf 1035944469642133588) (lf 12416458905) (lf 12416458905)) (node (lf 48933166964805) (lf 720657311219318804) (lf 48933166964805) (lf 48933166964805)) (lf 1693419988130267224) (lf 1116976278525247512)) (node (node (lf 1351717) (lf 1103490769752735756) (lf 1351717) (lf 1351717)) (lf 1777863) (lf 3326247) (lf 17046683720)) (node (node (lf 7449468967) (lf 1130514568285077542) (lf 7449468967) (lf 7449468967)) (lf 1585320401323098144) (lf 3457387) (lf 94565114314796)))) (node (node (node (node (lf 548883) (lf 6443040820) (lf 548883) (lf 548883)) (node (lf 1450159) (lf 134701986414640) (lf 1450159) (lf 1450159)) (lf 134155788370084) (lf 3375485)) (node (node (lf 1140957193) (lf 9371927876426256826426) (lf 1140957193) (lf 1140957193)) (node (lf 140200551833775) (lf 7231790286609372577804) (lf 140200551833775) (lf 140200551833775)) (lf 111830139851395718072385586) (lf 116557561462868)) (node (node (lf 981871590588432522) (lf 1144039658134257764) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1810635) (lf 855785094605422618) (lf 1810635) (lf 1810635)) (lf 2007229) (lf 119858310889516)) (node (node (lf 1400875) (lf 1130525562193559572) (lf 1400875) (lf 1400875)) (lf 136354006204568) (lf 3522871) (lf 139653278580836))) (node (node (node (lf 1409359877) (lf 1117012562409111604) (lf 1409359877) (lf 1409359877)) (node (lf 34638307680295) (lf 1130534361105285182) (lf 34638307680295) (lf 34638307680295)) (lf 135805726941351) (lf 954846693215076376)) (node (node (lf 14161240211) (lf 1026940568519524424) (lf 14161240211) (lf 14161240211)) (node (lf 5033730115) (lf 7305631306099873546252) (lf 5033730115) (lf 5033730115)) (lf 991349) (lf 94568200896536)) (node (node (lf 10805829787) (lf 1103475376321282056) (lf 10805829787) (lf 10805829787)) (node (lf 6107603027) (lf 972878685991010346) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 16643981364)) (node (node (lf 26941055131661) (lf 1130494776672829472) (lf 26941055131661) (lf 26941055131661)) (lf 9224371956933029609626) (lf 3195211) (lf 9150404810258172526636))) (node (node (node (lf 319495) (lf 954863182198407222) (lf 319495) (lf 319495)) (node (lf 11585104751532957909034) (lf 1130522267282505802) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 61030076604459) (lf 16644137080)) (node (node (lf 1499283) (lf 8486484175180238897236) (lf 1499283) (lf 1499283)) (node (lf 14295801989) (lf 7305604288900155785236) (lf 14295801989) (lf 14295801989)) (lf 16712130743) (lf 954846689523826712)) (node (node (lf 2617548835) (lf 137997836943368) (lf 2617548835) (lf 2617548835)) (lf 102762974726248130400518164) (lf 3293455) (lf 125356808634426)) (node (node (lf 846773498580123788) (lf 1103490771363348516) (lf 846773498580123788) (lf 846773498580123788)) (lf 69825364451359) (lf 3440993) (lf 954857685445673004))) (node (node (node (lf 1155211) (lf 1026920777712959542) (lf 1155211) (lf 1155211)) (node (lf 34638576148527) (lf 828747002958528520) (lf 34638576148527) (lf 34638576148527)) (lf 17114718383) (lf 954863185889493046)) (node (node (lf 14564139161) (lf 119853881753690) (lf 14564139161) (lf 14564139161)) (node (lf 48933166964745) (lf 6494019607249497178132) (lf 48933166964745) (lf 48933166964745)) (lf 1121531563521802424) (lf 8412670144302153367576)) (node (node (lf 125905692565637) (lf 1130525561656688652) (lf 125905692565637) (lf 125905692565637)) (lf 1108007568621060294) (lf 3309867) (lf 126458065109076)) (node (node (lf 12819243183) (lf 138001058709546) (lf 12819243183) (lf 12819243183)) (lf 7181492323) (lf 3309935) (lf 9371972904725949218860)))) (node (node (node (node (lf 1204357) (lf 136347495497780) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 134703463465030) (lf 3959857203) (lf 3959857203)) (lf 57731273482279) (lf 3473789)) (node (node (lf 3288473609) (lf 1035930175990972474) (lf 3288473609) (lf 3288473609)) (node (lf 12819308721) (lf 8191020978444014092300) (lf 12819308721) (lf 12819308721)) (lf 2007251) (lf 119856096346202)) (node (node (lf 2214813709) (lf 138003608412254) (lf 2214813709) (lf 2214813709)) (node (lf 1810629) (lf 101165405372442) (lf 1810629) (lf 1810629)) (lf 69826438225983) (lf 11543593004)) (node (node (lf 90068884478223274941366282) (lf 1130494776270176282) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 52232909905947) (lf 3473723) (lf 17046683754))) (node (node (node (lf 4630814725) (lf 136347495694388) (lf 4630814725) (lf 4630814725)) (node (lf 12819308727) (lf 1103500669115629636) (lf 12819308727) (lf 12819308727)) (lf 1108016365720846502) (lf 11543863340)) (node (node (lf 46732801155093) (lf 125351037239368) (lf 46732801155093) (lf 46732801155093)) (node (lf 14161584323) (lf 7969759128750899150860) (lf 14161584323) (lf 14161584323)) (lf 2040053) (lf 10201137176)) (node (node (lf 1302683) (lf 134702523547656) (lf 1302683) (lf 1302683)) (node (lf 14698586323) (lf 108864000032838) (lf 14698586323) (lf 14698586323)) (lf 3178761) (lf 116560447045686)) (node (node (lf 59926403964941) (lf 1130507970812559392) (lf 59926403964941) (lf 59926403964941)) (lf 6510321755) (lf 3473749) (lf 837764095133827116))) (node (node (node (lf 79791760533807327459983364) (lf 1035927976699035702) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103916399648923) (lf 134704670769240) (lf 103916399648923) (lf 103916399648923)) (lf 109412288167125515646877738) (lf 837764092583575559)) (node (node (lf 48929945329673) (lf 1026937269984690260) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630279) (lf 6051252713483388846100) (lf 1630279) (lf 1630279)) (lf 2023655) (lf 819738699897421848)) (node (node (lf 11476967587) (lf 1130488178260787212) (lf 11476967587) (lf 11476967587)) (lf 9002984002601856041108) (lf 3522845) (lf 139650460008506)) (node (node (lf 3288719403) (lf 1130525563267301412) (lf 3288719403) (lf 3288719403)) (lf 17114587355) (lf 3391845) (lf 9150539918246993887276))) (node (node (node (lf 1155085) (lf 1144014369366818870) (lf 1155085) (lf 1155085)) (node (lf 11732696719070832476190) (lf 882780300735184904) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 958563) (lf 1116992772475125814)) (node (node (lf 101715631349897) (lf 9371972930014716657754) (lf 101715631349897) (lf 101715631349897)) (node (lf 57729259970569) (lf 972878684514615316) (lf 57729259970569) (lf 57729259970569)) (lf 1007723) (lf 9371927857734559154200)) (node (node (lf 125355399856260) (lf 1103472078591655956) (lf 125355399856260) (lf 125355399856260)) (lf 53332287332377) (lf 3211569) (lf 14630518874)) (node (node (lf 16040452267) (lf 1130514568553513002) (lf 16040452267) (lf 16040452267)) (lf 15504007363) (lf 3391859) (lf 100060390408244)))) (node (node (node (node (lf 1335435) (lf 1026937269984591924) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 138003608961118) (lf 12282388627) (lf 12282388627)) (lf 57731273252903) (lf 3383707)) (node (node (lf 3422773267) (lf 981901273039798344) (lf 3422773267) (lf 3422773267)) (node (lf 12685090977) (lf 828747003226963980) (lf 12685090977) (lf 12685090977)) (lf 2023603) (lf 1144034160575987719)) (node (node (lf 1279072873855795220) (lf 1103463281693196296) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 120959836651660) (lf 972878685319921696) (lf 120959836651660) (lf 120959836651660)) (lf 1148555360443678942) (lf 12482723892)) (node (node (lf 102816082649251) (lf 1130507970409906202) (lf 102816082649251) (lf 102816082649251)) (lf 104576584825608357357961242) (lf 3277119) (lf 1026915279751774252))) (node (node (node (lf 13221568645) (lf 1144039658134208564) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651925158) (lf 138001863475268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076870067985174806694) (lf 1138760)) (node (node (lf 83572884127876) (lf 139646433230920) (lf 83572884127876) (lf 83572884127876)) (node (lf 1613893) (lf 972878683977744396) (lf 1613893) (lf 1613893)) (lf 8121147495) (lf 125354526933016)) (node (node (lf 1826975) (lf 1130511267736879112) (lf 1826975) (lf 1826975)) (node (lf 1728659) (lf 891820485338775620) (lf 1728659) (lf 1728659)) (lf 3195149) (lf 126456051843126)) (node (node (lf 11068532857727317475340) (lf 1103500666699710496) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 794717) (lf 3391835) (lf 954857684640268332))) (node (node (node (lf 1122436) (lf 954863183674900534) (lf 1122436) (lf 1122436)) (node (lf 9224227824150620029082) (lf 138004682096744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1639370194860933164) (lf 94567328989228)) (node (node (lf 10268876937) (lf 1144030862041153620) (lf 10268876937) (lf 10268876937)) (node (lf 12027736546106405347334) (lf 7305631310497920057364) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 66528440295513) (lf 9371783742546483036184)) (node (node (lf 12013854883) (lf 1130496974353940492) (lf 12013854883) (lf 12013854883)) (lf 1777875) (lf 3211559) (lf 15301640264)) (node (node (lf 3154468903) (lf 138001058676774) (lf 3154468903) (lf 3154468903)) (lf 139652943790238) (lf 3539301) (lf 8486484153190006341676))) (node (node (node (lf 385055) (lf 1026922976333332538) (lf 385055) (lf 385055)) (node (lf 12819325087) (lf 5682263784414951669772) (lf 12819325087) (lf 12819325087)) (lf 974931) (lf 1035930178205564986)) (node (node (lf 3959644179) (lf 1144034160576118874) (lf 3959644179) (lf 3959644179)) (node (lf 58829979607107) (lf 6272613645666841002010) (lf 58829979607107) (lf 58829979607107)) (lf 2056411) (lf 1143997876692320280)) (node (node (lf 10846928735012479320070) (lf 1130500273425743892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 66526963769417) (lf 3391797) (lf 136354072559706)) (node (node (lf 8781505959783715651750) (lf 1130507971886301232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 59930430971941) (lf 3408249) (lf 1035927976698888244))))) (node (node (node (node (node (lf 286731) (lf 1116994970222805044) (lf 286731) (lf 286731)) (node (lf 167129056133136) (lf 1103500667773452336) (lf 167129056133136) (lf 167129056133136)) (lf 107598678076771388835266596) (lf 3539321)) (node (node (lf 1433739) (lf 8412697184591615311930) (lf 1433739) (lf 1433739)) (node (lf 17114325151) (lf 6493920523659648335884) (lf 17114325151) (lf 17114325151)) (lf 811091) (lf 125353654517832)) (node (node (lf 120409073901723) (lf 136347495776352) (lf 120409073901723) (lf 120409073901723)) (node (lf 14698504387) (lf 7969714100451206758426) (lf 14698504387) (lf 14698504387)) (lf 2056413) (lf 102266124582956)) (node (node (lf 126455515504802) (lf 1130512368053829652) (lf 126455515504802) (lf 126455515504802)) (lf 14564368537) (lf 3359031) (lf 126459138850916))) (node (node (node (lf 873787397950750852) (lf 119853210615860) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11363716796102272647188) (lf 1130514569895690302) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 131407143526599) (lf 10201686040)) (node (node (lf 1466515) (lf 1117009263874179144) (lf 1466515) (lf 1466515)) (node (lf 104465954111648) (lf 6272613637970259607564) (lf 104465954111648) (lf 104465954111648)) (lf 1859763) (lf 1117019160754192486)) (node (node (lf 4228112411) (lf 1130493675550572552) (lf 4228112411) (lf 4228112411)) (node (lf 7449731143) (lf 7969849215037097885734) (lf 7449731143) (lf 7449731143)) (lf 3187075) (lf 15301640244)) (node (node (lf 837765199679471754) (lf 1130525562596212762) (lf 837765199679471754) (lf 837765199679471754)) (lf 122610245001371) (lf 3227975) (lf 8412535047308448284716))) (node (node (node (lf 13221666949) (lf 837769591081353270) (lf 13221666949) (lf 13221666949)) (node (lf 136351858475160) (lf 134703462809670) (lf 136351858475160) (lf 136351858475160)) (lf 61030211084331) (lf 15435874315)) (node (node (lf 1302681) (lf 1144050653250650184) (lf 1302681) (lf 1302681)) (node (lf 15369543875) (lf 828747003763834900) (lf 15369543875) (lf 15369543875)) (lf 17114800375) (lf 7822194189957278826520)) (node (node (lf 10805829785) (lf 1130522262853320712) (lf 10805829785) (lf 10805829785)) (lf 102762974726248130400632852) (lf 3211535) (lf 116560715481146)) (node (node (lf 103915460010125) (lf 1130500274499485732) (lf 103915460010125) (lf 103915460010125)) (lf 1826911) (lf 3318163) (lf 94565114118188))) (node (node (node (lf 221195) (lf 100062672453686) (lf 221195) (lf 221195)) (node (lf 12685107373) (lf 5903624711100845686792) (lf 12685107373) (lf 12685107373)) (lf 13503584176538181550126) (lf 9328918580)) (node (node (lf 14563942553) (lf 1117009263874359380) (lf 14563942553) (lf 14563942553)) (node (lf 57729259987013) (lf 8781370836397368541204) (lf 57729259987013) (lf 57729259987013)) (lf 136905775325369) (lf 1143997876692123672)) (node (node (lf 55528894341157) (lf 1130512367516958732) (lf 55528894341157) (lf 55528894341157)) (lf 2023641) (lf 3162411) (lf 119860995244116)) (node (node (lf 7449600047) (lf 1130525563401519142) (lf 7449600047) (lf 7449600047)) (lf 1859683) (lf 3342701) (lf 1116987273641721900)))) (node (node (node (node (lf 548899) (lf 125351037042740) (lf 548899) (lf 548899)) (node (lf 1450157) (lf 138000521297968) (lf 1450157) (lf 1450157)) (lf 1099004218327990436) (lf 3391869)) (node (node (lf 2214731789) (lf 1026922976333529146) (lf 2214731789) (lf 2214731789)) (node (lf 140200551833759) (lf 7305577262904345001996) (lf 140200551833759) (lf 140200551833759)) (lf 2023669) (lf 1026937272601968724)) (node (node (lf 981886983751221386) (lf 9372063007504822370404) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1663117) (lf 891813891624452122) (lf 1663117) (lf 1663117)) (lf 1810621) (lf 11543511084)) (node (node (lf 58827831877675) (lf 1130534358286712852) (lf 58827831877675) (lf 58827831877675)) (lf 1794139) (lf 3359035) (lf 136354877866086))) (node (node (node (lf 2483101701) (lf 125351037239348) (lf 2483101701) (lf 2483101701)) (node (lf 65425170161703) (lf 1103490773510832196) (lf 65425170161703) (lf 65425170161703)) (lf 131407143297191) (lf 1026904287253135384)) (node (node (lf 1220629) (lf 1035947767908483144) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 7453205258689818394636) (lf 5033746499) (lf 5033746499)) (lf 958565) (lf 10200973336)) (node (node (lf 1319071) (lf 1130496974085505032) (lf 1319071) (lf 1319071)) (node (lf 6107586627) (lf 972870984980430890) (lf 6107586627) (lf 6107586627)) (lf 3449251) (lf 17046683700)) (node (node (lf 59926672416811) (lf 1130496975696117792) (lf 59926672416811) (lf 59926672416811)) (lf 9224362949183415074970) (lf 3375445) (lf 9371765739143089799212))) (node (node (node (lf 581639) (lf 981884780365283382) (lf 581639) (lf 581639)) (node (lf 11585104751532957909018) (lf 1130525565817438282) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 109412288176133265261609034) (lf 17046790270)) (node (node (lf 1499295) (lf 981901274113589332) (lf 1499295) (lf 1499295)) (node (lf 15369543813) (lf 7453178241490100633620) (lf 15369543813) (lf 15369543813)) (lf 17114783975) (lf 83569326587928)) (node (node (lf 2885984291) (lf 1130534357481406472) (lf 2885984291) (lf 2885984291)) (lf 119311307415701) (lf 3408153) (lf 126456320278586)) (node (node (lf 846771849111306380) (lf 1130512369127571492) (lf 846771849111306380) (lf 846771849111306380)) (lf 105785658228184424664121374) (lf 3490145) (lf 8412670155297269645356))) (node (node (node (lf 1269899) (lf 9150611981338590085174) (lf 1269899) (lf 1269899)) (node (lf 34638576148511) (lf 101164197412872) (lf 34638576148511) (lf 34638576148511)) (lf 139654017630382) (lf 981884783653765174)) (node (node (lf 101715631349909) (lf 1144034160576036954) (lf 101715631349909) (lf 101715631349909)) (node (lf 57729259986953) (lf 7969759133148945661972) (lf 57729259986953) (lf 57729259986953)) (lf 136905573990584) (lf 954846691000483864)) (node (node (lf 94569074278532) (lf 1130534357749841932) (lf 94569074278532) (lf 94569074278532)) (lf 1777753) (lf 3457325) (lf 14227947604)) (node (node (lf 16040468655) (lf 1130507971483648042) (lf 16040468655) (lf 16040468655)) (lf 15504023779) (lf 3342703) (lf 1116987273641803820)))) (node (node (node (node (lf 1335429) (lf 139646433034292) (lf 1335429) (lf 1335429)) (node (lf 3959873587) (lf 138001998348358) (lf 3959873587) (lf 3959873587)) (lf 61029942616135) (lf 3506557)) (node (node (lf 3288604689) (lf 9371981919621785370682) (lf 3288604689) (lf 3288604689)) (node (lf 12819308705) (lf 666609717644263436) (lf 12819308705) (lf 12819308705)) (lf 2007219) (lf 1035947770391609434)) (node (node (lf 1812111373) (lf 138004682154094) (lf 1812111373) (lf 1812111373)) (node (lf 1613965) (lf 7969849208440028119066) (lf 1613965) (lf 1613965)) (lf 14093884496544902529118) (lf 136350985551916)) (node (node (lf 90068884532267570048622602) (lf 1130496975293464602) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 52232909840411) (lf 3506491) (lf 94562832252972))) (node (node (node (lf 9463472261) (lf 139646433230900) (lf 9463472261) (lf 9463472261)) (node (lf 12416639143) (lf 1130522266879852612) (lf 12416639143) (lf 12416639143)) (lf 1071983720075411622) (lf 1138740)) (node (node (lf 5704687637) (lf 126450683084872) (lf 5704687637) (lf 5704687637)) (node (lf 15235326147) (lf 765688909446594572) (lf 15235326147) (lf 15235326147)) (lf 2007269) (lf 116558433779736)) (node (node (lf 12819095707) (lf 138001058430984) (lf 12819095707) (lf 12819095707)) (node (lf 14295916739) (lf 118759604682840) (lf 14295916739) (lf 14295916739)) (lf 3227913) (lf 119858981978166)) (node (node (lf 26941055082509) (lf 1130511269347491872) (lf 26941055082509) (lf 26941055082509)) (lf 6241869909) (lf 3490133) (lf 837764095804915756))) (node (node (node (lf 9740205138888510980100) (lf 954863183003811894) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103916399583387) (lf 134705073422430) (lf 103916399583387) (lf 103916399583387)) (lf 7315742821) (lf 94562832187399)) (node (node (lf 48930482233353) (lf 1035944469373648980) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027628456416746422278) (lf 6272613642368306118676) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 16577781943) (lf 8043600154838469885976)) (node (node (lf 12013838499) (lf 1130491476795719692) (lf 12013838499) (lf 12013838499)) (lf 9003002017000365523092) (lf 3244321) (lf 14227767368)) (node (node (lf 3288719399) (lf 1130534359360454692) (lf 3288719399) (lf 3288719399)) (lf 14967070879) (lf 3424613) (lf 9371900847131911159852))) (node (node (node (lf 9887652990688889487364) (lf 954865381221662778) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96114251522628260181950494) (lf 7969885227341442498568) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 958547) (lf 102263910105146)) (node (node (lf 119309428072601) (lf 1035947768177016922) (lf 119309428072601) (lf 119309428072601)) (node (lf 57730333745161) (lf 7969849205141493235732) (lf 57730333745161) (lf 57730333745161)) (lf 1007707) (lf 1026904284635856920)) (node (node (lf 1026915284114751620) (lf 738671711003901972) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 66526426865737) (lf 3244337) (lf 125358956118106)) (node (node (lf 12819226791) (lf 1130525563669954602) (lf 12819226791) (lf 12819226791)) (lf 15504007331) (lf 3424627) (lf 954863182198259764)))) (node (node (node (node (lf 1597579) (lf 1035944469373550644) (lf 1597579) (lf 1597579)) (node (lf 12550824099) (lf 16443179112) (lf 12550824099) (lf 12550824099)) (lf 61029808365607) (lf 3408255)) (node (node (lf 5570256915) (lf 116554675683400) (lf 5570256915) (lf 5570256915)) (node (lf 12416589985) (lf 7010456379322219577356) (lf 12416589985) (lf 12416589985)) (lf 2056419) (lf 1144034161448697946)) (node (node (lf 1302559) (lf 1130484879457419272) (lf 1302559) (lf 1302559)) (node (lf 5302214727) (lf 828755800930730020) (lf 5302214727) (lf 5302214727)) (lf 1148555360443678910) (lf 589876)) (node (node (lf 6862972516324592599178) (lf 1130511268944838682) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 104576584825608357357895706) (lf 3350935) (lf 94565113954348))) (node (node (node (lf 10000375941) (lf 1117019159478976564) (lf 10000375941) (lf 10000375941)) (node (lf 12416639129) (lf 1130534361507938372) (lf 12416639129) (lf 12416639129)) (lf 66527500755045) (lf 14228217940)) (node (node (lf 116558434312338) (lf 125351439925320) (lf 116558434312338) (lf 116558434312338)) (node (lf 55531042054213) (lf 7969849200743446724620) (lf 55531042054213) (lf 55531042054213)) (lf 8121147447) (lf 126454038577176)) (node (node (lf 14966841503) (lf 1103490769484300296) (lf 14966841503) (lf 14966841503)) (node (lf 51133264076869) (lf 972885278631592004) (lf 51133264076869) (lf 51133264076869)) (lf 3244301) (lf 12214681654)) (node (node (lf 97318390292645) (lf 1130525562998865952) (lf 97318390292645) (lf 97318390292645)) (lf 761941) (lf 3440987) (lf 981879282807144492))) (node (node (node (lf 10201669764) (lf 8412697182392592056374) (lf 10201669764) (lf 10201669764)) (node (lf 9224227824150619963546) (lf 5460866824533992112136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1957999) (lf 1144008872681259052)) (node (node (lf 12416393365) (lf 1026937270387376212) (lf 12416393365) (lf 12416393365)) (node (lf 12027736546106338197510) (lf 7453205263087864905748) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13872496543863466164312) (lf 954846689523990552)) (node (node (lf 15235080355) (lf 1130500272888872972) (lf 15235080355) (lf 15235080355)) (lf 14967054535) (lf 3227943) (lf 15435874376)) (node (node (lf 4228243499) (lf 1130507971215212582) (lf 4228243499) (lf 4228243499)) (lf 53332690018337) (lf 3359083) (lf 981879283881033772))) (node (node (node (lf 647199) (lf 1035930175722291258) (lf 647199) (lf 647199)) (node (lf 17114325179) (lf 5903624713299868942348) (lf 17114325179) (lf 17114325179)) (lf 974899) (lf 102261695397895)) (node (node (lf 6107389979) (lf 1035953265466703968) (lf 6107389979) (lf 6107389979)) (node (lf 12175256455500754599946) (lf 828750302701420570) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2056379) (lf 9371972893730832941080)) (node (node (lf 10847144907794593103878) (lf 134702523645972) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 53332287234073) (lf 3424565) (lf 139652607492186)) (node (node (lf 1450033) (lf 1130511270421233712) (lf 1450033) (lf 1450033)) (lf 57731139018789) (lf 3424633) (lf 1144014369366392884))))))
set_option maxRecDepth 524288 in
private def p20951 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf3608083cd134d2e8627e84fb16a503e607c81ff02622faa4b9c3250642303a4b8c4fb09fe04ec61340f983fe03e44bc4633810a2e820bdc97302f6254c089895482f7046c08a897081f3141c24884a1182e0a5c0bd8bc301f203c41a98baf0c66024404b8956980f12cc606463397661c2c3198703016e25ea5e1c17b182e0a5c28384910942016c01c803d17860d5c04b86ad176618cc38580b312f505ee60b81fb09f613fc0bd813b047e0a420bdc17b17fb04ec612463383f6075c02684fb08de104c5b58bec82f7008c00d8c1703f60a5c6038c2903ae05ec0268bb309fa13ec38687150c662e9c17d846f0612104c5fe89f49853305c0fd84fb09fe047c613c2350521309611a80d0981b08546064c23887a2db45fe4c1783fe11ca4accc1712b22572610c4fd13ea2db44f94c1f809a076c293c0830a8a149c2b982068a4b01c40f984ff034606a42924c1d83b6081a60dc5f90abd306604a809112352e4621a8b90982f06dc0d689c49787005401b8039178625ce4ab8973022e264260ac0e900b5304e089897a9823155c29bc5f90a6d25e65ed813b176208d414b8995135a304406880df12f130465d88995135a02844bcc11312f1303e4f28b6d13c530361118b81049d302e30e858e981313f45b6830f12cd301e04b809512452f7e2598223171a1382101c56917be080a4acc1ab12b130164f2842514813006187895a969f08ac5d5453389fa26544d1842516da2682295c48d0a0a2d3c2f9451b8a66146a294c06b0a5601341b589f7025214a45d3452b812e025404889af125e30044ae452986d627dc1cb812900d601340d4852901060254048892f175e2572294c06b009a151c2a485290a5616b42af817f001e0bfa601c60b0ad130060718ba897af2f5c2af4bff809a2fb25fec9e512862fb404a8b6a97f71514304853a97f302440db8202975f01b45d74bd186460c9c520452d8ab6158c293852d0a6a16a45e84bf78a562fd62a4808297e7020c2a285490a4e14ac29a85a717a32f4402b4bf18bf2169a5f7c9bf052e28725f6c15102fd2fae28482a897d313f4191832717cf28145b68a0297cb1134157839706092f865b68a4497b72f6c2848be105512f8e4d08b6d13452f860fb84ff09f604c407e453d8a7a2f7e305857497bb01cc0454bdb83ee13fc27d823302760a425ecc115135d2f5e2fc854897ab14b42bc4bd1800a0b625dec06700d2265a5ddc06d17412ebe01b8078974b020c5d285348e9f13fc27d818f0eaa11843a74b9189f61c5438c84610e25004628484ff17222f44036801102f207dc5dd81c902b6069a0bcc01113ae27a40a6804d172206a428484ff09f605e403d807d023e2ebc4e18299142207240f98291144308ac5ea417982f22eec5084179802227a45e8806d172206a428484ff03fe07240f981a700422f0c4d580671442149404b8178944307cc5e8806d173e022c09f8a5a8a4b075c156c04d174d004609d84ff09f600440e1c1f701fb08ec148401197a22e440e28a111442253c04a81c313f227a40a8804d176226ac0ea8069035208042b98527062e0c3c2928567147e294c0c98031055a03f40084b9b977a156a510cbd1176226ac0208a2100b62d640788b9b13852f561008b6902f92f4e304855a97a32e445dd8bca979f182c2a84bcb8a1213fc0e681d100e207cc5e54bcd83a22f2e0aa81a6979318242d24bc781061544305854697232e445104ba397460454036896e97232e4414a8a1097232ecc4fc8b910356275c0d6896f00822f160368078978704dc5ca4bc1808201e25dfc0a101a12ef6304853497770a545104bb389fe01c45d94bb980e60c225dbc52d0ac52ea601b805a8bc318442f04b9189fe1c1c31a84fd0e1a04ec5d48b90976b158c041852d0a992ea627f84fd17512ece0f981a282f3270c14b8a2082e305c400b8178976313fc27e8bac975f047c27f84fd024226ac5d6c06f17512eae0a8817c975302940884ba78402020c2b98ba58c1215125d1c113022a263c4b78ba1807e01e25cfc4fd064a0c845ceca4b16da294a5cdc113131d2e660a98184869f0d3c0604b97807a0172299c61b0a6618363068504972b13fc27e8b9380de04425c8c0ff13551636234851e8a6314c42c64b819702163a0aec15d02be12aa5c7c0ff02392e1625d8b84971b17f42bec6110af92e2e10d80269713130c28d45878c3a161a5c3c5b10c22172a5c2c4f30a352e0e30d8b818c3a15ea5aec2250aff14145ae857e96ff12b42714b7d878614422fbc5f70919154e2a985b38c0216ca5bdc4fb098e147a2ddc5af0b1718742dd44e9896a13a2297c52f0b1608c25bcc4ff04ba097c10f81a096ef154c5bac6010afd2dce106808a8b9b058c0fa81a0866307c40d042c1865a0cc416080110b46182429243e187c217fc30085cc96e309745b3807102aa07cc0d04b6f84fe09725b6c07305720c225b5c20316d3156c304857284c313fc133826096cf13fc1304b6589f62d8e134851096c313541714b5f8a0a175c5aec6010c2505660ab815909552d6e26584e896b303d402d44ef896a13ba5abc943072e25225aac2b105c52d4e09983dc96a314142dd8b4f8c3a18325a6c4ad09c210145a5c5fd0bab18442ea4b498bf62d1e30e861a815b02b40864b4583f206125a1c4ad097e138a26fc4ad09bd) (ReplayFast.packedGroup 6 0x30f615582b3187a0b5a63dcb6d149d06be0d7852a97a32f44525831f14a5317e09e8a28935b15140414973861e289a4adc1410549060663781d913dd05a65f5811f009604f4097895b030226544d689e712e6019c04980830a8a18242b98169040e276a0b4c47102d106060448169025e04f4042804b09fe06044df809308e2282c63e814b02a2069c4fb418192b6022427d816908de104c0978beb023e021402584fd09fe06044c8809317c630a40d3802502960c245da806b134530a65de899702a22ed25f1c4fd06420c945f1418192b6022427d816908de104c097811f009613f40338181185230b45da8321064a317a616c09508e226c2614c089010a13fc0a5815118f506060338c2912b6022427d816908de104c08f8085009613f424f849909fe024c21c82d516da30b40a5800b000605440d38c2106420e5c04185450a8e15242a586090c1617e42f585350aa2157c2e28053020606041388143079d30b65da817f0642156c30484710ae6081c5024c2992b6022427d816908de104c097813b027a047c0258c2d136a30a4514806701262ed4632c4fd06420c945138b9f96da28924adc089025e04ec4ad81e303ae077461689b513de32544fe495b811204bc09d8beb132a26b44ef81df03b227644ed81c112b505a609d81690ab315640f281e713bd15664f481e3145905a6641812f027604f45f5811f0112021402584ff18ca27a44d589c3145a296c5cf80670106151430485350ab2321c4fc81a70346052c0aa81a913ae00bc5da805702d2110452e4c8797d626ac033811f00962e7c04185470c1615a41258151032606a45d14c65990604ec09e8beb09fa321c4f38a29134e322c4fb824b18ca0c8c1938be197c2293a632cc8b13ee05445f589a700ce047c042804b09fa020c2a385490c1617e42b485a7033211345278b6d0612291415582b3084a319451c4c8b97d6269c033811f0112021402584fd09fe069c012814b0612293c1918bb5082610941718a44990f04bc09d8509054a0ca46418beb023e021402584fd190e138c4ca8c8b177a265c5e18083089a2db418485490a66268415582b30bf2267c2d38c6499172fac08f8089010a012c27f81a7038200940a5895500ca2ed4209842505c62682643c329190604bc09d811f0096019c04185490a9617e42f585a70b8a321c6458c91136a323c4dd4c918652320c08f804b00ce020c2a485f90b4e321c645854b0bd6171409d8089192e1454648839713ea070408a8968992f02244f78c958382324e08a89609923047c1e94c8f8a2a0e5c1e94c8d89fa13ec4f789f50a2a0e5c47c4c8b8112021402584fd09fe0be4184802505560acc0d389f113b232246104c878652320c08f804b00ce020c2a585eb0b3a15242fc85a70a8e182c2d6812f0276021427e8c8716da0c2415582b3061e322c4ad8c8d022a259a646c04b084a0b64174811512c5322e02589ad137226dc644c42518c9321e0338329023e321c5138397060711341814c8789fa13c427d84ff0a2a092c446827711320e5c1ca83910896111c4f28913045f08bc116852a990313f427f8c8113693216226888a990704bc09d813d17d6022427e84ff012602540468991136a26fc4e189b112ae070418789af190326ec125844d072e222a5dacbb502fd31fe22689ee98fb075c04484fb08de104c0bf8b6996d2081a63dc1a7135d17d630885f5091931e60d4819281e7011407980bc984f309c4cc4c77809600bc0294c75841e0a92614c089010a13fc0a58151185131ce08a895c98e327e462689d698df077c0ea89fc98db022427d831f0646291452d842f885e11ba635c44d149d31a6025803105ea01524b9c4fd12e5319e0f389f898cb0ba416c4c638826061a630c329173d2f5e5eb818098bf26ec5b689b898bb17ac2ce456d8a9a064c2e3856c98b7316c4d54c4d82aa313262dc24b13f131660aa81cc98af07a44ec4c5581422ff22d5c59f0b55070603684ff0382068a5fdcbfb0105314e0aa816e98a327ac12589fc989f01c461f4c4d89fe01c40df81a49897083c0e64c49822e25824adc11512b514fe29b853e988f01a40c94c33895a30ca622c50909fe07440e78c4383d2069a61fc4ff187d164630885909783011405e4205835208120e2c06d038a2f02620c299133130fe0ad81f1034d30f6174899e9877138461cc5050bfa18443074c378a12037c06d82a2986b11c41524c33897613822dec6110b791e0e22f84728bff18042ff458f8a9a020a271c72b0f0613fc3a884b3042a138c618822501ca30d2271cc3109f61e5427f875109e215ec30e858f17221cfc2c285a10c0e12cc120823f0f261b0425d84e28f0713fc3a884fb0f2a1424619826b04e21cfc1518241047e1e4c39586c1095a12ec10a8c35044a16142d0860709c7138c1c08782986b02c43604c33985a30c411a84ff0ea213ec3ca84f10e7e085c26182310b1218442c8824e98632fac4cd45b18c2216c2617c4b3042a0892616cbeb133930ae28482a49853069c4f74c27852a266a2bac1990ad2182c2ba8206984b08541114c17944e0c8c5164c0f85ea00c402b4c0d87d210fc5a64beb826a2ec25c8c21704e2093a30dc61d0c362e1207cc1ff093e126407c801117b62e425e1c997089a268a5d7c0e300b52d5e5ab892081f303e40fd86350115)) (q (ReplayFast.packedGroup 6 0x3540f58a05012a020c2a585eb0b3a09d206ac1af072e294c28a868113ea092c11d81d318c204a40338169009613ec27f89e5146205441178083012626ec1c8822b1432039436e80d106ca028452680d513110e4602582770b3617e42af817c845f0e5c4f284fb0a2a13fc12588990896111c4898391072a04a4278854b0bd6167411782768d0306bc6308067025208ec0e9804b072e07a45028095010e30fc4f28a5303e6289c28a868108322942340c0830a9a171c2f68466847706bc1cb8a5307220e54630812900ce05a402584fb09fe28ac4fa81e10d02289c1488a3d0106151c2a4854b0c1617e42f585690abe167411d89e0947b024c04a8c2d13751a064fa84fb09fe092c28a8681011528c6529849f093213ec27f8a30945706bc1cb8a5318c204a40338a2b012a023450281c112d128ce4f28c1f140928c621e8c05112d27860f0816909f613fc4f28a31144e0a4411589e0946327940a881e1122604a403384f1049614540c9819904ee1164225822e9457012c27f8071187e069c4f28025029607945da841305c630124f0c04b1755220e0698575845603420d7c06702d2012c27e80ff035e15d40398b6d139e0c2452289f7056628e401882e9061e25b40468bdd03a607bc0fc8a0b13ce06b40a8819300ae14dc2b54575835e03fc033804b149e220c0e981ef03f207ec0fa8a0b13ce28a44fb809502a2049c4f08a4514560bec2ba4a2b8096020c5da8545082618245aa85351472303c52c49e1863e2ed420e8a58910703fc0b484ff0c76022a2bcc095063e322a2b3cb69175506be03381290af2074c0f781f903f606bc63189fd13be31ac51541af8af20e441ca8397025203fc03384fd035e2db418588830ace28c417a8a488acf0bbc1748a3c882b012c1928bf70829106e04a808d12bd105602585a70abe0b641748bed13c1065e1cb812900ce012c0e28c2113e202340158325032d06be0fa81f903de074c02584f1122627d450289e5012a05442358a5118d629045aa8a3300620bd402b85350c12156c2b38bed02fa064c20d8415045a06ba635c095064a1074645419785d2065c0414c3785d22fca2bcc3970252019c0b4804b09f611bc238841317ca2f744fa8a05012a075410385770af217e42e3855f0a9a2fb404189e5064a10bc520488389f613fc44183c910f530b614c8a0497cb01c40454ba3801a0b5a4e7c4ff00e207d40d3802509fa0c224e2c49f093213ec0388c3f03ea263621c846e832f152429b805682d32fac0cb8095011a05a44cc8955061e11c464d4973885e11c45014169825e05a24b3c30f12d91bd6187896e84e728a44b0839712e507164fb895d072e0c3c4fa4169832e025404989b102d20a544d94169832e024c0468957061e05a462789af038a270c640813d137d07160cb80931859065e0b48beb011213f4139819713422db42178c9a832f04bc09e8169189e065c648808904e6259c00881e1190e0a544f64197992205a46438273131a065c5f58c4f177a047c02580830276152c2f585c50a8e182c2d685690aa22ef408f84fd079e1bd40e289b9944a2db41818a26838b13f427d84ff04960714446888b16da26de28a8c6a8deb270c5168ba3049606a4081800b03250f3e27e84fb13de26bc4e289f713f214541e78143186e1bd20cbc12f032d0c0622682fd0601261e62789f3085e258a4b3c96703be0784512842f1459259e62789ef13e610bc4db4197827a065a4b1cc21064627e2319c9b717c907164dc8113022a261c4b381c50c66258c4e7419782d2321c1398197131b13f42388c61148a31b463d419782d2313c1398c130276318c0ef824b17d62ef408f804b09fa020c2a3854b0c1617ac2b4859d192231cc5228a5b137e2db40898115149e26344b6844d0c6606a40cb4c7398c6077c1258397173a145413a4b9d89fa2e72631c4fd144a28a45b68397144d304e610839713ed09ce5f58169189e2ef408f804b1922325c13989ab132e304c0f0808297cb27bc0f08a2c84e709cc64b8c9117d605a46278bbd023e012c09d8c5f13de28b40f080830a8e182c2d68c6317ca289a631cbeb02d2313c5de8c97023e012c1398c91145a27bc0f080830112021427e830918c60acc51143d38a2a0f4a633c51504ed304e64b8c9102d22fac044808509fa326c1848c630566267a4e2cc13135d258e0a78c7884e72fac0b48c4f177a325c08f804b192226dc041854b0bd617144b18c9b04e627e44fa8c6718e615143048535190e05a4627804b038a2714017831713e23276174805684e732444b18c9b04962fac0b48c4f177a325c08f804b136e020c2a585eb0b3a0b54044849f093210cc0c5822b04e5326e0b48c4f17d632662718bc313550c16226830498e705a462789af17d631cc4cb4c67823e04cc64789f6936f077c6334963992e32445f58169189e2ef408f8089010a012c27e830906160c3c4b189f913e2079c631808292c7325c5f58169189e2ef408f80890096077c0418c63133e258c08a812f136d318e2a485f90b4e0aac012804b05d2318c16c4c9799220b545f58327064a2f444d58a5b061e04cc64ac96f022a270a648c471190d287614a8a1c885f13ec21742fd83be092c006800f02060bf40cc4c8b85de2fce0258bf2990f05a45ed8509025e0a92641c1ab040131f616b82e9147d) (q (ReplayFast.packedGroup 6 0x10f434b88f71112022c0f489ef0416063c3ee409d80ea05a404e817309fa11c46308a5b064e0c8c63d8914813b05cc03a816909fa13ec27f8471013a279c4f48515111a1a7c045824b18ad02760938067009611c42ac80830a9617ac2e2807509fa13ec27f809d05aa2db408c82ff0496222c4db888c85ff05a404f812700ea0f4a08cc12700ce012c04185470c1616b42b4855100ea08b417e8b9c813b156403a816909fa127c24c84fb09fe10f448a809d084a222447c824b0a2a027e48989f6813b151c30585690aa2049c03a806709fa13c427d84ff14b6245c116824b02a2222c446810303262224289809b013e02740d48459084214ac4c78119177625ba17ec2fd05fd255e5d18102922b13f427d84ff148a292c28a888d049627cc489c1e917c91d5602580830a8a182429a805700062ed237ac5150efd1b764b081c113dd1a060cb84fb03f613f42848b5312e20aa22f6c36b1449168e27e84fb16a626d22cec4fb09fe048407e89b48aeb13f45dc41db83b607944ed454d89fa13ec5a989b088cf13f427d8b53135e07044ab444b93f207044b74399893e126427d8398860315442b485ad0601111e0fc8bdc885f0bb41748a36884707e4217441f9822051220ac36b14810f365a982a48603049c0338300873307bc4c6439589fa13ec1878b5305bb2f644ae4205840a06920dcc2af0096020c2a485f90b4e06e2161c36b13e501d60b98074845b15242fc855f0a8a182429a89f900e230fc4f4826b0ab205a402584ff18e207a40a68c77034e05f406980210ae9035616a831f01a907860ec81e313b506be0fa8be482e713f427d816907b903564e289f480eb13f40d7807501aa2db45228173058608ec51481e102422fba0f0ca5b045a07841938067009605442128bb484770b0c033812704750b0e04689668477296c0f084fd16da2914193804b01061514304853b0476282c18781c312d908ee27e8b6d0586296c522832703c2012c04185490bf2169c11d8a5b148a0c9c02589e7084a0b720b9c1af00ea296c27e80d516da2914193807300ce27dc61f89e703ca10941ca81731452049c1cc439580ea27dc06a8095072a07a45054399858613f45b68bf314890b0e27e8b6d148a0ba41858a3881ab06bc03a8a5b02d2293c06a8093012a02344df8a0b12da0a640368a29038227dc226824b05860e4e0f5808a8587296c4f382c308322962161c49f093213fc21a889484e7279c52d849f093213fc522843d038b109444a41c183d2070206ac1af00ea296c527832301aa28a40b989f7089a0714116c9e7143a2f6a0e2c1af00ea296c03380fb09f613fc50e8a0b0f2a307c1e6875082e7019c0b4804b09f613fc0388c3f03e62ecc4f381a7052206a40f2814b045605f42b1855b0b8e18242a68573010608040908a0b053226fa06ac1af00ea296c19180670096049c0f380830a8e182c2a885690b5a0354627830113ed03560d7807514b60c8c03381270096079c04185470c1615a44f380d513ee113412581510331035603a89e7035e296c1918067024e012c0f3808307260e6406a8173141506e621282de82e701c40f380830a9217e42af891509e213fc5d381a9034a052c0aa8bb502fa2754211841f045a06e429540d580e21514304853b00ea019c27f81e90382068c4b681a904e901d60d7816901aa01d40b981c50586023413981f717b90b0e03a81af01aa05cc0e2819703c2318409480670096020c2a286090a760b0c5ed89fd038609ca161c0d502e608ee0b481eb17b90716094806704960e540f5868100e613f41ca8309004a07ac0ef8c610096020c0e2854b0a9a14542f585c70b3a17b413b84670456104c0c441c598c2077c02580830a8a182429d8a110dea070e0d6827482e701d406a81af088e07140b9808d04e607b43404173835e035403a8447038a065c03984fd06120acc15581d316da318409480670096020c2a485f90b4e08ec0f68173082a10940e1423b835e065c0258c6313be322451141c580e613f418482b30556074c24c8b6d093e10f4630812900ce012c27d84ff04960714041808d18121bd428a8897084a30020e2c4fb09fe071428a8754838b15242fc85a718c2012c63e8a4a838725e44ee4173832e278c60f8a0280eb05a427d84ff00ea05cc62781c313dd05ce0d78075032e03540398c610252019c27e8173038a074c0f981e90612318c4ef89fd0566109404a8c37144507160b980d509fa01cc27f8390832f00445164173835e27e44ec81e501aa01cc27e83090566065a03ac0d500e606bc630812900ce012c28484fd088e074c184802500320aac159823b189e07ac60989f113d600c41748095038a020c03a8545039a182429d85a300ee0b0c4ac83fb02e508ee06a844703a608ec0f4844b0d030c3c20d444b835e126427e80d516da01cc18482b300463184094806701f605a402584a1010615142a586090bd614d42ce844b0a2a0c3c07f827704560db406880e701c205ea225c04b149628fc0188c9c847706bc11d89f8888f03541cac07302d2022a1c8c1a7004a0c2213ac02b00ed08ee28a81af093213f406a8b6d093e10f427d84ff1826276421280ff112d03561cb81af18c204a40338a530476035451381f703da28f451940d5872e1a044fa823b03a606bc5298c610252019c025824b0a2a) (ReplayFast.packedGroup 6 0x2f0a0edc9f9084a27620e1c1e313b105e620e89a8813f108c5d889a081032f2429a407582562fac4d3400b82d213f403a800b012a020404f841b00da0c3c51e81730b4a00420b9c1fb0115027e040800b012613c204ec4ff0475020604e80750016023404084fd013e25840cb830f08c6289a06ac9df032e13f424f8499087a289421288f6813f13fc27e8075060a027603a800b012a020404984fd09f602742a689fd14221bd4505409d8016023436e800b011a024c2338081089605a403a84fd09f61bd404f40818016025403a816909fa13fc2388179060a27f2005c07502d20274005808101aa05cc0088bdb03b60c9c21082fd12c505ce0e180d5801605cc06a8c650bda28a2182c24b0e91035606a824b09fe01d411dc4fd0e9105ce11d80d500160c7c19281731452289c2d1830f192505ce0058325063e027403a824b02e6063428484fd09fe293c18781cd12da0bfe0d687b284770274005850909fa13ec11d87dd06420f34505423b80160274192817314150356005809d0a1213f427d80d518c208ec1938323079a0b0e27e8be08477142427e84fb079a296a0edcbe9142103560058169035e0354610832102e627da06ac32501aa0e544fb4179835e27aa005c09d00ea076c005823b00222f6c0bc82c305fb012c02884fd093e126427d84ff0e921dfc3bd8461031e1134611877885870274005823b17b605e400881db00ea05a427e849f093213ec21089d90efe1dec2308779087a0b542948c208477002c0e1c07502d213f40fd86410115026e27f800d83f60a44115804b0acd002e0ed809d00ea019c02584fd069e0bfc62781810106151c30585510ad216b417e823b001a002c4dc8196801706041a7806709fa13fc125888b0cf6040c005809b032606a40d681ab18120b0c295844d082a1a5a006c23b05fa0d3c033804b03b6027417f8c4f0302020c2a3860b0b5a1514304853b00ea00340cb8305144e0c3c0e18960801b08ec17e834f00ce012c0ed809d05fe313c0c080830a9217e42d385470c1615a42a8807509fa13ec27f824b1116223433d8103001a002c04d8193035206b40d582c308c20b7a161c98f12de275c022807884770bf41a780670096076c04e82ff189e0604041854b0bd617144f7823b13f201d416183d30d2d08ee17f8c4f13de0bf44fc834f00ce012c0ed809d0302020c2a585eb0b8a151c30585ad00ea142427e84fb054a2d4c1e9823a85ff0bf41a780670096156404185450c1215cc10381da85fb0d3c04e82fd02d20bfc0d789ee85ff0d3c0ed81d905fd0d3e09381210b46144a17ecc6f05fe076e04e807502d213f40ed82fd14220d3c3ee85a5884227ac231c44d0ef510860f98be4869f2f6c4ed8a1109fa127c24c82d5084a10f43bc42fd83b609ac04e806702d2012c27d84ff08be07ec5f2829108de27ac115841305fa25cc4ed868103ba282c094842085fb05a40fd84fb08de13fc148849f09320b5421c823313f5076e04e8067009627f409382fd1422079c041854b0bd617140ed8a0313fa2844093807506d60f4c50541db813a27f4093806700960bf450881e70106151c30585ad00ea05a427e84fb069e313c4f581db12cd0d3e0b985a485fb02744fe812705fa313c0fc897313d6118c1778a0e85fb02744fe812700ea019c0b4804b03c2020c2a3860b0aa215a42d6834f0fba06bc17e89ea869f02744fe812700ea019c16a89c513d63144231810305da0ba404c809b141227fc4be80e1008e0d3a3eec4fd17cd169616a8499093e10f427e84fb13fa276c5088a0b0b3b145421288f888c7019c025809d18de020c2a485f90b4e151c3058551031a01d4628895685ff019c116c04b0a4d076e4fe852b142105e62ac81db02f103f602b85350c12169416b409d80ea05a427e84fb03fe02740f580fd045a261c4b982ff032e022c34f84630d310bfe03a81690fb908b60f582d517ba11c45e840fd813a07ac0b480fd024e167414c8ba10a2503f604e81eb02d213ec27f80fd045a02740f58c4f03fe01d40b4897305fe24543ee891685ff065c5ee82ff01151f7627e84ff0fb9245e27e84fb13f227bc28a869f011514ae27e84fb09fe092c28a888c845b02740f5816909f613fc07e809d03d6313c03a806702d2012c23886330106151c30585ad122e08b4295496787ba08ea116c0670096027462781eb08e218cc041807502d213f427f87dd0459245e4f7819717ba0c1451342ff85fe289a48ac1eb189e01d40b484fd09fe1a5c16187dd849619ec045469789fa13fc52289f714b62db41258c85149d14ae2a3860b0b5a02746278173047701d40338a5b13ee08ec5278305855e0c12116c54b0bd6171403a83d30459144e09381291451027604e81ed02d201d427e851317ba11c404589e5002201c434c844d13b1144e04e807508e200440f68169052a13f42898a1716da286404580710d3211344f64513813a07b40b4807509fa127c24c82d50732004421e84250d2e022a278c295053226ca210cbd701050c0e0ee8baa813b01d40b484fd013a0c0c2388c1702322e7a181c09d00ea05a41818a2908e204642f64303813a01d40338169009613f409484710ab2065c04185470c1616b408c8a2516da289c17f808b03d20c0c4f742ff89fa01c463f86988233065c4ef84fd093e126427f82d5084a)))) (q (q (ReplayFast.packedGroup 6 0x13fc4998a0b072e026c07a80d50392271c3d981b11752257a08cc1190135052e01b8b588233002c49780f50291044601b8b590135040628481cd09fa13fc4af896d072e1ecc4ac809b01ab00ec5ac409b8a120a8203ecc2b001b13fc00680850112047c03e899d13462654035804d03c611c464c89ab189a07040d18323132625540d480330136023c097899080fb0354006812f00f9035606a800b01fb250c50c80e900c1035623880d505aa0034044808509fe04bc09e810100ba005c01b81a705ba03f434b852b192903f61cb80fc8203002c4a78b571292248c295892f0382045448d40fd92da04544df40d5801a03f45138399032e04bc62f89b5072e035422681150db903f600680fd0732294c6028499093e10f427e84fb027a293c28a8a3101fe23e207ec00d07320224042850909fe04bc09e8111029603f40d38101054503f607e89f6801b244c00641118932127c21e800b09fa13ec495894f12822d5c2ce89488203005c60a409b97f601da006c49f093213fc006809b1932049c2898a2713be27bc0cb836b089a10f451280d5084a040444a409b8222267404d80748223144c04dc36b073101f6005893900ba00e401b817a801b01f42388c990222026c03e847119320464088800d029a26d404f8c92829b0dac16a8c99177a05340b489e513760b0c0268c610a5608bc041809f011e25a20b4c24b06d613f427f8323089a19fc4458397060226fc30585470106023c04f896c829b270c04f811512dd026e07184a30932026a08cc499093e10f427f8169144e277c512819702321094226814c82d3126424f843d09fe092c0b489e51482294c212867d16e505a627e84fb07ba052e12584fb09fe052c22688990a2a09ca0a5c499093e10f45258a5b072e052a0a6c0ff1129052e27e84ff049614ac44489e9083a2972088c00b09fa127c24c84ff125624e44a1894f049611344458b5706d610f40e2894081370a7c11e80d1002a2eba03ec07d001624bc0718060802327d44fc832313b201342a4854b0bf217ac2d385c50022026c4fb401193ea27e41918011132d03f64fc849f093227cc21e81db191901f64fa847113f20c8c4ec804d001624bc4cb800d177a26bc03e8083011e257404fc03700b901f64fc832313b201342a485f90b4e01f404dc36b13e60abc0ed82de80fb152c2f585c513f20c8c4fb8397079d004664789ee801b00340ef81dd13bd00360e189ee80170c1404f81b9060a0034039809f001613f427f8011132e07cc1c8401181fa002c4cc899509fa00345b682f9013e138c24f849900fa004421e85330e9e1c4c1878bca80fb044403d807d013e05a427d809a801b0c1407e811100f601f404f800b02d2012c27d84ff132a26640068071176607cc0d381a90522052c510400d8016044403d807d013e05a427d84ff05fa00344cb411182d22ec40b4809f029a0604182811101fa13f45b6809f0016012c24f8499132a26844cc81d702f2004421e8327084a30a43238524822305a45d8809f022206e60b4818189f613fc0fb82910466002c4cd41118222053618280950126027c0058c41132104460b481111762027c005899503ae309a088c30501fa027c135800b1332268c4ca811106420c8c34089a68223002c4d1806b013e05a402584fb09fe020c292854905fa265c2fc81fb0abe2d3c14840fd813e002c14a8c30813f002c04f83051339027e088800b02d213f427d809f01fa313c0a6844703020f7403a418189fa2db400581b90016012c5f58999177a26ac04a8327010615242fc85a7187a15d207ec4fd013e2db4005804b030201ec03f80750aea0aac1598beb06c2267c4d0842f006203f20c0c4fd013e2db4005818103732fac4d041818222027c5f581e102f20be4005804b135626644ca8533064e02542ba82b3133e0ba43aa852d000e05fa0bcc4fd16da002c0b4804b139e15d401182b3172a267c4cc89a1132a265c01882e9012a015c29a86090ab605e45f6409f813e06e404f855902220604182800b13560bf44cc89a3134226540358323040a0dac03a4205812a012c04185450a92152c30485f90bd614d42b9855f0b8a0254038800b09fe0dac4d38515045a0084102422d80e2002c025822d18ee014c4c980290062055401382b1133d08b6005816906d6269c02580d301a208ac1b2817d07a22694001837f00ad060604f81810373313c18282fc8303044404f8559060a0b545e8800b09fa13ec4d589a3132a08ec035800b133202540dc409f801605a40c0809f030204440b48bb103c2002c4d189a106d6002c0358999012a01d44d38be3045906060b48bb10222002c27e84fb1332268c0ec806b030207e42378413135215e411dc12300ea2d4c4c841818222002c4cc816909fa13ec1ee800b132a01ac0ec8075134e31ac4d4414d98de06044f5411188e205a40888c4f03d62ec411d4111801605a427e84ff029a0d3c0398b6d061226840118110869f11c40b48bb102d2244c17e414d88e215640058169009613f427f814d05f201cc184802500460aac5ca89ab132a14cc19382df0b52171c2b18c430016012c5f68996829b05a4238855917620532182c1691761053616a8bd10016012c4d5899513460bf421282af189a0b7c4c985a9029a171c2b1817e85fb002c64c423b8016138c0b489ab17ba) (ReplayFast.packedGroup 6 0x124610a824c891b0f141314467804a05d2231c15902e9071e0e3851088bb075c20c8b6b02fd0ade1e2851080f301a40d5814f00f10ad615b82b5095511562c3857a807300e402d44538ad6306c17e44518142037c05e407983aa01e2227c04d17690cbe279851a85830cbc160404f809e14b203ac04d00e90f4e19483d2889712d45ad427589fe2dc2032c06504e9111e27c8c06885f13e45c8400b80162d5a211c4f31711106e27f8b6e80af012c02b40538096014a02ac04b00a901660258058882f13d4229441589ea1152208c4f508a1103e27a844e873f13dc1cf439b89ee0e6a203c4af080d05f6026817c80ef019403b410380ce040a16dc04f05b50b6602782d885af013c16b42df809e0b7a0bfc04d02fd089e2598226844b12cc1124229896608a21a4c4b106910d36258834c869712c41a5434789620d1a111c4b3044506660348198881b12b4270440b89e6145a126c4f904990e8627b83a0873b13dc1ce425389f2094a128c4f904a1093e27c824e880b12b4272434589620d12201c4f30a310f462578402879f12bc20243cd8c0217da1e5c6010bad0c263088308876318244d643af8b4216621d6c5a10b090eae2d08570875316842aa43958ba2173a1c8c5d10b850d662e885b686af17c42f243558be21762180c61d06010d4e30e85de85ff167c17f43518b3e17ba1a7c5eb0b890cc630c85048647185c28243098c1e1412182c6150a090c0e3098504860317cc24642ff8bce117217ec04d06050bee2598c2485bb13ec2c642d580e21732161c07106610abe25b840c834f01c40d3419f80e2067a0d0c07103410ab627d8522855713ec28f425d89fe097213bc4fb0a3909ce27d852084c712e41a9425f89fa0eaa12dc4fd075908ee27e83ae845f13f41d4422d896e102a102c4b70821080e25b840e840312e41ac41fd89720d520f0c4b906a1076e25c835683b312d427541c5896a13b20e1c4ff04c5070627f825e837313fc12d40ad80de02b2086c06f0219042e037810a821f01bc08741a589fa0ec20d1c0df18a9065e26484e8832b002c4a34193801624ca0c0c00b125d05ee005891e829b002c48d414b8016253208cc12f01ca0342080c12f01b62efa07ec5f10add038e0ec820681ab09a40e4409d825e038c0684083810604540898a9081072abc08b8ade80fb076404b820080f3080c0ca407583c6049c1258bab04ee157c2fc859a807700ec02d403780220a540064011801624da006cbeb001a004401b8c2b1336002c03e8920806f00440068c4f08e23262008c0111426004403a800b127203d402d8039006e31244c1401180ea01e400680110a120a8403ec0f500b60054097823701a101e603e824b002201d40068c4f0106003428482a101aa005c03c4083801613f427d894f16a6020a03ccc4f013a01b428480d502a6072403c40d583f208dc0c2409d801624cc28484fd09f607345a9814c80fb01d40068c4f13da002c49780f500fa016a04dc12f011501f601c803712f6045c4ae40758a120a94008c00b002201d449c4011801603f4238800d002201d6283805d006e00f418e4011989e18cc0f5800b0922127c27f894f125e0c8c226824b0602182c2f48011128211944a68413030e2d540a9893d0816249c1ff889080230c8c0058465082e2532006c07d174201f400889a300d600344ce899503c2267403a8999009a269c5f1800b1242142415080d5132604640a589548023003427e84fb0022289c04e8b5314520e5c509800b1272035404d89fd1396142427e89ef039206ac386409d8022003451389fd136a277c080809d063e17b20bcc1f508dd027609080670139044601d805c820326d4090806714520c844fe809d812e01340eb8526802313f427d807d16a6004204dc07109fe03d406a810100b5020e005892f16ae14ac4a4401180fa027400681e1024e019c0058509054200444a189e5140a293c06a804d18c2274408c814b12d100460068509054201f404e800b09fa13ec0088111013624ac4f383970a2a1a740a580828137044402680830296002c5ab89490a2a13f427d877e81070c8c04d807103c2049c033850909fe020c07a80d503a2069400b805a823306dc0488ba68107002c5ab89491832020c2a585eb0b8a0f4a088c09b03c2049c033800b129e296c07a80d518c204445d4896e8223275c04881b702f1026e038800b09fe24cc07a80d50136040600b8037188a069204dc00b00b624ca008c00d0a120a8403e800b01360464008892b13b204440804011801a027403e809b02f60c8c008806d013a00340fe808a80230134006807d013602740f0812700ce04044ae80910022020a0bdc00b0a1213f427f894f13f2316c52d80d5072e07244eb81ab0f65026e04d89ea82f30ab44f4416980e2142427f8bcd0345027608c81af013a0466097807c813b00340f0812700ce002c04e894313ca27d40268151049630ac08c803716b2286208cc9f5140a142427e84fb09fe07344b481ad01221ecc0c987bb0ad2182c2a3808307962d4c527409d801a13f427d807d16a6046404d8101022213f427d8b5300162d5c125809c8203092c00681e1024e019c28484fd09fe07340a68101035a02443d986550f6e0e5c17d89e7010605442b6414d801613f427f8b5705fe246a04dc24b09fa13ec5a9800b0a12)) (q (ReplayFast.packedGroup 6 0xe44070847d098a0e7435383c708d209da070c63b018600ac042801b01a217a433a8217010e00b4148852f0b261a6a016c01b010a0344016806d00de038458681010ba100b607280df0059030e135802b0c76006c04280d101860d841c4836704e609ba061c0850036034401580c30c990a6622c818f04a610441ab859484df19d413886aa84db0e24061c24509dd023e182835507a100ae136863b010a006c01580c304d60ecc28780d1083e023c2ac826f0b9a09c432f829900e201bc58580e50a6109be039806f01fe09ba2e6c4ad09f2194c30a8331075e094c14cc18f0531156600d84d104d60aac61a811908e20a82298c06d00e201bc54d8afd02362b12136c26d00550a6633982710d5109be298829904de0ce41b081a48a631a7c138866e85330f042fb82710d4a0dcc349426d8a1e094603680711895030e01583b30a1e12b431d84f900360214068808704da0a4429780c301be0404154820f053203fc2f986730ca61854128429989f219bc34c865b042e1732061c085010e18ec015826d05220a64047852f076612b427c8309066216241d7824f01fe030c3374251831e0942297c07300de0ce41ea81a488ab13e418442998c7600ac287806d00e214bc10b84bf053207342988455046202dc2c4857d0b22088c127824d01fe06cc32d83c10cb114c632884590cd10a66015863b04da14bc14a8299042e01cc03680c30c2e02742c480ff0106164412684490bf20f0434c452f8a1e01b403886151896194a136c01b010a0344136841f8a1e037c08082a284db006c016811901c301b403785d6818712fc118406389f21732016c06d00de09b4031402b8c76006c04280d100560384076802d01ce1862047c217042a1982016c02b06ce0d841b7860b0c7619bc10b809d04d609c4139869e8057182c31d808f0ace00ac3378217005a09ac300809d897e14c2016c60b0cde159c04e86950c0209bc01680c284df01b4038824b156a045c577409d80da02743008af7022e2afa136c5df15b2045c554409d80de180458b40638bca2c02015c01b011e159c31d806d00de00ac08c80630bee173a031c01b0ace046430984bf042e03fc297802d80de006c04e8119010a159c06880d300e601b4031826b04e209b413785eb06e60df4312869309a209cc1b58a6d16222a745638b0f005a023402a831f174900ae04785670c7600ac2fb80ff018500ae042801b0ace0344069806d00de186407480ff01861564346866706ee02dc53e8a6508aa2b0c015808d00aa09bc20f455981fe12fc2b385590c7d179e1d685e6818701b403780c315a115661b985590bd9186607f861780da01bc57f8a9d02362b1a309c06f0d1a199c07f80b7158d14c61188b7f0a62181a2f9c4bf042e164e07f852f849e14bc2c945ed876a01b4037832d06e60d1c061cb0702362a92047c085003618ec06880af01be0404047826b0bda030c338837d0cd5030e22a866706fa198a047c01b010a034406f860b0c76023c2f9869506fa1a0a047c0c30c7603fc04780af0c25023e00d808501a2037408080df0c76034c047461588b219ca061c63b077203fc042801b01a2037c080863b042e185406e80af095a13e4069801304d2030c19981e1011e2d740378071161601b454e8013003a19440d88b09059605da047c06f0be6023c53682f716291856080801b010a034406f82a28c2712b427c86610772184610a8b5c8c1f0f241ce460b80e601bc304c3390475023e036807100de2bfc54e8b0b14da023c0da802b00aa14fc0324455897e085c11284550461180634583730d2917e634883730d4517de33683730ce117ce038806f16262cb41258b308be309a410782a88bdf0dcc196854d8a9a0c0a2f6c06d00de2c4c55e8115163917ae036806f0b9d17a626583890389179e303840c8bcb2b2408d8a9e8bbf044c08a8a8a8bb3045c55845d7961a2aec08b8af28ba32aec08a8b1a8b9f2bd458981171579173622c818f0c1a302c126416182c2058c25545c7977217161e185448b8701ac19083b08b7f078c0958bf4837f1304201419f83d206fc0aa819e8b6f186c2fd45ad969610322d4c3eb080d169e02280c08b4b0e5419145a38092009a0a7c14f0362311a2d0c26b031a06e22cfc279043206e22cecb470815042e1f483ce818b028c08540bf818a005405f425186620ebc128459b866a07822ccc2b905c516361138489080d161610983ad044515e61ac83228ae70f241da83e28ae30f0419a82628adf0cd40ed456d8596076a2b5c4590c1a0d4c20b41fd866607f22b4c30506ae10522b3c33304c5158e16582028abf164c5ba8c2e8ab70fcc013455986b218145bf4555865a15462df854d8b660d1a2a5c4bb16fd15261f983f1004d151e19a822e8a8b0ce412f4523876e148a29dc46d011514ce26882728a5b134413f83d504e514ae61c84de8a530854129452798722dfa292c3eb0829148e19683a08a4301342d48bf1176e2fd4003817e8a3f00540b7451d808a05d2040c2d90102015a099c1330115146e018809505ea015a28cc135014a042a1d2c3a50159145e26882aa87f30fe42554513973605fa284c33303c114162bf822689e300ac029429b85361442228c04508a113b61da830289d709f404544e583da04fc04544e1827e05ca264c13b02e511960eb841908c9) (q (ReplayFast.packedGroup 6 0x1fac4c4c265128d261e4b889048d3b059c1144019804a006434e4983896e133a1f6c3ed08c2103a4bec4b5099d16162c283308b831fc42e088748a0b13cc10985048b83059c2e0497b84ca086413c825c924324840d0469d85760acc34e497186e625c22edc5db0bba0eb41ac897b044d16e621f85b892f7122c1a5491b832e0dbc48d441b971a137a1d1cad315ce045454c425989fe09fc12c82730746127420d4979887e10324b9c28909a609ca48bc917069525c605b895692d312cc29345798af20d324abc47d12ad105620a8969038d1eee3dd8272862704ec09a81c0838f099c27f820f0392073418981c71772125c0118261037204dc0864969882a25a24b7c4f507d6115c5af83ce8c67084c319496d88ae17a24b4c3c304ce13fc0398b63092a125c4b3c25f0372041c13d808a8c0313d41f584570c0125064a08bb892c70fbc26a84aa8f0f110c3c34961971a10124afc94d116a0e0c37b494d86fa0e043714941857608b248fc269128d223625684af1075184605782248b83084c113452588ae1492291c0fb0a4511de26a843c88eb13e42598610882b253448f89408743223423a8477082a17041d0488d8c1a15a42c5888c82c7058c0aa82ae92832504490c1e9124125060d38025177118864a0862092bb14c45c1840292b304d4052810c92af2dfc49bc5fd0afa16c448d410186de040247dc4f3126d1ece48888fb09e625522a8c39b065a0dcc2a845e38f66178a334c309060617f45ba8669081915561b88555073525565a8839b865a0e6a4a7c02704420cf619e84aa929b247c0964949803205d212cc273091e1442096c267033601cc1078bb9004604b418684ff16c6125c2758614825b0964086812d0549251e25a85108a5314a45c082fa923f0f0c48f85448ccf199c5a149439222242443a83730cfb084c05b867d1685080e167816d040525062ff8c32927b2dd41124939895a12c44114937861217f4619491f923e146247fc44311fd15a627a85688bd313cc18485fd0bd124ce1b88373118124be05b892b869a030c1144927903a2084491c4af122924860fa8472923f01cc0cd81070115245627a84571229246e1a389178916089248ac3eb0ad123e627984bb0a4d23de61c84048fff12ec25f87fe912b0dc41b988148cf713cc27a88428bef0dcc1ba86d28b7f10fc2fb4077809a16fa019c03300ed19d633a867a883f0edc20f439782520e5a2f9c4570be516d625c85b481c7025c07143d382560f4a2d4c4570b51019604680648837099420d43a582720e92448c425009d223624383a09113097c2548b668fbb13cc18247bb893a06e20dec16703791ece2ff840c8ef3086411e474f8506181a040c4a7087101f60d5807c809f0204027469987aa15122ecc6990bb22c1a3a4c80f016e2282389c33504bd031609c80c48deb0ee45c746dd89560ad4355c3f7004d0a46148826516cd0b0e0ad82c28d53006405e46a789aa10ca2fbc4bd07d217dc2064613884a184a352c3c503b51a7e1db832d068916962058b4916fd0f962d283e48d3b05bc101469b8786043234cc11b02262a9234bc3bd07c91a4e17a8a2e8d1b12940ed468b88b2149a341c38d078a0ccc0ed4077836e01da340c3ad045119fe206867d971a0892175c2eb05e229c233dc67b16760bdc59e467b85e60bd45a0467585d20bbc1768b3e8ce70544227467183ba2ffa2dbc5b718650b9653c82e514e913a626384e88cdf179c2984391876e0e422cbc597185d19ae1e285088cd311fc11246678bfa15f42984663959a2b7408a8a8e8cc30fac22b83ce8cbf0fbc157465b87d20f4221dc57d045110de21d849b086d19561e285668ca7194c58281171559194e08d81131545194625b85108adb0ccc1e2856c8c8f12ec205429385261442319c5fd0c5b15f411146298c52299c52f811514c918a63148a63022e29aa314c11b02262982040c00f00060202197c3b5065d1896266824103b117262c082228b3b16742e4461d84ca0a9230dc0c3185d0b7e26381d885af003c16f405585ae001402a461983ae113a027c04f02fd185e0d381a104321856133825c8c2707940bf460789a60aaa0aec15d03090e5e1cb810283cf04ac0f38c668c030c141ab840e8b830d5c2e0459f84ca167a2fcc5f9016202dc37645f98da202cc40e45f78bfa17541e844cf89fe0994288427788d2133c13b45b9897a137a2dac3330b1b13642554349857e16341a484870916101c2c082248b1b16d42dc8355075a16322f9c2bf0bdb0fac1e8447d88fa11fc08045eb89a60a0c13945e98976137a2f2c3ef0459177e26c836c87370ed41e4839a8a5f12cc29745138a26015a265c4cb03b1175e13582dd899e0b72031c3bb0962085c13880628ba300740c245cf8b4a0f8a2e6c2250b2f0eb43038b7e8b2701b40098071003a05d40e7458186aa1602128c26904a1156610980b1044914c610982248a5f15fc17d450f8bfa15f417d44ef80e214c42778115022e2b5a277c53100da01c45428113154d107e1ba8391865a0d1a1b3c385089500b6039806f078200b2137c26f0c5202dc316426f816602c43324101868e038611280c3875a16e2016c335047500ae042801b01a200ac01682450c9900b604380850c7600ac061802d0522006c29784d101a217a433a869b042e0ee407f824f0b2e) (ReplayFast.packedGroup 6 0xe841da88dd11aa0fb446b41c784ca022c0d0827d037104b609681c68bc713040cb811d103224e44118825103a206c1da880906fa11144b645db82ce1daa2e0c7cf0fae0fb43e845b39196234c1f688cc8b5b0ee41de88c88aff0c2c4a043ed8976115c21f85e307d915ae10c81c28aab115c2d685ec832f13040cb455188b60c22260c11d082a099413f82ad0f7611b42a88bb888670124169440f88b20c8a1d4c4610982102a1cdc0b512ad065e08e8415032e0d4e00c8bb8832f10540cb811d077e12c417c840f016e0d4c11e83a909e610cc2aa845b02ce0c0c3068b750b16089c1098867073621822aac2f90fbe1f942aa87c6886710cc4804551804a0682219c8f105f2155445f43a991fa24343f885c109ee15fa1a9c40f016e0efc17c843309620d4c1d487ef120e116c3d9435386a6242a219c40f016e0efc25888fd121a1fc448884f7065a116c3fd8908881f0efc25882f9105619ec42188390f3e116c30688330b160e6a1d4c4f309620ea43ef85510fc90ea60b3845b0d010d4e47885511201065e219811d082a103c3d48265016e13d41df84b100e60be41d4819708b20c0c5ba8353122a18040b3818d08be089c1088473037209f45b9435385f20ea40cb8459077e13d4258860d06a60c0c2d98b75016e1e7411e86d0832f02dc1df82f90f5e0be41df84b1122a06342cf84f508ae18341a983030b662dd40cb43a984ca13fc2b5826509fe0c344a383a9118e059c15f85da8ad71fcc293c30d128d103e3d4840e8a4700840d0440f816e13d41df84b105f2148c2938459060618345ba85b306a614c434e85ef08be15ac207818d090e167c1a3837310c517be13284ff00e611cc186820d16e614445dc827d092e00940d081b88a4f02dc27a83bf096217cc22b89150a4e0c0c0c68b750b3e14c43d14523816e13d41df84b10bde1164181860d16ea162c298869d10e223d4291897a8bdf13d425887ed0fc21fa422b85ee8ff70dcc2a647af8fb61f8c2aa87c28f3b13d425889030fd623cc22c89548df3059c4b745f38fb615443f145a1877e261a219c3bf023a2db42d086f909620be4300845f061a133c3fd848f092610ca2d0c3bf023a2db417c8265082a1ebc37c84f5096224543008997060618340c6845f0796162c2f985a10f3a202c2918b668b4312c427a83030bfe168237cc11d077e10543d784f509620be4306858b0f521be23d7c55b0f5312dc18684ce8f3b127425384328df320a441e839b105d13163e9882111be239442e88e702ce131460646ef8bf214c2345c0e10699176e05b83bf0bb616a211ec2190b3e09e42668241058608f212cc165057a24aa08ec2590239156e22b84590f3904761e189830239105e10282af059e156a08ec3c312fa105408e87730df2105c28183bd11b2235446d87cd02ce0fac25d868b1699105e25983c300e60be438584170dde1ebc47346ef896613cc17c87a911be236422d816707020cc437780c9075a264442e47a9896613cc22c8331075a1ff40b3891512de0634222822304261ea23fec8d506fa228220bc76f09660f0c03982f9082e1ebe3fe88e0882f12cc27984168f53167c42646f985f204741e180731036099426783bd124e125424b818d12cd16062c082288d172354222889e823b0f0c4c1811c8c67059c2f4c633168514165bf85fd0baa15f42d483430451105e25d868a823b105420b811d016e0efc25883c30bd21be43d487af02ce116c4be89110a0a21ca37cc0b7077e12c41e187a90f5e059c22d86f9131e24423d7c4ff13121fba3d4c4ff1312242a37cc17104520eb419889c912ee090c05f45e98bd21be41df897109b602dc258894310ce1f9427985310aff116c2bf46f9816e0efc4b8895706f6032437c45e9816e0efc4ab8377117d0ea627f8989121d047627a8415082e02dc1df84b105f217a408e881308ae0c0c1828b750b660d5c34e8197816e0efc1d4853108ae1ebc3d183ed057e1ea40cb834c9027047427a80b7077e12c41e182f9131a1164181830516ea16cc1ab86d18a6221bc43883ed123621aa08ec3bf09620be4368811c87531f2415f834d06e21f9a08ec4f5016e0efc25883c300e6263422c8331075209944bd827901f6041c08e8b7312b517a627a8415082e02dc1df84b10bd2204c22b830316ea0f2c29885f30d3a1e8a2f4c415082e13d405b83bf096217a422b830316ea17fc2d9822584520894245847f06960ffc20645e9882a17a420b481389ea02dc1df84b112ae0dcc43187e30a6211642bf45e9816e0efc4b8895706f6032437b44178786105c3cf883908b617a442183bf0a4e204a2f4c97d1081149e2588377088a17a220bc67b0a4e105c1df84b1078601cc17c87fd922a18040c6845f04ca22240838b7308e51fee4be883e8b4316841b988308b4316e45a187fc882f0be41df84b1078601cc41e879d0ff611642618265099e125424b825f020e0c241828b730c3e0d5c239845f082e1684201483f908a118441f4527877e0f0c17c8527132f12c4368c915031a167a2f9c4450be5149e33d83bf096213fc41e879d08b2167c1328279128e133c161883b091e1de425d823f0a4e0dec3684831906e11844184995898a12bc21f8c3a84b3099412c4979897a25e20cbc36f032d264e0b389918426088a4c7c4f30d031a04198498d89fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2352488c4b50972208c05886f08fc3125c28687e10055241e483891106ee241c05b871e9223241c25a80b70e59243e2358472920f12dc25a84b90ed61dc42228756920308540c7825291fb0efc3ce48f9815e30bc1b78960818b0314117447f82ce11fa47bc28305b923ce1e282cb03c10cf619e802691cf13441ed827284bb04e412e435d878608ba0aec35d02b923960a9851c8b8312ec22d85c085030a04141853b0c0d237625c84fd07821442159c83505660032126c271042e0932448c3271121236e0fa81a691b312c41df830891af235c08b81131555235e550811b160519965498ad1022a2b822bfc78b0afe1cb232cc6650cb2059c34745d18ba2022a469c38f0219148610b824e82b7056c0f881848013148416c8009001e113a2d9c3c10d3111fe2d9847b08fd16ce2d9840c8d930efc4ab46c7809205da2e7c3bd0b9d0fd61df80b306990b861fa82e10871102e25e84610815104620886c906e61b1a447c7d50fce0dd4365441187020dec3e642a7911e09c44314281828e0a04153435787d60d541ab8411079d23461348c748f2301243c841cb80e201b40e586348e270f0438948cd812a015a300c2150c01232605b8530918f084c44c48bb842a093a44cc3810b99169622f85a4860313e410a8300911b15f427c821506020c241d9832a882310440b2818d039116b610784728823115c2084091877e16b2019c0910065210627988408b370f042cd4889896622322a8c4af0aa115e62588578867f0cfc16e46f5816e30ba355c6f516ee30ba055c2ab03ea1aac0e080ab0219173605885cc8aa70ee419680b3068e154c37a428783de04ca142c287050a022a02fc3c9084500f601e805e90e701b4039831c8c8f19d4539864714f50cf610e833c90df0fc4164822c903f10b4255433b88c2207a0b1c163034d064e26c833a829b073c0e8820b034d03e60c980f90299210627c84f511311f86037807116cd1e46039884084bb04fc12e418189fa06022c6c4430f21060610e83390b1903e65d980f9035a06020abc4a702ae1f82421c135014a0342294c18f0a51147e010851e90830acc013483f841e074241cc1f3034d201e40387a0906b15d4006483383f611ba323c2e714ed177e32385de86e31d8c3b883710f09201e403818f10810cf626c833c90631f041b987bc843b086c10e47bb819a2e2c2da46e18f921f9c1b887d4843b087401346df8dc21b7c1c0889e8dc30dec1b986e0883f12ec20f46e5965e2ce41258b188b4b12ec2d2437f8f761b941bf88da9057110c38f464781920e32310c6210c8d13ae13d84ea886b135421a45c182ce1702413c4d70869206627984f511d11fbe0b3870a8487090c30646d1851611b415546ab85161b440dc4263842617bc1b78263015e1e7223fc47f079d172626a84ab07ea1aaa189c16706250b1616281da873b122c1ce43cb88b60f2a085c43f021516a622b84af11f116762e485a8879712bc0b3830307962dd41148223015e12242ce81da8a0b0dbc2b344e58426130c1e6434188b6115c3f7433f88d209dc27284728627141419f83410625204e22d84570fa51ff60b387188ff70e142b343bb877602d4340459d857a101a1f1c59d07c510461f584108a9f15f42a746f9895e1be23f8c03f01811fb610980e08fd302d434547e1845a01240b742d589fe0b52207c4f5081d107e5bf8b4908050dfe1bf88a686770cec25542438b160e72070c0b501c2107a0e2c24303891b7613f86dc87370dec1cd47d789a218421f0c3e116fd17ce2cf82c304f217ca307c32d0c1d1db63b684430ead1eee3dd86e48fa30dcc1bb837b0dc11eee1ba837911751bee37d8815106a0dc441146fb8df622541be88088df720341bb881a8dcb1bec37283710de11ece10f81b88f5f12b447b47a984ba0704038821e8f3f01bc03881c0843f087c11080268dbb070412e8071093a1b723cec4b316b91de65dc831c8dbb09fc5bc81c10da307d415542d583720b54255461184fe09ca300c4bb0b9917ce26c877884030dbc100432b8656122c2f94581866616022f9c61103b517be25f89688bdb050c2e745e3897612fc43a43a1874211e424285cc8b8330cc2d9cb4d0bfa1224316447f88fe17222c2c45b0575105627f84148b030e140f042bb82ce0aea1fbc4d707ee12aa2bfc1670e2d0476293811c8a570ef41dc8826874312b41d0452789720f14267450988b21f6a262c4ad0a5513061b78508882b08642da43ed815e14c21d0c969060611fc49e435387e605ac15743138b0216a211ec1670e1d071e1de8834832f135c36e412d87820cd4024804503b5047608e812d082a0d4a096c197025a2084259811d119e13dc46f8313077210543e9816708b608f40e34313832e04b446f84150fa6116c41088e7023a0c4c474827712e61312189c7d308b6233c27b8313076a2362189c4bb09660c0c2ff840d088a229215dc4b30b09071e2c2885c825b04b427f82650a4d04b608e857f04ca065c08e807305f2178c259812d11a2238446d845707d60ed42b48601031a117c239831316e504b608e812d00e60aec5dc802500460e8418681c7092e133a1d0c265011209ec0fa810d03810aee08e812d0982099427a819716da01cc17c830d1772133c01282bb092e123c0e3827b037209740c682c301f610f42e085b308b2) (ReplayFast.packedGroup 6 0x2a54042c36b151d01562158431095500c64a8895300622a64193841300ce2a5c177805517e501f60e980538036002404540318852207a004ca970012297c017cb9700c2044454683ff040a1d7417880eb1525002654b800901260ec2004c07d005e2a0c08f8031151e1074177800903c6032a018c03106ca035a018c031152201ac0178a83027a2a5403e811f010a254c4a88173153204d4549809718d231dc0298a8d150200a400182b116aa13541ad8413084e12ac2278619043e0774543819f1509025e0178a83009a047c29a80970b8504d60178a83027a2a5417b80590a6e01dc065c13b1515025e0eb835080af07940004031857200bc541813d0112254c4a8859916c2104c1858a8d00620bd402b853517a619c45428b6d0b8e0ce408381a680fb04f454a8325151e01f409e8a9480fb0f1c1908a91057204d42e3405b812e025453f80f514bd00be0178a5f040e016a017c08912a62544017815f01ae2a645448237031610b40ae402f805e04bc53f8093009604f454a813b1516047c04480530a7214dc5ea8207030a056c0a98a85150201f42088a87065211c454c402f811202144a98951005e00c45408a8d02a6061c0c284d70472032c15a405b8112061400b80c700b50e8e1d1805a81af2a4c06b83b082bf2a5c0af83b1825e29fa0afc0d715122a4c232845f01120ec45418237030a062c0af83650d4d11961938329151e0d7c54a43b183ca047c0978a7f012600041778365151d0d462388a8682e7012c0f28419089e0ec40018902800f01cc045842103a607dc0f68a8515062a1c0a8817302fe02542b2835108ca11340038a9081eb03d4030450585ea13be17182b1151905ce039841902e62a6222ec1d51905069e0b081a68893106454b441180d2077c5fa42b5856a168a16cc36115250a5e20e8a9684df2a1c14f8a8881eb03d45444207846e2a22092c0690ce5003e212832717e2306c16c800f0c25048e0398a9682330c2c54640018832000413740078832108454281510ce211745e981ab0a6a2a041858a8d0a36044452f40018002001c28940559512015453f8119014a29f40938297151501560908125024629f454a8a8b1086034c07480ed06d6297c5498a8f05da081c5f8853700a9081e2bb8295040e2a1a1d1c0e915110e862af88ba864713d4191437f86fe1b7c3e8838306fa1baa1b1c36306b612aa1bdcb4310e10d2e208888e864713dc27c888a85ff0cec50d42bb93a60cec4ba426f83ca1d52130c75706e61d6a112c6af016e1ada108c94506762472060c80d185e21ea040c2d3004a1b1a039c25100e60204009801d02de197c32440818102110c31e407384a218d403982110c8a0304128822509ee004c038801d0c6e059c0bb864b04de09842cf86210c7509be11f8261857618e2060c38f0181089622b845b0cb9084632083c30c1506d605b88fc80e701cc31b40838bb21992039c08300de0ecc039860901830ef41dc86948107020404180c1052218bc222862a818302c404080830026006c05e8211018213bc03682250d46050c1d08a7f036a098417f854300ca016c5334261802600741fd83fd02ea2b52112c0b10c860202060c3c50a09020e009801b01820d2c108826f010212b427780830c9a17441bd84f508920c24191879d060617f41ac821504262dd411286790cda08a413086588697193404082110026006c060826f095a0d2c1bdc69106f618c21a5c08309de021c036806f09ea1134224832307461e741818359091608541098b750452059432f820508de0af41a586790ad619b2326c081042209bc32689570d211936009801b018209bc321c08309de11241d0408380e601b40378083159d09662f282590cbd18fe05883a08ba318bc1bd868e85230f141658872842302140a440e1878e17aa040c64d010201cc038806f0c4a09b4148844b00562d9c1ad835f070a08440d286370c86189c31f80e10c8112760d881ad15d50a46132802a81031934312802b010a021c31285d100da006c009807100de176c13f8291093a02040ec8245052e11bc05e864b0c9e192431b862708c202c41d1426180e201bc10c82608ca7194c3314081893a02021ffca8107fe2a32310c18f163d17de08b82268ad701c403782890ad5179e01585db80e201bc13281c08b0f0f14165868d0ac514fe1de88ee89270ef418444898a7e019223bc4bf0bce264219dc33b0bee03944838a1e86770cec23b84b5112a1c92233c04908ce0b4a11ec23d0f0111de05b833a84471224111433b8bee12e419d80c90e690cee1b789070bee1b3c249848f092e143425a84b9092a08ac3f085db1046031c1b684bf078e10342fd8b470b0e24444938825170a09c4310880308be06e40ad847706762082493c50d054a123c37882aa922312e425a8823097e09ac2db8231104a085c13f88028bb7176c25a84b90ee11bc60f7808a8bb7084c48384bf081a17f42fd857d0b0e08c4135899111a2176c25c870a8bb712dc25c85da8da711fc3e646cf920e12e41b5876913820f7c52b45f78bee1b3c1bd84b901621c82367c0b312211b3637880b70da517de25a84b9124e1b342fb86ce924f02dc25c86b688ff116c23f491b83f6026a481c53500a51bee25a84b90df612dc370816711c32384499890291ab0ddc46a4915916a24cc45048d586fa)) (q (ReplayFast.packedGroup 6 0xdd42a941bd82722eb20d8c4bf0cfd06b620d8c2e806700cc29e8bf8835712b433441a386e60e42098c13111cd067e415872883330dbc2b3837e80ef0f2407f83b900ed023604684f0832f186c1c8418b8d9a02cc0588822809b02c41df804d09161e720c4c909024a23a20c3c1250ed5061628c869882ff0d8428c854482fb16844714173816e09c44ae415f817202ec013415d8f3e2de2034c0a100d104f6279813c82b70f1416240f9979603e206ac20f01a9054626a82e0828b0f042a340ab851602aa09ec4b309c904d6134883e8257099436e4129876e183a093c21b07ed04961df8970824711143c34121895a12cc416403981e200e208fc3a7177104661c581c480ff083c03f883e820703ec11d40f5877203fc12140eb87de158a026c4b10099039625688fa81c70b2c2f2403184d200c2040c049010103662df82bd12f217f444685fa81af12bc25888a081970f140f040c5842a089a054c4b10a9901e603c8272814f12fc051c4ad1875026613f80790c21025e13887b88127116c0b385d50afa088c1e7408789660eea042c50f0a9501fe0b88c5902e901f614288e70a7501ee21f84bd17bd01e615182a1050e0aaa03bcb850c3e16442de839d049d01d61df892e80d3037c0d188e701a1019e181848107a1016e13488dc80b303143044057816203642a7853080ab0f241f1404f859a1a92026c3bf01661532025c0230d51000e0018ab9156606ac55b4031841e0a82017c21508ae059c480818f0bee06f2014c2130b99008619988f2801f0e1c2b34009877e02dc30d834c800f063c126400581460432001c003165606c45914003836e06b4590400180060014547804d00622a0c0eb802f14be016c025800900022a5c039808b03ea2a14034800717ea049429b84130a3613ba003c001000a2a3c0048a9700e6022c0fd8a8b06d604ac54a400180620014547804d1532001c54580031506075c0178a5f00b60d941b58a93152a04ac54b82f70001001e001802f14be00240038a9680070014547802f14be01340188a83001e00244a9895100060344115836906ca0dac5498a9506520c8454c8a91152e048c15c8bdd05ee07d454282fd17a614d4466851b00522a3410e819716a9000e03f8005151e00bc52f804d00622a0c02d80d306ca0dac5498a95152e0bdc0018557151203940108a7e800b00140178a5f009a016c0188a8303ae0a5c0278a96800b0c7c548802f14be00245ee800505d20462002c04d00622a0c0eb802f14be016c4488a99152e07d420e8a850ce215945e985ab0a6a0b6c00288cc806301540f88a8503f22a64026805b005e297c54b8031150201e422e844d0aee2a4429b830b0a362a32018c04d00aa07e454c8a97005e297c02d800f02a600c43c88a8d0a3614e45ea8c1c8063054c026802f14be01540f88a8503f22a64043800f15221134018851b151a012401382b1151e0bbc3b04055952e0024029c073011501365438a9700e6019c0268073001210643788a98809b015c54c8073005e297c004805900aa2a0c21b891301162a1402981ed00d219c4545856118362f4c62e834f0a6a01340178a5f05ee2a4c1af846500ee2a5202ac07300a90166039805900cf0154541405980ae2a64039802f14be00240f2891301162a1402981ed0ce22a2c2b08bd318ba0d3c29a8059151e0c9c0274059805e297c282802f14be013602c80d30099013e177804e80af01cc00486f0805f00bc54b405580120e4a001c1d700b6003c004853718360164441800280a7014c52f404d801e0024068836b04562a5428a81e707a601d4124838f0099014e0498a7f00b609ba026cb9314f900c6004853917aa01cc045839303f22a1c54c805b183900861ef814480072334001817c801f01f404c8023014a29f4033805300f6003c54c81ef03f607d40fc8a8715162a14541805b049601340108a8f06d62a542e38a91072e0c845e3402180a6003c54c81f9150600840fa8a8502a201f414b817e8043014c0078a9903f22a0c02680a514fa07ec54581f5150a092c0f78a8700b601ec033807d0132008c2ae8c1b179e035c5fa400f80a6003c54381e903d62a1454180210aba00c42098670806300842ae8053001e2a1c0f58a8303d22a140a880310c262a3a018c053001e2a1c0f58a83014a29f40f68a8b03d22a1412580a70386117c1b582ad152a2a5c28a8419112d00860528a7d00a6003c54381ed151607a4542824b03d62a0c0a8807b00fa02640118c03179e0664081844d0195003e05480a70042254c4a8800f150600c45478055019a0622018c00f1506016c02b8a5f1512029453e80a7015201f401082370062062202bc0150745003e02d807b00a6029453e806700fa003c54a832900ae297c22480f514fe013402d858f17aa049454281f301c62a2a02bc07b009a029453e806700fa2fd45f8858f176e015c547842505ae184a02bc07b00ae2a5c1b282f71525015e02b8a96801f025c026805b00f6014c0528a7d00ce01f42c78bd5176e0214545800f14be03d40718a7e801f01ec02680a514fa019c03e8bf506d62a3c075800e810b07cc54281510c26021203dc053014a29f403e801b00f604a40908127152a29fc54584e101ea07dc54c8a5f15060dac547889101d70bb416c40d782060c7c065c38f17722a4204bc329064e) (q (ReplayFast.packedGroup 6 0x3209fc13f07b909ae13582950f06107a14bc205055e0b442a4421d894e0a620e4c03b007a08120c1c6b508861afa0c0c2c70459020e06484db052e0724010837f09b2060c25b8073043a02fc06780cd05460aa416382cf081206044ac83170292020a154c22d094a0fc403982e316e60db423983c70b490a8e03982a1840a0b1c20b429982ae0aba14bc0c909b60724039838d059615b4102822d008a127c2a481f304d2147a147c5f100e60a2e2d6891b0061057e039886f059615b411683f302bd0a1e1c38020843b16343b2418389b6060c0e4419384d20c5432841838bca197c16580c9071a0dfc0c1803b0329060e03985e50cbe0124163821d096e0fbc0c9818308d6033c0454277888a23fa131c5990bbd07260e4826182460a3c091875c8393033c0398b73121e022a07cc4570e2901fe134807e806f00dc07c4175839205d40e642538eca11143c6423d8ab61caa118c0cd0179085e13081ed888a23520f3c4bb03870ed41e483e083230efc1cd4141902e111441e41339152111447140fb8dfe111437340d992b225ea062c4f90aa103061b9876a813b13cc27a890c80f70f140074077895a09bc39980fb013a03141b7874500f601dc02d806b0ae215ec057853101b218341de80c081b3116c3cb40778eb209c4256826f01fe01dc01a845708b6138c15b87c080f709c41b788b500ee22b4407806b0ae215ec1f6405f8792084c25f84ad00be01ec2db861f07fa18b2062c54b0bfa17ec2c880c504e2148403580ff01b20ab2062c0c510f9040e02f857304d6050446840c5818a016c0e140c584ee16a4440409d81f61ccc04e8745122a042c10b8271097e12b406281330205031610b8271097e0dcc081857d018904ce22a84571149040e2c48230813b03ec399810304e2085c04e410b877e0ef444f41038e6603ec2a585fd0afa21dc464880081f700bc3b240d984e2152c2fe859110160214319849102ca03643df40f588ae0d5a06cc18d01a901ae1388b471816108c1e3806b0a4101ee1e4832e80d703ec389403581fe0ee43068c0b085d00be03d802f070a13a2017c763005e149c03d402f855600bc16282a0805f0aac256826f006a01ac11585eb026603641de860d060a0c0c60580fd16ea03d408183d5101600bc45841038bd60f543df40f5845603641de867710f20b5408540d990f61f0414b880d11720fa421f8167047a0f3a035c035055612b403d826f01b2064403583bd0c1a302c0f3821701ea1614405833507821cac1f5818f0ad2094c17c810281eb1efc1e080f483cf09bc42787f50f460cd41e083ca80d722ac0358850832309bc43c884710020a2c19a83c104c5042e256887b0db60e040a1828681b300ac03d805b10f2202c06c82a281eb09bc3cb87bf066a098a035c2a903cd00d615584ad04de1d140f682830bd61d3c16e83c708be04cc07f83b90c1a0c1407a858b18160d54243848b073e094c035803505321cac4618167021500d624386570f8e1f140c8843f0cb60b0401a83ce82671d3c23682830bd6094409988d083db1d1415584ad04de0b1407f83b903da1834605852104d60b744ca826f102216143e241e7842e1f04406816703ce175c22341ed84de1fd40f687a283cf1f0445b81e710190aae15582c50f86116445f42ab90fa1a1c256807b04de203c45a82c50f860ef43068c0b05560b34456833505aa0f04131885285ab17ac11f83d916e60a02166c0ff120222fa155c8b5077a1b8c155863e858b01ec15cc4fb056f09a40f942b5877a028a06cc3e9097a12b406c42ad81fe22b2100c2bd015e0802155c8c1129a22d2154c0fb0b650a2e1de887a84ef0ee443c422191b607320e1c8470f6218cc400419782720f54070407b80f6061613f85db00f903861d2810d04420b5203dc07b01af0f0c0c240c58dea203203dc7570e8a01ec3128759018a1c7c3ad87ed04da1ad2062c851038609b436a407b84ee031444e88771142229c3de880901fe059c10a807b088e175c45140c5818a035c1b9868900f9035e342807c818b09dc06b826f0122031445688b30f7e116c18185ff0b7222bc234874f1686213a062c2770e8a031406b82770e8a0244196819705420382062c8c10f92205414581670189065e4078749032d0a5e45b88f710a109de128807c81c309bc13b80e101e909de137830301ea17fc1e385b904ee215446183eb052d0a8e19f88ae8543116c22b87c6850f09bc18185cf0bfe0f1c2dc8286818b030c0624297842e12fc1e6428f887e1d7a137c4f304de13d4462428b816e229a137c4f704de13d4458426f87aa1f5c137428784ee21fa137c4f909ea22020c1c183104d093e1e0856e84970c6428841b1842606c2124c21309ee1e72121c3b908a908f62e985dd18160eac1d6802e8133099413f879f013108e63b1878b08821e3a113c50312550466266811884470fcc0a982ae843f0a3c473407d80fa0a1428b421b847a1c92103c50d055106e613381b88327064c19e4175808205d20fdc4f309f2226a0fcc4b3077e02dc34041f78a1e137a0f9c4b9056d07c613281b8828b04740a241ef86ee0dcc3e041ed82ce14ba0f5c7fd0e5d04ee24e8000825f04ec09782a283d31ce43a083730e69079e0b3807a83cb0d043f584591215078e0b282fa838b23cc25285628187030c1c841c38286) (ReplayFast.packedGroup 6 0xa34053816304721fe20a0c4bf08ae13d4053866f0686155202fc0070396017c1e2872b09722d9443a82130bc624243378899015e003c380405f83961cac003818904a2050402f85fc82831014206833f0281017e0e5872b0afa096c02f41cb8e5611fc38a40079866072c003826901ea180a0e5c72b000e30cc2fe85910afa017c464847702ca03540c6824d0ede149c3a8405f84d2219c092885d0a4e016c0f9884b04fa2182003cc330bfa15f4189831d07f60c3400381a301ca115c11e813703961f7c138805e862730cc2fe857d06260c76293831d186617f427984af11b20c241de86d305190c761fd823d026e23244094313986617f42be85fb09e612bc186800706262364184816f00d60ef43e6431387f608f409b88c900d6204a003cc330bfa164427984af08b61704249872b000e1fe2186cc330bfa13cc257830d0f6e1ed422b8492861b30cc2fe84f3095e116c2e084931009068e1dc83bd0fb1044e08981a285ab0afc16a430580460432162c4f305890c060d8886284031ebc03382010355023e05b82290802245a033c4ad00ce11ec23c808e85fb20bc37b855910c506ae0d58479090a19fa01ac4f900690a9615287ae85e30ddc172418f831e2012168c213042a1cc20e1c5550bfa17ec15e81c281eb083c3c180f485930df41c186fc84eb0b44164827485d709e441c40798506134c03c42e5816e11f449b84de85c302dc09281ab09ea219a16dc4ad080a17f418484f50e55065e13f84d10fae065c28b42d992c22322046c48901190b5e4ac861485ab0ddc34f41cb8fca115c3f1400380e201cc0368003039509ce269836104e50b3e0ac83f8859b02bc2b6423b877a08ea0efcbbb0ef107760ef81dd164d0b1e09d8ae8803f007c1698872828312f425f8140854b029c152425f922a235447041a584be0c340d242c589f2224a160c4c908e50a06323867505d60a02155c4eb10710456329862905d2235c00082ab022a2b2a155cadb05d22b72145c28b0be10aa61e2831c8533035446d85ac841b083414a81a103e10a3e02382d285170944145414981120522140c67505c909f607f84e284eb15243dd426b805e205a05cc2910b0e158c05c80bb0a91098605b87d284b723243b74067881a17f42ff85d500cd094e08e833906b9073e038806d039d08fe22c87ae84770ee447541ff89ea07fa104cbd5041108e61de87ae842f0ba453741ff88b2124a082c23f0501006e00d810483df12cc18041ed84c208e20c0c3f10301056e19b815a838712cc4464067895e019a02ac3b500a902ae04480aa805312fc01441bb89f214ba0c1c1830dc1067e3cf87b2832302c436c4183906207bc1be87cc82e70ee429f416f877a1e92089c573022604a20b4c72506e61c820b1c7f906e61fda0afc3bd10c5055e25f84bd10d5041e083815304b612a412e4153820e08ea082c267004600543d987a903360414045415191ce14ec28b414190ca0dcc42d4139877e0ef442b4137826e1e9c22b87aa826f116422d886c81f7204c3e7845911bd02b61df83bd0ed101de2798298809301240cf80ad00ee012407d815f030605043ad84bf118d02b6024819f00ee0124130844300a600842b6836f015e199c39e4077815a012403b4133877e02dc345410b850a20ca07dc04904c102b6024819f00921db4024805308860ddc33e873c80ef067c3b6810b12e21d6a024c0fb015a012402984db0a4e01da070c13901c102b607d80ad0092016c0998445051e1e041298777097e0df40e140fd870e091a056c0ad01f7038c02440ad815a0df42228780815b111405687110f121c9c27a84590bde0ef43c040ad888a0a3a024c0fb0cbe0594039833f096e014c25680ad01fa0124454884d114a1ef409b884d1322202209bc45904de15ec1d68c0b0662001c1d984cf10ed03f607d806381fa1792024c0fb0cbe17940248137015a03ec32f85e5009201cc19f83ef00a605bc0a9843508be018c26e8373117a2034428817310f502b607d85e5015a03f6134820f0b5a11ac18b81cd02d2064a056c0fb02a202b407d865f00e60cfc02981650ee61cd43b7870b0e8e12ec138800708b2063c2ca83af01fa188c0dd840303fe1e0a056c3770159054632f85e5009204de25b84cf04ca147c629815704ea07c413e869a815b03ec32f85e5009201cc1f784b700a61354056835304d2083c2d6846b062e2e640e6815102c605a44a740ad81f6197c2f280630092099427f84b700e6147c62981570b922d9c0f88339026e02b2031c0fb0bca0af4039833f00a6064403980fb067e197c0b285e90e561c0c397871d00c61c920c8c8410e7e1c1422c83bf0af202dc38d414180a61cca07dc0fb026701cc19f40fb842e07b40998141032203ea0f6c21703da085c160854b0bfa15f4155421784a6085c13542a590a60ddc42c41b5842606d2135c2a904d209aa147c0530e7509ae03985ad051e083c235826b054a051c04542c189e6014c222871f0e661d5c3b0821308ae06d2156c38306ee1bb2154c253097613cc156844505521c9c3b587890e22084c22c81b4855b1c7c154875d0eae1c243b083130b0907b60f686de85570aa437787268553014c39984450e750a361df83bd1035020e146821f0115014e041821f00a60a36146846d0c0d0a8e165822c853313d43ca4037806e)))) (q (q (ReplayFast.packedGroup 6 0x1b4560822b08a22ca45928453029d01d6029840c80c7007c1e2804b0ada0b2c0ef403588ae028a013c0b30405008601083bd0d75008601086bd0c4e01d436180350d8a13ec03186ad04d201e40e581f30d621ae435b809909ee009a031c0750d8600d436284c7014a1acc25a81a904fe2dec13286110da2007c031815c814b1abc01086bd02ce116c0dd403589e601d436186af00421af425780350d5a116c19883ad0c4a264c358403589e601d436180210d7a12bc13481cb0d721b0422b83eb060600d431286b0806b1abc01086bd095e00d409e86b3065a13fc0f986b680eb008435e800700a601d436280e50133115c360407580421af400386c108ae13ec02986af0df206ac35682b70449009e0da86ae80430084362862700f9008604c80210d6e13cc03a82050d820594013832d0d721abc0fc845903961ab2013c02701d602641b780ad0d6e08941a3402780ea179435d822d07e2129436086bf040a026435b84b1015a189c2d78359168e0ea41e383c90d7206940528027081e1ab203ac6bb01d602641b780ad0d6e189c15e8075094a0fbc20486bf0d82042c1a285af168e0ea41e383c90d72069405282a082170af404c80eb06de1adc24581330d5d01d61578165013203ac1b780750d6d03ae225802080eb01d4357409986ce00860c9809906de008204cc1930d8603ac36286af034e17f42be810b02a21ac412385e902ca01242b181ad093602620a8c6c3032603ac36286af034e17f42be810b0c4e014c0d6828902a106b635786c30d6607dc2cb8165015e161a085c4bf097a1ac435f83ef0ac6105408541a796fe101425f80530d6103ae36184bb03261aec2a585fb168e1abc0d3804901d6161c35f80af0d82102c0d683c90d66007c35c41a78d86152c2fe86af02ca15f40c98229015e0b2c34181fc83271b0c35b86bb024a1aba085c1e30d6503ce31284cb047215b40c9851f01e5030e061853081c303b41c6406381c206f202bc4c106fd013638f81a70eae02dc0dc836f00ae1d94031826f0eb60e2435a81c30eb201340e5810b0e1106e6225806280af018c274806305be0dbc38f875b00c6090412287330d6a050c02b41a786ce018a085c4590ec1018e3b180490e3e1d8c31e810b0eca00bc19f875f0eb612f4092840d0eae17f42fd8527078a0b2c2be806282171c7c3b184bb186617f42fd857d02161d743ad81250eae149c1e282cb00c71d14195806282171d8c25d826f0eb61d8422b82b480c70bec0f7816507ce158a00dc25104d216b41a9806300ba06040f486510216083c134801b063208820c9c5ad0516083c1288269096e01740c081e90326091c48f822d0632129424d81cd058207d400d81a6821716b4128810a833b1d6c05682f10ed101e6120807882e3011c102410784f2041a0b5ca4705d228ea0a9c01f1771047e22c816a820f086416b401f8786007c083898302e1042625b8962803f007c084801f04020812084c10900de0a82016c1eb0f19007e1e18153003e0474183811f033a133a00fc02d0786007a016c4fd07861824016849704aa1442094c1290d7900b60a984eb03e1007e009802d003d0676286849716cd066e1df82e482a7041c0a9811d1242067403882e082a70f0c27e81530a22095c3044153892a0f0c0a98913035e11ca083c2530786099c27e85110ca2164c08381b90336022a0dcc49704ce164c27581b884a7094c13383c309fa0e9c2888267092e097430a842116cd0b861eb808a858f129420481da832701740c942278e2e1e4c3a9857f0a521cb2111c2231689080e39080b10d6d017624f8203045a0c5c02e830b006d070e0a181c2816b02d41138348855317e4003818a851b210c2e2427d82861a5a09dc13b058d09c60b187a083870dd40e1408f8b6215f446c83bf011d09ae05881430d5505b602985c082d70124072402782da05ac0134097812e1eb20fbc6c30d6607dc35740a3809212ec051425b89661a0211cc2cb040908061e1830b0c1107a61a9802702da0a820e5c4fd0786247a0e1c573170e0e42082cb730209065e5e2801500820a820c7c51f1781016605b80590b760e420c4c4f309ee23d20b9c3bd0f0905be05b877082c702dc3ea408782ce021a03cc26900f1056e39581670e2904ee000813b036e2bb2094c1290d59012e025815a82ab07340e8815505d505063f381430d9504e65e282a88253059c35740a78026007a044c08908dd017e012894880b303fc09440078092001c02f84f508ae029c25c83c500b22d9409c8141097e21a41de82008283016405383c509722d94003805f02720fac22b84f50aaa0af420685fd0afa0f142578201065605cc2fa859b04260dbc11c88688273016405383c509722d9402f845709ea001c0a04059814e149c02c80a7078a017c22b84f508fe04e425f816f040104e602f805908fe029c22b84f502720ad43da4059814e12e402f845709ea001c0a0805904ca065c095405980be115c27a800707f6016425f87f904d60df411c405980be115c0538163078a115c27a80a3081a155429585fd057a0cd42f086a50a4a0be402c416389ea0ad40c7879a828320dc3ff82b482730fac22b81c30819029e02f845709ea029c09c84bf056a05043b44139814e017c22b84f509b604e40b1885703d208e20b1c45705c1029e02f845709ea) (q (ReplayFast.packedGroup 6 0x1c42f88eb0092000c3bf8477186600f40b285fd01aa1644293818d007500f63ed80030efe12ec0c4847718660ad42fe81b30b22149c01dc24d110d00ce019803980721df2019c0030efe00e4090801b009230cc01985fc807309b42258385015a00ec3918039009a1cdc3b38213057e041a01dc44b070a01341b786af0dd21b5c1098133057e00dc3794039806e1dda019c70d0ef607fc3ba4013802600f40748033007a004c03684b70a1a12d425c803b175207440c58039010d01463b480b70e4900e600984b901e202fa019c4b9009a005401e8013007203a425b84b509720e3452a805f1315004e0198013009a0374176833b097212d41bf836b130a037c50a403380a22514040804d00fa0c5c25c84b700a2119c48c806d1262143449281d10066075c0ea8929058624b2028c01306d60142040c35f00250146026805100da12dc25a84b90116290c5008317071a2594069808d035206dc04089cc811701341778a5506c2004e2478495014a0db406e804d014a004c063808a8027036c052806d0a1612dc28684b9062e0ac4053828f0866004c15d80cb12d6262c019811b03a6026c4de40db814a013406e806d140e0bdc50640a5897200f425a80e0807b12d401e806d040e142c28680db01ce0bfc05240dd896a12e406e80eb071a251203ec07d129503ae03689310a1a12d425c833b123a02843f885a71232074449281b70695037649a80ed01be084206dc06d01be036c10340cb809a12e400a86fa80a3014403e816a818f0bdc1798a3a811728d417a8a5480fb01f4349893e80fb0b9c177893a80db01f406780c9096a12e40368b7280fb1f8403e8b72810f15fc4ba407d8a1a12d406380cf048e04ba038c45b010d01be3b486f50e9501a600380ad054900561bb81048007005400d800280971cac22c8702808702e41e285870596012a00ac015000500be10d8070802710cc0214003800609a42c98013050a2342009c00301d609a42c981310115000e06b81090006001c009801d02ae12b45bf85ff005e20a411e8116805f042400180070026055c017801d16fe17fc091806901ae001c256885f026e045a034c003000e042400e8477036202bc109815711320494094807b0ed500760038780802700bc26d836f12be097c1be833304ee032c32a8b55015e01a406e806e800701f43a7801d002605dc2388002821323dc16e827f00560cfa079c55910910346024823d026e0b6407d40898572005201bc03706c2112a01bc26d009a00dc044829509950226265844b01e6006c0c08835017e18942f38037032e12dc14d821d01120a7c0e48843062a0452044c2e306b620d40844037889600dc18a826d0c4a006c00a8473040a179428f808901a100de312826d099611cc11184e70036087403084b7027617941f78439062e0c2c01b8362827709b44be8385005611cc00d801502f20a3405f81970112034428f8021004e04ec387870d0e161c143f68702825b15f437a407180e21c92095c09f0269049e27e8b7c80bb09a425b813500ba092a08bc4f709d902a63ce848b0151005600a8073021b00ac03e40e580ea17f402984ad0612039427b877e820b0df43b44075821a01cc017810d043e23dc03a84bd00a610141be83830d42041435d410d80a6101461980c9059200841c088bc81571d4c3a680450e0d005626882650fae04ac13f852d01560f6c08685230029035e29680d6821f00141c6410b9666085c59a406f966a29bc176806e820f0de43f4407986f201e2075c46d041611ca03fc07f119502f64768125119d026620685fd0afa026405ac2cd0451026620685fd0afa0bec442807f824a1dd2033c2f50099017e0c580530551008e0b7872c802b2eb408680150045013e0b280b8803300640a9404784da1aba022c00700a6116c23f804500ce0af40298045008e05a416d4047808e1c8c27b87af06de19aa023c59b06de0b6a022c3bd0e49010613d81490c3900f625c838d06fe286a012c0990e49008e0cf83050381005e62c81d08023001c002c0c909720ccc26c80b5008a00140088367002e07b401d814a802f017c16740118192001402284d904d20ccc25c801102b2005c00a812d0082041c087820f02aa05d446881490c2d005e19984b90022011426c84630009004600280c90666141c022803b0022005c47282330566076a00bc00501920ccc283803d008a011c011803b004a127c27f84d904d210f41cc88db0a3a07340ed8311002d011e2ba80cd0076005a01ec507066600f41b281e0807b001427e8b6d019200ec18b8036800b032419984b9000a00f402381db049e141c09381070531011e02280050666013c18b807e807b09a40f98005008a0d9c0f683330a0e052c01e81da800b001401fc0470461005e0088bfd001900160678269017a00141188017007e25ec0a640bd8782166c1b0814502fd01161e280b50666017406685b504d201140ed82c7039e09d2022c0cd019202f40228170816b128c15b4073816a020a036c073071a01b205ac62505060a4403980c904e601b61bf806c81671e7410a8752814b25fc4c0851080870b4c02181d08147086410685f2813330bc3a5404b8096077a03cc2bf016901c617d874a80df2cdc06f8afa80db01bc0368b19158201c408b8afa80e32cdc0388b2f046e08d40ee806f0dca) (ReplayFast.packedGroup 6 0x1e00283330ff6003c0ed8003111200840cc82bd002a018c22d805f0036001c1f3802f02ce101c2ee8355075a1a743ee805a805f017c00a8725005e01fc1e383c9023a021a00dc05f0006116c00a8889009e01cc00d802f0aa2050c03f85cb0ae60f1c04382f90079006e00a804f003501ce00187250e96059c10a859d0021018e3fd8005002a00e4279805f0086000c25783c5001e0664031805307c9016e058802e800f1364003404d85de0132019c3390065012613e8b8707e900c60088459001a00a200dc3cb0005005e1368060802b06140868073030a04343128015030a04341348593010500560c280d7006602ac07f8076801b09a400d820f001600540e6801704a20aac4688147035e16b2005c269061e0c6403e806909fa2fac0068033027e002a00dc11102550056018804d0036000c1348021071a0dfc030819500d2012405f801f002a01e415f816515f20c6c09a4031800a083c134805b00620ae4019813f03e62fac5e5830f013e002a018c03111a209a412380ef01ee07cc250848c8007000c3c5403d800600f2044c00306e1008e0018022810b000c059407b800609c203bc003044d01d6001809680df000c3c740638006050202fc00302e50176001816280a7000c0f2404f800607ea024c0030315011600187d48087000c3f3403980061fca01ac0030f7100be0018844805b000c3a9402980061e82012c0030e2d007e001872c803b000c3a0401580061dc2008c0030f25001e27f821900bd000e00180070022012400a84ad00ee1e5438c845903fe0ad42fe84bf00ea1d0a003c01b000d00560268011002a0df400f8062800f001c00e80030f190076012854b002a00440038527018218141ca85fd0b7a16c400a8011000e007c293803302261daa00ac011000e00540148187005200b403a801c805b001c0148011002a1d3410a80030f1a12ec44c86bd0bfa15f461780af00f500a600a802d005201d42fe857d005e059405a402f80220054016802900ea17f42be802f09b612b40e280b9021e1d440ff8706805f0bec0b28038805b009400a802d005e02140b280110a9617f425681250ede07fc02e870a805f000c00881250ee500b600a8011024a1d1a012c01106fa013200ac011077a009400a872f00361c0c08f872a802b00940448014804b001c3934015800e1c9c001872f00221c841b984ad0a9617f400d804280230054008802900ea17f42be802d0e4a00943a580b105f6013c010402d802a00a403a85fd0afa01bc39240158052014c392819d003200463c08007800e01d42fe85b1009a00b40088003003e005401982d50ed2079c3b9402d805e0f0c27e8081005900be008800700ea17f42d8804d00660b540018773000e01d42fe802f01160c8c01a804481170244008c01100590116047876e805f001c03a860300a600b439580f504d200b6016800700ea17f4029802f01261caa017c02d000e01d42fe857d0e56056c17d843b0f6e149c130402d800e01d42fe85d500a6000c1fd8661005a011425d802f000e036425d802f0066001c03a85fd08ae12b41218706805f001c02980750bfa115c27a857d07f6007c15a802e810f08bc019408184d201a203fc4f30bd9009e01382248027004c149407d80262d92036c013099d01ae009816080d3004c288405f802612aa01ec72b1076201c0e389228053007402680290006005405680490036017c33d803d0f5d017e0248003002a02b40cd88190ede08fc385404b878600ca021c72b03fe1c0a01ec01b009500a600e80e3003a21bc26d804d0472012417180290222102414080fd021500a6151801d809a010c00e8029000e0ab400180690bfa15f42fc86c9007900a60038043003a017c019895f000601a42fe857d05fa000c00381e70051017e003801d0086000c4af80690bfa15f402f8c2f0cce007c424405f803a000c003895f00d217f400f805e80d3152c1bd405f8086001c00e895f000615f4014805f0bf6152a02fc05f032201ac014405f81e6008200ec003000e01b402f806907860074021800f015e199c438813702be012404e84bb098901b602f8069000e010c026836f06fa15c40578049060101a6026801500be007402480d10006001c00f82c500d1017e0268003000e010c036817d002a018c02f406d878a010c026800f015e00cc00380030a4e01b41be874b120a0a9c07f83a080db149c05780070006199c43886011091018e0f38032805321c401486fe80bf001c431867d0ed1007600180070f1a013400e804300be018c02d803280c70df40f3405f800e1e0400980150006001c0be8269024a216402f81270065017e2a58605072a17ec5a381028087001c393403d903a14c442c403b857e013200cc01b0032018c165856d017604e201cc049038a23e42c340338eea00e43be80030efe12ec279803300a600ec295872b056a00d422c882900361e6201dc0390efa000c3bf80330076039405680050a4e068c021816d047500ee01c877d00061dfc01980750bfa140c01d803d000a010c02f888b0fbe0314478405f8a0613cc01a8508808700e43be80030efe12ec019805301320594021403d8a0600e43be80030efe13cc05e803508b200f400d81250f9500f601c807f0ef900ee06c803280731894019c039007600cc391800700fd00ee01987230072))) (q (ReplayFast.packedGroup 4 0xdc3c0400f80060014225836f02862b945338067009a2b6c56e835b06be0c2c2998ae3010e154c13583c9104900360018245000a009c01080bf0c4a112c1b7874b0e8e1c740a182d115ca299c0338132800f000c24c81d9048a018400280bf000a009c0bd4003800a0034001801f000e00b402f802308e9000e007800308ae0042007c00d0062140c003800f0032012c0088459008a00d403d8183025a187c00d825900dd006e23084130066001c1d481bf078e01d413180868033001c00d80190069006e007803100320114021818300b1003e00a80190071001e00f8005000e0074007826509fe01a4025802300be0922007c01f000a003c00c805c801f0014007804500331164008400f89fe0994034804b003e001c00e8531000a160c1ac80890721001e27f84d912f6167c06680cf11a600cc035800e800b00141b3801e800b00541e28367000a000c199805f0a4e013c1e5800d004900162b68367000a0a1c006818e800b0064002802b01420a5a002c007006e001c16583c50666001402f801109ea076c057806d004a1164042801e800f0f14003400f8192167c05180410341001e003800f0b02046401f400f8192001c01f8057004201b400a804f00be00140018333001e15441e585cb04fa1c92007c05f015e00a401a805308e9) (q (ReplayFast.packedGroup 3 0x1c407c4007800600140568037002a00343b987ef01f613cc12d40018006003c00a82450042112c003824106de00142d6808108be000439a87730ed2130c025814300a90006001800f041e005c0038081035209140028027017e002c18a803b00022bc45348065012a08242a040098006003c12280088027000c002800f048a0144120844b001a0dbc39c80c300960022008c0030a021214241800d0202112a004c0610011003600180050e42112c392804706de00dc006400f8996000a006c72700760122004c003048a0014003801312fa251c14e80bf004e0034001824500420014225836f001e1c943b480090076) (ReplayFast.packedGroup 2 0x6003c01b824500420904006800500021dac3c080090e7500060018005015a003c12280270002001c005801080131fb402580088023000c0078245000a009c0008013000d002e001800f048a0084225836f001a001401380110152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20951 : (runProg 6 (evenMask 217) (s20951,get4 s20951 0) p20951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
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
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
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
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h75 h78 h84 h90 h96 h102 h104 h107 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s20951 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5328 u90 90) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6506,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2579,Z3861⟩,⟨⟨(R u7 Z316 7),(R (R Z5528 u100 100) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 Z1585 96),Z6887,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u57 Z2942 57),Z4420⟩,⟨⟨Z615,(R (R Z5839 u112 112) u117 117),Z615,Z615⟩,⟨(R Z1894 u38 38),Z7298,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u62 Z3182 62),(R Z4900 u117 117)⟩,⟨⟨(R Z942 u20 20),(R Z6132 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,Z2261,Z3568,(R (R (R Z5172 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5378 u90 90) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1280 121),(R Z6568 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2629,Z3883⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5666 u100 100),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6924,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u121 Z2959 121),(R Z4656 u112 112)⟩,⟨⟨(R u7 Z707 7),Z5968,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1992 7),(R Z7510 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3260 u128 128),(R (R (R Z5078 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1072 u117 117),Z6268,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2320,Z3620,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5413 u90 90) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1427 96),Z6632,(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2669,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R Z490 u90 90),(R Z5696 u100 100),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1734 u38 38),(R Z7032 u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z3029 57),(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨Z758,Z6004,Z758,Z758⟩,⟨Z2149,(R Z7828 u116 116),Z2149,Z2149⟩,Z3378,(R (R Z5100 u20 20) u84 84)⟩,⟨⟨Z1105,(R Z6342 u116 116),Z1105,Z1105⟩,(R u126 Z2380 126),Z3738,(R (R Z5251 u100 100) u112 112)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R Z5484 u117 117),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z192 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1498,Z6715,Z1498,Z1498⟩,Z2836,(R Z4256 u90 90)⟩,⟨⟨(R u75 Z576 75),Z5777,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u107 Z1805 107),Z7078,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4842 u100 100) u112 112)⟩,⟨⟨(R u65 Z854 65),Z6068,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u107 (R u75 Z2222 75) 107),Z3503,(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117)⟩,⟨⟨(R u7 Z1145 7),Z6420,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2475 u40 40) u64 64),Z3803,Z5291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5353 u90 90) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z6520,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,Z2596,Z3866⟩,⟨⟨(R u71 Z330 71),Z5561,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1592,(R Z6891 u28 28),Z1592,Z1592⟩,(R u57 Z2946 57),(R Z4508 u100 100)⟩,⟨⟨Z644,(R (R Z5849 u112 112) u117 117),Z644,Z644⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z7310 u28 28),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,(R u126 Z3199 126),(R (R (R Z5061 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6148,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u107 Z2278 107),Z3574,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z35,(R Z5391 u90 90),Z35,Z35⟩,⟨(R (R Z1314 u28 28) u30 30),Z6592,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2652,(R Z3988 u90 90)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5671 u100 100),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6937,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u121 Z2963 121),(R Z4720 u117 117)⟩,⟨⟨(R u7 Z720 7),Z5978,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1997 7),(R Z7628 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3320,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩,⟨⟨Z1076,(R Z6288 u116 116),Z1076,Z1076⟩,Z2342,Z3649,Z5217⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5425,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1447,(R Z6648 u116 116),Z1447,Z1447⟩,Z2729,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z5761 u112 112),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1746,Z7059,Z1746,Z1746⟩,(R u121 Z3046 121),(R Z4777 u112 112)⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u112 112),Z6020,(R (R (R Z806 u72 72) u78 78) u112 112),(R (R (R Z806 u72 72) u78 78) u112 112)⟩,Z2160,Z3385,(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R Z1124 u118 118),(R Z6363 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2404,Z3758,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5493 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6740,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R u120 Z2856 120),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u75 Z580 75),(R Z5785 u117 117),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1822,Z7083,Z1822,Z1822⟩,(R (R Z3118 u116 116) u128 128),Z4860⟩,⟨⟨(R Z887 u20 20),Z6080,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u107 (R u75 Z2230 75) 107),Z3519,(R (R (R Z5150 u20 20) u84 84) u112 112)⟩,⟨⟨(R u71 Z1158 71),Z6448,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2509 57),Z3820,(R Z5297 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5358 u90 90) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,Z6532,Z1235,Z1235⟩,(R (R Z2612 u116 116) u118 118),Z3875⟩,⟨⟨(R u7 Z337 7),(R Z5573 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1605,Z6895,Z1605,Z1605⟩,(R u121 Z2950 121),(R Z4576 u117 117)⟩,⟨⟨Z651,(R Z5871 u117 117),Z651,Z651⟩,⟨(R u102 Z1957 102),(R Z7356 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z1041,Z6236,Z1041,Z1041⟩,Z2299,Z3591,(R (R Z5186 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5398 u90 90) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1364 u11 11) u28 28),Z6604,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,Z2659,(R Z4036 u117 117)⟩,⟨⟨(R u14 Z452 14),(R (R Z5683 u100 100) u117 117),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u65 Z1689 65),Z6942,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4753 u20 20) u84 84)⟩,⟨⟨(R u71 Z739 71),Z5986,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u57 Z2102 57),(R Z7737 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3339,(R (R Z5088 u20 20) u84 84)⟩,⟨⟨Z1082,Z6308,Z1082,Z1082⟩,Z2347,Z3708,(R Z5223 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5447 u100 100) u112 112),Z141,Z141⟩,⟨(R Z1471 u30 30),(R Z6668 u116 116),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2741,(R Z4192 u90 90)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z5766,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1758,Z7064,Z1758,Z1758⟩,(R u121 (R u107 Z3056 107) 121),(R Z4793 u90 90)⟩,⟨⟨(R u1 Z823 1),Z6030,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2183,Z3443,(R (R (R Z5111 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z1128 u118 118),Z6380,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R Z2426 u43 43),Z3763,Z5272⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5498,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1566,Z6856,Z1566,Z1566⟩,(R u120 (R u104 Z2914 104) 120),(R Z4344 u112 112)⟩,⟨⟨Z586,(R Z5824 u117 117),Z586,Z586⟩,⟨Z1832,Z7120,Z1832,Z1832⟩,Z3124,Z4866⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6108,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2253,Z3534,(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u71 Z1167 71),Z6464,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2541 121),Z3830,(R Z5309 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5374 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1274 121),(R Z6548 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2620,Z3879⟩,⟨⟨Z387,(R Z5583 u117 117),Z387,Z387⟩,⟨(R u96 Z1640 96),Z6900,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u121 Z2954 121),(R Z4636 u117 117)⟩,⟨⟨(R u14 Z661 14),Z5954,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z7393 u116 116),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R Z3233 u64 64),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z1049,Z6252,Z1049,Z1049⟩,Z2313,Z3596,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5404 u90 90) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u75 Z1381 75),Z6620,(R u75 Z1381 75),(R u75 Z1381 75)⟩,(R Z2663 u116 116),(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z470,(R (R (R Z5689 u100 100) u112 112) u117 117),Z470,Z470⟩,⟨(R u65 Z1698 65),(R Z6990 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4760 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),Z5996,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7792 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3357,(R (R (R Z5095 u20 20) u84 84) u112 112)⟩,⟨⟨Z1089,Z6324,Z1089,Z1089⟩,(R u62 (R u14 Z2358 14) 62),Z3715,Z5233⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5467,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1487,(R Z6704 u116 116),Z1487,Z1487⟩,(R u62 Z2781 62),Z4216⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R (R Z5770 u112 112) u117 117),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1788,Z7073,Z1788,Z1788⟩,(R u121 (R u107 Z3060 107) 121),Z4807⟩,⟨⟨(R u65 Z847 65),Z6048,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2188,Z3488,(R (R (R Z5130 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z1137 7),Z6404,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2443,Z3780,(R Z5285 u112 112)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R Z5524 u100 100),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u96 Z1580 96),(R Z6867 u116 116),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u57 Z2938 57),Z4384⟩,⟨⟨Z592,Z5831,Z592,Z592⟩,⟨Z1871,Z7148,Z1871,Z1871⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4885 u112 112) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6120,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2257,Z3550,(R (R Z5167 u20 20) u84 84)⟩,⟨⟨(R u71 Z1174 71),Z6492,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2556 u117 117),Z3854,(R (R Z5320 u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5330 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6508,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2581,Z3862⟩,⟨⟨(R u7 Z317 7),(R Z5531 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1586 96),Z6888,(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R u57 Z2943 57),(R Z4484 u100 100)⟩,⟨⟨Z625,(R Z5841 u112 112),Z625,Z625⟩,⟨(R Z1895 u38 38),Z7299,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u62 Z3191 62),(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨Z958,Z6136,Z958,Z958⟩,Z2262,Z3569,(R (R (R (R Z5174 u20 20) u84 84) u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5380 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6572,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2631,Z3886⟩,⟨⟨(R u65 Z418 65),(R Z5667 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6925,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u121 Z2960 121),(R (R Z4660 u112 112) u117 117)⟩,⟨⟨(R u7 Z713 7),Z5972,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1993 7),(R Z7520 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3261 u128 128),(R (R (R Z5080 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1073 u117 117),Z6272,(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2330,Z3632,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5414 u90 90) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1430,Z6638,Z1430,Z1430⟩,Z2674,(R (R (R Z4164 u20 20) u84 84) u112 112)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5698 u100 100) u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1735 u38 38),Z7053,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z3031 57),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u14 Z771 14),Z6008,(R u14 Z771 14),(R u14 Z771 14)⟩,Z2154,Z3380,(R (R Z5101 u20 20) u84 84)⟩,⟨⟨Z1108,Z6348,Z1108,Z1108⟩,(R u126 (R u102 Z2382 102) 126),Z3739,(R Z5252 u100 100)⟩⟩,⟨⟨⟨Z194,(R Z5488 u112 112),Z194,Z194⟩,⟨Z1499,Z6716,Z1499,Z1499⟩,Z2839,(R (R Z4268 u90 90) u100 100)⟩,⟨⟨(R u75 Z577 75),Z5778,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z7079,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R (R Z3094 u28 28) u64 64),(R Z4843 u100 100)⟩,⟨⟨(R u65 Z856 65),Z6072,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u107 Z2223 107),Z3505,(R (R (R Z5136 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z1146 7),Z6424,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2477 u64 64),Z3805,(R Z5292 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5355 u90 90) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u120 Z1212 120),Z6524,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2607 u116 116) u118 118),Z3868⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u72 72) u103 103),(R Z5562 u117 117),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u103 103),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u103 103)⟩,⟨Z1594,Z6892,Z1594,Z1594⟩,(R u57 Z2947 57),Z4560⟩,⟨⟨(R Z646 u78 78),(R Z5858 u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z7333 u28 28),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u126 Z3205 126),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6154,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2284,Z3575,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5393 u90 90) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,(R Z6596 u116 116),Z1341,Z1341⟩,Z2655,(R Z4004 u100 100)⟩,⟨⟨(R u65 Z430 65),(R (R Z5680 u100 100) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,Z6938,Z1659,Z1659⟩,(R u121 Z2964 121),Z4732⟩,⟨⟨(R u7 Z725 7),Z5980,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2083,(R Z7641 u116 116),Z2083,Z2083⟩,Z3322,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩,⟨⟨Z1077,Z6292,Z1077,Z1077⟩,Z2344,Z3651,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5427 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1461,Z6652,Z1461,Z1461⟩,Z2732,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨(R u75 Z531 75),Z5762,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u102 Z1755 102),Z7060,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u121 (R u107 Z3047 107) 121),Z4782⟩,⟨⟨Z811,(R Z6022 u116 116),Z811,Z811⟩,Z2161,Z3386,(R (R (R Z5108 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z1125 u118 118),Z6368,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2415,Z3759,Z5269⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5494,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1553,Z6764,Z1553,Z1553⟩,(R u120 Z2858 120),(R Z4324 u100 100)⟩,⟨⟨(R u75 Z581 75),(R Z5817 u112 112),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1826,Z7084,Z1826,Z1826⟩,(R (R Z3119 u116 116) u128 128),(R Z4861 u112 112)⟩,⟨⟨Z897,Z6086,Z897,Z897⟩,(R u107 (R u75 Z2233 75) 107),Z3521,(R (R Z5151 u20 20) u84 84)⟩,⟨⟨(R u71 Z1161 71),Z6452,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2512 57),Z3823,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1239 57),(R Z6536 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2613,Z3876⟩,⟨⟨(R u7 Z339 7),Z5576,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 Z1633 96),Z6897,(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u121 Z2951 121),Z4588⟩,⟨⟨(R u14 Z653 14),Z5930,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u102 Z1959 102),(R Z7358 u28 28),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z3230,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z1044,Z6240,Z1044,Z1044⟩,Z2304,Z3593,(R (R (R Z5188 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5399 u90 90) u112 112) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1372,Z6608,Z1372,Z1372⟩,(R Z2660 u116 116),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u14 Z453 14),(R Z5685 u100 100),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u65 Z1692 65),(R Z6957 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4754 u20 20) u84 84)⟩,⟨⟨(R u71 Z740 71),Z5988,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7746 u28 28) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3341,(R (R (R Z5090 u20 20) u84 84) u100 100)⟩,⟨⟨Z1083,(R Z6312 u28 28),Z1083,Z1083⟩,Z2348,Z3710,Z5227⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5448 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1472 u30 30),Z6672,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2743,Z4196⟩,⟨⟨Z546,Z5767,Z546,Z546⟩,⟨(R Z1762 u100 100),Z7067,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z3057 121),(R Z4797 u90 90)⟩,⟨⟨(R u65 Z840 65),Z6032,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2185,Z3454,(R (R Z5113 u20 20) u84 84)⟩,⟨⟨Z1129,Z6386,Z1129,Z1129⟩,(R Z2427 u43 43),Z3775,(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5504 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1574 u32 32),Z6859,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z4356 u117 117)⟩,⟨⟨Z588,Z5826,Z588,Z588⟩,⟨Z1833,(R Z7128 u28 28),Z1833,Z1833⟩,(R u62 (R u57 Z3125 57) 62),Z4877⟩,⟨⟨(R Z913 u84 84),Z6112,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2254,Z3545,(R (R Z5156 u20 20) u84 84)⟩,⟨⟨(R u71 Z1169 71),Z6468,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2542 121),Z3833,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5375 u90 90) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1276 121),(R Z6554 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2622,Z3880⟩,⟨⟨(R u1 Z392 1),Z5586,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1643 96),Z6920,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u121 Z2955 121),Z4644⟩,⟨⟨(R u14 Z663 14),Z5956,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u102 Z1968 102),(R Z7444 u28 28),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z3234 u64 64),(R (R (R Z5073 u20 20) u84 84) u90 90)⟩,⟨⟨Z1051,(R Z6256 u28 28),Z1051,Z1051⟩,Z2316,Z3609,(R (R Z5201 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5406 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u75 Z1384 75),(R Z6622 u116 116),(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R Z2664 u116 116),(R (R Z4136 u20 20) u84 84)⟩,⟨⟨Z481,(R (R Z5691 u100 100) u112 112),Z481,Z481⟩,⟨(R u65 Z1704 65),(R Z6992 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3019 57),(R (R (R Z4761 u20 20) u84 84) u112 112)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5998,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7799,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3372,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R Z1098 u30 30),Z6328,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u62 Z2360 62),Z3733,Z5234⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),Z5468,(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨Z1495,Z6708,Z1495,Z1495⟩,(R u62 Z2790 62),Z4224⟩,⟨⟨(R u75 Z573 75),(R Z5772 u112 112),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R Z1789 u43 43),Z7074,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z3071,(R Z4814 u100 100)⟩,⟨⟨(R u65 Z849 65),Z6052,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u107 Z2217 107),Z3498,(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112)⟩,⟨⟨(R u7 Z1139 7),Z6408,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u107 Z2446 107),Z3782,Z5286⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5525 u100 100) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1581 96),(R Z6879 u116 116),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u57 Z2939 57),Z4392⟩,⟨⟨Z599,(R Z5833 u117 117),Z599,Z599⟩,⟨Z1885,(R Z7168 u116 116),Z1885,Z1885⟩,(R u126 (R u121 Z3151 121) 126),(R Z4887 u112 112)⟩,⟨⟨Z917,Z6124,Z917,Z917⟩,Z2258,Z3563,(R (R (R Z5168 u20 20) u84 84) u117 117)⟩,⟨⟨(R u71 Z1175 71),(R Z6496 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2560,Z3858,(R Z5321 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5333 u90 90) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6512,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,Z2582,Z3863⟩,⟨⟨(R u71 Z324 71),Z5543,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1588 96),Z6889,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u57 Z2944 57),(R (R Z4488 u100 100) u112 112)⟩,⟨⟨Z637,(R Z5842 u112 112),Z637,Z637⟩,⟨Z1897,Z7300,Z1897,Z1897⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6142,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u107 Z2271 107),Z3570,(R (R (R Z5176 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5381 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6576,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2632,Z3934⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R Z5668 u100 100) u117 117),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6928,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R u121 Z2961 121),(R Z4672 u112 112)⟩,⟨⟨(R u7 Z714 7),Z5974,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1995 7),(R Z7562 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3317,(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112)⟩,⟨⟨(R Z1074 u117 117),Z6280,(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2334,Z3642,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5417 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1439 96),Z6644,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2680,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5704 u100 100) u117 117),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u102 Z1743 102),Z7056,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u57 Z3033 57),(R (R Z4767 u20 20) u84 84)⟩,⟨⟨(R Z783 u32 32),Z6014,(R Z783 u32 32),(R Z783 u32 32)⟩,Z2157,Z3382,(R (R (R Z5103 u20 20) u84 84) u100 100)⟩,⟨⟨Z1114,Z6356,Z1114,Z1114⟩,(R u126 (R u102 Z2391 102) 126),Z3754,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5489 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6732,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R Z2848 u56 56),(R Z4276 u90 90)⟩,⟨⟨(R u75 Z578 75),(R Z5779 u117 117),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1820,(R Z7080 u116 116),Z1820,Z1820⟩,(R (R Z3097 u28 28) u64 64),(R Z4847 u100 100)⟩,⟨⟨Z864,Z6074,Z864,Z864⟩,(R u107 (R u75 Z2224 75) 107),Z3506,(R (R (R Z5137 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z1148 7),Z6428,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2480 u40 40) u64 64),Z3806,(R (R Z5294 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z6526 u116 116),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,(R (R Z2608 u116 116) u118 118),Z3873⟩,⟨⟨(R u7 Z335 7),Z5565,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1597,Z6893,Z1597,Z1597⟩,(R u57 Z2948 57),(R Z4564 u112 112)⟩,⟨⟨(R Z647 u78 78),(R Z5859 u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z7353 u28 28),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u126 Z3206 126),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨Z1023,Z6160,Z1023,Z1023⟩,(R (R Z2294 u100 100) u112 112),Z3579,(R (R Z5182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5395 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1352,Z6600,Z1352,Z1352⟩,Z2657,Z4012⟩,⟨⟨(R u65 Z431 65),(R Z5681 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),Z6939,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R u71 Z733 71),Z5982,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u57 Z2089 57),(R Z7648 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩,⟨⟨Z1079,Z6300,Z1079,Z1079⟩,Z2345,Z3663,Z5220⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5444 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1469 u30 30),Z6660,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2735,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u107 (R u75 Z535 75) 107),Z5763,(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u102 Z1756 102),Z7061,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u121 Z3048 121),(R Z4789 u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z6024 u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2162,Z3388,(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R Z1126 u118 118),Z6374,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2417,Z3760,(R Z5270 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5495 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1564,(R Z6769 u28 28),Z1564,Z1564⟩,(R u120 Z2860 120),Z4332⟩,⟨⟨(R u75 Z582 75),(R (R Z5819 u112 112) u117 117),(R u75 Z582 75),(R u75 Z582 75)⟩,⟨Z1827,Z7107,Z1827,Z1827⟩,(R Z3120 u128 128),Z4862⟩,⟨⟨Z909,Z6092,Z909,Z909⟩,(R u107 Z2236 107),Z3524,(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R u71 Z1163 71),(R Z6456 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u57 Z2518 57),Z3824,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5361 u90 90) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),(R Z6542 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2617,Z3877⟩,⟨⟨(R u7 Z340 7),(R Z5577 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1637 96),Z6898,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u121 Z2952 121),(R Z4624 u112 112)⟩,⟨⟨(R u14 Z654 14),Z5942,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z7360 u28 28) u116 116),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3231,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨⟨Z1046,Z6244,Z1046,Z1046⟩,Z2308,Z3594,(R (R (R Z5189 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5401 u90 90) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u75 Z1373 75),Z6614,(R u75 Z1373 75),(R u75 Z1373 75)⟩,(R Z2661 u116 116),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z456,(R (R Z5687 u100 100) u112 112),Z456,Z456⟩,⟨(R u65 Z1694 65),Z6978,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4756 u20 20) u84 84) u100 100)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5990 u28 28),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u121 Z2115 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3351,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨Z1086,Z6316,Z1086,Z1086⟩,(R u62 Z2351 62),Z3712,(R Z5228 u112 112)⟩⟩,⟨⟨⟨Z163,(R Z5449 u100 100),Z163,Z163⟩,⟨Z1479,(R Z6694 u116 116),Z1479,Z1479⟩,Z2744,Z4197⟩,⟨⟨Z561,(R Z5768 u112 112),Z561,Z561⟩,⟨Z1765,Z7068,Z1765,Z1765⟩,(R u121 (R u107 Z3058 107) 121),(R Z4801 u100 100)⟩,⟨⟨(R u65 Z843 65),Z6040,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2186,Z3458,(R (R Z5114 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),Z6392,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2439 107),Z3776,Z5275⟩⟩,⟨⟨⟨Z247,(R Z5505 u117 117),Z247,Z247⟩,⟨(R Z1577 u32 32),(R Z6861 u116 116),(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R u57 Z2935 57),Z4364⟩,⟨⟨Z589,Z5827,Z589,Z589⟩,⟨Z1834,(R Z7133 u28 28),Z1834,Z1834⟩,(R u62 (R u57 Z3129 57) 62),Z4882⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6114,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2255,Z3546,(R (R (R Z5165 u20 20) u84 84) u112 112)⟩,⟨⟨(R u71 Z1171 71),Z6472,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u121 Z2547 121),Z3835,(R (R Z5315 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5376 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1277 121),(R Z6560 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2623,Z3881⟩,⟨⟨(R u1 Z404 1),(R Z5664 u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u96 Z1644 96),(R Z6922 u28 28),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u121 Z2957 121),Z4645⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z5958,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7449 u28 28),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R Z3258 u128 128),(R (R (R Z5074 u20 20) u84 84) u90 90)⟩,⟨⟨Z1060,Z6260,Z1060,Z1060⟩,Z2318,Z3610,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5407 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1389,(R Z6624 u116 116),Z1389,Z1389⟩,Z2665,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5692 u100 100) u112 112),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1712,(R Z6997 u28 28),Z1712,Z1712⟩,(R u57 Z3020 57),(R (R Z4762 u20 20) u84 84)⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z6000,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7801 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3373,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R Z1101 u30 30),Z6334,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u62 (R u14 Z2364 14) 62),Z3735,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R Z5469 u117 117),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1496,(R Z6712 u116 116),Z1496,Z1496⟩,(R (R Z2795 u38 38) u56 56),(R Z4240 u117 117)⟩,⟨⟨(R u75 Z574 75),(R Z5773 u112 112),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R Z1790 u43 43),Z7075,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3079,Z4825⟩,⟨⟨(R u65 Z851 65),Z6056,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u107 (R u75 Z2219 75) 107),Z3500,(R (R (R Z5132 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z1141 7),(R Z6412 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2451 u103 103) u112 112),Z3783,Z5287⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5526 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1582 96),Z6885,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u57 Z2940 57),Z4404⟩,⟨⟨(R u14 Z605 14),(R Z5834 u117 117),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1888,Z7295,Z1888,Z1888⟩,(R u126 (R u121 Z3156 121) 126),(R Z4888 u112 112)⟩,⟨⟨(R Z938 u20 20),Z6128,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2259,Z3564,(R (R Z5170 u20 20) u84 84)⟩,⟨⟨Z1177,Z6500,Z1177,Z1177⟩,Z2573,Z3859,(R Z5322 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5338 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),Z6518,(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,Z2585,Z3864⟩,⟨⟨(R u71 Z325 71),Z5560,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1589 96),Z6890,(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R u57 Z2945 57),(R Z4492 u100 100)⟩,⟨⟨Z641,(R (R Z5848 u112 112) u117 117),Z641,Z641⟩,⟨(R u102 Z1902 102),Z7303,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u126 Z3198 126),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6144,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u107 Z2272 107),Z3572,(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5390 u90 90) u112 112),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1312 u28 28),Z6580,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2651,(R (R Z3980 u20 20) u84 84)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5670 u100 100),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6934,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u121 Z2962 121),Z4704⟩,⟨⟨(R u7 Z719 7),Z5976,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1996 7),Z7601,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3318,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1075 u117 117),Z6284,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2336,Z3645,Z5216⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5419 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6646 u116 116),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2723,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z5707 u100 100),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u102 Z1744 102),(R Z7058 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u121 Z3045 121),Z4774⟩,⟨⟨(R u96 Z790 96),Z6016,(R u96 Z790 96),(R u96 Z790 96)⟩,Z2159,Z3384,(R (R Z5105 u20 20) u84 84)⟩,⟨⟨Z1119,Z6360,Z1119,Z1119⟩,Z2401,Z3756,(R (R Z5254 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5490 u112 112) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1535 126),Z6733,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2850 u56 56),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u75 Z579 75),(R Z5784 u117 117),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨Z1821,Z7081,Z1821,Z1821⟩,Z3107,(R Z4848 u100 100)⟩,⟨⟨Z882,Z6076,Z882,Z882⟩,(R u107 (R u75 Z2225 75) 107),Z3517,(R (R Z5149 u20 20) u84 84)⟩,⟨⟨(R u7 Z1149 7),Z6440,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2507,Z3817,(R Z5296 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5357 u90 90) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z6528 u116 116),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,(R Z2611 u118 118),Z3874⟩,⟨⟨(R u7 Z336 7),(R Z5566 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1598,Z6894,Z1598,Z1598⟩,(R u121 Z2949 121),Z4568⟩,⟨⟨(R Z650 u78 78),Z5862,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7355 u28 28),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u126 Z3209 126),(R (R (R Z5066 u20 20) u84 84) u112 112)⟩,⟨⟨Z1032,Z6168,Z1032,Z1032⟩,Z2295,Z3589,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5397 u90 90) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1359,Z6602,Z1359,Z1359⟩,Z2658,Z4028⟩,⟨⟨Z440,(R Z5682 u100 100),Z440,Z440⟩,⟨(R u1 Z1672 1),Z6940,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4752 u20 20) u84 84) u90 90)⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5984,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u57 Z2100 57),(R Z7683 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3333,(R (R (R Z5087 u20 20) u84 84) u90 90)⟩,⟨⟨Z1080,Z6304,Z1080,Z1080⟩,Z2346,Z3707,Z5221⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5446 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1470 u30 30),Z6664,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2740,(R (R Z4188 u20 20) u84 84)⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z5764 u117 117),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u102 Z1757 102),Z7062,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u121 Z3055 121),(R (R Z4792 u90 90) u112 112)⟩,⟨⟨(R u1 Z817 1),Z6028,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2177,Z3433,(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R Z1127 u118 118),Z6376,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2425,Z3762,Z5271⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5497,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1565,(R (R Z6846 u28 28) u116 116),Z1565,Z1565⟩,(R (R Z2877 u103 103) u117 117),Z4340⟩,⟨⟨Z584,(R Z5822 u112 112),Z584,Z584⟩,⟨Z1828,Z7114,Z1828,Z1828⟩,(R (R Z3123 u116 116) u128 128),(R Z4864 u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6100,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2242,Z3531,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩,⟨⟨(R u71 Z1165 71),Z6460,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2535 121),Z3825,(R Z5308 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5362 u90 90) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1248 57),(R Z6544 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2619,Z3878⟩,⟨⟨(R u7 Z342 7),Z5580,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 Z1638 96),(R Z6899 u116 116),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u121 Z2953 121),Z4632⟩,⟨⟨(R u14 Z657 14),Z5950,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7366,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R Z3232 u64 64),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z1047,Z6248,Z1047,Z1047⟩,Z2310,Z3595,(R (R Z5196 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5402 u90 90) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u75 Z1375 75),Z6616,(R u75 Z1375 75),(R u75 Z1375 75)⟩,(R Z2662 u116 116),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R u14 Z459 14),(R (R Z5688 u100 100) u112 112),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u65 Z1695 65),(R Z6980 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z5992 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u121 Z2117 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3353,(R (R Z5094 u20 20) u84 84)⟩,⟨⟨Z1088,Z6320,Z1088,Z1088⟩,(R u62 Z2354 62),Z3713,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5466 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1481,(R Z6702 u116 116),Z1481,Z1481⟩,(R u62 Z2777 62),(R Z4205 u100 100)⟩,⟨⟨Z564,(R Z5769 u112 112),Z564,Z564⟩,⟨(R Z1787 u43 43),Z7070,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z3059 121),Z4805⟩,⟨⟨(R u65 Z845 65),Z6044,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2187,Z3471,(R (R (R Z5128 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z1135 7),Z6400,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2440 107),Z3778,Z5276⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5522 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1579,Z6865,Z1579,Z1579⟩,(R u57 Z2936 57),(R Z4376 u100 100)⟩,⟨⟨Z591,(R Z5828 u117 117),Z591,Z591⟩,⟨Z1838,Z7141,Z1838,Z1838⟩,(R u62 (R u57 Z3130 57) 62),(R Z4883 u112 112)⟩,⟨⟨(R Z915 u90 90),Z6115,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2256,Z3547,(R (R Z5166 u20 20) u84 84)⟩,⟨⟨(R u71 Z1172 71),Z6484,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2548 121),Z3837,(R Z5317 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5377 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1279 121),(R (R Z6562 u28 28) u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2626,Z3882⟩,⟨⟨(R u1 Z405 1),(R (R Z5665 u100 100) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u96 Z1649 96),Z6923,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u121 Z2958 121),Z4648⟩,⟨⟨Z705,Z5960,Z705,Z705⟩,⟨(R u7 Z1990 7),(R Z7502 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3259 u128 128),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100)⟩,⟨⟨Z1070,Z6264,Z1070,Z1070⟩,Z2319,Z3613,(R (R Z5204 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5410 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1426 96),Z6628,(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2668,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5694 u100 100) u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1726,Z7005,Z1726,Z1726⟩,(R u57 Z3022 57),(R (R Z4763 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),Z6002,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2147,(R Z7813 u116 116),Z2147,Z2147⟩,Z3375,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩,⟨⟨Z1103,Z6340,Z1103,Z1103⟩,(R u62 (R u14 Z2367 14) 62),Z3737,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z5482,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z1497,Z6713,Z1497,Z1497⟩,Z2825,Z4252⟩,⟨⟨(R u75 Z575 75),(R Z5775 u117 117),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R Z1791 u43 43),Z7076,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R Z3092 u64 64),(R Z4839 u100 100)⟩,⟨⟨(R u65 Z853 65),Z6060,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u107 Z2220 107),Z3501,(R (R (R Z5133 u20 20) u84 84) u100 100)⟩,⟨⟨(R u7 Z1143 7),Z6416,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2461,Z3801,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5527 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 Z1583 96),Z6886,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u57 Z2941 57),(R Z4405 u117 117)⟩,⟨⟨(R u14 Z609 14),(R Z5838 u112 112),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1893 u38 38),(R Z7297 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 (R u121 Z3157 121) 126),Z4893⟩,⟨⟨(R Z940 u20 20),(R Z6130 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2260,Z3566,(R (R Z5171 u20 20) u84 84)⟩,⟨⟨Z1182,Z6504,Z1182,Z1182⟩,Z2576,Z3860,(R Z5326 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20951 ok20951)
