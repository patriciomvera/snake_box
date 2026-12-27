import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s34918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 128652189450247) (lf 57349) (lf 57349)) (node (lf 53330676293663) (lf 8855419025868775440412) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738289045536) (lf 954875279242330188) (lf 35738289045536) (lf 35738289045536)) (node (lf 12913288357382577569822) (lf 909808494495481876) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 1187977) (lf 918833289358835764) (lf 1187977) (lf 1187977)) (node (lf 1433767) (lf 981879284820557868) (lf 1433767) (lf 1433767)) (node (lf 13893181639) (lf 828739306377019400) (lf 13893181639) (lf 13893181639)) (node (lf 130857051930790) (lf 7231979445490303877146) (lf 130857051930790) (lf 130857051930790))) (node (node (lf 5436219409) (lf 1053952273296474184) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 9371927873127721943092) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 8191147077034557440008) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 936839988938145830) (lf 974899) (lf 974899))) (node (node (lf 101165808402580) (lf 1144046256076603504) (lf 101165808402580) (lf 101165808402580)) (node (lf 4228177943) (lf 9371846814931498893376) (lf 4228177943) (lf 4228177943)) (node (lf 1745107) (lf 6272613637970259607564) (lf 1745107) (lf 1745107)) (node (lf 3277083) (lf 936853183077679166) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 1008892087498440732) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 7084360466799689891884) (lf 12953329821) (lf 12953329821)) (node (lf 3615931174303144902723) (lf 8412724220483030745172) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 9371954918371161129118) (lf 828759098526138390) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 80999653353768227677749252) (lf 98965375615028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882259080) (lf 7527109350565335220276) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120437257) (lf 7010438362724686807048) (lf 44535120437257) (lf 44535120437257)) (node (lf 129207851638955) (lf 747685504979615776) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10134659219) (lf 112158239719431) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 7379562422871689527354) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449731143) (lf 855758701897170952) (lf 7449731143) (lf 7449731143)) (node (lf 8121024600) (lf 7674701312056231444522) (lf 8121024600) (lf 8121024600))) (node (node (lf 120407194820755) (lf 7822230220953321111580) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325099) (lf 8855446067257749012544) (lf 12819325099) (lf 12819325099)) (node (lf 48384216432660) (lf 7010528436916257636364) (lf 48384216432660) (lf 48384216432660)) (node (lf 3162411) (lf 999907975907491910) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 864785690750451723) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 7527136367765052981292) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 1008926171352268890) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101198496) (lf 891795196571336726) (lf 15101198496) (lf 15101198496))) (node (node (lf 253963) (lf 1053944576715079738) (lf 253963) (lf 253963)) (node (lf 129205167022243) (lf 8855301945472603127860) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 7305631303900850290696) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 882793493800976416) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182836931262867980292) (lf 116556286296075) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106114751766673) (lf 9371846811632964010042) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 999873890375893000) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227907) (lf 855780692129726512) (lf 3227907) (lf 3227907))) (node (node (lf 17594132365324) (lf 7379562406379015110684) (lf 17594132365324) (lf 17594132365324)) (node (lf 1482909) (lf 918844283200045128) (lf 1482909) (lf 1482909)) (node (lf 53332287332425) (lf 891789697939456012) (lf 53332287332425) (lf 53332287332425)) (lf 3293511))) (node (node (node (lf 73735) (lf 1080958476085460999) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 8043699245025388494892) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182341) (lf 1080987063925211232) (lf 125908377182341) (lf 125908377182341)) (node (lf 57181383442468) (lf 7453223280784909303834) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1302663) (lf 1053947875249963072) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 8633995059783214399540) (lf 11879686315) (lf 11879686315)) (node (lf 8043708269824413548682) (lf 7305658325498614562824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856913489) (lf 7231979450987862016036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1252017190627065862) (lf 123154362990688) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12550824099) (lf 9371954898024021098554) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579089) (lf 7674512144379207122956) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244303) (lf 111063023288394) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 9371846795140289593372) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117051) (lf 8634085142770878251080) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610245001371) (lf 6272613642368306118676) (lf 122610245001371) (lf 122610245001371)) (lf 3342687)))) (node (node (node (node (lf 548869) (lf 810733703893778460) (lf 548869) (lf 548869)) (node (lf 53330676293649) (lf 8855446047466539712540) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575585) (lf 8855446073854818779212) (lf 12953575585) (lf 12953575585)) (node (lf 15101321423) (lf 7305604289999667413014) (lf 15101321423) (lf 15101321423))) (node (node (lf 106507) (lf 1008905281637974068) (lf 106507) (lf 106507)) (node (lf 12416589991) (lf 1008900882584829996) (lf 12416589991) (lf 12416589991)) (node (lf 1646665) (lf 630578720528236552) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 7305793443383040573466) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940557) (lf 109959216431111) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 1008905280631341108) (lf 11879702699) (lf 11879702699)) (node (lf 114362968260748) (lf 882806691161735176) (lf 114362968260748) (lf 114362968260748)) (node (lf 64877763379250) (lf 7010555475006696325162) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1269787) (lf 7379472334386467536924) (lf 1269787) (lf 1269787)) (node (lf 64875347197974) (lf 8043735284817523802176) (lf 64875347197974) (lf 64875347197974)) (node (lf 1794259) (lf 7453205258689818394636) (lf 1794259) (lf 1794259)) (node (lf 3211553) (lf 891820484265033796) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204363) (lf 1026906486276390940) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 8043591158634331406380) (lf 12953329809) (lf 12953329809)) (node (lf 15235326147) (lf 9371954912317672259668) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 891813891356016662) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017453136196747268) (lf 864793392365174842) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 32438613270563) (lf 8412553066105004310580) (lf 32438613270563) (lf 32438613270563)) (node (lf 57730333810761) (lf 5903651732698609958920) (lf 57730333810761) (lf 57730333810761)) (node (lf 129207784521898) (lf 765699903489130528) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10403111059) (lf 981901276059746388) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 8412580091001303466042) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966989007) (lf 882780300735184904) (lf 14966989007) (lf 14966989007)) (node (lf 69826908110910) (lf 891806191687614506) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 8043492070650799079562) (lf 8633886960198017777692) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 1026926276210622528) (lf 105015911276715) (lf 105015911276715)) (node (lf 117112082825364) (lf 7453277316283856453644) (lf 117112082825364) (lf 117112082825364)) (node (lf 3309867) (lf 111057654448202) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 918828891043889196) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 8855301941074556616748) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 1026940569861783642) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772459235) (lf 999881586957287446) (lf 15772459235) (lf 15772459235))) (node (node (lf 385055) (lf 102263910498362) (lf 385055) (lf 385055)) (node (lf 8633913990596238000266) (lf 7822320306140008218676) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 58829979623499) (lf 6493992579054663139336) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194287) (lf 7674755349754201849888) (lf 16175194287) (lf 16175194287))) (node (node (lf 14295408787) (lf 1026940568519524359) (lf 14295408787) (lf 14295408787)) (node (lf 16174817457) (lf 8043735281518988918842) (lf 16174817457) (lf 16174817457)) (node (lf 101553310987325458780586000) (lf 5534689831825006821388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 891809490222497840) (lf 3318163) (lf 3318163))) (node (node (lf 10537361557) (lf 8412580074508629049372) (lf 10537361557) (lf 10537361557)) (node (lf 4362592315) (lf 8412670170690432434248) (lf 4362592315) (lf 4362592315)) (node (lf 1549291054346960968) (lf 909804097522712588) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3178833))) (node (node (node (lf 1122439) (lf 94567329103916) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 8855355984270085161004) (lf 12148121765) (lf 12148121765)) (node (lf 8412670170696942895236) (lf 1053967665184194660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369781412) (lf 747682206444732442) (lf 15369781412) (lf 15369781412))) (node (node (lf 1695903) (lf 105562445381696) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 8043735278220454035508) (lf 11879686309) (lf 11879686309)) (node (lf 8634058124478159274122) (lf 6494019600652427411464) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129789796432) (lf 999889283538681892) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 10805764245) (lf 1080989262411497483) (lf 10805764245) (lf 10805764245)) (node (lf 29140480991253) (lf 1053944575440011322) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353681) (lf 8781316788803793485836) (lf 132506252353681) (lf 132506252353681)) (node (lf 3178773) (lf 122058139484248) (lf 3178773) (lf 3178773))) (node (node (lf 10805829787) (lf 8855355975473992138780) (lf 10805829787) (lf 10805829787)) (node (lf 140200551866527) (lf 8634103157169387765832) (lf 140200551866527) (lf 140200551866527)) (node (lf 120410617757850) (lf 720657310145576980) (lf 120410617757850) (lf 120410617757850)) (lf 3162479)))) (node (node (node (node (lf 286739) (lf 837755301926486044) (lf 286739) (lf 286739)) (node (lf 10625756967207516225552) (lf 8855464061865049227292) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953526433) (lf 1026932873280389196) (lf 12953526433) (lf 12953526433)) (node (lf 140202833862815) (lf 720658409657204758) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1155211) (lf 1026919680415924276) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 9371972904725949218860) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 7305577260705321746440) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 891797394520850458) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879587985) (lf 954875280517398604) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 1026919679140855860) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 101164197281800) (lf 5436465227) (lf 5436465227)) (node (lf 15168323762) (lf 909828291207708714) (lf 15168323762) (lf 15168323762))) (node (node (lf 50031738707987) (lf 8412490002516081475612) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581241) (lf 8855392024062220468288) (lf 1581241) (lf 1581241)) (node (lf 14698569875) (lf 7453223273088327909388) (lf 14698569875) (lf 14698569875)) (node (lf 3195173) (lf 936856480538820676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 85770967646236) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 8855247897879028072492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235375299) (lf 9371972926716181774420) (lf 15235375299) (lf 15235375299)) (node (lf 53332622835744) (lf 7305766419586253045782) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 6346382602072256233604) (lf 954865384644313146) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827831861283) (lf 9371783757939645825076) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455614661) (lf 6493947543058389352456) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929871) (lf 891813892027105312) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161240211) (lf 1026937269984591879) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 7527172404258653405242) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714443) (lf 8191246156226359771144) (lf 16040714443) (lf 16040714443)) (node (lf 17114710238) (lf 999892582073565226) (lf 17114710238) (lf 17114710238))) (node (node (lf 1286173) (lf 7084387479601361141788) (lf 1286173) (lf 1286173)) (node (lf 1581243) (lf 9372026958916594040896) (lf 1581243) (lf 1581243)) (node (lf 14967005335) (lf 101164465717260) (lf 14967005335) (lf 14967005335)) (node (lf 3260721) (lf 130849266532440) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10000375941) (lf 981879286095626284) (lf 10000375941) (lf 10000375941)) (node (lf 55528357404707) (lf 8043681230626878980140) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907840344261) (lf 9372026973210245202010) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859779) (lf 7010483408616565243930) (lf 1859779) (lf 1859779))) (node (node (lf 1187979) (lf 900825487919087680) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 8633977045384704884788) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813212455107) (lf 7453223270889304653832) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040943823) (lf 7305658340891777351716) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295474325) (lf 119854821228555) (lf 14295474325) (lf 14295474325)) (node (lf 1466419) (lf 954865383637680186) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 6124985642184786214924) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260681) (lf 882809992917844030) (lf 3260681) (lf 3260681))) (node (node (lf 720662262378037388) (lf 9371810766343270563868) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592303) (lf 9371900862525073948744) (lf 4362592303) (lf 4362592303)) (node (lf 52232909840411) (lf 675621313871790100) (lf 52232909840411) (lf 52232909840411)) (lf 3227993))) (node (node (node (lf 1122313) (lf 837768490630152203) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 8265096202707324796972) (lf 15369412773) (lf 15369412773)) (node (lf 12027628456416746422278) (lf 1080992561483350122) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040878279) (lf 828759098794573850) (lf 16040878279) (lf 16040878279))) (node (node (lf 1140957193) (lf 918844284475113544) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 8855392017465150701620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336231399437) (lf 7453250292487068925960) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507191877809) (lf 882796792335859750) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458903) (lf 125353654681700) (lf 12416458903) (lf 12416458903)) (node (lf 3557064724) (lf 7527172407557188288576) (lf 3557064724) (lf 3557064724)) (node (lf 8855446076609906966672) (lf 5903651734897633214476) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3211543) (lf 7674728344649111994430) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 8412670146501176623132) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 8855491107652069310536) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701915) (lf 792714904183635988) (lf 69825498701915) (lf 69825498701915)) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 918820095219302428) (lf 1106053) (lf 1106053)) (node (lf 12953329823) (lf 9371999917527620468764) (lf 12953329823) (lf 12953329823)) (node (lf 1597507) (lf 8412697198885266473044) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 747680007421476886) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1155085) (lf 1080962874132037643) (lf 1155085) (lf 1155085)) (node (lf 101166882275492) (lf 9372026947921477763116) (lf 101166882275492) (lf 101166882275492)) (node (lf 57730333745223) (lf 666607518621007880) (lf 57730333745223) (lf 57730333745223)) (node (lf 60480320782378) (lf 84669375381530) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1204243) (lf 1053954472319729740) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 9371999930721760002100) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 7231979435594699227144) (lf 5302214727) (lf 5302214727)) (node (lf 66528440295513) (lf 1071957877793341482) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 87421711769747) (lf 6862999529118679597084) (lf 87421711769747) (lf 87421711769747)) (node (lf 34088820293674) (lf 8412697187890150195264) (lf 34088820293674) (lf 34088820293674)) (node (lf 48933972254741) (lf 7453232280287582666764) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227943) (lf 936857580050448454) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 810742494416699403) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 8043618180232095678508) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 1080980466855444564) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101313232) (lf 882787996242837526) (lf 15101313232) (lf 15101313232))) (node (node (lf 7527046286980775231620) (lf 1008908580172857402) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204361732267) (lf 8043645206227906461748) (lf 129204361732267) (lf 129204361732267)) (node (lf 936859236700815496) (lf 693629115311538184) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503521126143666798638) (lf 101165808025632) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 46732801122323) (lf 1080980466318344203) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686383) (lf 8412616119798322495546) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 909801897425715208) (lf 1712209) (lf 1712209)) (node (lf 140203706269886) (lf 101166881767472) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143888187405) (lf 8264979100320919928860) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581237) (lf 8265060189303468556360) (lf 1581237) (lf 1581237)) (node (lf 14899888278) (lf 7453340366678639755276) (lf 14899888278) (lf 14899888278)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 1008900883859898412) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 8855337969871575646252) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571875973) (lf 1026943868396666976) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 6272631660065350516762) (lf 1876069) (lf 1876069))) (node (node (lf 1695889) (lf 1008911878707740736) (lf 1695889) (lf 1695889)) (node (lf 26391299309580) (lf 7822338320538517733428) (lf 26391299309580) (lf 26391299309580)) (node (lf 129206375243971) (lf 8781388844198808289288) (lf 129206375243971) (lf 129206375243971)) (node (lf 17114718415) (lf 7010555471708161441828) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108525670533) (lf 1026943867054456843) (lf 117108525670533) (lf 117108525670533)) (node (lf 483379) (lf 981886981401952314) (lf 483379) (lf 483379)) (node (lf 123709085556937) (lf 7010429357724455305228) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195149) (lf 107764488273988) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 8265042150715703230492) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956063) (lf 8855419050058031251528) (lf 69823350956063) (lf 69823350956063)) (node (lf 51683154018330) (lf 7010456383720266088468) (lf 51683154018330) (lf 51683154018330)) (lf 3211615))) (node (node (node (lf 1188989884648439812) (lf 864790093830291508) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1368103) (lf 954857687056285740) (lf 1368103) (lf 1368103)) (node (lf 1468216364241534982) (lf 5682227753418909384712) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 15973761222) (lf 891813891624452122) (lf 15973761222) (lf 15973761222))) (node (node (lf 3288473609) (lf 1008916276754251848) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 8412697181293080428596) (lf 4228259887) (lf 4228259887)) (node (lf 42336164282380) (lf 7010555456314998652936) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507124760752) (lf 891803992664358950) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12416360585) (lf 128652189565034) (lf 12416360585) (lf 12416360585)) (node (lf 12416622741) (lf 8412616123096857378880) (lf 12416622741) (lf 12416622741)) (node (lf 6107603027) (lf 7010456379322219577356) (lf 6107603027) (lf 6107603027)) (node (lf 3326231) (lf 891817185730150462) (lf 3326231) (lf 3326231))) (node (node (lf 14966579351) (lf 9371900838335818137628) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 9372026963314640552008) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393756454942) (lf 882786896731209748) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 9329115143) (lf 90117) (lf 90117)) (node (lf 35736342732817) (lf 981870488727535644) (lf 35736342732817) (lf 35736342732817)) (node (lf 4362469408) (lf 9371900864724097204300) (lf 4362469408) (lf 4362469408)) (node (lf 15101321435) (lf 81370840498196) (lf 15101321435) (lf 15101321435))) (node (node (lf 13490069641) (lf 954862086377865268) (lf 13490069641) (lf 13490069641)) (node (lf 11879637157) (lf 9371927868729675431980) (lf 11879637157) (lf 11879637157)) (node (lf 1646791) (lf 7010393326728413020168) (lf 1646791) (lf 1646791)) (node (lf 66528037642341) (lf 855768597501820954) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940489) (lf 1080973869248479239) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 8412724202890844700724) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 792708308187611144) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 999890383050309670) (lf 811091) (lf 811091))) (node (node (lf 101165137297544) (lf 139647305891960) (lf 101165137297544) (lf 101165137297544)) (node (lf 7986470935) (lf 7822338327135587500096) (lf 7986470935) (lf 7986470935)) (node (lf 14698586323) (lf 828750301761896460) (lf 14698586323) (lf 14698586323)) (node (lf 3293467) (lf 999903577189843006) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1204359) (lf 1008892087766876188) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 7379508371979579588652) (lf 15100813469) (lf 15100813469)) (node (lf 13356277955) (lf 8634085149367948017748) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 7010555464011580047382) (lf 1843297) (lf 1843297))) (node (node (lf 81000833945388945089052676) (lf 1144013269854748683) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 7822257255745224917044) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 7305586267904576503816) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857656139978) (lf 828755800662294560) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10403094675) (lf 112158239719435) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 7822284280641524072506) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449862223) (lf 855758702970912776) (lf 7449862223) (lf 7449862223)) (node (lf 2089087) (lf 855777393594843178) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 8043591149838238384156) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325083) (lf 1008911877701107776) (lf 12819325083) (lf 12819325083)) (node (lf 117112149942421) (lf 7453250294686092181516) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195179) (lf 1071965570348154950) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 864785695783780396) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 7822284272944942678060) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342723) (lf 9371954915616207143002) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 909809594007109654) (lf 1859683) (lf 1859683))) (node (node (lf 385035) (lf 1080966172666970123) (lf 385035) (lf 385035)) (node (lf 6862972516324592599178) (lf 864790092555223092) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033081294923) (lf 720650713075810312) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192090799) (lf 7674737335355692335136) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981046450943836164) (lf 116557561659476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132504104607917) (lf 7822338323837052616762) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395921) (lf 74773770731528) (lf 53331750395921) (lf 53331750395921)) (node (lf 3252619) (lf 8781505959779352690736) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397525) (lf 7822284264148849655836) (lf 88521223397525) (lf 88521223397525)) (node (lf 1417373) (lf 9371864833728054919240) (lf 1417373) (lf 1417373)) (node (lf 66526963769429) (lf 891789699013197836) (lf 66526963769429) (lf 66526963769429)) (lf 3342663))) (node (node (node (lf 188423) (lf 1080958476085461003) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 8265060173910305767468) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167502018) (lf 9372026976508780085344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 55531914428452) (lf 738675007189975066) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1433735) (lf 1080969471201902603) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 8855355988668131672116) (lf 11611234469) (lf 11611234469)) (node (lf 8634004080183119200394) (lf 747672310840082440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856913457) (lf 855774095059959844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237139) (lf 123154631426144) (lf 1237139) (lf 1237139)) (node (lf 12550824083) (lf 8855464078357723643962) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353737) (lf 666609716570521612) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260687) (lf 1071967774337515594) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 7822338307344378200092) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117039) (lf 8855446071655795523656) (lf 140200686117039) (lf 140200686117039)) (node (lf 122060489244874) (lf 828750302298767380) (lf 122060489244874) (lf 122060489244874)) (lf 3228009)))) (node (node (node (node (lf 155659) (lf 810733698323546123) (lf 155659) (lf 155659)) (node (lf 10625612834976808796176) (lf 1008892086491807772) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389105) (lf 1008918474770874444) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114603743) (lf 693636811892932630) (lf 17114603743) (lf 17114603743))) (node (node (lf 221195) (lf 1008905279020367883) (lf 221195) (lf 221195)) (node (lf 11879637129) (lf 9371954890327439704108) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453701) (lf 8190984947447971807240) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621357445551784008) (lf 882790195266093082) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 10805715081) (lf 109960223457352) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 9371954894725486215220) (lf 11879702695) (lf 11879702695)) (node (lf 112713499443340) (lf 891813890416492552) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859795) (lf 7453277332776530870314) (lf 1859795) (lf 1859795))) (node (node (lf 50029859676187) (lf 7822194192156302082076) (lf 50029859676187) (lf 50029859676187)) (node (lf 64874541793302) (lf 8265096213702441074752) (lf 64874541793302) (lf 64874541793302)) (node (lf 1728707) (lf 720652912099065868) (lf 1728707) (lf 1728707)) (node (lf 3244321) (lf 891820485338775620) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335435) (lf 1053928084040663068) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 8264952087519248678956) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 8634103163766457532500) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 909828289865531414) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112710479126669) (lf 900822189115768890) (lf 112710479126669) (lf 112710479126669)) (node (lf 58826892337187) (lf 8633913994989921583156) (lf 58826892337187) (lf 58826892337187)) (node (lf 48933703852041) (lf 6051225685288554807304) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071985919098699946) (lf 7305703374689027883040) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12013723795) (lf 981901276328181844) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446929) (lf 8855301948771138011194) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040730831) (lf 7453376393276635529224) (lf 16040730831) (lf 16040730831)) (node (lf 69826907979838) (lf 8781541985277836836906) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 8043618172539944263818) (lf 8855247889082935050268) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 9371972915721065496640) (lf 105015911276699) (lf 105015911276699)) (node (lf 117112082825364) (lf 792710506137124876) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178801) (lf 114356189331536) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9463472261) (lf 918828891312324652) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 864785694508711980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 9371972930014716657754) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789635) (lf 82470352125974) (lf 15369789635) (lf 15369789635))) (node (node (lf 647199) (lf 1144016568389681163) (lf 647199) (lf 647199)) (node (lf 8633913991695749628042) (lf 8043681235024925491252) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 58829979639883) (lf 828752500516749320) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203907735759) (lf 909815091565248544) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670547) (lf 1026940571136852058) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686353) (lf 8265096210403906191418) (lf 16174686353) (lf 16174686353)) (node (lf 101553901283135817486237712) (lf 5682263784414951669772) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178761) (lf 909823887658270768) (lf 3178761) (lf 3178761))) (node (node (lf 10537361549) (lf 8633941003393546321948) (lf 10537361549) (lf 10537361549)) (node (lf 35738356244527) (lf 8634031099575349706824) (lf 35738356244527) (lf 35738356244527)) (node (lf 1549304248956297288) (lf 999876089399148556) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3244369))) (node (node (node (lf 1237127) (lf 1144008871808172043) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 918828890037256236) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 1080989262948466788) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909249589412) (lf 828755800259641370) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695919) (lf 1144019867797536832) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 8265096207105371308084) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 828755799051681800) (lf 1679437) (lf 1679437)) (node (lf 62129789796400) (lf 90166933520420) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 10134659209) (lf 1080989264223535204) (lf 10134659209) (lf 10134659209)) (node (lf 3557179428) (lf 1080966173204283450) (lf 3557179428) (lf 3557179428)) (node (lf 8855446076609906966728) (lf 828744804203675660) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3195157) (lf 12348883032) (lf 3195157) (lf 3195157))) (node (node (lf 10805829783) (lf 918820093944234012) (lf 10805829783) (lf 10805829783)) (node (lf 864796144299262110) (lf 8855464086054305038408) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 999919527894007962) (lf 8781370836397368541204) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244399)))) (node (node (node (node (lf 548883) (lf 864776899690758172) (lf 548883) (lf 548883)) (node (lf 10625756967207516209168) (lf 1026906485001322524) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12953460897) (lf 1053954471044661324) (lf 12953460897) (lf 12953460897)) (node (lf 14967070927) (lf 7305649325995941199894) (lf 14967070927) (lf 14967070927))) (node (node (lf 1269899) (lf 1053941277911760948) (lf 1269899) (lf 1269899)) (node (lf 12416491657) (lf 8855491092258906521644) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852103) (lf 7674512142180183867400) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 7674755346455666966554) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14027071633) (lf 981896878281670732) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 9371972909123995729972) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 999900281473581064) (lf 5436465223) (lf 5436465223)) (node (lf 8523817079) (lf 936849888971980842) (lf 8523817079) (lf 8523817079))) (node (node (lf 85231410240267290920763402) (lf 8855211860285916020764) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 954868682172563520) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 7674584201973245181964) (lf 1744981) (lf 1744981)) (node (lf 3309861) (lf 1071964470836396100) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 85769960259595) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 810742498980167724) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8855491114249139077204) (lf 1613893) (lf 1613893)) (node (lf 436900846807679008) (lf 855766398478565398) (lf 436900846807679008) (lf 436900846807679008))) (node (node (lf 7526974222789667537028) (lf 954865381221548043) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 7379562419573154644020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 828747002958528520) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856929839) (lf 909828290536620064) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7748434236364146507923) (lf 1026937269984591883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 7822320309438543102010) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 891787499989942280) (lf 14966972615) (lf 14966972615)) (node (lf 17114710206) (lf 93465468403754) (lf 17114710206) (lf 17114710206))) (node (node (lf 18143888236565) (lf 7379535384781250838556) (lf 18143888236565) (lf 18143888236565)) (node (lf 1532085) (lf 1144019866925072448) (lf 1532085) (lf 1532085)) (node (lf 14161600663) (lf 101164465848332) (lf 14161600663) (lf 14161600663)) (lf 3309873))) (node (node (node (lf 11074117765) (lf 1008900880973791239) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 8265042159511796252716) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342661) (lf 1144034160576233562) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859747) (lf 7305631313796454940698) (lf 1859747) (lf 1859747))) (node (node (lf 1187975) (lf 918839886428602432) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 8855337974269622157364) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416455883) (lf 738665111585325064) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 7010528450110397169700) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925125) (lf 119856096542810) (lf 12147925125) (lf 12147925125)) (node (lf 434227) (lf 9371900854828492554298) (lf 434227) (lf 434227)) (node (lf 123709085573321) (lf 6272559594774731063308) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293449) (lf 909831590682116158) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 7527172387765978988572) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 8265123239698251857992) (lf 4362592287) (lf 4362592287)) (node (lf 50033349713947) (lf 5903651739295679725588) (lf 50033349713947) (lf 50033349713947)) (lf 3277145))) (node (node (node (lf 1188959098322862084) (lf 837768496066019380) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281669) (lf 8412670155297269645356) (lf 15369281669) (lf 15369281669)) (node (lf 12027628456416746422278) (lf 1144042956669255786) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040878247) (lf 7010555466210603302938) (lf 16040878247) (lf 16040878247))) (node (node (lf 2214731789) (lf 954873081225707592) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 954862085102796852) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 765686709349597192) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175186128) (lf 7453376409769309945894) (lf 16175186128) (lf 16175186128))) (node (node (lf 12416376969) (lf 1144039658134208523) (lf 12416376969) (lf 12416376969)) (node (lf 12148170917) (lf 7822320312737077985344) (lf 12148170917) (lf 12148170917)) (node (lf 8855446076609906933904) (lf 6051225687487578062860) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3227927) (lf 882809986475393086) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 8634031075386093895708) (lf 12819095707) (lf 12819095707)) (node (lf 1144019871287591070) (lf 1053952272021405768) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332690034719) (lf 855785094202769428) (lf 53332690034719) (lf 53332690034719)) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 954848891969896476) (lf 1138821) (lf 1138821)) (node (lf 15100813471) (lf 1080949680529866780) (lf 15100813471) (lf 15100813471)) (node (lf 4765294659) (lf 8855419056655101018196) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612319) (lf 828755799991205910) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 24740957921293) (lf 1080962875944468532) (lf 24740957921293) (lf 24740957921293)) (node (lf 96768164659336) (lf 1144008871808794668) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166964745) (lf 5682272789415183171592) (lf 48933166964745) (lf 48933166964745)) (node (lf 58830449360938) (lf 7305649331493499338784) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1543675923) (lf 1080976068271767559) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 1080962874669400116) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 7305766411889671651336) (lf 6375989323) (lf 6375989323)) (node (lf 66528373178456) (lf 7231979454286396899370) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 120407060603027) (lf 7084360458003596869660) (lf 120407060603027) (lf 120407060603027)) (node (lf 34088820293658) (lf 981890279936835648) (lf 34088820293658) (lf 34088820293658)) (node (lf 48384216547396) (lf 747674509863337996) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260711) (lf 936857581124190278) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 810742500255236140) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 8264979109117012951084) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 9372026969911710318676) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101313184) (lf 7674737329858134196246) (lf 15101313184) (lf 15101313184))) (node (node (lf 253969) (lf 1008908580441292858) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 8265006135112823734324) (lf 129205167038635) (lf 129205167038635)) (node (lf 110514207752328) (lf 693629116385280008) (lf 110514207752328) (lf 110514207752328)) (node (lf 13503584177088541343790) (lf 7305766425083811184672) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 29139004465157) (lf 1080980468130512980) (lf 29139004465157) (lf 29139004465157)) (node (lf 132504104607919) (lf 8633977048683239768122) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843434573) (lf 909801898499457032) (lf 62127843434573) (lf 62127843434573)) (node (lf 3162371) (lf 7231979457584931782704) (lf 3162371) (lf 3162371))) (node (node (lf 17594132414484) (lf 8855274910680699322396) (lf 17594132414484) (lf 17594132414484)) (node (lf 1581229) (lf 8412634141893413404744) (lf 1581229) (lf 1581229)) (node (lf 14094483606) (lf 855760900920426508) (lf 14094483606) (lf 14094483606)) (lf 3211591))) (node (node (node (lf 13221798021) (lf 1026915279751708683) (lf 13221798021) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 900814491527741484) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 9371972933313251541088) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139264549) (lf 6493992588950267789338) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1302667) (lf 1008911878976176192) (lf 1302667) (lf 1302667)) (node (lf 24741830492172) (lf 8043699249423435006004) (lf 24741830492172) (lf 24741830492172)) (node (lf 129207314784459) (lf 6494001586253917896712) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114718383) (lf 7453277329477995986980) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136283269) (lf 1026943869671735392) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 8412724206189379584058) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 7231790286609372577804) (lf 132505178579145) (lf 132505178579145)) (node (lf 3244301) (lf 108863999901766) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 8412616103305648078876) (lf 6375612447) (lf 6375612447)) (node (lf 4228341807) (lf 981894677983346760) (lf 4228341807) (lf 4228341807)) (node (lf 50033282596890) (lf 7453178241490100633620) (lf 50033282596890) (lf 50033282596890)) (lf 3244383))) (node (node (node (lf 1188989885118226438) (lf 900818886352863239) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3154436131) (lf 9371900847131911159852) (lf 3154436131) (lf 3154436131)) (node (lf 13490512067) (lf 5903588682303826657288) (lf 13490512067) (lf 13490512067)) (node (lf 15973761190) (lf 909828290133966874) (lf 15973761190) (lf 15973761190))) (node (node (lf 5435957257) (lf 1008916277022687304) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 8634058110177997701172) (lf 7449485359) (lf 7449485359)) (node (lf 43985633050636) (lf 7305703361494888349704) (lf 43985633050636) (lf 43985633050636)) (node (lf 16174940336) (lf 8781541983078813581350) (lf 16174940336) (lf 16174940336))) (node (node (lf 12416458889) (lf 1144042957541720170) (lf 12416458889) (lf 12416458889)) (node (lf 12148056213) (lf 8633977051981774651456) (lf 12148056213) (lf 12148056213)) (node (lf 5704933443) (lf 7305604284502109274124) (lf 5704933443) (lf 5704933443)) (node (lf 3162395) (lf 891817186803892286) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 8265123215508996046876) (lf 14966841503) (lf 14966841503)) (node (lf 4362584112) (lf 1144024264971583560) (lf 4362584112) (lf 4362584112)) (node (lf 12913288357932669026334) (lf 891794095985967124) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 94567328481287))))) (node (node (node (node (node (lf 155653) (lf 774704907143184412) (lf 155653) (lf 155653)) (node (lf 53328528777233) (lf 8412724189696705167388) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953575609) (lf 981896877006602316) (lf 12953575609) (lf 12953575609)) (node (lf 140202833862875) (lf 828747003898052630) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1646729) (lf 981883684142137396) (lf 1646729) (lf 1646729)) (node (lf 12416508069) (lf 8412724198492798189612) (lf 12416508069) (lf 12416508069)) (node (lf 1630403) (lf 7305541231908302716936) (lf 1630403) (lf 1630403)) (node (lf 62129454227529) (lf 8191210137324945391642) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805715085) (lf 1080973869248479243) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 8634085131775761973300) (lf 7449468967) (lf 7449468967)) (node (lf 114362968260804) (lf 8781442887394336833544) (lf 114362968260804) (lf 114362968260804)) (node (lf 811059) (lf 91266445148198) (lf 811059) (lf 811059))) (node (node (lf 101165808402568) (lf 6641602571436743295004) (lf 101165808402568) (lf 101165808402568)) (node (lf 34088216215574) (lf 8855355995265201438784) (lf 34088216215574) (lf 34088216215574)) (node (lf 14295916739) (lf 7010483400919983849484) (lf 14295916739) (lf 14295916739)) (node (lf 3326235) (lf 104460584681534) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335431) (lf 1026906483658555399) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 7527082324569524437036) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624713411) (lf 8855446078252865290324) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 7305703369191469744150) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017446539126980612) (lf 1144013270727770164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32438747504683) (lf 8043618184630142189620) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166948361) (lf 675614716802023432) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857656139946) (lf 7305676353091263610912) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12013707411) (lf 112159515148364) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 8043645209526441345082) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448523) (lf 7305793433487435923464) (lf 14027448523) (lf 14027448523)) (node (lf 69826438225983) (lf 8781505956480817807402) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120409073868947) (lf 8264952078723155656732) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824091) (lf 9371954901322555981888) (lf 12550824091) (lf 12550824091)) (node (lf 14295908548) (lf 765688908372852748) (lf 14295908548) (lf 14295908548)) (node (lf 3244331) (lf 936859779073704010) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 900814488306286603) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 8043645201829859950636) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853827) (lf 8634103167064992415834) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181475939) (lf 936831191771381782) (lf 7181475939) (lf 7181475939))) (node (node (lf 647179) (lf 1080966174479351866) (lf 647179) (lf 647179)) (node (lf 8633859947400709554314) (lf 9371810779537410097204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829174317131) (lf 720650714149552136) (lf 58829174317131) (lf 58829174317131)) (node (lf 17114734831) (lf 891800693055733792) (lf 17114734831) (lf 17114734831))) (node (node (lf 10537312403) (lf 1144030862913814612) (lf 10537312403) (lf 10537312403)) (node (lf 132503030833297) (lf 8265060181606887161914) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418129) (lf 1071931485487562760) (lf 62127843418129) (lf 62127843418129)) (node (lf 3260675) (lf 882802289893998640) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397517) (lf 8043645193033766928412) (lf 88521223397517) (lf 88521223397517)) (node (lf 864793395117523100) (lf 8043735289215570313288) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 66526426865737) (lf 7674755338759085572108) (lf 66526426865737) (lf 66526426865737)) (lf 3195211))) (node (node (node (lf 319495) (lf 1080958477897957420) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 8412634126500250615852) (lf 125905692565667) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 1144037459111116896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57181383196708) (lf 828753601236353050) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1695879) (lf 1080969473014235200) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 918833288083767348) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478226456714) (lf 8191102041038283653128) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856716849) (lf 909817290588504100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302679) (lf 1144037459983581280) (lf 1302679) (lf 1302679)) (node (lf 837768498751226002) (lf 1026922977675739194) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085524113) (lf 8191020978444014092300) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293455) (lf 114361558040656) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 8265060165114212745244) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117023) (lf 1008916275747618888) (lf 140200686117023) (lf 140200686117023)) (node (lf 122060489244826) (lf 7010483405318030360596) (lf 122060489244826) (lf 122060489244826)) (lf 3309929)))) (node (node (node (node (lf 286731) (lf 810733704162213916) (lf 286731) (lf 286731)) (node (lf 10625756950164884652048) (lf 9371954881531346681884) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691389089) (lf 9371954907919625748556) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321375) (lf 8191048005539336503318) (lf 15101321375) (lf 15101321375))) (node (node (lf 352267) (lf 1008905281906409524) (lf 352267) (lf 352267)) (node (lf 12416508041) (lf 8855464070661142249516) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964805) (lf 630578721601978376) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621361844068098120) (lf 7453376403172240179226) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 11879456905) (lf 109960491892808) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 8634103146174271488052) (lf 12819243183) (lf 12819243183)) (node (lf 114362968211596) (lf 909828288926007304) (lf 114362968211596) (lf 114362968211596)) (node (lf 1859763) (lf 792726998811541546) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 64875347099670) (lf 8412670166292385923136) (lf 64875347099670) (lf 64875347099670)) (node (lf 1728659) (lf 7010501415318493364236) (lf 1728659) (lf 1728659)) (node (lf 3277089) (lf 8781541999571487998020) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597579) (lf 1080949681804935196) (lf 1597579) (lf 1597579)) (node (lf 15101075617) (lf 8412526040109193527340) (lf 15101075617) (lf 15101075617)) (node (lf 15235342531) (lf 8855464092651374805076) (lf 15235342531) (lf 15235342531)) (node (lf 53332622901328) (lf 101165136805910) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 112711552868493) (lf 900822189384204346) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 8855274923874838855732) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874249) (lf 6125012661583527231496) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 792721501253402656) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 1008922873824018516) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 864793391090106426) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 7674737322161552801800) (lf 13893198023) (lf 13893198023)) (node (lf 69826371108926) (lf 909820589123387434) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 8043618171440365453450) (lf 810733702887145500) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 1053947873974894656) (lf 105015911211163) (lf 105015911211163)) (node (lf 14295793812) (lf 855785093665898508) (lf 14295793812) (lf 14295793812)) (node (lf 3211569) (lf 1071971067906162768) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000343173) (lf 954857684640038923) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 7527172396562072010796) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 1053962167626055770) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 6272613645666841002010) (lf 15369789603) (lf 15369789603))) (node (node (lf 647215) (lf 1144016569262653498) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 8265042163909842763828) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 7010501413119470108680) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735727) (lf 936836690403262496) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 1053962168901124186) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607889) (lf 8412670162993851039802) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298454544) (lf 5903624713299868942348) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3211529) (lf 999895880608448560) (lf 3211529) (lf 3211529))) (node (node (lf 10805813397) (lf 8855301932278463594524) (lf 10805813397) (lf 10805813397)) (node (lf 35738356244511) (lf 8855392028460266979400) (lf 35738356244511) (lf 35738356244511)) (node (lf 1794139) (lf 76972793987084) (lf 1794139) (lf 1794139)) (lf 3293521))) (node (node (node (lf 1368199) (lf 1144008872681259052) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 9371864818334892130348) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172896167501956) (lf 9372026978707803340900) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 125909249589412) (lf 7305676349792728727578) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7600842271574581133446) (lf 918844280247222279) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686285) (lf 8412670159695316156468) (lf 11879686285) (lf 11879686285)) (node (lf 44535388921925) (lf 7010528434717234380808) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129789599792) (lf 7305676356389798494246) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12416376981) (lf 125352379449351) (lf 12416376981) (lf 12416376981)) (node (lf 3557179412) (lf 9372026955618059157562) (lf 3557179412) (lf 3557179412)) (node (lf 8265082710607389065360) (lf 7305586270103599759372) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3227925) (lf 7305793463174249873470) (lf 3227925) (lf 3227925))) (node (node (lf 12819112095) (lf 9371864809538799108124) (lf 12819112095) (lf 12819112095)) (node (lf 1144019871287689390) (lf 1026930674257133640) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1826911) (lf 738671708655091732) (lf 1826911) (lf 1826911)) (lf 3260783)))) (node (node (node (node (lf 548899) (lf 900805696441352220) (lf 548899) (lf 548899)) (node (lf 10805829789) (lf 9371972895929856196636) (lf 10805829789) (lf 10805829789)) (node (lf 106115288670369) (lf 1080976068808933452) (lf 106115288670369) (lf 106115288670369)) (node (lf 17114587355) (lf 738672808166719510) (lf 17114587355) (lf 17114587355))) (node (node (lf 1400971) (lf 1053941278180196404) (lf 1400971) (lf 1400971)) (node (lf 12416589961) (lf 1053936878858616876) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874311) (lf 666607517547266056) (lf 57729796874311) (lf 57729796874311)) (node (lf 60480320979018) (lf 909811793030365210) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14027202705) (lf 1008918476045942860) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 8855491096656953032756) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 101164197412872) (lf 6376005711) (lf 6376005711)) (node (lf 991351) (lf 101166478983210) (lf 991351) (lf 991351))) (node (node (lf 85232590831888008332066826) (lf 774704905868115996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 9371900858127027437632) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972369429) (lf 738667310608580620) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162407) (lf 909835982286176326) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 85771236081692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 9371756731943835041836) (lf 2885984291) (lf 2885984291)) (node (lf 42336097181763) (lf 1053958869091172436) (lf 42336097181763) (lf 42336097181763)) (node (lf 53332220182560) (lf 8191210135125922136086) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 7527046280383705464964) (lf 954865384912748602) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 7527136372163099492404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 7010456377123196321800) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324303) (lf 101165807894560) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 1026937272601968724) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 8043681238323460374586) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714439) (lf 8781541966586139164680) (lf 16040714439) (lf 16040714439)) (node (lf 17114579134) (lf 909828291610361904) (lf 17114579134) (lf 17114579134))) (node (node (lf 18143888236557) (lf 7822257242551085383708) (lf 18143888236557) (lf 18143888236557)) (node (lf 1532077) (lf 7822338331533634011208) (lf 1532077) (lf 1532077)) (node (lf 14966907031) (lf 7231979437793722482700) (lf 14966907031) (lf 14966907031)) (lf 3326257))) (node (node (node (lf 13221601413) (lf 1008900883591462956) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 8412616112101741101100) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377215173) (lf 8634103170363527299168) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442819) (lf 7453205266386399789082) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302673) (lf 954868683447631936) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 900818889574252596) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206509478091) (lf 8191093033839028895752) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773485263) (lf 7453250307880231714852) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295408773) (lf 1144034161448697946) (lf 14295408773) (lf 14295408773)) (node (lf 3959857203) (lf 8412697184591615311930) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595529) (lf 6493920523659648335884) (lf 132505178595529) (lf 132505178595529)) (node (lf 3326217) (lf 104465953390654) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 7822320292945868685340) (lf 2214846491) (lf 2214846491)) (node (lf 8523358271) (lf 8412697192288196706376) (lf 8523358271) (lf 8523358271)) (node (lf 51683154083914) (lf 6272586620770541846548) (lf 51683154083914) (lf 51683154083914)) (lf 3342681))) (node (node (node (lf 9740205138888510980100) (lf 864790093561856052) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 8634031084182186917932) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468213065706651654) (lf 1144046255204139120) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 15235342503) (lf 792718202718519322) (lf 15235342503) (lf 15235342503))) (node (node (lf 3288473613) (lf 954873081494143048) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 9371900851529957670964) (lf 3288719403) (lf 3288719403)) (node (lf 43985633099844) (lf 8191120055436793167880) (lf 43985633099844) (lf 43985633099844)) (node (lf 16175186096) (lf 7674737338654227218470) (lf 16175186096) (lf 16175186096))) (node (node (lf 10805747849) (lf 1144039659006836836) (lf 10805747849) (lf 10805747849)) (node (lf 12148170901) (lf 8043681241621995257920) (lf 12148170901) (lf 12148170901)) (node (lf 8855446076609772716176) (lf 6272586616372495335436) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3277079) (lf 882809987549134910) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 8855392004271011168284) (lf 14966579355) (lf 14966579355)) (node (lf 1144019321196232862) (lf 9371999941716876279880) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825498701903) (lf 101165002588180) (lf 69825498701903) (lf 69825498701903)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 954848892238331932) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 9372026939125384740892) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 981901275053113428) (lf 5033730115) (lf 5033730115)) (node (lf 17114587343) (lf 7305676347593705472022) (lf 17114587343) (lf 17114587343))) (node (node (lf 42333143932933) (lf 98964099989511) (lf 42333143932933) (lf 42333143932933)) (node (lf 101166211170440) (lf 7084387492795500675124) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259986953) (lf 6493929528659879837704) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411962059) (lf 738678305724858400) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812111379) (lf 1080976068271767563) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 9372026952319524274228) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 7453340364479616499720) (lf 7449731147) (lf 7449731147)) (node (lf 8121139304) (lf 7305766430581369323562) (lf 8121139304) (lf 8121139304))) (node (node (lf 120409073885339) (lf 7379508363183486566428) (lf 120409073885339) (lf 120409073885339)) (node (lf 34088820228122) (lf 9371927879724791709760) (lf 34088820228122) (lf 34088820228122)) (node (lf 48384216547348) (lf 6494019602851450667020) (lf 48384216547348) (lf 48384216547348)) (node (lf 3309863) (lf 999907975236354118) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 837764092583575563) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 837764096744439852) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1144030862041350228) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709957996704) (lf 891795195497594902) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 385041) (lf 1026922976333217803) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 8412580087702768582708) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362699792520) (lf 6493974564656153624584) (lf 114362699792520) (lf 114362699792520)) (node (lf 16175194347) (lf 855771896036704288) (lf 16175194347) (lf 16175194347))) (node (node (lf 46732801187861) (lf 116556286296071) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 8855337977568157040698) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 936823495189987336) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 7305766433879904206896) (lf 3187075) (lf 3187075))) (node (node (lf 17594132414476) (lf 837755300651417628) (lf 17594132414476) (lf 17594132414476)) (node (lf 1581213) (lf 8633995070778330677320) (lf 1581213) (lf 1581213)) (node (lf 14899789974) (lf 7453376395475658784780) (lf 14899789974) (lf 14899789974)) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 1026915282369413164) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 9371846803936382615596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 8855491120846208843872) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 828752501724708890) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433739) (lf 1026926274868150283) (lf 1433739) (lf 1433739)) (node (lf 26391299260428) (lf 8265060178308352278580) (lf 26391299260428) (lf 26391299260428)) (node (lf 129207314800843) (lf 828753600028393480) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372026984762365821102) (lf 792723700276658212) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230220957683957892) (lf 1053965467436007520) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 8855446063959214129210) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 7305577262904345001996) (lf 132506252353741) (lf 132506252353741)) (node (lf 3162383) (lf 108864000032838) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 8855337961075482624028) (lf 2080595991) (lf 2080595991)) (node (lf 4228341791) (lf 9371927884122838220872) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066955) (lf 693635712381304852) (lf 122610245066955) (lf 122610245066955)) (lf 3277151))) (node (node (node (lf 9731907717) (lf 900818886352863243) (lf 9731907717) (lf 9731907717)) (node (lf 1324083581831888902) (lf 8412697176895033917484) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 13490512067) (lf 6272523563778688778248) (lf 13490512067) (lf 13490512067)) (node (lf 15168225446) (lf 101165405241370) (lf 15168225446) (lf 15168225446))) (node (node (lf 3288604689) (lf 1026930675532202056) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 8855419039062914973748) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 7453277314084833198088) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 909818390100131878) (lf 974947) (lf 974947))) (node (node (lf 828750302433935496) (lf 131950724448368) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 828761849185206420) (lf 8855337980866691924032) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5704933395) (lf 7453178237092054122508) (lf 5704933395) (lf 5704933395)) (node (lf 3195163) (lf 909831584239665214) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 8412697168098940895260) (lf 1318945) (lf 1318945)) (node (lf 4362584096) (lf 8412670172889455689804) (lf 4362584096) (lf 4362584096)) (node (lf 105785658228184424664121374) (lf 891794097059708948) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 102263909990407))))) (node (node (node (node (node (lf 286725) (lf 810733698323546119) (lf 286725) (lf 286725)) (node (lf 53330676293661) (lf 8634085118581622439964) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575601) (lf 8412724216084984234060) (lf 12953575601) (lf 12953575601)) (node (lf 123710025195679) (lf 7010456384819777716246) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1138699) (lf 1008905279020367879) (lf 1138699) (lf 1138699)) (node (lf 11208532105) (lf 8855446056262632734764) (lf 11208532105) (lf 11208532105)) (node (lf 1695943) (lf 7453115184498247565320) (lf 1695943) (lf 1695943)) (node (lf 66527500738633) (lf 855768598575562778) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456909) (lf 1080973871060746312) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 8855446060660679245876) (lf 7449600047) (lf 7449600047)) (node (lf 936861435992506508) (lf 855785093397463048) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 828759099868315690) (lf 679987) (lf 679987))) (node (node (lf 101165808386184) (lf 7084324429206577840156) (lf 101165808386184) (lf 101165808386184)) (node (lf 64875347197990) (lf 918839885153534016) (lf 64875347197990) (lf 64875347197990)) (node (lf 14295916691) (lf 7305631306099873546252) (lf 14295916691) (lf 14295916691)) (node (lf 3178785) (lf 7453376426261984362564) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597575) (lf 1026906483658555403) (lf 1597575) (lf 1597575)) (node (lf 123705863938193) (lf 7822230229749414133804) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 1008922872817385556) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 792716003695263766) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017453136398098442) (lf 864793392096739386) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58827026571307) (lf 8264979113515059462196) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729259970569) (lf 675614717875765256) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857655943338) (lf 7453250305681208459296) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 14161191059) (lf 1144026464867303500) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 8265006138411358617658) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448519) (lf 882780299661443080) (lf 14027448519) (lf 14027448519)) (node (lf 69826908110942) (lf 882798991359115306) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 6862900449933387776138) (lf 8412526031313100505116) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550758555) (lf 8855464081656258527296) (lf 12550758555) (lf 12550758555)) (node (lf 14295908500) (lf 7010555458514021908492) (lf 14295908500) (lf 14295908500)) (node (lf 3260715) (lf 936859780147445834) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 900814492802809900) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 8265006130714777223212) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 8855464095949909688410) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876195) (lf 936831192845123606) (lf 1876195) (lf 1876195))) (node (node (lf 385031) (lf 102262634921995) (lf 385031) (lf 385031)) (node (lf 8633913991695816810634) (lf 7527172400960118521908) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 50032947060803) (lf 6272631650169745866760) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175194319) (lf 891800694129475616) (lf 16175194319) (lf 16175194319))) (node (node (lf 12147925139) (lf 1008926172627337306) (lf 12147925139) (lf 12147925139)) (node (lf 12953460881) (lf 918836586618650682) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192777) (lf 1071931485487693832) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293443) (lf 891809489148756016) (lf 3293443) (lf 3293443))) (node (node (lf 10805813403) (lf 8265006121918684200988) (lf 10805813403) (lf 10805813403)) (node (lf 1564735) (lf 8265096218100487585864) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 909804096448970764) (lf 66526963769417) (lf 66526963769417)) (lf 3342667))) (node (node (node (lf 581639) (lf 94566053412875) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 8633995055385167888428) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 8855491123045232099428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369781444) (lf 7305658335394219212826) (lf 15369781444) (lf 15369781444))) (node (node (lf 1433759) (lf 105562176946240) (lf 1433759) (lf 1433759)) (node (lf 11611234445) (lf 9371864822732938641460) (lf 11611234445) (lf 11611234445)) (node (lf 8634058123378647646346) (lf 747672311913824264) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129454063665) (lf 936838889426518052) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546515) (lf 1080989262411497479) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 9371972912422530613306) (lf 1482805) (lf 1482805)) (node (lf 132505178546321) (lf 666609717644263436) (lf 132505178546321) (lf 132505178546321)) (node (lf 3326223) (lf 114361558171728) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 8412634117704157593628) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866543) (lf 9371954905720602493000) (lf 140200551866543) (lf 140200551866543)) (node (lf 122060489179290) (lf 7453205263087864905748) (lf 122060489179290) (lf 122060489179290)) (lf 3342697)))) (node (node (node (node (lf 548875) (lf 837755296490422283) (lf 548875) (lf 548875)) (node (lf 10625756967207516225564) (lf 8634103132980131954716) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953526449) (lf 8855464088253328293964) (lf 12953526449) (lf 12953526449)) (node (lf 140202833862863) (lf 7305631311597431685142) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 614411) (lf 1026919677798285323) (lf 614411) (lf 614411)) (node (lf 12416589989) (lf 1026915281094344748) (lf 12416589989) (lf 12416589989)) (node (lf 57729259987013) (lf 8781280757807751200776) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 7674737332057157451802) (lf 1925227) (lf 1925227))) (node (node (lf 14026940553) (lf 1144024265575612488) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 8855464075059188760628) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 936849886690279432) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 855785095679164458) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 8264916049926136627228) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515701) (lf 8634031095177303195712) (lf 1515701) (lf 1515701)) (node (lf 14698569923) (lf 7231862344203410636812) (lf 14698569923) (lf 14698569923)) (node (lf 3293473) (lf 909834882774548548) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1335443) (lf 85769960259591) (lf 1335443) (lf 1335443)) (node (lf 123708011454609) (lf 8633886968994110799916) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 1026937271326900308) (lf 14161633475) (lf 14161633475)) (node (lf 53332622901280) (lf 1071957876451164182) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 112711552966797) (lf 918836587893719098) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831894059) (lf 837768494790950964) (lf 58827831894059) (lf 58827831894059)) (node (lf 57730333745161) (lf 6272586614173472079880) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574827) (lf 855785095008075808) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013756563) (lf 1008922874092453972) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 9371810782835944980538) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972619) (lf 891787498916200456) (lf 14966972619) (lf 14966972619)) (node (lf 140203773386943) (lf 936842186887659562) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043618172539877081226) (lf 9371756723147742019612) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 1080969471739166784) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967005383) (lf 909828289194442764) (lf 14967005383) (lf 14967005383)) (node (lf 3244337) (lf 122052770775128) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 954857688331354156) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338083) (lf 7822320301741961707564) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747322053) (lf 1080983765390327898) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925347) (lf 828750302701420570) (lf 1925347) (lf 1925347))) (node (node (lf 81605370723245044590002182) (lf 900825487650652224) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 8412616116499787612212) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 7305649318299359805448) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718443) (lf 87967910264864) (lf 17114718443) (lf 17114718443))) (node (node (lf 12147990677) (lf 1080983766665396314) (lf 12147990677) (lf 12147990677)) (node (lf 8855301943827497320592) (lf 8855392020763685584954) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709085573325) (lf 6051198665889813790732) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 96764003287088) (lf 3227913) (lf 3227913))) (node (node (lf 10805813389) (lf 864776898415689756) (lf 10805813389) (lf 10805813389)) (node (lf 69823350956091) (lf 954873080219074632) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909905947) (lf 1071933684510818316) (lf 52232909905947) (lf 52232909905947)) (lf 3342673))) (node (node (node (lf 1630343) (lf 837768495797583924) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 8043735273822407524396) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 1144039658134372452) (lf 1630279) (lf 1630279)) (node (lf 15369535652) (lf 765696604954247194) (lf 15369535652) (lf 15369535652))) (node (node (lf 1187857) (lf 918844280247222283) (lf 1187857) (lf 1187857)) (node (lf 11611185293) (lf 8634031088580233429044) (lf 11611185293) (lf 11611185293)) (node (lf 44535388921869) (lf 7305676339897124077576) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129386946608) (lf 765703202024013862) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 10805764233) (lf 125352379449355) (lf 10805764233) (lf 10805764233)) (node (lf 29140413874196) (lf 1144016568390189114) (lf 29140413874196) (lf 29140413874196)) (node (lf 8855378520966094717072) (lf 675616915825278988) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3162391) (lf 7453367415764194721854) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 8043735265026314502172) (lf 14966595743) (lf 14966595743)) (node (lf 1144019871287689374) (lf 9371972920119112007752) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 53332690034767) (lf 765693306419363860) (lf 53332690034767) (lf 53332690034767)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900805696709787676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 1053928082765594652) (lf 123705863954589) (lf 123705863954589)) (node (lf 869299194036617376) (lf 9372026965513663807564) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14967070879) (lf 7305658333195195957270) (lf 14967070879) (lf 14967070879))) (node (node (lf 1663115) (lf 1080962874132037639) (lf 1663115) (lf 1663115)) (node (lf 828759099600830600) (lf 1080958476622889004) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 8191020976244990836744) (lf 44535120453641) (lf 44535120453641)) (node (lf 60480320978986) (lf 999883785980543002) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 7674638256168252833928) (lf 1026932874555457612) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 1053941276905127988) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 1071957875511640072) (lf 7449747535) (lf 7449747535)) (node (lf 1040503) (lf 101166479114282) (lf 1040503) (lf 1040503))) (node (node (lf 85232590957989897410068490) (lf 9371720694350722990108) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 8265123235300205346880) (lf 32439015923739) (lf 32439015923739)) (node (lf 46734814781461) (lf 7305658327697637818380) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211559) (lf 909835983359918150) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 1144000076588236828) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 7379535393577343860780) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 9371999948313946046548) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025113761) (lf 7305793441184017317910) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7527046286980976582794) (lf 981886982677020730) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267569981440010) (lf 7822284277342989189172) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362699792580) (lf 7305604282303086018568) (lf 114362699792580) (lf 114362699792580)) (node (lf 13503584177088541573166) (lf 999900283084193824) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 29139004465171) (lf 1053958870366240852) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460911) (lf 8265042167208377647162) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 7674755336560062316552) (lf 16040845519) (lf 16040845519)) (node (lf 140203706269886) (lf 101166881636400) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 15944730714125) (lf 8043618171436002656284) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532061) (lf 8043699260418551283784) (lf 1532061) (lf 1532061)) (node (lf 14899888326) (lf 7305766414088694906892) (lf 14899888326) (lf 14899888326)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 1008900880973791243) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 8633977040986658373676) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853765) (lf 8855464099248444571744) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442787) (lf 720660608680460314) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433745) (lf 981890281211904064) (lf 1433745) (lf 1433745)) (node (lf 26391299309604) (lf 9371846808334429126708) (lf 26391299309604) (lf 26391299309604)) (node (lf 120410282221763) (lf 738665112659066888) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773485231) (lf 765702102512386084) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14295670933) (lf 1026943869403299936) (lf 14295670933) (lf 14295670933)) (node (lf 3557187603) (lf 8855419042361449857082) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353743) (lf 828743704692031500) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178765) (lf 936856486981271620) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 8043681221830785957916) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956079) (lf 8634058121173113978952) (lf 69823350956079) (lf 69823350956079)) (node (lf 51683154083866) (lf 828747003763834900) (lf 51683154083866) (lf 51683154083866)) (lf 3162463))) (node (node (node (lf 9740205138888510980100) (lf 864790088797028363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 8855392013067104190508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468216364308684806) (lf 5460866824533992112136) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16040648871) (lf 855785094605422618) (lf 16040648871) (lf 16040648871))) (node (node (lf 2214731785) (lf 981894679258415176) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 8265123228703135580212) (lf 3288719399) (lf 3288719399)) (node (lf 43985633099788) (lf 828759097586614280) (lf 43985633099788) (lf 43985633099788)) (node (lf 132507124760752) (lf 891803991590617126) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12416458901) (lf 1080992562758418538) (lf 12416458901) (lf 12416458901)) (node (lf 99517816152213) (lf 8265042170506912530496) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 828747003226963980) (lf 1728595) (lf 1728595)) (node (lf 3293463) (lf 7674737351848366751806) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 954848890963263516) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 1080973869785677896) (lf 1581121) (lf 1581121)) (node (lf 69825498701855) (lf 855765298966937620) (lf 69825498701855) (lf 69825498701855)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 981870490002604060) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 1144000075715772444) (lf 10805813393) (lf 10805813393)) (node (lf 5033746499) (lf 9371927890719907987540) (lf 5033746499) (lf 5033746499)) (node (lf 17114587295) (lf 765694405930991638) (lf 17114587295) (lf 17114587295))) (node (node (lf 42334217805837) (lf 98964099989515) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882275464) (lf 7379535397975390371892) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729796874309) (lf 828744803935240200) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411765419) (lf 7305658338692754096160) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812127763) (lf 1080976070084001868) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 1144013269855305780) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989319) (lf 7674701293364533772296) (lf 6375989319) (lf 6375989319)) (node (lf 8121139288) (lf 7453340383171314171946) (lf 8121139288) (lf 8121139288))) (node (node (lf 102815008776339) (lf 7527082315773431414812) (lf 102815008776339) (lf 102815008776339)) (node (lf 32438948806682) (lf 8412724209487914467392) (lf 32438948806682) (lf 32438948806682)) (node (lf 46734747664404) (lf 828755799320117260) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326247) (lf 108858631192646) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 837764098019508268) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 7379562415175108132908) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 8412724223781565628506) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709957996704) (lf 8191246163922941165590) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 647185) (lf 1026922978950807610) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 8633941016587685855284) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362699776136) (lf 828750301493461000) (lf 114362699776136) (lf 114362699776136)) (node (lf 140203907735787) (lf 7305793446681575456800) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801122309) (lf 116557293224020) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174686381) (lf 900822188109135930) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418185) (lf 936823496263729160) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195139) (lf 7453340386469849055280) (lf 3195139) (lf 3195139))) (node (node (lf 15944663597068) (lf 9371783744745506291740) (lf 15944663597068) (lf 15944663597068)) (node (lf 1482925) (lf 8855355999663247949896) (lf 1482925) (lf 1482925)) (node (lf 122059885166742) (lf 7674737324360576057356) (lf 122059885166742) (lf 122059885166742)) (lf 3260743))) (node (node (node (lf 1105927) (lf 1053936880133685292) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 7822338316140471222316) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 1053965466160939104) (lf 125907840311429) (lf 125907840311429)) (node (lf 57181383442500) (lf 7305649328194964455450) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1695883) (lf 1026926277485690944) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 8412634130898297126964) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314768067) (lf 7010510420318724866056) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974385) (lf 855785095276511268) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 1080987065200279648) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 1008908579166224442) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 7453151215494289850380) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211535) (lf 111063023157322) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 900805695434719260) (lf 4228112411) (lf 4228112411)) (node (lf 8523341883) (lf 8412724213885960978504) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 8781343814799604269076) (lf 122610245066907) (lf 122610245066907)) (lf 3318163))) (node (node (node (lf 1122437) (lf 900818890849321012) (lf 1122437) (lf 1122437)) (node (lf 1368227) (lf 8855419034664868462636) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 6493884492663606050824) (lf 13893181639) (lf 13893181639)) (node (lf 15973531814) (lf 1071957876719599642) (lf 15973531814) (lf 15973531814))) (node (node (lf 5436088337) (lf 1053952273028038728) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 981883682867068980) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 792708307113869320) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 936839987864404006) (lf 974931) (lf 974931))) (node (node (lf 87970997764232) (lf 1144046255204073483) (lf 87970997764232) (lf 87970997764232)) (node (lf 4228276247) (lf 900825486644019264) (lf 4228276247) (lf 4228276247)) (node (lf 6107586627) (lf 693631314334793740) (lf 6107586627) (lf 6107586627)) (node (lf 3244315) (lf 936853182003937342) (lf 3244315) (lf 3244315))) (node (node (lf 35736342749213) (lf 8634058096983858167836) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738289045536) (lf 8855392030659290234956) (lf 35738289045536) (lf 35738289045536)) (node (lf 12913288357932668928030) (lf 7674755343157132083220) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 116557561364487))))))
set_option maxRecDepth 524288 in
private def p34918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19481a479581e61e521c1c08f07051cf6033873ca09b075c82642b3811a0aca839c51520f5414e17c907c9fd7022483947f980de42aa3fbc1d7210d1fd6289908c8fe70bf482947f189563faa03cc06100f101d603080748327022c0c940a581120292054c08901510ad604682b4832b022c0ca41978116065a23ac06708e9028604480a0899f023c267447180ce11c223cc06708f111de033847682c3018c0b044cd811e1332051c0890145029e04480a68fdf150427a42b7811a0ada3a0c7f50e811f8e3fa87e28fa31fd43e8476d8fea1db23f4c7f721091cee3fb873a8fcf1fdc3f447b78f6e1fca3f2c7b70fcd1f863db87e08fab1edc3ea47cf8f6e1f3a3efc7df0fe11f763ef87e48f271f7c3c947d38fde1f723c8c7ef0fa51e363f7878c8e7f1fe439f47458ff21e4200bc745002d1d063a080168e7f1cfc00b473b8e76005a039c0f700c201ca861c1d521853fee04a8ffa9fef02547fb4ff9812a3fe2171c09505c5138604b84e08173024405c40b5812202d2271c09709c5139e04b84e68597025416542c3812a0b0a162c09505890b1e04a82c69f9302547e442c9812a0b22059c091016502c604880b0816f024405b41a9812606a20d3c093034d06b604981aca0eb0c6c8314073a0ea01ca861c08b023a06cc0c9407b8c5612ac03d50c18caa00d282dc0f920b5379e082809105de02c26c4cd89036a06cc6af4d899b1206dc6f347ad85f203f41fc832c8f471eb43d150bf80c201ca85ec621217716242f450b98d7e1cda3e3c7b70f8d42de2ad85048ef71fdc3bd479d811203d416a804301411d1e00b87470f3942d6018846aa167048c01a50b183d603b2857c1650b7542b624185ba9f9702547e547638ba61c2213ec06504f9033e3b180cea1570454854c52701d9429e08a90a58a5203b2851c3d513610ce619c80eca1431b942a5509f87f2082a84ec5630df5426e3dc874aa13317b42df5097822a1d7284ac7bb0f8b1fe43e2475d812a0c2407644e5812e139203bc061019e1d743fb874b00ee001c81a4345868a03b2274c09709d1424e036830b01d942462ae86fa80f701ec82e8210a11f1d3c3d2438381f214641c144738a22018420f8472a11b0184239c49708e5422e3e4854a8ecf1d9c0675089819e1d743fb874b00ed421e03081608e8718a47ea4383893a01843a1437f87060dfc3844397872e1c22842c75d019d40d681a827ca0ff018483f50838e9e1eba840c06100f541fe01e8072a0fb0fe4198507b8c52153283cc7730efd410e00b80cf20861cfa3d4c7df0f511f0e3db87c28ebf1d7c0674fd5819e15347ea875ca0ef0c3c3795075a0ba082a839c06101e2028403a874f0eb50ace1ca82b2a0e30c341f8506f811a0aca82cc3cf07f50bae048810705d64162836c22d0c811d1e3ef87468ecb1d94067506b86aa0db2834c1f307e9419e1ac83df073541961aa839aa0c714ac076474982061d22830c35506d51e863fb87a0a0bf0fdc19847998fea1e6282ec78b0e9f1fd43a7505b80ca00ec03947598ff21d62818d031065d416602980b0a0a70234032823720a60ad43cb904f8ff21e8a3dec06520a51e560ea81b5019e028c3ae87f70ead1d26048804b01611cf63ca879d0e7a1d243a587c1209d1d863b080ce8e87033c3ae87610e7a1d0c3a587bd209f413c03b50578fea1ef282ac79d0fbe1f02829c23704f91eb63fc87aca0a3025c29280ec8ee71fd43b947b38e921eca827c00908e51dbe3fb876ea07f018c81f504d80c600f407b904b80e640be067902f0e951e063f78780a09312c423350478fee1e523bec7f90ef91ee63fb87b8a08b033c3b087430f7a11c2821c7f90ebd41063c3820c8357024c0d5503f823e40f606787610e861dcc0b047758eea1fbc3cd503b8ede1fdc3a5476b8ff21daa819c09520653f9604b8fe4a0731d243ce50378c8a1a5281ac79d019e1d243b2503386260b1a0d7c093025206ba818c0cf0f5640be3fb875ca05b1c4c394502b8a721412814c093035d0fbe389871c87db0fbc07383eca04f1b1439950258b8e408e344871a848b113c2d242438486091438850218a8e18b280fc39b0e0e175a80ec4330a19406e0c681baa0331c4c3955017863a0fea80ac23f0069404e2bc85d6a0231c5c395500f8b0240360a885a6a017057c0bf5009826a0db2803c20707f9401629c86f2a007021425e50018ac21be27ffc1311ffb04bc388433b869a0cec0764ffb84920c541624ff986260b0a7fbc31105893fd622d85048aeb136c282456b8ad603642ba4ff38e2e0f541c34ff1803a00c423242e384760b8c1614fd388563f4a7f7c0970a5a10ac2744d3d9fde34f424a8d2e9fdf3fac69f84991a593fb619787950fee1eaa7f5c4a9092634ca7f4c7ef0ee93f9e06f80e5006908fe11e823f0e213f9629784e89fc71bcc37d830f1fc314dc0764fdf8e1616e27eec5f10c611f5e3fb87d69fb7292c1da8b2c9fb3039c1184fd7882604441a74fd58fee1f227e9c0970a5a13827e8c2710cdd09d604b842504e93f3e294862084eb13f429284e084cf09d413380349f9b13242ea4fcb862a0b1a7e4c24105853f1e26486989f8b13242ed4fc38aa615940764fc18e2a1c7a7dfc5850b0e00d27dec71f1f771c041b54fb9864e1bba7dbc35907920e627dac32705ad3ece29f85471815) (ReplayFast.packedGroup 6 0x6c04a88e910d20f247878dad055a0b4c4bc90ef1dbd483e1e483fc8ba7174c408920f029e21cc804c3532011483e2e98811201e22d4048809303a2088c45d88c9241b170c7e0520b86a641161dc88729d6f025c04885089d6715e42ce4eaf8c1618ea6f9c091012639f46d881b51d69360e04880932411174e2e98d8311923abc1dc887306a6402404880932412061c04288ad0b8a37ca757c5d31b0623240488093045a05a445d92090b8637ce8ca88b48ba723241c7887306a6057c38a83910ba60e226f1cdd9037235e26e9c1b3036a35623fec1b71b15174e45480db01ba0fac01483d5119a449445d820707a60f446c188c90e2a05b40b981710ffa025c04880870056024c1b2887306a6174c6b88e571caa374c65485c70b86010407888ad00f222d43a591b3234a113c3f488b7098622ba2e9c097012236246f18d4d027a22d48d98581116e1c442e986430e11378e0db836c9b07232445480db01ba0fac04b80910126378c905818b1b0616242f583d50c2a23326f1c1b11152036c06e83eb01a2024404981690462449446683d51cee36b40db8df2831702449058d830792062c45b4d839b5a06d4757418ba416062c3fe80970122021c1e883d5119a449445d82071b063acc0db85d11bc63adc0b585b5197e3ad475880f10b8e107c28c9044a417024c7278e77040e0f241ea88bb224a2332904cdf51cfa06dc6d85207855a0e62902c24704921c42901c08d05ea1d928dcd1b9078602ca900c1150ae11cee03282330e7547fe28e841f08f147f61a284e8a3f7023c28d87e8a3f30c0c0f38760a3ef03d407e8c7aa3eb08cc12d51f38c4a17fa8f8c1f3075a069a8f7c1ed01d947b608881ef01d947ae18482df23d308ec16151db9d8a3de47a391e903da476a8f4c415081a3cf28f1c06b23c5479e3228662a3cb0c9c1fd51e380de16f28f0c113020a35828efc513092e0e3684d8476870b0e14380838ca3bb077408f8192a3b70c341f551d98af23f3288ec0f10072446431b856d036244728ebc095062603b28eac6a51fdd474e07c90bea3a3046c08f8d4aa39f107439f874ca07b018c81e51cd85a208dc83751cb823606dc864c1dd21921dfc0c951c980b600d23d1c2f5065a1e8c83742b585ea08d416782b4a38f148423851c58dca0cc28e1c1f3075a0c4c1f551c1875a3fe2792c2ad0d5e3c928dfc123034d46f62288666a377160c2d2446d862a0b8a231c463004211b28dcc1090169140602a8501236f109423251b586a60daa8d9c5830b4d46c626d9134a35f1c1432f51ad8b0616aa1cec3cf073946ae044808d22d946a622d85aaa34f0d2437a51a58b0216a28d1c4550b5946860428186a33f158c320519d8bda1c9a8cdc35307aa0e228ccc70b0cd2199c02d842708c9465e1318034a32b16042d351938bda40628c8c45b0cd9463e32486a2a31b136c2f1518b886616928c4c4550ccd461e3268034a30b17c42ec5183810a12fa8c0c7130e3d45fe2ce917d8dfe1c7a8bdc6fd0cbd45e6326864b006945de2c185e2a2eb06741a2c5890bc90cd619a8344a2e71b340765171844e085c076516f83fa18f28b6c32705b145ae09e81bea2d30f1c1fe516785761a928b2c6490cd1458e35f86f2a2c30d541cf515f811e02348ac515d8a8213da8adc20703794566322869aa2af15e42ed506986260eb4834515580ca1f0482b90390ec2003413e5153811e14743f44e8580aa02ca71ac4e509d210942864e0d9c1a077471a4e0d9c1a381c0f28e849c1b078c0ef81e71c19446608991189c6b07840ef8e34a2a3107c24e9148a29f00fc07c84a700e9453632786a2a29700fc248914988e2426e84d8074a28f124424d8f44a28b012c05951438c2645062c485e2a27f07c409481a6a27b036406b864f0db944ee37086b8a2130284884820ca27304bc1ad81a6a26f1c4411f80350c9609da89ac5890c06178a0e1c12303d2070c0d350d58eb2413c86a47478e8e09f2899c3b70161430632b90c0a26319c4388512f8c1618e2896c49d224e01e2895c5810b4944a63658730a24f1d2c823827c8f7b0bf43de51258c161cd2891c6d50e6144863248666a23f1afc35350ed85fa08dc04680650eca1ea487650b180d642c288ec4eb0145446e07890fea23318dc118511783f60faa88ac39503be064a889c30d03f6429a7f0c1fb1fc1444636e910f8c9e1aa2886c5810489442e36080eca0eb07dc0359074a2131d643c45107a18a11a2882c2f70dc61ae27f0c31b1fc1440e32486a8a203417410650ff807242fa87ecfe9002d43ee293856ca1f30d541cc50f78066119a87ac35907353fb617b86e31fda09f2820c7e92081422e3f4908aa1e70e441f950f187ea0ec41f9507982c241e40ca5085a10a1da2877c6a90c92195c13b50ed856e43ae1c983eaa1d308fc13b50e78e9e01d2872c72f07e1438e1f690e187d60c6c39850df83ba047c0b050dd8ab61bea86dc7c90a9143667f48160a1af1cbc18d83f2a1ab028400382b4a1a70e4c1fb83eaa1a30284866875aa19f1d3c84050cd8e9e42fa039c1d5036600ec03950cb8e961dbc3fb508fa11e42fa864c77302c1431e06e83eaa18b10a42138710a1570fac1f6831b211b182c39850878e9642163b78160a0fb044c2b64de780a6073c6f3507b839e02c282ad05508e101ee030807aa06b)) (q (ReplayFast.packedGroup 6 0x48962ac864087b7374c04d8391077a20ac9118097012a024c354870b0bd20f6a911c097012a440c048802d003648e2415c097012200b400d8095104620749118819244a20ac8819238a48f0f7c792522586b2481c1e383df224a20da911c359244620ac1569207078e0f7c41b8de1103e15e47e68fc70bda1ab439b5223812e02548818829245e48921edc0910126443c48c8de307b5443e04b8095221d3c5621f865e81370ef46e9809b03160e4478a9223105248bc40681571f82171c0c18085102d48be12b9060a447488c912c3b91019488e38a906b0e3e04d42e391a3102d3c561de920d1039393e1a486fa813748340d886231ba60e440c583590136393c7e08f15244e06349179067078e0f744a24f15812e024c6ec8f118b12251490e85ea9c9f062c1c88dd3241a026c1ac871501ba036c04b80951c9e0e6c0c68f1107ea16042dc872f0d4d3c462e9862301be036c04b809507ba18844aa8fdf0e521ab43554e4f83160e446e9920d01360f1c2e986230316037c06d8097012a0f743108fdf0d510f7636787328137026c1ac87150362188c1ee85d31c9e378c1cd8f150b8e488a727c359055a1914903839f0d2e0f1c0c686ad0e66393a1eec097012624dc1568645073e1c240c685770bd224aa04dc7150c46025c0488087012a024c38f85c70136488c881893511fa174c2c0894b048a063448b83db813e35da04dc359055a481c7358e1b1b3e3c441ee83db013606d481f85110a3618c2911c1b10122024c91289010ba616046f18245244635da922c6ad0e51490e0429241890612ea726c6bd0de9374e7268dd2a47709c43344dd3877a201438a884f247e216491d818d1ba548fe2e1871e9c9b0e440c58e4d077a2012726c5d310a206341ac871520ce0e6c43683c70e3e39348928858a47b02144234e4d8c4639340429195030a04d40fe81baa4770d64833839b10da0f1c89252398a1614242ac8468a46f09b4178523586a60db2918c7df0ec9488e04f89189db30b4c1678da69b1b36341688ed8a433025c048855d0a11484632286609bc3025c04986050bcd375604a8dd5242206d40db8de0a423375404880951aa606cc6c04de39bc620aa76fc5c322fd174e04b80930ba5396e264869a9cb30ef441a4d73812202540498d731cb20b4472d45d38b0617a20c5d21103163b7c2e9883506b20e6c0c68953012e024c2c48dd90bd6260c2f69010a423062c2e99211079223a2908c5d3031648844a98edf106a06341e3835907be260c39983bb10d20e7c15686cf12f1454629c86e8a1df0ab41cf4e4d90b2171c4234dd5812202540498d751c9a06e46ea48eb87be23aa728c3df12f5393e1ef89549be714648a84de58c8e1c426f1c18d1299376604b80930b1218542f54dd3812e214489a88589b0b025c04a911e9b07024404987ff9b0a378a0c5d2211dbe174c0af818b1b06207c1ac8e4f0ffe0f1c9154d79845a3aba3ffd221232a35e41ef8955224a251c9138dd30ffe37ca6e9c091012a0e546d281b71bdd35e60488d791b0a08b49138df7036e36ea6c2cdd31bca06dc6c24d798122024c7418dd91af2489c0dc822d1ca1393e2e9871506b2057c90b88d69b07036c0c591951dbe174c06e8e4f07d6360c87783c907be486490850ef82be487c38a83592445360e38a835902be488c0c68df302e2360a727c0db0316465476f85d301ba393c116863b1d5e17b41fa90ef243620da877c09101260634817894507be378e6f18e50a05f06348094e4f83163b7c2e98e4f02be46540b890ef205e0ee491a502f86b206341cd87ff812605bc0b89195012e024404383c707be0f6c1ee8d830b86171c3ff89450e6a16d46598e7b1aee375c73c803b01e201d428c902ea1df208c40e85c324623c561e38f149c9f062c76f85d3232a057c1c88e4e9be702440498df31bb9393e91883c7077248d4877818d0122024c7278d770372375a91ac093104624bc446818d027a375a918c35924571c541c4521f86b2487a6f9ce57037235fa0c5c0db24423b7c2e980dd026a05b40b4818b078e0fd47578df32456055c9185233831a4192918c35920d6487c406522b826a48ac1ac922f243e208a917c5c3243e2072915c359243e3acc40e521f831a0e6a6f9c135103e41ac4428157244e37ca0c5c1352442174c0c5922b06b20ee41b68884a4334494475418b82be174c76f816d243206349178169026a487c0ab818aa45f00a40b685d306b23b7c09a801b07760ee40ae85810b4a0db404980951cd602446bb801b005620ec04f82d31102397422d8276a45b15cc284521986b204d490c881307720db4406418b86b248840c5836d10f1487e910922b02d205b409a8edf0ba6057c1ac8715243e488e90b8812a43f48840c588d50af2487c911859ca45705a40b68edf103e062c46b52298be2175a910c097012642ea877c81d0b863c5276fc5d302be43bc76f922101b603741de83eaa44f24ac2e18946a44b24dc2e1895ca4430ef4910522391aa170c46d52219e2a403c90c88d50b86236c111921fa24a18ec475921d8bda486e1ef9018a4331c541ac921787920e2290ac5ed24270f3c80c5211a422170c1e488d4a4230f2446d4f15812a024c73e8f15072a3d5276fc0db21de174c06e83c3077a0f041f58edea1df0244049817102da074276fc0970122) (ReplayFast.packedGroup 6 0x37ee9528961251a24b42e2848925153266380836c992f34bc648cc91095612b47cf4c919f3212bc7cd495792ae01a40378c911bfa12bc6fd495792ae127424d8e029927432c83f495780d2325c9528c9312c23264343928112ad324e035806902fe18dc64a849319254a9672992a50c594a9e3df90571fd21d840058160a54b171c2e0928d127d4a8e32386688f2b010c3ca52a18e1616ea94ec06905354a660458794a5170394069806f1f3a3e642b992832515425620f851901ca038494186210b9a425423c4f6b9ed612bc24d8f5c9ed73d6c24e8f6a9ca701bc0349299253a342c2568f5c9af735ec72981b71b0d35ee0dc81b31af546a62c091a8a53f1c4c393529da53a12b4255929900de3e7a94ed29900de01a494e85c70b8218ac49f8cc102ee465294ed29900d201bc697529b846649e294cc495092e01a42498d42a12b4254266529783ba40fa942c0e100464a140d452958af2166a654c0e301c243ca63dd29518f606dc6545295837206cc63c529384ae1992948c06f00d2342c24a8d14a29300540039148a51f1d2c3dc8470a297106c8a5528b81ca0384037806b25161882946c06f00d616042dd528b8b1216ea944c3d520214a1e18e829aa50b0edc814528380de01b4362867e9fd700fc2488feaa50301bc036927f8c8e19f293ec471001201d293dc69f0d4219e293cc2f720691cf639e827ca4ef077c1fe5275846649ce182827c8a931524873d0e70f9549c604b80950d5a1a44460926f8c9e1aaa936c42509c1177e2ef9028a4d70f8430a9028a4d317440cb52678b1610c438850798bc23f4a3f9c1dd023e06cc83c4329811e1a4411b903504fa1fcc3cf83290f6e1ae2918d2310d7149960e491bea4c708ac31e5261845e157c31e525f822618ea92ec5310d3a10c42714919a32a3abc0b48918a4b745c431e52598d8a1cc292bc5810e21495621e92538c8a197a928c6ff0b39493e21d86870cbd4936341924b8cc2492637e871ca48f160c31b85e5038646ca911c7130e35165e38185970cc511b6324910308da1a8a905c4db0a1546de3238666a35f19a4333805b236d42d604f84faa08b46bc1b64f638be217527abc44708b200d278cc38f010a060a72cc01d216938be1ea83fc8d27015405c437f8136024404a833d04d20bc204dc09b11923964462871506fe1c743448683115a22fc9058647078e1c541c382790b9f120c33e437f86fe026c4648e59118a1c5489288bb204a22b424187150e3a1c7c34185c3010a22fc45a845509750dfe04d88c91cb20e440c588cd118a1c5406f80dd012e0254049871d0d0622fc88188c10dba1abc7178f191ec639fc39487270d260dfc2f685cf0aee17ac45b4f3ba24e01d2783c5ed0c61396606e83490722026c464871501b6396445691a70d8a0fd420b8e6b045a22ea735c5c70e3d39661c8809b069241141a9836b049a367e04282a09ae73c5c6d982d11e71026e6b983bd01360e4406f80dd01b6025443488351b3e48644be8e5912a6174c6f0922307ea260c36e924712f1396643483bd106a0d640c6910f21de25e26cfc097012202540498925013e367c15689792206396478389529cb325c449280dd01b60244016801b0ba637844a1846b07ea260c21f83df1b69367e04880951b3d35ce04d839106b239ac6b985d312a621a472c89250122024c04f8f07831a35da6b9c5d312a621a406f80d1012e024400d809500563c1c4bc91030d4e25c42858509089e15cc1de83b90de220d44508277031a095c6b94f0790d20ab42e98953073e39c60c68e589cd7026c4348359072239c4783910f12f20ab4751920713060f1c39986ad0d2e190c322897112fa258c06f80d11cd646f42b94e6b812e024404a85071cd611442a3890c9e0f026c7388963012e024428489430ab63c1c4864f13878e409a788c3c70e653c1e2e08f07012e02442cd84330a153c1e04b80930aee15e42f489529d470d641ef92069ce3026c4348e7101be03442b88f0712f2249475182ad05b6027c72c4f07924a250c06e80db012e0244016801b012a440c6c2897108d60fd44c186a7087e0f7c3788f1b1b6a0b4479d4ea3813624944a1886901ba036c04b8091005a006c04a8ea312f2440c6c2897108d60fd44c186a7087e0f7c3788ed91e353a8e04d886907220ab48d38091012a1bc475182d51b3d3a8e04a8f069ce30e4404d886912c639c4727897c9ce324944a18097005a006c04a85411cd625e4881897108d610fc7ab4e6b855a3c4a728c70b0b7d378e04b80930bcd374e2a386e892cb1504316482b8872166a1edc2d3037d026e0c583911ba6026c1de83db0ba620ac4b289470772174c442906b026a08b40c0496581220254049818d06b239ac6bb8e0505a20b4c7388e5d07360e041418e649233160430585b892231a0c38e482b877220341ac906106da48bc12681351052169c385866887b7374c04d8391077a20ac1ed82ad06b2024404a839f1222367c0da822d1d4524461ac82ad073e063490383df12ca37644a343db9ba6026c04b809507b62574881895b245e0ee444643db9ba6026c1c883bd1056025c048809307b624dc9118911013e35dc0c6892b1bc23c421edcdd301360e441de882b012e024404983db2492246404f8d771bc637842f3897b1ca2464a924c7150e3e17144809239845a))) (q (q (ReplayFast.packedGroup 6 0x384037806d00d6017c01182e705de0ed40d38e8d1cbe39b47448e671c12107483f811b038e1d32054c06900de07240548d0a8ed310740e341c5837207120e3c08d046e1cfa0e2c0f3014502a603780691a5e01a40378489038a164c2cc8d25038e02a40a0c06900d604d40bf40a980d201bc0358ca300da33842088e8b015232dc7288d22815301a4037806b1946046c0b087710ed61d64013801908ca13ac0368ce101a6022c0548c850a02140c0588d2b1a5a0b9c176851119f634cc080903e8153046c02091cb036e02a40a08393059a0d9c1e241c7891207142c98027003201bc03485991a4a119427585c100d6328c08d80e3004a06c43b48c8500821db40e38cb703ba0edc1e1816105861dc46778759014602a407a8d3c8edb01a40378c85198203cc66d47698912009c00c846500de01a428187f11a590716034806f00d604d40708023127e1da4642876d196e06a40e2817e8edb01a40378135127e1da464280d300321db40588d43232a24a40c683b51161350e8ca881a8edb01a4037806b0ed2321409a81cf02fd1da6034806f00d6328c08d8769196e07748428eea8ed30104034806f00d6328c08d806d19c2038401181a9205206c40a187690eda1dbc3ad838102c2346c05d83ad0142350c677493f80de01ac8d985bd0c0624b649685c7127d3bae02081b70285394607080231ca13a2e034806f00d6328c070802303c6077468d8cb71ca3071c1d181a699b701a4037806b1946075c0368ce101c6038466d820d0f121df41c08d1b080a0fac1c983a3218632da66dc06f00d206e464280e101a601bc0348023003206c40d98cdb016137ee3338d478e1616aa6a1c2d11a7b0b4c67d828f199d34ee037806d0cf934ce17b82fd19d1340e88090be99fb0b540524cd78bf21f843bc4ca98ece1f842fc4c97855a3eda4abc06f00d639420e4c1c90f2b17b48f144a581f20bdc246c7e9207a1d2c00290be881f104431d437980de01a43ca837886530ca47c484af1f150ca62528dfa83934a944ab8c970392123424b849d09360ca47d5849b093a01bc66b8f6b01c60384069806d00d6103c1478eeb1d9e3c14725803d01ee075c85f874b0ea2411c3c6820d19520d3c37892751f6132a61da82ed24ca37340da8e9886530724246849b092e255c64b83291eca05dc320432992ae325c0e4848d0936124407180e100da01ac66b863b06523b047ac8e391de2451c07b81d705ee0e047b98ca9080a0fac39783a307423e4c7458f270a42022c673c23720690ca64ab8c970392123424d8cd70c76127407180e100de01b40358f6b1d9e3c147258f4f03ae0bdc1c08f85195210141f586050e5e0e8413a8fb11e663ea4290832899af18dc0bb8f6898ff095c1b847958936127424b8faa891b07240378c9103921234070806f00da01ac3ca8f5b1c7a3bdc1c08f79080a435c33f4795839201bc7b581c9095e129464b848d0c6e01bc0358ec71c823e2c07b81d718fe3dec65487950c0a09d47cb4c7f80d601bc720806d07023be23cac06d00de3be407180e1080a0fac86b83a11f463ca428e869121d912360378f9d095e3e820e4c06f00d2072469e8d3300de01a41bccd3d1a8601bc0348d3d092634fa0e4cc9723c601ac0348637030a325c4ab91e3254a122407280d300de01b403483790ade335c24684990f2a321463f81c899b732dc662c3b5034d0726034806f0c6e33040368ce100d6328c07080230dea0e446628cb70392069c1d18d22998b03cc034806f00d6328c0eb806d19c2038c07081b5041a1e243be838123ba346c1c990e4991b01b494e448d891a01a43ca8c8c891b01b40348ce719ae01bc034848d1a66122406980e50ade009c00c8465011218dc035806900be329c66281d701e6336c3788d47060a148467e4cdb80d218dc66280f301c2008c68181510c0606a413a8cda9a53180c13a448d80de01a4699848d1a5133f681e92a7002611e266bc06f00d234bc7cf8cbd8912009c00c928108cd31fe378867e8f2b034c00c91b886f301bc03483790f2a3e7c697479586f201bc03487951a4a128c699479580d2123424c8d2886f3325c4ab91e30c6e03840118019004a13f4281837907221e541478cbd19ae057422d8277076a499463f4cd783920edc63fc06923ee038c070806d00d60fac69d8cdb194a338c1c08d208f2b255c64b91e309d613f428183910aba18dc0708cfd18fe499407180e100da01a402f83eb1a76335c6718cc31a7232246698cb90f2a348269dc06f00da01ac0348ca319c2348e1c08d1a99af01b4034805f0932339c6628d3b191a335c65d8d230f2b0c0c3ca4cbd80de01a465e4c7f81c6034c1da834f18fd33f60368069250d1e5604785190f29336e036806b00d212646538ce7198a34ec65d82f703ae023c28c903e997b340c67d849919fd32760eb821098ff01bc036806b00d233ec66d8cbd193a33f463f81d7011e1464079838119f20e8c1d08cb119d20bf481f4d4185a633a2684cd15091e342264bd28d192e4a944b08069125a17147cc8d411f3f349c2478d429a834a944b0892d0b8a01a47cc8d41192e12240378027003211947cf8d3d0e413e7e275806901ca034c2b984fd212a34e27ccd2a512c224b42e28c971bfb12743904dfb894e3e7a64bd2a51bf64a3429c896100de01a449685c5192d) (ReplayFast.packedGroup 6 0x1c44862875b8ca600d23abc5c30e3518ce34f91fc899f09047fb443581e2434220ac1f3075a0c4c09483eb20d240a42c4926b0b6d104629785e10c410de632a84d90d450b8e01d91d284f71b9c7ea41cb80aa02c20e4c08b023e0774821407386a61c2200cc06b00e600640e4849b093a392a0e4c06b00d2329424c8ca6838b04d48d241418f2e09f208dc1352329039635e867e81c70e84171402583ae0092070d06f0f52480a00cc07306f2072409a806b00d200640bf405f837206cc6bf4019886a1e54039805f12c2006424d81c9092e04d4035806902fe07f4319405f80e6006424d8dfc803301cc1bc81c9003204d40a08435232a24b42e085c512c100660e4813500d601a400c817e804b03f481e401980e60de401284110912039406981c900e610d42b684eb0ae601b40348ce302360094070823103620064644804100be1dc43bb87592072028c07a8cff0de23514147927519a5017e034806d19c60e040b08d2103ba394465c401980d200647cf402580d2072c01292911a1d009603481cb00e634240e4806900d6072c64f811b00da3374039805f003232040208cbd09d613f46868519083e071465f80250ee20e0413d8d0703ba39446594025811201b40348cdd01c6017c01287c50eb21cfc0e384cf046633ac3478ccb058a0b3416f80a501ea33da13dc1cb00d207240358143193d071602080890236075c0e280f30eb61d5c3a0827b0fd10ca68ca84648033034c00c85032371072e0378f6a8287046c0b040a983ca0582039c0a900de3dac03980a9039201bc0e581431e8e12bc7a44143865201cc0e480a902861dac07c81350912039407080d300de01b402f8c910ef61fc420a84af1df23e5c17b905b0e961d343ac83811ef6103488e876d1f41105607c80e501c2034c037806d00be3bdc20a8f9505ee416c206874b0e9a1d6488e876d1f391fc6013801909fa09d48d984648ef7370c2578dc08edb07948fd476b80de01ac71e84af1c810ca6054806f06511da61938402886b18dc8f1441580de01b40358e3d1dee0e047bc41cb80de04d424480270032072c194846508ce169c385828f0cd1072e20a831d03fa01bc07180e101a601b40358c91086a08c42ae8fd7076a072a21ac06f082a0c740fe80e301c201b403583b703970fac0e584af1df239041c08f7a839701bc036806b1c7a476c1c08ef6828701bc0a18c910a060ca20a1c0d3003202cc1e180b480e702a40e4806f00e63ac40e58eab02860bb403780d3003202d43b48ec6828701bc0358e0f023601b474f803b0912017c01380191b0e0224078877b0eda1d6c05184eb051e3a6c83f82330e9a1cfc3b5843502863afc2c984648edb01bc6c380f10ed91dee0378d8700d6383c0368e9f007606c46bd877b07023aea3bdc02301c2069c1c9806f23e23a943bd82d3051e3a6a3bdc06d00de3a7c11b82fd01e2423c83741cb839201bc03580731c1e01b474f80a901c2008c82d82f70e961e841c08ebb039606c43bd8d871af647c40d38ea5072647323bdc1c9015201cc03781cb036201ac707806d1d3e416c1c087530f660bdc07c80d3003202c416683fd06591da625684a71d86140c75f41cb80de01ac707811b00da3a7c82d874d0ed61d6407c803b0912050c2c981cb1d861da475f84a71d8d1da603780270032119427585030146361a0e5c06f095a3b1a039c7690c821da405481c901ee00ec07180e100de01b449f81cb00e602640dc87f11042394c77a8e8f072242fc3a583810ef63ddc87591dc80e71da449f81cb0152072407b803b01c60384037806d00d642fc3a587510ef61e3449488b91dea38ec74781b323ba01cc1c0839307ee215245cc0a9039203dc01d90bf0e961dec037806b1ca60e441c788d9111225841a988b91c1248ac0ea811d03660f240c948b981ee00ec069806f00da00640eb8d03036206cc0588e67076a0e0483288b892531da40e580a9039203dc03787f11af636fc0eb8e530419072e054806f039624a46df84ad1b8524fe0e4813500d601a40be4929839206e40e587f1015200ec070806f00da008c4108e531dea24a40d383a307023dda494c06d00de3bd407180e1076e0ef41c0885587d63dda410c1d701ee340a3f8c1c900de01ac7148e3b1ada394c3f841cb81c2034c01180190396331405847f181c601bc0358025037220841db83c30586215470e82d105a638941478e128ed3122407280e301c2034c037806b0ed2075c0ea81d903b638a47048e311c7e4a1420283a307e2181494185728edb00ec86647698ed2122407280d30eda15b427580a9039203dc01d806f00d642fc3a5874d0ede1d640e289291ad91da607280d309121db42b9856d0152072407b803b00de038c0358019004a140c27f90bf0e961d343b787f105de44cc16187691c6e24a608d87f68ed300ec037806d00d6017c2538ef91c823e5c794811b0ed11fc607b806f01c6034c02f8019004a323419f86f122660b0c3f88929127e454c7c384a71f2d24fe7c684a71f4524a618282fd1e551fc6037806d00d6385c7798eed1da23bec04783010a3a41323b6c0a9039203dc01d876d219a1e2a3b6c6230152072407b80e100de01b40358023041a06c40dc876d1b2e35ec6b681a707460e046db476d8362034c00c80b30a0613fc06981b1003202c40d980f70076)) (q (ReplayFast.packedGroup 6 0x222409e911d09ae025c2c48345074a1c443268957006a117c71d866e911322241d88ac3076a4abc4448097223a40140d884b9161235141038b170362130431a85390de61bec35686950e064a8c1758e5e9113025c1da92af223a40140d884b90762222409e90e51dbe2ddc2e2859d0b421c1c21991cd06dd4396444813d012e0ed4957911d200a06c425c84c1228e45fc2e28f2914a64b141d283449113025c957911d200a135c96690d711124a8c1399196897311442ad850d0cce1d2438684b900de4392969c45f232d4b3e2ad850d0e9212fa6f2c5891bc94396228850d0cce19bc3858053226d40168729005259e45d450b52d18a1a0c7404c82dca59f439480292af076a4b3c1db84c1135a265412b91e7256a10f42ad89dea59f45d4509514986924372872d0e5200a4abc1da8f992291499e8c08a14a457100c18e86faa29348ac1db91490b864a9c4c7522ba2ea499a872d0052456401495784c121c94b369068b0aa1cb439496652b58c8a4ad437950e5876e26bc81b90e50d5a4af44ce52cd876e269a965c2571c513bce779836ea593157431e52c787622ea2962c13d06e20db4382869b05460b4c167916b07f606241e383aea00b4abc7289004a5870dc41b687070e02167c32e871ca00b401458c8b0d162e4394568855b21ba0c7496183b1157d4b0e86b8b050c7a4b060fe8402a1cb171487252bf8b8a3f0219cc34b06714ade24185b6a00b401495b92bf07622b0a95fc4c1206e1ab41d892bd15661a1c92a52b787622af2802c4c1256e401481b86ad257a1bcc29c855d15aa2c2410385c10c694af62ad86f2a00b40dc356900525764af434386f30ab62b3295ed255159a44262419108a577157437950058b86081c8028634a56f3e6495b52b988662b343439252a56f2c4c58890d71605476e8ed83faa56b1ab434a52b380a602e2935d26b206d4ac61a98ff2a55f433488452ad8d5a3e52955c4310cf14aa6116863aa54f095c8da52a5887e456427c82d30ff94a762bb85b6a5230934951528ba28e316a8a2cef122894a162b186f2a5031ca4935c6ad234d49a618e9100a4cf285486b8a04a4cb14c4076522ba2ea26a28fcc09f05b547de5178b0d15c210fc8fac09f09f147ce1a99132a3bf401c57551dd8a7213da8edc31d0de9474e1038e2ea39b093433751cb827a35b28e2d181163146e618e83fea2931c7c37f87130e423ef42cd865d1429451e09e8edea28b138c89dc5250a621bca899c24d06d537ae77884e29bbf377c6f581b51ad13a262928e88a23b16440d285e4a233149427151098b1216da880c5390df535b66b6859ea1db158c25b50eb8a7a18d2872c6872445435e2e19180a1a30f5458c50cd885614b427150cb9622456458b50c987aa307a859c3d5203142563569036a11f02648ad5085958a488c561507b89fa14942d285850b0613a27a4c0d701b23d22839c0d909d141a6341868715a5414e341868713b940fe27485250a1940760a480349ff7025c2d285a7084a42ca7fbc5a509fa18fa7eac6830d0a2fca7e4c6850cc9070e0e1863a9217006448548cf8032233a47fc01911fd3e8e09a906a9f430d4c1b74f9f83fa0ff27cec58b00693e662ae86389f2f16dc38586789f2b1c5c7c6c3d50e513e2e38a871c9f1308540764f87886213a27b5c13d20d53d9629883151e91176e2ed869a9de310c47784f4f849208ec3344f49859600cc2744f2b8b1a00d2794c5c30b8a2f82782c5c30b8a2f8a77dc70b0b6d3be622891b69def10cc8db4ef5a04a2b42779c7070b393bc621286669ddb1a0c3754eeb8d061c82768cc990e393b1e93384e89d871c543ab4ebf827a3aee10381c09d6315e42cf4eab840e18c2752c3d515653a7e2bc8f629d3700d41b18e8f8b1a1c42746c2070c5d3a2e2ae8e349d1314c437c4e6d890622e2733c3cf16c9397e31a8539203a166a729c13d0b39394609e92348973156c22884b89c831c141b64e3f943604f461c4e3d83d203b271dc24d06e138de09e836c9c631ab437a4e29827a0dc2712c26d0cdd38764ef868313b9385e2e085c313bd384e2e085c317d9383e2e085c317e5382621e91e69bfb09b43344dc3827a16826e0c4830cfd23ce00c88f29b7f1a1492a4db78a8e18d26cbc20703753636042817e9b0f41ac7ed4d7b867e1bea6b6c70706d935162e085c315a9350e10386348a9303ec2a44d3d81e6442203dc0fb00f518ce29886329a673b646c64d2f82024712696c06523f1348e07b820c9a1f14548f94d0981f6477a681c52122752586386896099fb010c67e41c780ca071a671c1e124d1338601e91f499bb148423b4cdb823e4322159c2ff0565332e07f9072998b03f4829441183ea1042660c1fb21ad32fe08491b8997b07bc88c45df83ea177a071c31301c524ce1888fc8909b24cc044808d05b62132499c84d04ae24ca653cc9f1179328e23385a48bb71c0c2ed4c9f811602348b04c9184ae0b6a646c19d0eed32161f0873292c30ebc1da8ffa820b041483d493f8e1a19f2496c41b08e924a608480b691b30b3c3d6473da2921cf245cc5890c2a16da42ac6150689208602b815c8ffb10fc8f347f1887e42d23e2cfbd135d017e02f87fd1cad1ea632386788f2b2b3c5e4813d13b510d601c84348bbf04c42ef477b820645123bbc5830bc91db60fa91be8ed7) (q (ReplayFast.packedGroup 6 0x2c4c581929d1ec53fee29e862c9fef40dc3568ff7027137ee0a88dfa9fef41ec3794edf82723a7e2c08a74804f0ec40134e5f80b2119a3e2c64d04c619a2013c0270272310c3e24c9999321c7a621c45b236d1f168a28026874719341328668804f04e464683b50b0617941d18e5f1dbe009c7fb85830f8a3a7c52547c58b0617947cc818918862a2412b85830f89009e76f8139191a0ed42c185e50746397c0138ff7932a3a7e12b918b23cd009e09c8583076a0e8c2608027170e3fdc52540278272160c2f28027076a0e8c2608e9f1512302c7fbc09f231613e276fc139191a0ed42c185e507462a3c76f8f991752323450985830bca06246218c589dbf2ea45098189004e304440a8c589cbf06242608a331cbe3e644d68b1115862c248658207037606f409a82d30b5610cc8f34e5f935a2b0c0c4802715ca2c2440ac09f22b51f168f38e4106e10e8e1da81390f8a397c1d18139191a160c2f282450982205476f915905461694219845d23ce3fec126836104fe194c1254edf93b63b7c2e3907b0c7228121d1c583048a0e8c7fb85830b4a10cc92991e70d0e095c51f4ff796f23fdc7cc8b9e9fef171c92c918117550e8e2c185e5031213041d185a5236610cc09a925323ce365c0dd868704ae07f47fb8a5287473e642c185e503120e8c0df8d9706e20db4542870505a61a6a76fd18124b2285272fc139219a160c2d291b3084a016427184670a4a400a3e2c1390b0632343e289a70c8a397c122899d0d0e462c32f4e5f8272323426090370d5a19144cf8e5f249e267272fd0cd0272323440485830bca397c27180332115397e33f852513ff27fc37b47c5876a04e42c185e50982397c3e2824515663b7c7cc8aba9dbf2af434390370d5a1cc42e390848f8b3a7c3e28f990b06169412292b89d3f160c2f281891885397e0c484c1004e3a7c6218ab51cbe2882013cedf09c600cc013908b80423fea76fc5250c713a7e5158add1cbf027c27c81bf1c8310cc09a85aa9bcb2b7c04f8a2c902b0064122881498870e8c6cb4c3786a60db409a91b294eb48d41d1c1350b4d064e02d80570b5504e61d189310272064c5778c2b076a4a9c53a478387aa0fea0c9c3b124b20e8c49883a30f06064c31c478389821e0c32286950d5a0e8c7f78f96948f1bdc33f89ff851612f240dc6ad1f2d1e0e1d18139183230c46178b8d184217c48594139a4b20e8c08283a30272206c2608783076e281c74f89fe8f070edc50c4105876a04121b4c43f0b35064e2928e5e82730ed409c83a31c8230da09cc3a312620ec41da881b07463fbc260813903260da43c18a471d3e2e8a523c71318863a7c52382572586479c2cc871e98873a7c5cf4783a55a3e5a1b4c4c106d22a049538de486d31c4c3c18645258646042ca87090b320da48f34783a1ae30fa0c9c1931d3e0edc4d2419395ee435c57f413989823b7c6218139076e287a09cc5790dbe0e4c845903722b24b0c18081390baa455c29181e103261e0c3ef86baa1170edc50a4c439886314c6258a8320ef170c802c2571f793b7e1db89ae9d17170c5e9481b874624c440d4105a276041472fc55d09c9206e40d83a3076a394472f4105a27604142724e5f89822bec58c91f71d3e39045824e3b887e167a40dc81b074638ea720c55d020b18f489d84e9020a3a2a71dc13d1fde130489d84e9086219e43568e410d29379662c8e9f189130de1d1893c90370e8c49e8fef098224c440d90370d5a1bcc29292ab09d104160108104927b44ec27249319de244ec274481b95f22c4c74f87c59f322c0a1ebc5630c7d0e8e1eb885507461cd225cc1fd22d10f5e957911d076a1f141eb893d076e206c26b8097126230dc25c493d8f8a0f5c8ba89f913e227dc389871d0d0e44244ea44b992621bec175850d08be00d42c4823e87af0f5c3e28097076a4abc88e84b911e6135c498893d186f13f4333870b0e1a09cc89b493d91e624c40d886fb05d64b4c28649318cde19a422f9186909b0f1c80b47e38e2639aa1ebd2af1f320f5a2fac53924550f5e26083b5255e1f1461b83d70bea13043f1893d098221341d88b8e909b379412b92110d0e21344984de587622e3249ec3b1172524c61d88b72909b156c4268257206e479c356843325a21bda426d14917191f8e5398a7524d6290a2fac4c1076a4abc3e28c3707ae0ec455b43d79bca0f5c8e98c2287af24f471d81b1109a0f5c61782572422479c21984a3259e2f3a1ebc7130e3a0f5c8e98c210d0e2f1a1ebc7130e3a1b7c244855b1cbe0ff420183d707b20c7419286f70d5a40dc94f893118421a2c2fa87e30ec1397e1038c2104ae479c21991829c7729e453885c72212293a49ec4eb0dbe24f48c08c34927b38ec4269181185e24f4613825722b240dc103862f2422479c15386b50c6a17dc392849f21160c941ff4e3ba30229e26f2caef15da2bac5798207206e37942e391091591379635686350c5e14e439291b90ded30de57a8c3714f630c46148257242240dc35691e7257a0ec495a8bd1172a14e42518d429113081c20147c5a55e3e643e24831a0ee1bea3e2c3b5255e40141db8097223a12e444487c5106246042e289578b862762418d11d09ae025c41886470cce117c01a83611bc91f1650689e1143e1704951824d0f8912e61db84b891134abc7cc92af200a) (ReplayFast.packedGroup 6 0x184431e523b8226418a8b9c32707fd1b2e3659172a3db0c3c8f64f2987ca0f8c0764e698c0a18f2611c6472475243e3018f291796171c611490b8be24042467c05500b20742455c6a512661a02269ce831cd20e04705401987824f1426983b70aba0ef437986ad26de233c4858019121e22ac38983cf0e514dbe9e284d30aba1bec1a588310de648649b78609279314c431e81cf0a114dbe8b8936f01d94efe04880970a1537ee04980970bd1134e9e284d311e7116c6fd44d389a6242c00c88f32302243a9b8c093012e036c85e8de289a746dc32383b70cd2134c12693c9049a3f04981cd4520c24df26f3c4870a031b1c33c44d3a78a4f3c3e2844b006a19a46f38591033617a428084fd09a620c49df4de7828a4c0c2818de70df60a441479370a607058c2c6819926054f3e22f92d6a77f025c9cb819901da3e241a593be816b040c05a464b8c964f362268666a79719bc334864b08c94f26450906111914f1680793c5236d4f1e2f6863aa78b3fc41db92a304e6098c23293c386ca43129e0c5e30bd2450c0fa80eca77f020408b538ba7162eca86ad0d50ebd4ef6575929515ed4eee0a882230c7607442ef85a691f30ab48b048f391e600642e188f8a7730ab416b53b78c060d129dac5810ed54ece16783faa76311342c285aaa75f1af435253ad8e021caa9d5c2cf21f13b6e499867a9dab364476d82d11da93b4e6998f091b420b547695397812e4e5a76bced71e1a36ac1698edc9daf3b5c16782d51b493b5e6ca82d11dad4ea61e7839aa6b3066c9ac430986120b1a9d3c5890e214e96184830f0d494e8e32492a30d7a47ac3525399a73245929d0c30905854c0606a9300a73f016c333539d84760b229cdc18503ee0fd29ccc649235e4e1a9cbc42500694df69be8b370b8a2d2a9bec5c326f94e562779298a727058400587e8a7233bc4270537ba6f628ca217c42f09c14e3e385866ca71b39d41fc8e56a3371c5c8cd538b87922dba9c4c3cf07f94e1e324918f0d5208ec9bc5385855a0b6a9c1c58d02654db637d936d0de94e065a8906115e508561ea8214a6ff0d54903537d8b8e2cca9bdcaaf055a2c5a9bcc6a90d860b0a9bbca530b86293a9bac35d06be00d29b9ca5b1512170453c537182c605f29b7c60d0c794db6295856c894b0194252536b8dfe166a10ac3df165906660cc8145042a07429b4cfbf006a052c2d352d3a6d64da496952cd9a2210d46d84b7796ee2dfc5c985c117452dde96685c50b862dda9b5cbfb187a170463253698b8a170c5f35367844618fa9b2cf551e6e0fe475a536387be2c8a9b0c3cf07314d7e5cd85f11745049609281270e213e2610f8f88a6bb19246fe535b825616ea7c8c53d1f214d662c885e4a6af171457a4f91887217047c8524d84ae49329aac53925f938d62848e3509a23f929a9c68307dd4d460ce85e8a69f035c06a83f2a69b2c6c3428ad4a697158c8c15349886649029a0c43f26814d1e3059258a68b088c7575095a12a42329a1ca9704ae2c6a9a0c43d1781157e21f855e8d9b0f9c36687328abf10f45db454f8abe153c076533f84f2057c1c5533d84ae479a99dc43309e94ce63438ab2a66f121433c53358992425285bc7110eb719443ad444f889e42da98ec25726394bae32992eaa66711242d5533184c209bc01a532fa54e2a62943c38707f609e4943532d8e2a2442995c5c31f7a4a5432e8720a653021425d5327810a0a6c0bf8279264b057c1c253238d8a496437a91130de54c8630e8730a63f484437582cf2611038617a80e0a63b479c2cc8370a6370d2c2b386f6a633479461c5317887e10f45df5315887e10f45dc53138bda1caa952c4c925494c4637f85d6a61f150431a530d878e4792985c6af2613191434b530784ae0daa982c43f24a54c0e2dc85bb0a661882980c0e90ad940ae260902a89cb14bc27252ff8b161c4297ec3270dd94bee19386ea88b3116433552f9849a10cc33752f78b8618ba97ac6af0e2e1c9a979c52f09c54bc632392e6a5df1b2c2aa86f2a5db120c25e52eb84fe19f2974c6ad25cf120c33c52e58bda4a7a971c6470b9d4b861c88186905715e42e0882aa5bf17b492c52dd8f02005a96dc6af0dd1176e26485daa5b3132427a52298af248a296bc2730cdd45d630a9174a5ab1c5c39452d39852171c5e852d186a61c541c352cf82d216e2966d2cd171535166a28ad5161217045794d45a59e35142e38ac8a59f2b342e28aeaa59b171c5b9522d8122025c06880df24594b1633e867905021b7295ccb150d122b4295acacd0d122c1a957c36106c600d2955c5471f714a761e38734a07f40fc285526b87c21cd2915c42509c547de1b0864d0e2146e60a885aca32f1c141b551878d5e1a5437e8728a2d304f46cb51458b8e1a24911513b864e222289bc5412213027c27b50e58c8e19aa865c03506c21daa842c2d506e1319e63386830d122fa2633cc670d0e2fc209cc5f10e55009e09c80272109422e2c085b6a10b160483dcfef0b6d3fde12b8f6382360dc2498c6870e35009e09c8583004e43342db48ff8a4a37aa122c45b0ccd009e01381390b06091447f84d7223a025c7b1845d006a0d842c189309ec746ec09c4edf97360f54629493da54e2a02498c6530e21041602881070161009e013893d24b23b7c01381051fde13044988ff715f2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c4603080f905ea033a3c8c79120fd02d62f8929e8097012c05a52e582da465292fd19500b21692915c3df06b20e628a9c64f275d43fe35e914ca1074baca088034a0bb1a7c1624fc98a421cf273fc0f100e938ae18a82ca8e4f17c498887269c433ca439a4e07a4be18e2702c68324a535066b18ddd036a37a2694c2370a424152668c97110d2095c4504405807a01d2109c78d0f610006079821303fa00049f443378c92334215ec6d3057a1a92109c1fd232a18ec320840501e600041fb862304261e2c3c490570e9e1d640b68d29066d33469d290a6866f190431d8cd1082e0ec40fc806b03160cdc8534cd18c7604842da806b0b4601641dc83bb0762101c3e8809b1c0a0c6c0518035047e43fc6a08e0719a13506021879d1a820282703ccd923fe333a702ceaf273534c690282c29a2717446894cbb9a621744695484b8a5e49b23e8d2051ff11e46841832c880b10140da81b101e600040fe83910762465431d876d0b2607f40c285b51cf1172612184d28b27164c24d84991975164e65c849d1d3110160fe91950c7606d40d880f300020fdc311859307621db43c88e21080a32743c587d10b911e460d8876d036a03cc0b6884b0f221d4473f47918b261e442e4440587ee06d40798c9b1c561d443c6821103b21014702484b8362212a202c40502da381a73fccb31c5700e403a4e2181e632e4705803903ae41741084e1b81aa03a42b74d6b8a4a48aa053c01d014d1e8e0fa81a68f1f1ecc662400183fa000408786408ef702340458d74864308d416787a2814f00c423340a3806600c49e1400183fa18ec00083bd076244fc3b692e4800307f473f864107224654807816b0ef635ac0fe83f70c464d6c0ea82110f1e1ecc3c487590f0e190431d860304ea46540b581570c1a403c73f8391096a14e421981b51c3613ac2ae845b014e4c6c05180011c420c844ef8fc914250c86715832120a61a244ed43218dde1ba419091529c4326ac4ee8a1114361a1c9494e1b872214a403483f70ade1b7c1a4841723ae388470d82f506614d6e8ca816b1cfe0e44702477b8a061dea98dc1b50086028a73fc1fd03ae0fdc31182110f161e1c3b9815f0c824b940a883910c7614a425a80692636105c1dd83b101361db48528fe105e639fc27e91a70add39fe0318161023e39ec8a98e7ea63714a4034833d066e0ec404d860d01d94b961c881809f9f07e47e7501da2aa11c4536c00f002a40d20e3c5230a2e18b20a0c1c7028129961c5940d00c643f252fc4db0bd127fe30285e4909706e40da8df50eda39f2424ca6b13fe29343438a65236e4a8c3e2827314da212442585c514be113480e919494db27fc5358a4d0d1229a4425884927a6460453649ff94d627fc53484830d062994323884910964f44533c58d26b61c42531c5110a9527fe424884b0906298c38589ff0d8e1b242db85bb03f203b42b38083097927fe535884b1092299c53687130906298c3858427144a19fc13c828113fe16fc0af93e493ff4c6c424884b13fe03b40fc92a093ff15544ff4a67a4b21b1430f931b2825298e2418a6b0cf21ab43628a6d0e26299c52f8a630e3d299e2c092e50b6d290602d8276884f109c5354429871e10a2213cc2314ca1a0c3438a69149a109c1dc8a671481506e41883eaa827120c30e867f1fa30a040764a6784de3f44424884b010a120c33c84bb25421c2c38681630ed5109e2138a672826297a7e8c6ad0d8a3e545364a678b023f42213ca670e161c34a0d842714bd506e424884b08ae1dac0a685a694cf504c52f845710962124222937514ca506c35686bd14ce4c24151941f04965072a0fc849109609fca0ecfbf0e21506e33c84b10de550662b18638a827298c7e04427884e01641c7837c884f164c72c846b084e504a531c5c314c6505e2b19415810a4bb2a09c84910961daaa08c651090a19f2a07c563097d3f460ab85a8885309c43e28fd10cd20df42148059028e00d2a06c3870716078c0b0540b8e6218549ccc52f09c14de6333937909fa4e62a04c64f0cf5501e7df85a4a80b15cc26a850a9d133a2436086a2a803137c2f153ff938e50049518a050776263c9ff825707722692a00c82327ce282c1f7940114121a2434189d9140a46dc223826304e600d40b18483280716342dd540194161c4c1a486f50d5a1ca41d883df13714ffe1d883b9137241844d253fd890616f212ac25520c141ee7f2907aa7f7016c9cb53f98c5a1b8439351418c2a450276ac2a305a63b523e3c1e9034d133620f851900ce023c0ee87670ebe1f1c8278759099a41bc0c680a6a14304048504049883a012400b508980c24222852c10f00d207ec85253f7812a0c4407653f58a32107c2384249858e0b0c12486a28167042429284ff0166008427053f38c921a92426c84d0df14fc635f86f4a7df1afc35253ed81f201d28b3c64f22cd4fae1e49064a0bb417403a53e9872206129f3c06f00d634ee9508d3a880303e407b8400a7cb0d4c1c553e386b20f241c353e18d7e463a9efc3430de94f7622a91b69a5f0bec69740af815e142a7b2c69f1ec933f607a8cfca4ef075493b5055a0aa49ca9edc79b0ea242fc003827ca52f022c94b53d98aba1af42715085a10a100a9ebc3fb1b5b0b446d653d584da4a8a36dc6db0e654f4e9919026a7a3199c3e28f56a6df) (ReplayFast.packedGroup 6 0x25f406e80db11920fac1e48781202e0f24450809310060aac739480381220254193897b10d11e060228c8b11d223241e480dd01b60fac153897d114220d43c08803064e0f0c43448038122025478491b51b4e3b6421a478191d20f2480b42a79142322c4748803054e232419f88691f6e0ab44bc864d254e25c2155c8a1031a254c2e98e5112850a9e0228803067e21a464588e901ba036c04b8091012a0edc41a896119060fcc88f89790f0248646f0892512a6027c2648daf1b4636f4144828f054e0aac6cc8d91007a44b2641c869012e024404a8093075e1c3c3868dfb0d52254c4bc87812432249404f84c91b71200e64588e9100625861e383d5204e260a401c045191625841da8869076e20d437a88e901ba036c04b8091012a024c40183f31982447c2f389790f02254c90c909d124a243404f84c9093a36f24b0c8a111d2037406d8091012a23241f5896112f750cc17849618792200e450886923e632ea3c0c963076e401c41a44cda2221a9a168c8cd055a25ea04ec8b7055a2532022c045013a4a8c141927e813b027402280dd01b60b4463c90f119560f8447442d1808a191c04e83c701ba036c1fb83f30cf21b1463c897d23ca21a204ec0450c9a025c0488087012a024c6458cb1100625e447482d10316232465b83c9196a33b46418d1d19f2328415782ad056203d428c841f03ba047c26680cf208613243c0809d03290b463268091012a0ed44b0886925460a146758c8105a233da663d1f30cd132de04a809319de349465b4cbb812202547694cb1a4fe0a1c9514cafa36a228263cc091012a48da022cc79008932b61da834e9957037406d8cac98f325c4042890d0d0a25f46558c790d8a19fc14586f4995b026c1f54cab812a0244645902711d2260c1ea8cab05160a1c1788ed310d132ae956867e92c319fc04989610cf9326e6a7865d1ab5323e6ec895284d3036c04b8268828306d41064045808a050463cc0dd01b643c2134c093217905061348045130632ec1c888e907aa31e44508353226631e404a8ced0122333466883b505e223240c58289028131e604b8d1d083e146404a8ced0122320c1b384790f761f043a290390f7a337c1428289199a34cc021823504b509a6022898304d2322c474426987aa341a022ccbb199e31e4813826912e225e44be8685008a322e1dd83b1013501164b8836711d2322c1da88c900ce025c0488087012a024c0c583c91906347465a8ca119da146420f811f056211c43dd873f008a010c8f34c8b91d225f406e80d1003600ac1a7886904ee33441938cc88283025c04880931916320c68e8cb51942337c666841f023e0bf411b80430281322e0498395195a0e0464d4269a04e25c44bc88a107660dfc4be868511d2024c1d988c900ce025c0488087012a062c1e48c831a3a32d46508ced0a32107c08f82ad056211c443487bb04d21cfc0218ccc990f0efc1a7829e98f3333c63c8979012e02546758d0d190e1a4468b4c8798f2025c686809319661cbc6f18d1312a531f64328977055a231263ccccf197625c44bc864518fa1ab4362897d0d0a1a54667897918fa1cbc6f189530122146420f84710f761f043ac9039190e1ef42648c790ba2322c67282850512335467e8d0098f302440498cad18f20a141448cab19fa32c2643c097012a024c6578cf50ba2518263ec091012a19fc142828905e221a46438c8f0d2231f466382d519d1323e6478d0505aa3362643c097012202546438ed519e1333e32793e49977342c0498cb7012a33bc06e80d11976333c695872f0d8a346c4be839511920ec41da88e9069e21a41938cfa999f32ec69a8dfb12a6024c65b809519de333c4648e711a4b0e5468d4ccf81220254692870d06b619f41428289199e0bc46684d258e22193c69289789a6b037406d870f1a5634d439790f09a6b024c65b809519de346c1d78d349ce3037406d88c91ce20fc269ac395119134ae04a8cef012e34ac69a86790d22193c4bc4d25812a33bc04b8d2b0d2234d44b880df01ba518c888921928ca2494a33890d08763492a34c55b0a11519e016801b124a11ac26485d312a551962b184bca8c7037c06d8097012642f465dc093196e025c65d546192a6517e2c485ea9977179c65d8952a1bb156c228850d0cde0bac86e545d8292058c0c14d4788b6351c8c8545b8062163ca2cc5e90f46178a326c095012e440a132c64d04ca4642a2bc6150e610d5e1ab813706d9514ea298af2a8ab2b3c3448b0ea8a710fc5725451881a330227fc4ff021214942b7544f867e43721f2d125211a44bc75783e307ca48eaa26c27905354ffe9ff8a0c820712ec25e81031d0b140c742544b83c6050aa24c4b10b6d511e10d860d0c75511609e89dea8871b2c84651298c3a44a2a20ca0b027a309aa1fcc2f1c263162a1dc5c5287550f65ef8e13179150ee2e38c20a87314dc33c543786a61c5c1ea91b5049a4a1aa1ac22125c150ce1269060a3db47b437954318d9248eaa17c6c90de9040e0848103097950b62b2822b0c8150ae38b83df0e5150a632786a4a84f193ca12c6cf0d49508e3228072a8430f241fd541f8bd21db42f14f118d5a3c42a0ec2572495504e32793e989064f963678678a1ef007c87b53c381f241fa9d7c45b0b4947b629b91eca737187c39a535b810a0a6a98dc6cf0cf5)) (q (ReplayFast.packedGroup 6 0x21642e18207122b440431a4823880231ec4018917076601144118915125626068808097012618c431a85ed28be489a48ad221103d208e48a8cd91176208c04f93849257081c4698cdf23f1245e1dc8400900731ec2008981184633b448b83b9076620ac0228961100624ac2e180970126179c2f485ed0aee18b42cd8541087e25aa401c045012e024c6f08803199b48542f34c7b812e024c66690bb080226064c0827118f533369108cf5199a252a67acc23080124ae49580448803025c04990bb080131ee9518980880333d4442801b005210040ae8135076e31ea67ac401026a174c91a888498f741ac45b4401a44210024a6c0450d0e1a244b54947808a241c34188fc9257257c341895a880310040228885128e24ac90c894d244e31ec666c045012e0244343946911ed253602280971992113c4a5868711ed24ae8ca8913080222140fe892b199a207c67a894d10a133d640f813d20d60ed445b4ccd8802221411183c3008a489c428900518f73ef4948894a928f07f40228981129e1a2447b8ef90c8e244c6fe8851234624ac4a6881f0446251c913930e929b027c09e81c088030114048809303a24884442881f080226044a7868911ee191c91a813d231224aa200d221110a024404981d1103e33346ea8045010e025467a894b0d0e23dc04291531916253446b8691286e255436290271bbe4af41e3813b18f6244c1fd83fd0802131417a81ff211133d69108885232a024404981d1103e24ac66ac13d19a931e619f8c78903b174c40e80930b864edc4114cf1878220b2677c45521c923064328c7d1182247a676c04512761a0c49a4ceb812a454c4704cdf876622a404a83bf19be454c15688e099d3204c47088d711a622a415688c099cb02548a94cdf8772210a460c09701220254049809f1b4635d4264818d118132c62ad8cb080bf017c6a04cd9812a454c4ae4ccd812e02440498d89199a39540dc8d7c99ab4a441b84ccd812e02440498d891bb5332622d93be9977074409a83b706da0d541b89291105532de1da882a991f011444d86830d12224477c887e930301144a786831295245e022891f0d06245a4bdc40310f1258602288df0d062392415c045117e1a0c4624803808a26043418974880f0114432868310b90aae1038e54808b101c49288030ba6254c1558963008a025c048802d0036024c4158961121a14f42c0900f232a169441a84670c9a25e42648e931f4a371425781b51a6e05d4764482b81a243ec258912a880f0aac4b188030ba6037c06d80d11d6e14e441585ed0c42403c88688350ae6409c36286f5080e3aac474482b90060aac4b185d312a6323c4c185f10b0216e40c5871707621cac1ea88e890070aac0228943100625ec4158c8f9d6e0aac4b080df01a249642b9496189060112415c92512c6323c41589609963025c04884510a0d25ee4018cb112f2250c1558963008a037c068897b196e19dc362872f12fa120c48685730b82151c2da8e451efe0e0477f4cb7839a120c4be896301be034404b8095121a15cc2e085471e5e3eb43488fa4839b191c33d80db01a2409c95186f5050a16d41488407030a060c0e6823092f7200c65889790556258c022897112f625c44a18097005a006c04a8483121a11a42e0843d1f263c9c3488f8e92f7200c02286c512f625f2658c6cf0551200e88780450556200c656c0df26e1200e4bc894312a615e44b189830be2200a650c2ad2611200e04b80911f9a249428493bf096210cc48685c10b351e0614282f08557024c4018781055621a46568cb719624864492809522a625e42648ca1250a2432658d219124a02548a9897911920ab4658895309924d1c46488e901ba036c04b809513060fc41e78f1e996f21a490c8925012a454c4bc809101260ef441a809f076223241568d75031a32c44a94cad8f02486449282ab10d202548a98979012e024465683bd106a027c65889530992368c15683b1119132d609e8d5e9963024c9db4cad8f021b144c188e9055621a490c8925012a454c4bc804501ba036c04b809309064edc48689530992328446483f1079e0ab478f4ca1876e20d404f84f7093e13e2155c78107764d1c4c188e905560ed446442ab879e0aaa641c33f0de925ee342896189062432155c3bf0555200e9db89528f03200c15486ad0d9e260c6458780900725f402280dd01a2120c486868512e2191c6fe8869191623a41a78327100623ae9869124900723a44bc897d01be037406d89830dba0fcc35783d51e851e067ca88e886ff025c04a80931d4e0e5472a42a7812202540498d71072a3602152c3b306fd07261e488ea808b0a9c1d980450122025446481c9077e026c4348cab11d20f241548979055a0a946d042a9812e025493742a5807203c404b80951e3e37cc78e41c9808a0a9c1d983bf0316232403080dd01a2025c04880950126026c4348cab11d20f243c0897d069e0c9c7398f091e7a369c79f8e2305520a9428c841f01e200e40e44781812a454c36289791d46260a155c8a1012202541fd9061063a093417842a785560a9c1db8834854f0aac0228c8b11d20a9c4be88a1012202543c0880307f60c9c43491f305e1200e4be88a106a60f1c1ea83b5130621a439986ad25fa0db4256813d236a24344a193dd19a11e0606e80d119590aae64588e9054e) (q (ReplayFast.packedGroup 6 0x9dc04e82d106fe025c04a8085089e403c27c883b100a21248a9835710be13248ac903706021d8c210818d27d51d8e04b809101260dc46c881b71cc1108604e80b5012a0b441bf915310be132432287fb010e1974129825909ea41bc29c87a5097a1d04237857f084113e604e82d106fe02d4155900f012e113c00d802b04ee02447fb8ce511022254406809f099213e432e8d908ba710cc8d242ab855602141c783b305a2174c1fb80dd01b60fac0c59027119a06140fe8e2e8ba70e3c1d9804507ee02d41bf82d1013a037406d809719ca0fac2e986450e2a0d641e490f50ec63d4a2e9c09110be0f249eb8fb685570ecc02280b506fe1a1c1688095108e22b48a98c97120102d6022837f0d0e02d415583bf10fd0aae2e980b505a20eec04e80db01a2025c04983bf07860ed4672880d10e6225419f944f031a4274440888d0462132415545d385a20eec022837f0d0e02744688ceb067e35ec2ad88d3266a1bd205ac04506fe1a1c1688091012a02d419f82f1076a093483088ac816b0114168809d0122025419f82f1213a0ed412686f50d5a1b1483088bb016a23321bfc2d1012202541bf88910ba60cfc17883b5049a418445f45d3803600ac1bf82771122322c46f804505a2174c042871506a650dc9438f1312e9174e1bf8891008a23f41a98fc106da171409a91951269101e38a8e6a86ff0ee41d988bf077e21741c780dd01b6024404a88df07d60f249eb8f0e85a30114168894d128e02141bf83b3071e20ac20389610ba609e438a93e28ba703740688c86880f0a941bfc2d106fe322c4b0437f85a201141bf8683112225344a3808501ba034400d802b07ee174c2038277069e0c9c14d827906a61c54201836d03fa04d4805838a8ba70b4404880950ba60934178831d07f60ed41e4882a8ba70b448308cb686ff0dfc44d8cf106fe226c1d988c505a20e3c4a68947010a027404b80910126063473d8d77196600e40788df3090639e21bfc2d112d60dfc41684011d3e24ea200c045027a4b0a1bfc2d112d60274022809101260dfc0e8822312be4cac807893a86ff0b44022813502a24b0c67642d1813a0374068809701220254326837f27aa100427582d112ee219426485d3118231f44168da30782226c40182d51e160ef41a74803a7aa0b44326837f080202744bb84c90ba6418446245d390ca24ec04b80910052006c1d983b711360574416809f19690b4620093d506fe037406885d310060ec41a7809d0c9a13ac1d983b705a213243238813099213ac016801b0cf61ab434a870506d60934335935b08c90b4641d8879064e0b42409c0972546199c14284331e6a1b9c27a481181ba036c04a809307e60ebc1a891332545200e9ea809b008a02741bf93d508021a242e984c910220374068834f10260ab44278803108d204e04e84c9012e02547e386e31e15204645688b5100715e42ea85ed0906062c2de45d3808a1a2432689010c9a191c04e837f126e011406f91b708664a542e1895d09064b1433e91250c1609e41e393250b791006326809d0b9a02440168401123e174c4838451207d174e1bf893b013a01142e28ef72529100664580450d124f542008803064e308c2e94401808a1a24200480391a63be446845d3808a1a2432680df01a20fec1e385d311e20214323848325da4b1489285708ba7011404e85d3080607f4344837f0122024c65d84278c8e109c77c866711ea10cc2bc813d0b3d174e6478880884f205c77c88188803212477c884686ff4f54213837f1992193404e840111a6210c47088d1099211548dc9183102614e48844401884e0e449ee83bd0c9a240404e8cc911e213244238401102d109e1bf8cc90c9a0274022868927aa23941c88427077a20b2213c977123e13244328401812e024404f8dae86ff308c664864d013a011406f80d1012e02448ca813502a24f541bf84890d1215bc44d891f12ee219441684c9013e32642548dc486ff46540a8813507ee308c664864d013a03740688097012202541a7837f1136247c4bb8865105a132404f8da91b460b3c1b8437f813a0dfc41d884706e20fc622a91cc86ff3324326832705a20254049836d06e241ac8f28351049a0f1c1d78cef11590b4604b8091112a220440684c9013e36a2153cce91085027620083b3013a174c0ab804519ea252c34388f703163c6204ec401077e10041d98c7b008a036c068891707820b4418e809d109e109c421883f100a208c11888590b86081c6a183ff054e13bc1bf409da442100463d83b310060f04168831d1226207c04f8ce5013a0b62168c91708020ecc0228097012620741f8882305a2207c4088de1199a20da411c0970126214441f8de1199a21b21f8c093276e235a168c803103a245c63d84010766011406e80db012e024c67288231bc20fc42f385ed115e027c45b82d120324a7c1e786ad24e2477437b48b7812202546d08d9d07f222da457c8af2426249a45bc091012a360465e86fa904710041d988b71006339404e8fb6903b011404880951046093446d881f103a3b5c40248db904609344018c7b08020ecc48b892b1302236c66c8c97117526062008c7b1006245c0228823049a24ac04880951302081c46a85c31dad24ae022884f084e210c42c85c3040e0e3c15090eb2479208e4018917008a208c4278843100a) (ReplayFast.packedGroup 6 0x21fe28985171aba19dc6b44301822a358401e83011a123572180c1111a9a03bc030808d0cee35a4180904d0fd235240ed887e9257102c660483b85ea0b3c3c890d320dd1e6e3dc86771aba16c423b4797895e03e443247438a2a1d0a259c06f09651a866ab82851a9d12ce1d685df0a6607ec8eb84b31abe17847a490290d423ff2259c53303f6475c6b180ef00c6144404780cf0f1a18ac10883f723850ca6182810f0652357429384b304b701a43cb879b209e1d147f481610702001408f91d11aae3564049829303e6475c6a780ed1aa60c3412d8d54896749d420cc8831a9d004e009801502c21dd413e432989660c14290892723fe20ec23c8d5f1ab6106427e804f0651249e3df87c11fd240e40b08011802209f2259c489096612d46ae8d5b0836148441d90550f7e004486c47c98f961f243b99392821b01a408680ec923f05c46ab491785ee0bf46aa90971aa5244e86291c8920305ec6ab48e59aaa236e14a8d5691af0404373854c91a7124c6b148cd811a339a462cd532386352a460c101060a125c7e448bf9ab622de27e8d6a915301a4087868d9fc204a60228d66800f02ec3de879f0f6e001c34786911abe04a47f74007878e1b8c02282f7220a1adc28b85230e4635846b281fb0d1a001c11b8d530626429463b80750ea61ecc82f83f28d1b1b8c17b827d0f3e1f9480c868c90cb1d2c84042c78dc60bdc432808d011600346a98d4b1fda09f41d68313059a1e7c16387b70d1e1ae2432c2f7206a4a6c11b8d4f01c7038c6a9442790ca109a094c1d3019604a429c88af23c235340ea81db115122be296806f0dc60bdc8eb8d53046e1ef47f6879f208e0b3c3db874b1a9e1ae434790cd09fa356c8a78c7711070a4c6ab41298dc6032c0e982f71ac20f646ae806f0a5a10ac44188af1ab204a48eb8d530f7a1e7c3e787b721421ae4275868f09c522be0f381df115335942f08d4a910710ac29686e31fa613a4275868f0a9644143ef87cc825335841ec8d5d0a5a01bc37182f70252352c0ee81e11103352443fc5b51ac904a606585e11aca07940ed8d491a9a04a443f91f11aa61ef43cf87cf0f6e15342fb86ba90ff035c0228f8890db353408b81d91fc23562432c003001a3cea42fc08f0a2201da42cc5b51a9121461c08d4887b321441ec8d2e8fbb0fe46ac43d9892a0bec37281010a26019c42c84710f82415c3ee87df0f961a2c3468d030d7615348af83d90ec1216637282fb020212542898067001e11dc3e090570fba1f7c3e587610d1a1aec2a683d987b217dc80c4851892a144c3d7905708ed213e1428d568933358c24c8d66908f355c3f6c17318ee16c624d8d62882b10540b88d4c882b074c0ea81db03b2352c6b28d5902e616d463b8d631aba126c20a90570e9e49f220ac5b5082a354c3d287af0b62354418b828505120e446a78d5507d608d4167839320dd16c62da84151aa635740b98c771ac6126c2d8809300d61fb46b4831b1fc21cbc66083f507ee102c1d58d550e220cc436f913c8fdb34a466e800921350c1e18385170b6a35946b1872503ce1aec68787d30fd9210e0b98d56907f011437086e31ac2355418687f89077106c290847884b708d4167825b20ca41ba41bc34b0df620b608782a090572e7c2e18b8c9047399c5d4481f97560f245b3481d87aa0f7c5944215842a4e2a40cc21507aa4d8c2e183df164d205e5ca8ba50b862eca105c0f70415204e2e18abb0b8604f44e348119726273c09e8ac289e705940c144f189e637fc2788d6089e713cc2768d5e856f0e5415b444f81f6439c22748059fd20122400c08706021a4428e880121a9140624085009007144c31584930a991fee3b8904f05650146028815c89f301640ae444f89da298a213c30500ed1086873854c88031af4a04437f843618ea168c12f034d0aae5a983c917290a9e0da8d3c854b4e940e6c6c30de90726998837c816b46bc231409d840e406a022c04505a24d1c02282d1016a191c3629259039a19e2022c0b5184602d416880450392006404e82a509d6332490c91b708660a9c6a284270b8a171c49742a5808a322c05a82d10392006463c91b708660a94408883b10fe20344408fc1095242d2152c01b005a46dc2328647005200ac1b292568393027416880b5191617340e4818b054a427406f85cd01b618849fe42a7a52a46044a242a59916021404e85cd05a202d40e48c23063a0cfc06d80df03164f7415287630c423f7c334824d051e06140c181fd026a0dc44bd42a5813a173405a864d05a232c4153818b0052006c0ae92c102fd072606e80db07e6021406f80d10052006c04a809307660edc1d7870f0e1a199c334845502ba072414792ed0ac608c40c341c9a13a1bec3109448816b0b44022801b00560dfc34380b505560724421884707220d2404282a1054a09da0e4c1c9254e0dfa0e4c2ab008a0dfc34381c911a20ee443f41c9855602d4168801b005602140e4827710f20e441a482a083930aac16883b3077233ac45480dd01b60fac1ac90270392481a155c04505a20dfc05a809d0556113c21084f9109e20ec200932b100a21643b1c223233d13e62278421010a0aac04e82d106fe13e4672889511064a94440855b25d913e612b836b0e0a4d24331444f816a0aac022837f0d0e211c953887e8843006c01580b50556)))) (q (q (ReplayFast.packedGroup 6 0x3564066811907260eb46a58ce30efe415c4698470818f0c146b485311abe14d46ae841f0a6e3594011872f1ac20bf46a982f71aaa0c0c6ac80cd0192031c06182f3023200bc39186d5058a0b2c16f8393075a353c6a582330ba2338c3bf87850e821f8401e85fd18ee18a4432472f860a35a403b852b122d1a76298869d23f9105606484148cd7076c3a145f7860a09f43cf87cf0f6e17da28ec5170a4214746b08d5d1abe025c3fc46338cee1fd46ae454d8506353a278c4890c56359c46b85171ad207f429c806f063a359c022854d10da13c22a6cd67008a01bc2a68d5901063f822a6c6e70c5603ec1fc8cc50f621e3464e885889e307f429c831d18ee045c7f087dd00f512ce6a882331aba49cc3cf87c30a42126423b4329861e418a0f5c1731a9104366b3810d0856108c6ad81eb0a0e13c46b0849f120235346b1862b0c822ee20f5c1eb04b7210c6a441eb821a108c6ad80771ac6128c0348533005a043c07682f3085a24046a6815f03020a4c14a8391193619ac6aa8b7907f235644548d69120235340eb828d052635446a7825b24e9043629989011a9a01a403b85b51ac635240f58d510cee35a46b38045021a0ca46b0810f1fa10ca628b8328821b01dc17982fb02190ca60eb806301f618ac37084a90f9215320f5cd67065207ac6b085331202353403b804509660bcc17b810d821a3552259c5b51a92075c1c08d5901f6233494b8d530966352a194c1eb1ac216d46a485af00d201dc28b85111ad2357c8988097070235647f0872f06360fd403e92ae83d716d46a481eb1ad222a418041eb920235346a481d7065101de3d68d51127607ac6b0807718ee24046a686290a2a03ec3d68d5100ca074c3198d4903ee07c46ac8d4b0606022c067878d128918ce31981f3121e3562319c07718ee1eb46a8863305ee2392319cd4b03d6358428a80fb252d01de03b81eb1ac2172e2568d6680ef1eb46a881eb1ac201dc28a893a80ef07ac6b080fb0f5a35440e987b51a9a18cc03b8d5903ee07cc0fd8d4923a235943148d63207a058418287790faa1f842e5902d1a1d01de0f58d6101f601dc63b86330f6a35343d68d5100ca074c18180cf0f1a243c6a481f91aca18a44a2c21107f22392487c7ad11b70e046a846338f5a18cc6a840778f5a354403b86338116352c0f881f30c6501de3da8d4d03d6358407d87ad1aa2074c48780771aca0c0c17b862921021d443c683fb04211ed60f58d6101f61eb46a881d3120207a40f68c771a963564045830300ed03ee07d80ff0f6921964808d4c83d721946aa81eb11b631da432c7ad1aa207ac63b88831a9e08cc18e829905ee074c07480d502e6352412d827c856f3fa43fb41eb9ace1eb46a882b701ee35340f581ed0c650ade15b87ad1aa2074c4328d5d093a40741818d59128a40ec840486590ca357c04782b71ac61eb46a8890f1aca12bc840874b0e9e1dbc69689451ab12196241842b0f5a354448780e901ce21946ad803f094e01d43a590470f7a354c4a38fef23fa16240d192050595251e327869f0cf5219627e90cd232a193c05a42b781d203544a38d69121e359428f851b1aba357c21582b70912129c6ad84fd26024f642b742b7928e35a405f890f1aca147c6ae82b710c9243e3d6890f1aa1251e3d68d510a4624ee6b2890f83f207ec319c8511ab10ade3b787a10f5a35443198d59056e35940fc88508c6707b40fb81f31a9a35248e887f6856f03343d68d5101d217b428d8d5f085621440f88d4b23fa18cc3478d53046e0ada3d6c8030f5a22be07e80f90f6b35344808c768f5b22bc0e980e71aae0a341428c771ace353c030893b121e1d4c6b287b3128e356417c91fb1abe1ed46a481eb1a9a0fe446c87ad0e8a354c1668d69048241723dacd57051a251c6b3890f1aca22bc3b787b51a9a07a48e880a8928f22bc3b7894583a607dc0f98d4923a20582457c74b127622ba3a2c2fb0e8924ee6b3880301f224de840892f895e358a487c1fb03de1ed46a648af856a31da401c74d1aa91ed63a687b51ad2039c6aa8c771ab20fe417c80f7109e353c01e8791059a0b3c6a982410cee0b146ae869f1be6357a3dacc7701ee35643a68d550dc633143d7884f0e9e41fc6a7474d8512355a3a2c6e30661001e037804501da475c1798317061a354c6a88d55011a08dc13e80f924f21e7c00387b7095a44146b08691115e357a2fbc3050a1e14cc293852d0d7635946b08d5f095a03ec42f85f70a990c4605e8df3007a1a82183c54104220f441fd42b5851a355a0cacd690dca145c08082f3060e352403181e30702354418886751aa6480c3ef86b90d761a443928d5f1aca06548ea4197811a08dc93c4195854609742da8d490bc2352c35a8d5503ba47442e6808d05e60ad46b0802502c235343b8877d032e06541ca81b11ab2102465e46b586160c346a883018702356215ac101252d09766b485210a4614746ae8d651abe358ca1484831fde4654301861525a61ad44878bf318be170461a410b8cee35746b380ef01b2035406b80d104ba31dc087810b021a35846a68d550dce0bd4167832f0f6a1f3c4018d6284bb08d412686771aba359c07780d9007a127403a8df30e961d343a98d5f0f420c043a287b31aaa0bd416782b504ba0cbc3478c9b0dce10946b084fd09c50c0608a8d610602) (ReplayFast.packedGroup 6 0x21446ac80091aba01bc34640e3821a354406588511ab200246ae806f00ee1454291851b1ac235a46af831b20a1032e06580091aba019463b8013115e16d46b18d650a2a148c6b08d691ace04a42579075017e35643c582c71aad002607180cb0011038e0328c77002622bc0868d5105ee038c6b34009846e01ac09685190012357a096c013021a354417b88af025900260f58d6100ca31dc03b90510b62004c0868d5105ee019463b88af1f9235a418a8d530f7a1e7c82387c30e9611d400493ec846f11bc009810d1aa20bdc0328c77115e352411b8d691ace0114071851f1aca0e046ac8d3b1fc108de009810d1aa20bdc4578521025907ae009810d1aa20bdc0328c77115e125c289873c821b0a040368077021a35848288d5f046e07ac6ae4237821a358403680770a4e08da0f5c10d1ac201b403b81eb1aca14a411bc12901d907ae0868d6100da359c28c8013115e019463b8077008a03b42958d6905f60e0c07dc0fb1aad043603680771ace01140768d67021a121c6ae410d80ca31dc2568013115e0f646b485311abe11cc3e18755210103ee20a81e51a91004e6aa80131acd02a625586250841020e3c987528027019463b808300d601b403780131aa2357424e8d57051e353c119803d00ea1d2c3dc904704fa033423b4083810635a4022806518ee01dc07d8d5101521d740768d53089e1ef4823874b126d03ee0418d69008a019463b80772126121c6ae849d01f635842928d5f083e0ca43e187550506353c01e807881f703ec2a6806518ee127401e850f071902a6182804500ca31dc03b80eb0a1e02a40718d5d0ff214cc2968d611aca357c37084ad10be17dc0f081e7046e352c6ac8d53075a47ac1198d4e81c7127439e40a980ca31dc0548012810701140328c7700ee04c41878d6101da03ec28785350a6214dc6ae8d5f1aca11cc04787c120ae40e46f9803d1a9e0a0c6a88d2d0f7a038c6ac406591ca220c6b3810d1ad2011403480651ac2043c03b80830a4e03b46a786731ace1b8c17988af12023534119827d1fda1e6416787af1aa633141898d58821b359c022806900ca358408780770106149c076831d06320c6c6a88d5911060a641c081ea810701946b0810f1ace01144808d4d00d201dc0418d690a5603b418c8315063635446a98d590f7a1e643d788d90831020e4418d4f056a12ca032c67304b60bdc4578d67120235340eb80651aba144c24a901c80cb0bf46b18471120235340eb82f700ca359c37388af008a01a425487431aca0434041827b0a2e35a47f084f11ab21e3c3e6427b85ee019413d4471920235340eb82f700ca22bc6b380c51ac612a43e488d685fb24046a6862b1ac502fe45790ce817b235c6b340bb8c9219b2054c0f705f9004e6a48045115e355407d8d6100ee01c422787f91aba127405f80bb017a02a46b290a700da3544009892708e102a66a48045115e355407d8d6100ee01c422787f91aba127405f8477093a1efc3e18fe90eaa02a40028078889f31dc07b8d4d123e352445786b51aa90ca624e91c6861b076c8fd42c782e2353431383f9042104c608a8328825b45545368478818f058ca0181631a92018c063844f058e354433b8d691ace04b46a5808b03ba0c343b287b30fbe04c46ac874d1aaa1b8c3a2834187aa1aea098c1631a92018c22782c71aa204b46a581dd018e022c6b386771ad20a0433a8031003a008c014802f00ee20fc74d8130861b0b1c6a88281004600a403b80ef01f603b42938d6082630fd439187310d7614cc3db80ed01de1d9a096c12f026204b2163c2c718ee058c6a48381061a35646ab80bb03ae07746a68d4b081a470c6a987bd208e1d2c2a5430d806200a4011801d02c635241c08d59018e113c18680771aae0d046aa840b07d64abc3fc8d6101f623346a991c327050d060b18d49058e31dc0638119115e43649ed430d861a0c4c6aa8d53115e2332163c1631a921d043398077089e058c6a489011a9a075c2fe83411ac203ec6ab8295052635546a78d6725360b1c0458d691a9619c47ff45fd861a0a041898d551aa2354c0cbc8af032d113e2278c7702c635242fe87419ab20e04339c2b51aa117f62278c770a1e008c01480770bfa03b48eb831b04b917f6041810f021a358428a8d64889f113c05f854ba10224bc6b3444f8196058c6a48119210d0e8601f80fb089e152c6af84eb20f10bf648f8d4c85971794274412d8cea1c42063c0c705fa35a41658d49025604b416f42cb819204640b0802905e6008c03b82cb05fa35a436880ed1ace0e846ae80cd017a1de47f487c30ea217f424a84768bfb35840878c77093a42021d0c0c70cee35a417ec2fd018d0d060118029021e42a2165c0c7059635a417ec2fb10050b2e17e85351aba14c46af841f0a6e35942958d61018e033408c8031003a008c0148d67092a11c43dd877d05960e4c9578ce305be04c46a542cb85fa1b64179802f00ee0b2c6a982ff07ea356217ec0c705e6008c014802f00ee03b417e82cb1aa6042c35042fd8052008c0638031003a4abc2c682df8ce61c42063cd5106060bf46ac8d530742354417b8d5500ee00a417980c70606356401180ed05fa354c0178ff906820faa063cd51060635641798077018e0fd41828d690a62357c29a8d5d083e14dc6b280230e5e358417e8d530606)) (q (ReplayFast.packedGroup 6 0x17143904077952e2a242a08a6a80cb025c036831924c900fe1aa825711f20ab464881b706dd004e1a9913322c9004626d86a8801f02c406b81090aea0b12004c5050a16001e08480b0800b0c6c8f74003801e35443a6800f1aa2019463b80090006033400380ef1aaa045c17a80051aa635746b383111abe452c93d88be801f355c00183031ab20c146b4800701a61cbc6b082f71aaa019463b80091a9a033406480ef001e353c01e907f0ea21d543c687cf1ace12b44958d650c52332c1838548801f000c17b828f1aa9002600180070222355417d8d6905ee3544066806518ee00243cd874a8013004c003400580060bec6b482f70cee3542001c009000e000c00291e10a2a145c43f8d651ad235444288d5728a23562002c0651a9a00246a48c77001e3544002874b0ede411c00887f6800b35340078d51001235240328c77000e03bc85f8005056e4f6a007c6a100ca31dc01f8d55000e03bc06b807720fe1d2c3a987a10f66003c6a988d9017a3562007c7530f661d2c3f3803f1aaa000c0078d5d000e03bc33b8d691ace1b8c3a2832f198a0fdc1668d59269e133c391868f0d6d00fe00180091a92001c06b8077022a14746b08d690a2a21fc6b28d511aae24ac180400f8012352400380650a26478480540038012352401f81e7000e00fc071874b0f4200246a481dd1a96003c0018d51015201ec6aa80ef01ae019463b80c700ee02fc6a980bd0d4102fe8f88225238502f611a883a807f003c0018d51015201ec6aa800701de019463b8061209600dc01f803d017a356a054c0c7011a022c6a98d4b048247c41e191c0800702a46a78233224e000a054c00f0012352400380ef00ca31dc03080a907ee000c3a58751017e1e346a681d704161fa404581be8007001c077806518ee42fc0718003019502fe2068d56815302fc6aa800f00123524003806518ee02a406581e503ae35946a691e101c61d543e780fb1aba23046608d6881f7001c0048d4903ae35348f081e51aca07746a580d301a2019463b80c70b5e03ec0858d5b07421b9c6b3410b80b6108c80a40fb800e00246a481d71a9a478403285cb18ed038e00380091a92075c6a6801380264782065c0bf1aaa00246a48065094a31da05fc00f1aae102c03d80a9811a022c462407b8012352400381111a9a075c077806518ee0184246400f801235246ac88db100600246a48d5911b600246a48d5903c6019463b8061000e03bc00787e90e9601ec6ad80a9006e00f405ecd4f0472001c06980d100ca31dc0638035272e108c6af8d5d0706359a054c0091a9235640f1806518ee018400380ef001e412a03dc06518ee00fc03d400f9ab200246a4800f1a9e0e044278d5080f7001c0778065217e31da007c0091a92356446d80071ab201ec6a691e100ca31dc007800701de41fc3a587530f721f9c3d986331ad2359c37183411a5d01ee0328c77001600246a4800701de324a00ac6290bfd002603b80150fae001c00481111a9a04546b080d700ca31dc0548d5d0b6a358c0c38d6503b6343c391839107e601ec1ea8d58815300543dc8007001204546b0806518ee125c2898476802b1d2c0038009022a3584009c0ef00ca31dc6b184ab210100260328c771aaa358c00487971acd00266b1806518ee00242578d668013004c6ae85b51aca358c0328c771aaa02fc3c587cb0012358428a8625017900263eb80131aba16d46b28d631aaa00246a882f700ca31dc00380ef00c2044c6a681db0c4e0c341088d5f07ee0fe46ac934f0e4617fc2fd85230b9a35a43678fee802735540048d5105ee004c3a587b9208e126413e801508e9004e0328c77000e03bc42390808013355400380ef01ae034c068806518ee031c03b80091aba16cc2da8d630486359433b84851ad200d46b3852305f600dc3cb86e30fce1aec05487230e4a47846ac90f3030d002600380ef00ca31dc004874b0b624202004c00700ca1ee46ab81710fda0a1408b93f51a9e357c23b892d0a42356c6b488b702161a7c6a94007802622bc0048d5d01960434003853301f63592003c1291ab2043406580091aba01bc0328c7700ee038c6a481dd03ca352c6b280931fc2001c6b440e381c6358406580091aba004c0328c770b6a358c6b284ab0c4a02fc3e580bc8253043400481291ab904360968d53012a038c6b080091aba01bc0098077021a475c0768d59062a0652086c06518ee018400988af021a354417b80091aba14b46af85331aca47ec3d580e31ac214d46b486e506620fdc075807703d635640cb872307e5065e009810d1aa20bdc457806518ee018406580091aba14b46af808f0ece1f840718d610a66065c6b241eb802604346a882f7115e019463b8061019600246ae852d1abe023c3b387e10a6635940718d610a6a35a439281979a1e358a096c0cb002604340cb8d5081c7032c0048d5d00de004c0868d5105ee22bc03b852701c6359c02280ed062a354c46680e300123574037852700ee359c02280ed063604b20f3c1d71a9904b66ac812983c6079c44040e3821a00246ae80131ad2038c6ac80cb1aa20bdc0328c77115e0e046a485b51ac635940f38d67095e109a071c0091aba149c065806518ee01dc003c0071acd032e03b80091aba01bc071850f021a354406588511ab2475c12e40e381c635940868d510196) (q (ReplayFast.packedGroup 6 0x1cd438881f305a118ce9db86030f8e18f2315d2130c4b30c49458a148c33207440f460fa76e180c0e145ff8d7e515a2fec3cf20c917ee8298a108bef0d4409a815706da3e2c83494548b9743d41cc90df0eea1ef22d9c3df202116c60a48155006905060ea8140800b044c002443188621a722a6c4d728b5152e04693108a3b147481345498aca498a29ac64f26350af632982bc8a6700e473f406d80da4fda296c0890ef507c62c0925e835f07c40d7452182123a1228fc5892781147694193228a2f335c0a1451580ae40520a0c0f30281144e10c84168a1f05640a5875a89e31564276c4510a0911e621190488473496411c902688e71c7437e87010cbe39041b6412d8b8604b220ac15723290bde38d86fd249d079e2e38ffa825b15e494a81e70ba903ee17b8b15082a2c5c58c87130e3e04b45828b1901f617c457d8589162e11cc2e3850e81f72c6407d9289157d11c6316902b0ba90cee09a91a085ef04b45828b1705ee483457742f78dbe2c5c2388b1705ee11cc0968b050676171c2468ad086770cec17bc6df162e0bdc238d2b90d064f7458642f78dbe2c5c0968b0501f62afc80789a9040e11e457085410dde1ba417b83c708e112e630a88b9219a45da23ccb17025a2c148868ad1089f171c6db40fb9126225407d84ed15a2113c57785810966120c8568163216e0ec41b28243127d113e07d812d160a170c58b433b889e2c5a07dc0fb077a26a207dc12d160a0cec58a84b9163211e457085410c5a17b439884f1162e1ab457d80fb1cda4ae223cc33b08f22c52278d26b0e6a2aac1e3921e88f32c5c38a847889731c8c0968b0506762c5458b847309e22b8425c85f115f616248a2850fa56e2b42278c71308f22c5220ac89511264f4a19dc3bb067613b45688b17025a2c142e18aef221a2b8420a8a2e867704b45828893112a13c4894850f0bda187c19d862d0a721b1437b450fa4b213c658b8b190e260d241c884f103fa105c1e3928089e30d240968915160913b60968b050b8e2c5a239c5ed16321c4c23944cf831217a223cd0230e3611e456844b9962a04b44b28b0488e711cc58b91c5025a2c142e38ad10b862bbc2c084b3163212e42c08893112a4a2455f808506925174150823f006a11ec222932889732c649448391157d12ce0aa84ab88ae16a2239c473161a2c5c24e8b15025a2c142418ef4893b191c93f867906321272239cb1508e61a0c58b4473962a04b4582847315a2409458b4473890611cc321865f094b10cc9944473a8724b12096c12d162d11be22285a4881b06342eb412d88e610340968b150e460fbc2378a2f094a2afc86891e4894b11cc2f6921b07622aaa24ec5370db911be58a868308dd12662418f96891b120c84544798d063be45864477a37622dc8bb4473a5522afc239863b03fa43441fe44758a7218f2239c893112a11cc1f28abe88e711cc39a40058a560012239c4b90c7511c658a87150e3a47943418a2f08df4f545864427a24a0014846412d825a109c44988951c0e18ec89281ed2885109e58b842715a204b48e285c515de11668ca8581062d113e9118b18884f158c0968638883314ac33c44158b862bbc8959195201e10cc09a89a9013e42d431581c0825b04b43018afa825b10542ae8ae10ac62b440968aef0872106494a4421886642d2096c419082a158c568855d162e180c305860d232a160458c85a50e2610cc09693c512622c32096cb17082a15745708afb083218dc2ab85390bda224c44a89a9025a42d451783b5066a2aac0c68e751cae40641dd83f9157d106620a856315a215745708539162e17b42e28aef0c1616048078b190b4a26a421990b5145e0ed4555901907760f3c55f44158de61ab458b85ed0c164a7c58c440d8c162c62205ce070ade18e21f9c13d03750f66629818d143d0eb65ca813d13a10e861d080ed0c3638821d0c61922450e3604f82dc87071b3c8a6437982560d921a0c2f1076a38aa198c649237a0062194d1ed0df50c862c191950c0644d445b85b902d218fa18bd2cf0c750c461aa836e860f16048ca85a500b2119c211816d0b75053e0a791a0860b0f1c87a4303878e1ce2180c3df14790bde35686e505ed0bf630a858923190bde783873885cb40648c082df8c4e0ff2165d1970cc10b1e32186fd248a1a92162c0110e16297a15bc43d0b410ad616f824306c909ee342868317f5099e98b8bcd08762ffa007c649002202ec905823b00a60b94007425d9e524e6c365425b8c1e1b64398425988a219ba0d3c1a7035a07d42f14239862e445a11bc059220d08c69b5871e844b438439a420b87920f7c5c0420981fa0fe41ca83208403022c11a92dd222907ae29284e083cf13b431641e58a5a16cc2da87110c9e0b2a0f1d09b27e9075e7a385b51e9907260f6823101ae0faa0e3c0d101b608c2093c1271f3906a61c781570b4e1c3c2c285870391065e2e08547087a1a146e986650b3618d437781c704a609642bd857d041208041919042832b10ec27d412d824606a2094c6870e41045e2c8858f04cd04369ba8710821700cc16182c9062a0de207dc5410dd103be35f873281c743fc8a98fd324f5034e9e887c522f23d5c96b40cd8d7a459a065c6c32215032622e85aa818f191c22c40bf8ca24cda05ec2f1076a3d9428440a98a1a142421284e880f7) (ReplayFast.packedGroup 6 0x1840458e331efa3c8c7718f7321be107411a803d21f901be0458f0d1dba3d2c7a28e27046a201486f406b81ee07541fc82110f221e2c70a877321bd01261da83bb02da0fb40018df705ce0bbc1768208807701c430983c3076a0eec09a811d007605fc03585b503160fb403781b301ee01243c587890e9e1df403a90c3023e36ec7bc852109223dca08fc3c907be2742037c08b1d8a3af40ef8d8b00c20f0c05982e705de0bb4290810901da0bcc7658ea91d3a3ab4760841d0a3208d407c9042809307540d98d22807300dc31b862300de047c0248fe921be00e208fc6230c6e00dc037811d0c16022c30983b507761e2c3c487870ee61df486f811f036605040b983ed19123484173911519e505061e18ca51ade02cc17785211c86385471c841d008e1cec1468e188093188c31b803700de012401cc11f03aa06cc10680fd007205cc6b782ed1c4d047e66181731c2101263d3811d026a00dc31b860b0c1a022c311861307860ed41dd806302be07740bf811f028202cc17782ed0a420a341f6879b19b6078c7658e9d00923b020f1c20d041e03f41e48f40828306241da83bb059a362c02f820d01fa36ac1708da5056641c46dd411f83ba04d40c48623023e362c02f820d01fa36ac17082e91b4a08d46ca411f826a057c0bf81dd0c460ed41dd82e705de0bb414683ed0f36047c74e82951db9047e11a82331ddd01be30981e321be1dcc7f4878b00de047c0bc8c8905ce0bbc679823519a5047e00182e705de37bc11a8dec80df01bc0f181dd023e018c045829302f237a40a0829581fa0832149c3c3191202cc17785211a72334c0248d268283022c0c483c300be02cc17785211c0237b40248df880df00e40bc800305da37c201ccc8905da33fa01bc6370056188c166803700de06d40ea81411a7a1e2c02080390ee6437c0f1c1e302da05e465241e39ba205cc64a406f8c6e188c04c818900de437c708817302da330c02f843480df02640c4877100de1d640bc82950526017c756879d1d3900de0f183bf07860b340b18eb5036a075469e8037008205746fa402b8c260f0c1df83b507760b348ca845922561db431b852100564b940b58e7d1d6a36c40da92cc805744ac13a84590c6e46543b6891903e2188c01581791cfa44ac31181f1232a116448c863704ea00ac0bc85211b6246540bc84590c6e188c0f1ce2d21be1dcc3c581411d6900ae290858103c600ac2dd406f8ee63fa43c587510282446c661402b82921604037842300561c4489890b70c9e02540228ecf1e663ea46e68fb1036a07540798800805705241f6802b0b62090c1538d6f1b760e046cd42a78f3e164c6528e1100720a9a2c9d0df0ee61e2c0a0879683c714843b681490b02395c74a8d7f197203cc01c81e3084601bc2c983ed0b9200ae01583648b9317242d845938b023a6402290b683c732e4748859303c51e7e0ef81dd1c651e6e0d98e110f2f3af41c08ea0841337b46f782091be11e3e7cf8640800b1cd489780051d5d1d960fe93c68dcb1a2439046738af2394a309c3b50c260f0c33a460f8c1e4652315c3c91561184e1dd83b507861a842c483bf0ce617942f686130f1e1d94350862b161626bc5628af5040e4bda315c62b141a2d847b58c288c5718ac8a38b9516a61b943a1462b937e27444fc85c3247e418439086ff049a166c951862a8f1f0eec1da83bf0786184c3509195026a1e3c562906b165d1e3e1df83c3076a1e3c4d7906b137d1e3e1df83b5246a2c2c5588767840e483a309c5890ce617941dd83bf059a184c3b387751fb62b0c3bdcfa323651d9e2c485e507760f0c1df82cd0eea1d9c7ed47758bda4a22309c5890ce6179430b86130bda0eec1e18dfb077e1c4c3ba877b0f1e4a7c356879b244618b43cb93f90a721bcc5c88ac1139a04f42d083110866093432e866f174d1e6e2c486730bca17b41dd83b50f1e206480c478f8eea16241dd83b5077e1e3c53a8a9c8f2f0ed41dd929f0d5a229c389922327f21d04595479382661d6a3c7c6730b1248742f247859f4646523bdc3bb077e1dd455d83b5164e0d541e189c70ef638dc5c5477b964e46cc09a906b15751dd62c486730bca1aee2f690b28ce70ed41e18589031244fc33985ed0eda1dec35d87850eea46042dd91b309064df23c2c3bb076a0f0c89f86730eda1dec35d87130b1216ec8d9871f09062dda35dc3c3076a19cc3b686a1077e1e145588b6123661aea3c2c77b076a0f0c339876d07761a843c291b3102e3f023c2c77b076a0f0c35086730eda17b41df8785161626bc74685c323662bd2315c65d0c551e160c493ea8eff026418e82f08ef70f0c1da86730eda06241dd86a1077e1dec50f8c65163e2ecc10391b307e630f23bdc3b5078619cc3b685ed03120eec1df82cd23661dec5af8fdb137a2abc8b48b508ef71d9c3bac3cf275a4ea23b3c81120d62b0a3b2ca1f163e2dbc7b58c3c8ebb16242dc46738b120f0c1da86728ea7418459f474d879243d23a2d06926991d0e9c482ab07f91d0619a86f48e7b081c9c4472f9606269c1038abc8e4b460458946e59852081c4fc46bb937e2d4c8a38b6e8d6f2d3c4dd813d155919d630186748d6b180c7cc46a18b12185433988548d3b4654346d28d0b6119d62c483450ce744fc2dc46619c1e317a31fc1b3271118d62c4861510aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4741f78143a46a2ac208ec6ad076a01143a0811d02831b8c1fd411da5122db2078c0f1009103e61df83c3076a01241dd80b3023203e42f680f082330f5431582ab1ca226fa07cc3bf07860ed41dd80b30e5a2ac44df8e5116a503d61da8049077602cc1e183bf026a465401c83d50eea03c201bcaaf006e26f2078cf9f0c7502ce30587351d5e07b41124075831a307409e8afe80d701ac31d4071983e04f4580406f93f217144f0406d9b0620d2035c1fd27110196151942880c700c4010815c80930194024806306a2495a031c049232a04d41b6806280cb0124895864300c60eec1da8433232a0b34327864700d6019402288df24a62382032d28d232a07c42c0806480d704d4035906b165501ae09a806b20d62ca2035c1350cbe1a0c6c34067866a1bea031c3bf07760ed40248ac300c62a72032c75b024216e4950860d0c1219c43a0406392322b1402fd21d08b101261da83bb00c62c8c3098b890786270c0c683bf156e017c31d8e070c72511c0d580650b7a05a40b880491cee375c8929363075901961dd806300be478c31d88d50c72149ca238065172250c43a040658776018c1da805f0c72381c31d91e30c262e241df8ab70786270c0328b7317261a2446a8527084e0fbc5ca40659646063446a8553084e2e549b1906480c70eec1da83bf0786184c011805f00ce18ec0fe82cd00ca018c0358fdb1022406a035c5c5164201845594065876a017c31d91e31c0e18e42a993fd02e2058c0c590b1256e162c03240698da64532032c33300ca367a033c9c5164a3dac55c4063939e17144e0405f8c260ed430585ed07860eec03185b307860efc1da83bb00bd018e4e88b2f173a40bc5ca4061831a0fca02fc9b1153a39445914037827a2d42011c023076a184c1e183bf07760b3401b4051a51200e655889bf027a2d4a01bd4472156190431c85ed225e06ac01b80391fb646045974039a5123f045b74037806e0f247e08e8325120f6201bc03702ee465401c83df1f8220446fb4039973a2b145ca83ad1d6500de73e8f55023e0f7c0c68b9c8057047c8514023876a184c1e194470356008c73e83b50c260f0ca2381ab004600ac1768d7f05d2398c021862307760b348558e83006e395c0ec8d3d00be05b414484d2806f008c1da86130786511c0d5802b05c239bc74182ff05da14b46bf8115077632f40bb817102f6478c74b8ddd1c1616f47ef8e0d1972512c031806701e21dcc01b8e9480570ed430983c3288e06ac0118e750c460eec8558e8305f239f4015938d045632f40bb817102f6478c74b85bd1fbe38346ee8e0b1972019c0a1806301f23a543b9808f006f146c3b0402b859a0be40158e5702ee05c40bd8ddd1c1632e4171903b289500ae0ec803a8047008c31d8037005605c479b80230c7600ac0b8816f02d2062417682cd24124b32015c051006e008c1bf91e31c0e062401586230c260f0c1df85bd1fbe38340338039066616f429391e30c4603b400d8029008a05747d78e031c963ea42e8851b0a2d0146011837f076a0eec87140399e9a3d2c01c8e26806f008c1bf83b50776438c01b4049831641d484683ec807307840344037804618ec311861307860b3401b80b305ce0bbc01c81df0092014403580611e6201a470f406b9dd23854034c5d10a36335c86f4061846a0acc3d2874f0ee64f0c86f8ca502f638b2028cf2d1dca390c11a87fb21bd01260b8816f1ebe0be40ef8d1100c203e47b4808b0ba2146c65440399f063df479181e10ba2146c2fc87db0fa61dcc2a590df1a4205bc719403780460dfc8f1863b1c0e188c30980371f06078401c8e330b7a3f7c86f80670ef23df43f085d10a3617e201cc1711ea900de892802306fe18ec70381890c260f0c1da83bb006e03d401c804900a238b40b48f692412174408f89b680a30be494b851b1ed1012601c80230c76062430982cd00a205a40b78f5f04ea01246888f5924123fac7ad406584be09ac01a40498046478c0c4861300921c3421681e480930dfc703804880a3008c1bf91e31c0e184c2de8fdf0093019c7af403981ea0be40ef802306fe478c31d8e070c46184c0b8817b0b7a3f7c293804900a200e40328067a0a23fbc15c86d30d49019672183811df9014672483811e05012618e806d0f0100e604585d10a3632a494b8061194900de17c8dcb1b6205dc0b8817b000635bc64490df01f23fa494b87510a36148c82d8dc71b9e01946cd4023806e008c6d8802b0c6e008c75a81d50c12182c30685ed0c46184c1e183bf076a0eec166809101660b9c17782ed0a42042401c806901da0bcc024805103020fb49b2803b1be2075c7a08f0d1dba3d1408e80470366019c20d820080930bcc0ea811902c60fb49b2803b1c4e018c037403b81fa0cb41098210807306140c3816300a1008e01b86370c12182c306808b0056188c30983c3077e00e4030803b0046362c6f480b305ce0bbc17680510a423b2c7548e9d1d5a04647608235007a473c9e140238c46183430586090c6e00dc01c803b03aa03dc02480231ade437c3b98fe90f161d44108806b1b560ba483f8d9480d70ed41dd83f907da36ea011c637007201c430580370c461834304803b009205fc030802b0c260f0c1df83b507760b3404880b305ce0bbc17680510a420424011811901da0bcc037806b07da) (ReplayFast.packedGroup 6 0x448228dc4db0c921aa41d38a5e8a2f02e4349805301751446362945689a72f3c9a08bec886b4f9c1129401006910b64ce825713b5109e8028a52883b1c449f390c088374f9c3028de1000a0eb2202d445179d0f663679166875b181439843ab8caa4e621d1c6bf234d0dfe367873086830e4420b43358d9e515a199c6150b710cb639a8731078e1ab41cc87050d2d0c8e22485a4862f0454849430d83121d3217fc5cd09c10bde138916485e70f249d98fb685df32fc0e842ed88aa4482174cbe50d0a3182173c6a30d520c5469842e3a3ee3a6a170c1250b461452168c6cd0e661bcc37a873107d2429a12ec25d1e521cca15cca2b0b86289a159c18d22c10a9e5b58685167d0a566338c691faa31c2149c0931c790a360e59372851331847828c2484d74a8c234425f8bba14bc21741df8c52077a121cfbf0b5508d638882258b220892119d0ad0b163caa112c58f006908465d783c916d5083e3858792841305e47b341ef8c8207bc31c4205904213e4336420198c631d40f2cb1d228e30ea0f1cb7d13ba081c5f141e19fbe19ea0efc51101fe0c3486d41dd83e60eac168411f81aa03a42b9402b8056047c4df41d78caa195c2d841cb8b8a170c52941a18342185c1a241c9828a07420d9c1150ae506b637d8509020e050a0cbc2bb27e5050e28481cb0a0903d62b1919f065218e2056c53124d902962f68fcc80cf4ebc3859190808340ac3744037867e09b48b286f5078609b471286fb074603d2011c0390046184c1df83bb028600dc5848ac315fe081c03385ed0bde17cc2f88b1f0e6a496439883c70d5a1b3c07d83ff077e2c6c1da8aaf031a0eec5618207113e2274166832b06464f543af8b110eb2406c81b84c922b601040524067877e00e41da8037155e050c3098aff031a0eec80f8aaf07922b0a01bc0230072184c0a183bb059a00dc7ed8b9b06aa06340338b9307360f1c80985ed26be1cd45d940758af20634809859d0c4e406a033c3bb00720b3401b8fdb0286184c5cd818d00462e8c0338bb307760b347ed916105461c9c8c286ad0d2250a45d64067877600e416680371fb6050c3098b9b031a0d540118ba311ce23a41cd83c7204e1cd439986db27362ebc2f6861d0d5a1b3c07685d9175a13042648b87221a02b42858b7f08b6151c5d486850dd100de91a802300720f0c3098143077e0ed409a813d032e046c01b807500cd065e8ca8c26828700e430983c314060f0c011803914160efc1e18039135a0eec1da83c30072273c4de883507924f545098143143614744858a1e82870f241aa882f10660db483083fb07fa04d4126831d03fa465499389f7032e277a041c451224100e60418039246904761ea8b40810700e40118613077e0ed41dd811d01062a9c54e886f154a21cc1038143154616048ca81490b4a3f042e38a9f088a16c420181c10a2a48143bf4181831a1d32041c11d0046184c1df808315ee06341dd874d157505c69f3875a8107047430983bf0776020c3b38ab8810704741df83bb0072406c103808302862ada041c3bb076a0efc01c811d0c260f0c80d820710f221d4102818d059a16048ca81490b4a06b40b883df158a028c2d88515048606042dd92e502d639f472e8e651966171c6708083080906062c083bb077e21e48ca88750b4a0f1c1da80a30b621ccc0a481550746060424186c50bed060643c88750ed505c690f811c8287170c759411d80460efc1e183bb076a266c4cc89a51f82171c2e1899d134246540a4912b0b0212cc404880d215a4ed40af83510e2a485a08cc4c1070503e634382f681e328342e189f880cf22248309161063a0934151908f05e101461e380ee8073008c1e183bf076a03c401c8fc10b8626e409e8aa680730ed41e180f1026a00e48ca89b480730eec1da83bf078603c407c8715026a008c309919511622d2c45a8b49040e3f049be871d00ce05946c681c9273601442f8803880cf03c41e183bf076a0eec03385ed0be2438c39a803880cf0eec1da83bf078603c407c8051044a187431883c3077e0ed429c80670d6e1b9c20140f9826a26c454e813d232a2c8a078c3bb077e0f0c011804901e2204c7e040f181e2012409a83bb0e2a465438e868327aa2e32078c0230c260eec1e18049026a0efc1da8fc1232a204c5c58b91171203c440b83bb11aa1472078d36300df17c480c404987920d6438a80f9070d008e30983c3077e0ed41dd82cd0046012407883c9028605c408e806e80e31dd431c406f816604d48ca817102320f24038806f13f2166409f90f524ee1e3c31185390ab227b41fe8d3d09f501c60598135232a046438a83c907da04f403894470e86063496883fb0e3a06ac0fe906104f20c7432087ff049a4d6c2908bd109463a0208cc3c9023105ee29884e082e304d48ca80b302e205cc61e813d143d05ce9c481fd0eea18ea0a1c0f106b20eec1da80b30c260f0c1df814306da05c658f8aff135a05be0c690668287012407883c90c260ed41dd80b307860efc8358119823204761fe8765242504661e489af243e2c02035d2130bda01aa07cc5cb071103d6290834081e30ed41dd80b300920efc07a80f901e2050c8ca85810d760c5a078c3bf07860ed402483bb016603d407c811901e103e691a8aae81e303e41df83b501ea01241dd80b327ce511c07885ed0c12)) (q (ReplayFast.packedGroup 6 0x41946a243038d5a0c0a133c4c1206d02f61f28267017a2f32133c3e50b9617645fb82671e0a08c22ecc015265a2f042698be50fde13048a045cb883600522e4d3e704b638821f2cbed17920b2c00a85c916f20f942f98fc087cb4f9c47e83e48b930c3442a45b5877e2952165c0150a220b2a21bc43f22f61d5a182c3bb146d0b2e59f80db83be3e2a020d3e727a6409c06d90c6802b4f9c00a804105960c1421b8b3311ea2f24527912904ba15841a686f90d5a1afc6508bca886f4f9c18282cb002a010421b85b50b920a3428391290bb2170c70b8bdb121a063412e8561069a1be435f85cb17e517669f385c922522f4c47d89d904ba06342b0834d0df21afc5f085cba1de0ee41aa8d448b934f9c90c83e48a0f4df459f4437886e3f045ed443780820b2c18284370b6a0ee42bc85c90a0e2624917899c8b931e5475945b5877a0b2a21bcb35077a26cc339842787722a7a182c3bb059701041658bc516662f240118a4f245e2b241e089d505e3063492c90270bda0f1c80f42cb80820c14165842705e210dc7458bda886f17645f289df00ea101421b8ad485e316d45ba8bd305e2275a2dac5790b9216d428389c08b6b172c5f289df00ea10142da8ad48b9715e42e592590bda3a3499585b5133917262e489da884f008c16583c1084e2f545ed8acb14a241dc5e94427802a01041e0830500460b2c2138d45051a48bc2f9ce1317bd109e21385dc88e316bc69844278782109c56a922f14b5109e2bc9295086611c4995842688e30f0456692df08e1177647e851c886f15e41e085d90d8a10da2ecc5790b86172e28389d88b6b0f042da89c10b93063496f90128b6b15e41e085b50a72141c4ec92df0c5916d6362884d204d16c60a180b100423f92296c64f1155141e96f840c860b00540208b39167e0c1459042cb802a0b2c0204305966a0b2c9be8b37060a4cac54f4305878226cc178c20725be18ba165c55d225d040612b82ca808301040808bcd17922f3c1dc8ac90d060eeca0e8a4e820301040808305167e2fb41dc82f10e890c160ef83050d060ee43a2844187764a9c52c430587722b3c1aa8e37077a276a0efcb390d062cf2080c0410202077c7c583b915aa0bc61dd8a5b04ae0ef4202831083bf2cfc38a93e7115a1d5c1f28b3682032fb45f5871503be1ab408040418082097e5e68bc9017b4cb45e74041802a097c02080bd17aa2f645ed8b7517ae1a0c1829253159610cc1df8a51064e0ab47dc82d922b214e404c84c10a0d02f6020825f05e202f414a855f009216c205ec01504be01041788f8b17ee2fcc908824d16fe02f492984410b6a2b54296859906d914b62bc852d0b3916d62bc84368b630d641e492070b47008c52d4305860a164e8bd871c860b3b442cc8eea85e32fb40248b788083097c00a8b39167a2cfc59d86831c0a10cc02086ad06090106020903684bf0bc412f8bd917b61b3c34187150eae168a2afcb7d0d062dfa2a5cb771dd514b621b8ad504ae10141e18a5a888315e41aa8ad5086f1cc41e085ed081a277a05ec6ad25f61ba43758a5b0a720c741e180bd13be02641df818d22d62b521ffcfb707570a8ca1343978baa17b439843058a963baa178cbd504bf0e0c26085790b2617520efc7570dd22f7c29c912e831f0c4c124825f0fa1005e88f83ab27dd005600a8017176a2edc2bc8bbb1662496481385ed078e10bc5de8645081a274c0c78701240e008c526418f8e120d541e08ac6825b0d6438a8708802f005400b8bd5178a2f6c2af934717a6170c1184017802e00540c781df025a0ac647a851c825b04b41cb890d0a3904b692c85ed17e604b49a38be0855f14e427a41df802e005492c90ff204e454c2f684c1078e0a8c2ea8707073106469f386bf0de64fc46c28731222603ba0c7c015179215e40c78be925be3f320c7c6bf11fa4fc437993e70e66444c39841018eae42345ef4017802a2ce459f8b35166610fc00b8b3b09924a542d89036802f2cd459986bf0a964a5200ac42f0b6a2edc5e08b31177e2ef45da8bbb002a2dc400b818d077a274a00bd0130bda0c1439a40158d06005400b81010d5a1a442968701073d040600b90130bda0054476868324220934478931f26121ba47768a4d05460abc0ef831d05e202641df81bd158e274c99585c91771005e00a84cb1c0a110421b868311de23b40c78191002e1ab48468ec32629005e34193090dd23bb415882af0202410a00ac5791c0a110421b868311de23b4391903722b2455c2ea86b10d660ac40c78191072a172c00b832b0fa61bbc00a83fe8b6b10bc2da8bc517962f2426490370d5a2f345e48bcf0d062f145e584c90e624234272856b178e15047d345d186060e6a2e5c18f0322410a2dac42f0b6a172c2e88bd917e22fdc1cbc645099215e421f859b24a63f148ac8719072d174621785b50b9610fc2e88bdb1c0a2f5a2e8c42f0b6a172c21f85d9052a13242e890368bb310fc929858f17e5174637084f48b972fa45ea85791f8a3f340c685ed13b60cb415683c314a917269f3873104b61cd4356831b22a2496a2dacb3b16722cf459f8683260916c6356854a8b4742345e945938bda0dfa2c7d2491e29152e846937c885f333c7e9838284bf10bc12f91228a5b1d5c8468bb88a43193c36786aa8a374f9c32484db0d520b0428d822508be) (q (ReplayFast.packedGroup 6 0x5407084cf08e627048c9863b0c72491c0b78b74899f2c84216c42d07f90e6e00a8b4113c22e041cd900717cd0e6e5c0839b13c110b60fe838883bf00540708fc1085a133c9be81df16ed140e4ab89d4899f005407081e3164211ce1fe81fd060910b67e082f1002a2d044f08b8125a60e6e3a68189031a4edc5ee434d8aba1902178c3bd05e10cd6356867a85e3403c00a80e105e20d3419a81df16ee3f020efd0110bda0d6438a81df27c50cd600a80e1066a0bc21c4d3130c750d3600a80e105e20cd42838fc0866b088c182d1930c750bc600a8b4100922e02158cbdb04f70f7c80885ed21ea06243bb420b855a4c2a06dc0150416036c0e1825d87be078a0e1c1c31f15082e5fd8bf7167e48ac151942b0d5a1abca148bf283c70d640f0c7170e5617b41c381df87121ca413c815f0d5a07820e1c01517de09ec5fc411d8da21b4c07640e181c2082c59040e18792047205ed2050591027635f80bd01dd005e189801680a31afc12e834d2001005602a83b1013a014402a8015077603840e18359031e4a9c5658583066a03ec32282ad0d360e7c26084ce83872cd461b8a9e831f288c61b8a50813b063c04e82f101c2070c02882b10859070e1dd8054831f014402a80e102a32a7c953830480a32ce402a801501c22b3c1dd8a55077a276c0288c3717a901461aa809d031a23e4028839a80ab01540c7809c80ab01540a881c301c202741da847303be078c9538a5288e70ed41db842d933a094e953898883bf078c56641c382a2015404e8bdf076e078c4ed4055813a01540c7c8d10a3901560c780e1002a027401180550386094c0ef906104ae078c52941df84a606c435081de838711040e1906104ae403c4c441c3a01e267202ac023031e038400a809d00aa070c216844103be418412b82f114a1110654f8ff7146d10b64ce8989136610b483043e588660712129cb3703c73c4c80341df85e22b2a028c05117d1063e2ee809c81c3105400a40bd831e005a04ec0e1013a0ee405e844115a502f600a809d077203840ef8ad507620eec59f80bd02360c420efd32d01c32fb404e8f8b01c20ec40ef40e181c22b3c3c2801481c30ee404ec3e508e6038456982b113ba2fdc5f58903120a027400a92a70e2a0d4c52c83d917e20db4a118135026e04ec48c91b52366078c1298bd907fa15fc1e8874714c9038623985bf0a0602741c980150bbe1a0c3a28909254e46d491a8a5b04a604d41ec91b3052a2f6c48c82e9040e401c20183d306561b9c3718631261217bc07045df9d3e3e2c56a45bf88e62b3c74f80148a070ac44ef85bf13b511ce1d9809d813a0f965bc801516fe157c20a8ab30b0211ca0c0c5810e810276158815107ca140c1588151002a16fc04e8b3d03021a845ec409d8b021a0c239871d0dfa197c21991a5237604d40ab8acd153e027456545bf9c3a3e2a281c2b11672276c3a68189031a21545ea4005800a1cc20e1c583236627fc30281c287cb2dfc5f289df200e2cfc1e48b7e85df035c7ec42cb8c3a03b2162c0a308cd0ac68078014817b02f456a426783ee16fa0a8c919002902f612b8a5a80ab4eec8068151044616b4320863b00aa140c2ef82ee802b00541d880bc84bb44a412e40bd84ce0ac405e428d820e02da133c2c5017a005413382cb0be635141f283b713be4b2c1da828c85c34f9c1704243a7ce090a149d3e7052508d69f38234844b4f9c11242d1a7ce0b42107d3e7041d00169f3800484674f9c11941d7a7ce075a171d3e705c514569f3851481eb4f9c07a450fa7ce143a1d0d3e707410ca69f3832886734f9c19c41a9a7ce06a208bd3e7022d049e9f381268e874f9c92d4741a7ce42da086d3e70219032e9f380ca84bb4f9c12e473ba7ce4142393d3e712251b369f393fa82634f9c09846cba7ce45e235dd3e71d351ade9f38e20866f4f9c19b46aba7ce501a339d3e7210519c69f394308cdb4f9c7944657a7ce48ea214d3e70851034e9f380d28cab4f9c7c4451fa7ce147a315d3e7272d18a69f393688c274f9c9ba454fa7ce153a2fcd3e7266117de9f392ae8bcf4f9c86545d9a7ce3d5a2e5d3e722e116d69f38fe08a974f9c7f140eda7ce03b2205d3e71f8500d69f38034880b4f9c7df43e58b8623ec28e42cb84ce00547e08ad5076e101491a425fa7ce097a162d3470179097e3059125211a0fa4365856924c502f605e825e84cf0ecc00a40bd817a0b141338b7d0a962dfa133c267017a00541658bf717ca277c1038769076a296a165c267017a005416589dd17c6451c1d98ad285974cb4162cb7917da099c4ed80bd17be451c567820717d61da42da40bda7ce182c84680bd11a2001205ed3e7017a005489283e907ce0f1c305908d058a24342a78f9f0c790b169f382c5265a241c00242c5a7ce23f40024267876e005205ed08d0c1644bc295840a802b005428882cb002a0f9405e85cb04ce18541dd82c484cf2fdc5bf841b0c2a099c5f242c594b6162417e85e317e61304156915884cf1cc439a86ad078e099c56a83bf14b645cc10383c113bd099e87c90650546062416285e704ce2fca2e8c18910a9172e00a86150596172c00a80bd07ca1764380858905fa21542f18bf10312130481b86ad0ba117662e58015179a106c91f8be28b970f9416580150b96185477586a110aa1cd40c483c70782) (ReplayFast.packedGroup 6 0x294c52c84c9236a4be43f743218352018c0f081c318860c8412691b501f64ad45698ac7133a44dc25c84c915950bc625181a900c607840e18647008a093413993cd05e1128e0d481e106434a8c0e141e183c24a8c138832088c31df48d94321808a078428e81a900c64a8c12691b708c2192c178c647236a03ec5118ad71d4616041718a9e856b0e3493490b483c30ad403187470ea206a402f81e106b6495a0f0c1e103520ad47e08719002a0c845f782f116f10c860d482b503c23f0438c801506420bc426742b58352017c1db8fc103c20ad41d984a2856b00545f78b7907aa0ad2251c1a9002a0c8425182df099f297495385f285bf4a241ea82de8947294c9538acc864328fc95386d8856b276c2af8bde83c3144c0d4c1e10d121a1c0318045056a133c02281a90b15077630281dc856b078403186870d12128c15a8b63123244ac8078c6d0bf60c840b78c468b173a7c58744cf8c8e16040f8912b089a0b8a0eec1dd0e69128e26793d503c21a2426780630c8e09147e084a30952171c5438c09201e42d450444cf83c21a1c20384ce8a0715a407684598c1a11620f0c03903c2018c15ad1b70c96191c95180450b020b842d341e183c20a16807806283c3078420a806283c33f042e384a909461a1c0f08a2d134e183c85a874715bd078674f806383c24f540f08c23050a018c15a8ac880c70784611828500c61a2457882b5a3e60ad2142c28503c209c415a428583c2018c14292bf1f82028c6a28a2315662b4c8f283c707aa449456b4465a6b21562142c1e1050a1e540518d791a890ad695181e0850f449430592610cd90a163ca85c500c6078405180fb15ae2b4c357942b07622a7a051d1f32545018e0f093d503c24a8c138828503c24a8c05191b700b6011428e8019050e1d1c2328ff1233202fca08806305690a1e5bb92d305623512142c1e1254609c402281e10a3a4a8c142824d0d950a160f08c2303c24a8c12691b700b6011428e80190e8a1e54143874708ca018e9519411050a018a143c5c50a0638a46a240638f8a4a8c8db805b0c8e011435d858b00c6108c05f94110b6e0a0c143860d030e19c437d479583c21e4e8db843304611d160f080450a3a028c00c83c481470ec40f092a304e20d247e081e12546093405193028bdf2bd4a158aa281474a8c8db805b2122028c23241e183c2005434386891f8217142e38c2d268e30820f0c03903c110b621c8c0e85e30f5421641e183c20ecc02f868705e24afc61842f183c20ecc02f86890d0e0e3c7e084a30b8e17146168b4d18420bc43a383df08c63d42178c3b907d909ee0b8812683c307842f785f31f8217145f78bf5263a29720f0c2f1078e46040f0874504f62b3a3a2c3c70b8a09ec57641e18d0e0784289c3b100bd0bc68c087930386144c17881e183c21b646a2847387aa11ca0f0c35303c21d1451f931d16f51e4e34386890b8a2bb461683530a2607843a24513872201141a486fb0dea105c28986708a2b05c433d41e187aa0782243c6c7090e19fa0a5d1a90cde052c28a45878b4a19bc2c285870ab11e4618a91e88f172b8c07d84c915f91d6e95185598f8a09cc01a44f1880a1d6a25bc4510ab213c48908fef096d035e06b80eb0ae10a262e382888a2b192c02286670e1614523c4c45523711b2e8c08fbd15e91a4e01a86cb0896199a2b0c5610aa203b225fcde5134d012e349804b097d0da68be83688f0f1ab43994781888a18a23bbc34903c51a9e3bb852f0ef9092612486a68eff03ec5758b030ffa2b723bec583283d1de6a1780ec8eeb1af4379476b831a3f123b2c5550ace03b22eec15b0bb91d8622e85a70b4a1124346445d8b0a1014346845d0b591d7e329875e8a1f1c2c28785a68ebf1c2c328875b8d1a169a3a8c70b0ca21d3e92f8ca2820f42440838e348e8f01142ae8f9906520d323a2cb730d0e2e322d5c5690df5145628a85aa8db34ce455e46d3863a42422e5c5cb233d183e5668687160517ce56b8687162517be5e886871861177e222803488ff011420580ed08fe400a002c60b000917760a680348b7f0d1c20b457f8db203b22afd00716f1133e5ef868918ad11061939058884f14d41cdc933284d049e0938710868b162c3a0430d8be2323452841c383860ec40a8425d8a8242d20e1c25d03863e2c178855f05621d12178cb79159e0ac61ea827b86a6078212ec3b302a1094e327925683bf0edc0a8c01500be2fec59f80db02a2077c5f2825302720ac2129c05f167e036c0a889df07722b547b58bce83bf277c59f801517f6077c0b7860f17b500068ca912b026a00020efc9df179e0ee47288ad482e72fcc7518a5a82a30ef406d413987be242a06dc05f01b62f9400a8bfb16fe2cfc1ef871702721cac5ed85ed061a0d1206dc05f002a2fec59f817316fd01be35e91a680bf077c1cd825d04a6017c06d806f04f605bc1dc8acb254e0eec528406f87be2f7c037827b17a9036e59c83b902a1017e06d81df0736097402f8b3905e24a7c35693df07721102178c5ed08b1094e17881df13b60ee44ce83bb04a509761cd81df05e2133c12e84268a0f08b41a644279666394421344cf84ba26ca1cdc1df002a2fbc1dc8ad707760d069538a5c800306ec00081be83c708b41a041df85e2005407081df0736133c0f18b211366401c59b44cf8e2a)))) (q (q (ReplayFast.packedGroup 6 0x2bc49068b0688ef018c2ef910d0bbe00e42e986830a72181c07d8adf162612fc97a84f70bda132423b8af88c0f3a7c2ef45fb8722157a2efc4430072174c34185390bbe17ec07d8adf097e13dc26084c9226a2be22fdc5df0ba61a0c0318fc1246a021429c825f226a17ec728859913ce283c96c89fc8bf74d242e545ef845a4b822efc02b0072174c341892901ae11bc2ef80fb16062c4c57684bf0d5e170c6e745df8056035c23780630e2a0d4c24186790cfe4cfc95045d38ba6177c2f745d38bde00ac38a80390a72174c51880fb15c62c3c4d58b1d216a027c32e84f723f21e2c348919d08ed174e01580390bde14e491a81352366174c2fd92a7152629a496c8a7e8bf7303c2fd8a108bdf00ac01c8539088617262e48a3115c62c3c2f78af08b930d4c8da85c904ae19744c991cb14ed17ee85a8a8c8bdf1fc44d545c9985a38dc50845658aa6159433685c90c221b6c20545dfa21a018a221c0630467120c022932925d6110c229803502c608ca2dec56509064494305908d20ea16f22e5cc2b17fa4b6460c458d960e170c5784185830e04840c2458b8e164b12202c04525d6101228fc4a30d062e44a1b8af089472bb4a1b8b8c89333964393446f8a561b72214c4050b4e11bc3464363890619ca0cfc61f0e61059e58185c315d900ae01c802a82670d8c2c68167033e04ca0a2c1450caa058c6c643058e1a0d741af85d90ccd097e86688b7097508e65028c211ca22c0a025cc310b86316a015c04b201e00aa078c6070671012e015804b00c6158c02288310b961b1c2408a46809700ac03183b701e2012c01583c10471053e1c7814e8473018c01583b71f8203c4a0a85550ace10a438c8045094608e42f7830504f2120c12f867d0d923bec95081f901d90c169f192d11561097e2418045017e126433c867f09c64a84140851f1f9d08e638c83b700c62064182901881e30ef40154079890642ba015c0450a3a00aa025c6c504723702015c07904be012c01589d1132e286464b83b3137d00ae03180f10ac601e412f804b0b161e3c1d9802a8b17012c4e5858b130d03c612f804b00c6177c38a871f0a2603c22efc5df00f2097c025871323020ecc01583fd0e56189c4c78a071d4626e22efc07904be012c4e5898713a2162e75183b31361097e12f941700c5097e02583b304be012c289806284bf162c03c804b00c63f041f685df04be17bc803804916c117be1e482ab0b862d8212fc31d0e2a1b7c94483d505be1ca471785230d5a0bec07e81ff0dee156c494825f10ae214c818425f871e0c7412f8dad1e1d177e3c183fb08060f241038b608b1701e402580630946144e1c7855e89471c5438f881710324044182c729090617b440d425f9f961bd203cc3b90097011428e8079009626bc12f899b1f8238bc16f83d503fa0c144d2425f808a14744d7898501f60ec475189988097018c02592a300f2097c2518563213a0a4497644a3808a1c548db84330a3a3be49ee871f0bf6128a12fc04b00f2018c1d893dd008a147477c91b70866469c3568349213a1b2c2f740798146012e022851d00c6012c2898079008a03d438a871f04be28d451082df1455097e07d80630b162c2c55d825f2511162e38a871f008a177c5628c970b02120c2dd858b1561177e0228ea305be2a742c084830b76162e259932902c611142f3455f810a01142c0848328ba12cc99492eb0bbd144e74f804a899f0d4c38a818f86d6196c0c7870884bf17b4246407980c6012c1a483911b3e160425990e88097018c022858b0096268403c86c5204e49641e381fb0abe097c8ef8ab680f3289c07d806315ea3a8c55183b1156e46041ea84a30ac61e3a025c58b009627c4953898a8097162c031804500961b148139259078e07ec2af825f236a144c03c9007184101e612b8513200e29c2025c58b08521b7c0318489099e1a2c5fe8a7318621f9404f83530eaa0db409d804b00f20214a1b8c8107222e32267c58b00c6192c8da92a70a26133c53d464b80c60d248da824d0db1162e03180450b16192c39286c5204e49640fd855f04be48344d24725934e10a44cf80fb00c61ff44d789a7133e10fc4058807130a1b7c244872513360f5471783fb063e0c9480882d50cd613ea392c24d0c1d1b661c88d9e8c97162c2148063008a192c362902724b20f1c0fd855f04be1b2c36c843f156a401c56e46d98e5e0ff455e46cb846217ee2e185fa8c97192c03184290b163f042e1804501ea1dfa325c0630b16192c2e186cb282e2c0a365c42900c61974a0b85fb945617ec56e460f8722183a325c7250cba08c2307c3491b3d17ee85a85f38a7250522c5c063008a39442c586c5204e49640fd855f04be1c5438f85c3131e281498e8a068b1746d472880630b16170c2f980850bf6095c4e49437142917ee4cb9437130d17ce03183f7069242749ff458ba4ce095c8c0899684bf409c92c81fb0ac6097ca0d455f808a0d241f187650ded144e52182571719133e042943689472bd455b82df15d510a603183218ab65052025c92900950bc613886690e1a10a2142c2df2301078653a870b198d06a62bb85a6831f15dc53a414b88b6052a031c06327aa06a403183b500bd018e14280630352078461181c280c7063c031891905e1063e0d4806303c2070c62182f10642063c5268a2314ae) (ReplayFast.packedGroup 6 0x30ba2efc5df1ee1177608982150bb919b6903866c8d6b2d344f88c3102de3062339c2150b8a0aae15583d526c50c2e0428d9f06160a7206bc6511fde035a2eecb6518d20d6435a45d98bb212847048c27187a307409c8b50885b3dcc2168f228b97118c2b58fb31ee23c84216c5dd0db21bdc2e542898ad6118c1448f731efe125421685470ce50c5635483150d451bde21c843d18211b6621d843d180105ce5fd8173167d0a2614486cb8d123e2a363cea318d11ad65b29207151d1a463488a788c3f3ecc30f467f892a19fc34490232446494461844958d0e03e41329223180501b60e3806c86170c2c1a7448b89163dd2247c495091e3dc2348cc35240e2d42253cf731a42129c7c2435b86b6184c085869081cf454c32786bd1db5035607380d5069d1a9e36a93208d231c3426c86128d1b153465680348d17170c61844bd9876170c63144819812170c5ff440b9436313c90f8b6a84cf03b42058481097907ee38781fb04cd136626c86a888f7111423d467f985a3acc62344dd89ba450a250c4a118dd11ee23d84ba8cf32a5c6388b6b1d4631d2216c42d185919ce6108439180d19b65478685152d19561538b648c970ab44de461da21e18fa250ca13189205bc5b244978a5215ba248c4970c3a12442508f76892f3dc468c84971ed918fe32786279d1e0d1401a4031806211a22e9d41102e204322bfc5d3152915ce36d857f0e6502ae05585728c3f2fdc5e0854117c9187668d848b1a3d181e6398a1716d205bc62645df9f66305461c8f9118c10c5618a82c280b3016423445dd986a10e460945d9942e2da490f8c4c8ba729e492a8a8e8b972d341568a728b770ab453c45878a7a3052274c53f087242d2132c43d0b361c0c32f410988aa161a029cd471992116c9d8903f00a6090c13280b101b204242748ff48b6f1694a0c85af21d916c600a8ad68b17494438d45718bfa18fc8354553849a492a2a5c43322550cce2c483328a3f0d342ae86b51f3208ac2d88e348a27156c8c144d186721be2182c271071e021418282a1077e12d606880dd069d1176664826508ba4eba252c45b2359041e083854a8597187c16544a3802a2fba0e5c1cb26e50cde326833688fb09fc14e43038bda0c0a0e5d3770396171c538446f84fe092a0a7c70d029e184a221c77d09c603a48df86a683bb1c3c0ee89fe81eb02142b1940f200611f407a846b243248941948f9881eb006c07a4319887a10ec5a1425fa04e32ac28e41af8ca24bfa0a7c4850d01051691085890e8104b601583ee81931c3c999835d0bba0324309411380563e2a06bc4d12589018e0158720809300ac38e40398e661874336402b8056403c20a803880573f0406b802b02261a0c0318483265210cc1198085282a097c29c812d0072012457685cb246a39b409a8c31286a128a024c5c316063154603923509ea04d42649435187e20ac2c49351009100ae096803901ae00ac0318085044601142418005282a08cc920855308de39649628171035e4a82096c14f078204b206bc06300560c646118039008a3be4a0a92e309064bc406b852b04fe051499441138226403c031802b0886129425a80850e2a144c7e0858d0466120ca0a93290a7210cc91a85710b8630cc5ff851f09ea30ec2648e6d183515c662e8c57184a1654a1145138226018c0158443096a02147e0858d201250d225ac3c1022512960898063008a4b8c9788483282a09fc14093290a5605160a285d88227110c0318039094a144c08944a5808a018c1828038893b17b495b444380c608cc03180850632110c01c82231d5e403c015804508de120ca0a92410aa639642c592c5215a05c40d7c8cf076e06ba237d1350c06097c9b34319888600e4031802b04463abc18c8483093a4d9a221c415029f018c2218223029d0c161388305071e0df40a380d28337066c9db44438072308c01c812d00c600ac1c78085008a49042419415046639642a985bd258a05c477d80590c6e061a096c0391846044c341812d0717281490689f0825b00e4089868307660ee47e0882b009230843b38b4c8093170c0248b5a8227018ca0a8063010a00e41c7802b008a044c6168c330c8a120c1d99329169e10cc09691e70aee09342db80791b3e0a742948316822700e41d983b900563f042e18ba100922d72063c273018d00e601c941500c500e601c846f1232044a15cc135235900e60898063221a044c23780390a7200ac03182b907161a0c9ee89a7007214e40318adf094a28b21c5cae3146226ac04f8e6d0f1613da15cc02b00c6044c7e0871906a648d409a91b5049a16042468483234a16ec29484b502be4804a26838a8227110c2378063008a16f4089803908de14e4031857101f63f0415c85d31342170c4d245d38ba6129456e45d38b862b6489b8e6d09922ba22b8c113007211bc29c80630ae2174c4f989e31cda120c4f7932909924cea2e9d1b5049a4a8c341806317fa29cc6158c211cda44dc2648c188b9310cc921457188de14e40318fc10b8639444f28a0706a639b41b689fb0b324b62252c09f0906129427d411388de018c02285bd005612fc01585c900c646d4126864721ca12c425a867924fe1c541a9852b04f248d42b8838b026a044c80545c9807200ac29c85c888ef47341b5446f805611dc0318319a5e24b8c18c846e897f)) (q (ReplayFast.packedGroup 6 0x1b242b040a987720f0403683bf07660df4387870d06ba0d7c6f3810b0e9201fc309868d0ba6121405f80a905021ab42b0872d02ca4262085c2a109e60ce2082c3b3077e039c00340e1869e036a06bc3bf0782035c3a483b3000e10541bd8153028e0dd405c80e701c209ac016c02d06890386286850b0aa2051206bc41506f6054c0a383750172308c14e827f046e4efc13d40b981ae020403f83b307820efc00380b9017a0ee420a80db069e0fb4073936d02260a44145806d06fa504430940d787660efc00380b9017a0ee420a80db08c60fb40738113042a1b6468c8f75095e129a05cc3c1082a0ee400383b3077e0dec0a980b92796035c04080db08c60fb4073936d02260c2410a86d9085a0b4c0e540d786f604d420a83b9000e0ecc1f683bf01ce308c14e811302e6118c49982150db234647ba8f1b095e16842dd40c98316071c0be40bd84e219a4386837c816f4acc41b80b680bb1af48a993a10de9013e14184870671001e003808507720ecc1df804f285a0c2c1bd81870306086c0c5826705020a7c1878dc0809f0ee40038305009e10cc1df83c10766017412680bd022619e410a815b18be2eb450b8a95040e45ca05ec0bd00bb001c1dc83bf00b30c2c6cf81152829013e9218006809b044c54d811318e62dbc64b8bb2800f0ecc1dc80071846036a003c3b90216044c1df83c10766001c126827104de0164027804d086611a42a6815b0c0d01361dc83b307820efc0858007049a09c402c804f04de0134004404f82261b6414485dc809b001c1dc83b3077e013c08583c1049a09c402c84c10cea044c30384a1009a1b1c8ac4059800e0dec8ca404d822608541448c6918d6461c63740078772013c1d9810b022608541df83c1254603240038433009a01641be870f06a20d7ca2c86070942494c336865480b30dd411b404d916e109402c846906fa0074387863320f5001e95180c907720ecc0858113042a0efc1e0804d000e0df4387835106be516430384a10d2249546df80e11435001e02692a3009e03241dc83b30216044c10a83bf07da0f04003874902ea142c36c8f6f1b6a1be42778f71021e125c31d4007a5460efc1d983c100ba054c003850b0e11017695185050db20a8468c8f71020a0c2425682d30afd013695180c907720ecc08583bf0782025c02e8749009a0df41a8811f0a4a043c2b7807f0c26135c06b411f822608541f6850d0db243347b68f710bba1a44247849304c9013602e804f02160dd402681750c8214940a3814480bb025c02783b90766042c089821507da0f0408f837d0e1a0d7c0a684ff0a4a0174309842b2589053624886331fdd047e1dc83b30216044c10a83ed077e0f041ba811f0a4a051c0a98145828a3b1a08fc491219a0a84082850c8217443c085826104de0dcc31f410b8766013c327910f077e042c1be870f05ce047c1ad84d500fe061c10d822b0929047e1d983bf02160df417b80c90772013c06d83ed08c60d3c08f864f221e24cc35286d10cee122c70d856f026220b208fc3b3077e193c38782e70782511c89c93b71fa619f2085c2f701920ee41d9804f0c9e443c1df83c1023e042c02c814702a600d415e827f029a0a5c3a4850d288e153a08fc3b90766013c17b80db019204d415583ed08c63d441e083b307720bdc06d813502a60dd4327910f0db218fc13f824b0546047c33a86b50b8a19fa08fc43b063210f47db8b82819303248ca40e18d0e0a9c3428c7502de313a064c3b901c1013e1df804f04e203241d983b90226093406d811f0cf2165c34282892422127a08fc04f04c2047c9168760851319940ad829484872d941568a8e82b7479c2ee411f809e0dcc137827104c20dec06483bf07660b241dc811307da0f0406d8215051201b41218467014e0d12064c04f017b0dcc13782610c39013e027811f06fa0d4405e922d01920ecc1dc8113077e4a8c06d86790b2e0854342869124aa01f63308264809f0f041df80bd245a047c1be835b009e0ee42b5404f8e92013c03e815a8ad7061c1778fd70541125607693a505410d3e10a86190ce604a20add4050a19047e1dc92a306ea02f491683bf0782038411b811f028e054c1a28145006a40fc13f8749020a0a5a08fd2a3046e0ee40a9861d057a09fc0a682970e920204286850b023e1cea0a6c105069e045428640e186ea094c0a640bd87720ecc1f683bf01c20df4387815b022602f410a92a301b6169c144c5cb0cf1056e95183b907660f041df856b01c20df438780db02b6169c231828900fe017414682a085130ecc1df870d0e1e0b9c04b83ed0c261214245415b81b6085430c85a70ce61252070c0e107720ecc08982150ad60fb41df92a301b6053423186790db23ecc7b8414d82260dd41df83b324ae056c0a6865302e219447f380dd0db90386070837507720ecc1f692a304a6036c14485de81c304d41d983b901c245940ab82aa8df31be45a347098db23d42169cf1b1dc20b4c6da46dd8dba02541f6897910d223244c1897d042a3c9237ccb8714d6325c60946c7887a16ee61a85bb16a1127e21e8c348917122c2478f6d093e3dda245cf7b09163e022cbcb6518de1b1c54744d98b42165c2cd410b82161362187c30f069d1bdea1e943b287d0ade1ea8b76855718641558673056d177e23180db0ad6177c36cc6d90dee) (q (ReplayFast.packedGroup 6 0x226444b826f03ff38bc1ea83fb03fe080c816901905f6148c91842918d0e070c341871502260a44039829518760d4c1ee8535078e09e41c342959ca202e450e40738d0646040398b9113ea24e43c1928923363e541ab8e2f05f60096291802480e710fc6b6859500e6196c8da429182262b0405c804d163a0a26356827187aa40b20c7c353031d03e69518f8b01f21a1c0898007023e454c02f8ac705764a9c42440f98d0e044c00392a301f2047c87f87750b62130429c827084f71afc94240f98d0e001c01d8113023e43fc726877509820c7429c80f904e313d432e91b481f31e0c559409b867e3932040c5c701f100ee1dd803b0762026c7c5839100fe00ac04083a1085d081604f84c91b9107ce3438f8a835f04d40c681be82cf00ac3438153a8260052025c6c50de900ee01d92a30096059c7c58153072209ec63686890abe128a0a9cf8b23024a8c02582890722054c2e3855f0385054e01d804b02ce3e2c14492a30722315c344855f02a5059e01d8f8b0d0e054c2fd804a82a74a8c13d81c28263001c0378b1c8097001c01d92a307220a240d7804b008a00ac0a986f702ce02141509235026a4bb402684f30261054e0a991810c49054e0038b0316262c3c56f9145261e2b3c0fe81f2809706bc01d92a302a60fbc0254153840a06bc9519223142a054c6184205835e001c9519223162506be1448391254608147c586830d0e070c04282a1067a4a9c0d7420585120e44003820520d21a0c6cf8af115c60cf421f85f304e10816003828900760e441489223000e35141028295063a17cc3774295800e367c6a2429196160a2e57a843715cd0a2601d827b87220d246cf808126d909ae12b809f1b1d00ee0038f8b008a00ec13d839120da4aa4294826b053a0a8422c831684f700ec9518f8b04f60e44116828b051230b47288a1085172c3c144c68903e6070a13dcf8b00764a8c34381c3072208b40f9c085234207cc921427193562b8c85a8a3084d70214135426f92322c72040c081068e0a82135c10f0add00ee01d81d380de00aa05bc34900561bec2ab91a70d8601142b480ed043a02dc2da863a816f0d2401586fb0aae469c36180450ad203b410e84170c1a103a01dc3bb0692188c1fb91a70d7a1b243628391045a0ec40f18f391d7202dc7e583f51ae63c5c0e982f50075099e326851a84cb16141914261800e43a207fc0ff0cd501466c280508487378c21a42378c0618f2102c20515c5083e62b8a11228e30b2102cb07086e2bc20fdd38f0b4905760ae818683ef11848d991bb084a110a092c125040907ce0c284f8838f096c3678383075a49b20d7ca771ca2264a0d0c6bf27e5056e1f080ee82a704f42c5414f824e3e2a05ec219045202f20a3c1f501d9051638e8127a2ca00aa08fc6bd250901c62b1807082174fcc8c782c301d649b2070c6c525cd035636793f2817b193405e40c9982231242648c68817b1b5c36a80ec81670ab49038f110d2d005e35f80ef0216005c398407f87c61b6a03ec2a30982440a029c4a500a501e662c8a13040e2ea202cd1210055001e1d980068083309c21f8c0a800f0f0400386a107820efc03f807902ae04d4070823701c20ee4003807f008201e40598157071e02f41bb81451846071c121805900f902f60a9814702e206bc09385f902b611ba059c14702a6001c32786cf07360aa4340814f0e8216bc398407f800e0ee40594079877203841c78007077e02f406a8041232a051403f81a1048601f404291a105de03241c791a1282a047c387870d00f2195c973407d82a236fc342807c823f0e3c0d7837d03e609bc2fc811f02c6083a03fc38f077e001c32786cf07360aa43408485284a07cc1ae835f029e4e842fc807f054107ce1be8e8f0bf103561df800707724d1c8469125215632ac0fb80d503e609841af81fb090a19dc2fc829884c30df4130826f041e189a125d2110dc64ee2121cb51172616ec7db4237906a250c464895300ea258a115c6d909a508464118c6e82171afc08580ee838f2ea45b28a131892487c1e48b64835706342ed41a1975231a45b28c97151d060e1218c6882fb1aa435186d723d105d653c8c01013e27da0b9c6e10d29056e7e590330e6505360f68734828b0844205411f835607cc0fa873481c30efc070410ba22e1cc2082c563225d03d606586a48037006c18a40e1800e044c367864f07660e6c33d409d8d7e17fc04e40db8d7e027604e873081af1afc84640b98d9e4232036c6bd0099001e1c7800680bb2fcc5e084c917b5013e04f82d8809b193c973402d84fe0a6a00dc02f28b1001e611801b082a001c07a801b000e0c841e083b307720fb4003801b009e021420a804d022600b41bd826106e601b424c9242805b0ee41d980070036021402683c1082a0fb4027811300ba00b4036837d0e1a0214280810a805b39641ba8153005a11aa02ed2430035013e1dc801b010a001c1d98215022601361df83b300ba098423e401b800e1054026804f04e20bc400d9219279502a606584d0809f0ee41d98007082a013407083ed07720efc1d980e70226036c1e0851f288e1b642318f731eea12bc25480451a323dc4040855706721de2026c3b907660efc08284150782044c00380d7017a01341f680e100da036c05c80a9049a098413785d90d1a068402786f50df6) (ReplayFast.packedGroup 6 0x1bca086c2030cd23bc404b810d03bd080e778870b0c924bcc2f241df8bca16442ac410d8c2e043208bc5f7075d04362978097067103c605a80970df61bcc418853124ba199c334926d00b603c42f082030c7903c607885e504c6089205ac0970a4a23fc3249165224249b4212805b021a02d4890916500b619240ef410d822e04320efc20f0bee077a107c2630469077e11e8378816b23fc89080b50a4a1d7493641cda3d61bd209bc711047e04bc36640b58a4a44849368649039a02d48d9916501c604dc19b84330bda04d412686f506f60a5c356837115ce4a7c57241cd826e192404b82a50ec904de29291210c2e49b2071c0e321721afc29791210de61bd4936861b066d038e77884e325e614c439b40738cb201cc022802b0d0e454c2008241026e04ec071413783be160c09b820e82c71b0437940af876e08ec16191eb039a4e72055c3b700d3440c03491e8806b1924890935d01a64594223845102c605f419981ea806309944b1858124be00c401a8007161216942198c4318b244340118a8904ae4a4c17491e704fe317c35e8514806305248ca400f89b6003c1db80af0155007600e803085271d2414692b3054102ce1aa80b285131f149e78692850b47a407a42778c924de2127d3f301f5092606586f28487285c09e8c3482b329e409e8994826f056425540aba41604dc0558574844f187c630858717ed07ae7e981eb2005015e02b8276842f0b3c1cc420f8f021aaa101c111052502a610b82270151073e80780548153073c284809709aa02a209dc13b03ff015432c8f8b0d0e0edc02f413b852204ea08ec11d009904ee09d8f8a83cb4d6412141538786015209dc6590d0e04ea09bc0eb09aa092426a852b0a0904c61de8055800e044c7c581370d0e19640e194131f1604dc09881130d1e01540a983b50d064cbc34181e5254e218443181fe83cb4a9c4c9415380aa3e2c341813702261a3c44c89ab112e07fc58e40559f1604dc098868300aa2b0495383b5149104de7c58687022600ec32c8137016e005209bc13102261af4066806d00aa044c3278f8b0d0e1a0c347867b04f204dc0a992b10681054e4ce8ad710f621f40ff413795664a9c51f41319f161a1c32c805f046600ea02ac00707763e2c02a865902cd02de35f92bc80ab3e2c343803b0cb204c402a83b1221a017a02acf8b00561a0c05b805500de04da05bcf8b0d0e00ec32c80b7027708cc0e140b7816e46046a292a7039504de0f28c6282630ec401d8f8b0d0e196491c805e816f452401dc659000e035c05b83f70076080c14a9068816f02dc06bd1f3002d02de01d8683016e080c56040b780761a1c0158153007602dc341802b026201bc8348b072302170c1c8855f15e102de01d8683005604c405b802b0c9e1a0c834809d07622ab204ed2e92855026e87b8a4080ab01bc50e403b8aa6005e00380172546015456f89e7246a04d409e919517f9009626082a30d51005e0038113002e026c01d802305360154951802501ae04ec09b885d1f16027454686892826070a09dc0d70e460154951820712b63e2c04e8c570d120abc0e14137813e070409a813b026e3e2c022809d0ed2027c62b896712d246cc8d28c47086647d427d9007098e130c2a183d307a246d4127904281af3e2c95180551052027450886890c9e1b3c97389da804b035c0128a8523a62a42012c09f004a083c62d4025813e0094107c20702360702012c35712b238bc3c1919b25123e5418f802481af28141428a148077026c14d805500764a8c3978891004638bc5898f8b013a2c3c32786cf0d124b9c567409d8d7e0b4404e409b802e246414d809b232a04d41b6835104a5026e951805516260aac1f740178226026c951803b00aa0a6c06b8f8b008a0a7c1448017041e1a240e182af228e504c61842afa826316a00bc3531c6e30c42ff86bf05a2005a144c353230238dc16f8c2081af026c95180550715026e951805505363e2c04d82ab01ae39446168689179202e402682891861035e06b83531c6e11cc61842ab8e2a0aac58780b90d122c4c1538ace8557035c2398b128137269c4f887150136284405c8689142a276c153c3d5248a013204dc715104a209c36f80d7013628544c8918107aa46d4717923507f61ca42cc85c520320bec16a80ff09f50a7e581829da41a2bb214dc007254600ec02a8abd1d3e001c951803b00aa27245c682019ca22af20c7c023078903e600a8bc280e7152c2c940558076044c34792a300aa01cc7c586830d0e2e144f4891d1236070c32781ff27d2305a039c03b01f2015400392a31f161a1c0e182950536133c01d811325461a1c0e18683052a063c38a8073254e0a747288207040229dc1ec920f169d0a7691f89f4831f1c543418a091ca2063c612429b8076001c34192a30d0e070c14a8ba1139a1c548a3818f17210a5634181130d1e225c4d58ac11132193c0ff93e9163901567c586870076044c07c92a304060a540368054852f1304157405580aa017c95383b514b90a563439181254e0a4402f83b514a60b7c51f426f84de4fc2148c06d0225080e34381130dbe001c347806d040509be18e8888840716c44ce887d10f607fc55940f981f2001c1018f8b0d062b8c34189e91ca2133c5ff4203800e3e2c951871500760a440c786830076044c34789ab1582))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc1db8b38839b03fc1d88b3881ff0e4c0a840ad86a63e5494491b51fe6148c0ed929a815707348b2401b80462c2451588871116006c581805502621c540d88abb01562c2c1ea872b0f061ca40ef83fc8157223428e801b16061c544888b068037006c05680aa803702b400d9120815b02b408986cf1f16013495a40eb8d9e321407f40ad911a14748db801b803602ae0968b0a803710cc51586490156269400d8add25460934012401b815610cc228845b1a8a006c9de40ab961602ac56e833108a208d495a9222815713ac05580eb27e602b435692a300b62c2c3898263233a0792075cb0b05460edc91581a2815702ac9514025a3f200948fa40e98c924e1c77884e101d60364074828483d303ac27041b984ae0c9c16e837103721da20d6cca11e22481a0d1c1a3000e3a7c55341a396be001c55381a301462d6a0d1c1a316ba0b24341813b0b1e2d120d1c1a305222d7a0d1c1ad03462d7c9be80071f7a2a9a0d1c24d2546068a0d6c1a3117602c20d1cb3716b6001c5538b5f0d0e068ca0e8a3b0786063a0d1cb5f166e001c5ad8687154e50741dd8a3a80ff01fc2b2864082cb115402c41638c920912076c02b2445032e34483ee812303b489a8ef1012102a65198a79047a35b2048c0cb012202a497991190c79045e1d88b6882230ec459f4107800e2b5207ad39f0cd103b607680910c7503b6076909d2546191c14185ce81db183430481070df61bd42b480f50d9203b207ac0cb0c1600640548037020e1bec49484e501e9041e05480cb0c16006401b86090c1a139419c828d01e9032e048855d019639a49b792c9243202a408340cb8122032c912801881974a8c04892c90aba02a406582371c69032e2ae82eb0df5024695180a9019618dc19486fb0122025c0229219051e044c49282411ecd03d6089804510d220d44bc8925040a254a065c21b015218e42ab92a3049a044c06586f5000e32bc19c40cb815218e4089821b254609340038caf0ce102a6065855d0df60cfc07a81110196104c324855d0c9a001c33393cf0de602a42258249035a0f140f681e9022d03d632480cb0aba193496480f5000e0cfc33393cf0de60d241a5844b22c609242da833103ea06b41e281178d3e045a07ad0910197193406580f5231e1b0437881ef067103d6065821d0c9a03d49db81a309ba0ce207ad3910aae058a065c21d0c923a2406585ab2722192432693b703460e9c07a40cba13a19348c785ab019611648cc860d02ca16e20e6c1cd27e508769d18e4c83bb0adc969407f845e087403f825b01d904de35682a3049d00d60088113001e0b9c16f8af111363f042e2803501e103fe367807f05a60dfa007cb1d025a2c7407f82e70022008c38982df15e2003c8c085c501e24a8c03484c1026e1c7402c84b704ea212c9b3413780222ab40078afd05be2bc44d5818d22ad00461da83b7002103fe16f858d2301004609b801101f60b9c16f8af111363f042e280f1254603fc892860b0d4e0fa41f3854901d903fe58e871307622b0416f8af11f82171409b89ab049a1c740788a31001e0b9c44b889900b212dc2198ae307aa42d48fc838d1c5e406417a80fe826f0b7c25f40118d1e044a007c11300222c74007918105be0a6c2c6400f80222c7416f8af1001e2b8c173889711322b0409b8a3107de460402c85c50b1a10cc89a8e2f0f064a24260831f01fe13d209bd3d505cd004617392a304da004430282e72546226c09b846d09be077423283c483bb0b9c09b8649077a18d209bc2e7002219241db81dd274d04be219805880230b9c008805905be1634390401185ce1924951858910aa04dc8a0400f85d2044c26d82e70c92004444d8083001e117c225858921760b8c3889205025d0ba68d8811285cf0ba417782e701e10bbe16f807b15e10b9e17482e7160e226ca0a85bd07de2c72174c2e7160e2c3c0159069009a1c5409880b90d5a2b047c68b1c85cf0b7c9068af085bf0b9c58782df201e00ea173c89b01634a8c323912b232a11341704009a07e02c4839800885bf310c09d8b0e85a70354238852c85930b240118a7085a350cc95142c9800e2bac6138113254e004c6104043864e0ab4347802b0dd60b5c38e86ef0d621acc37e87010ed21a6c16c839f00864e5201cc0390e61042e056810a858703f484f42bd883e146494785328577001c57642af9df20062155c113175a0f245b442a5a10a070214fc5770ed5099e1e387350e6617b4356863107f21bb2097c12f06c9006e32484db0b12099c00d429b8c064aa2057c0af22a505060a0902c852f3a9456b4295800e03ea120cf6109de36ca11ec159146508ee8c78fd30f5108d68078d4481e303c45fb81c3005645941268007236a2b4a0efc52305f6076c192904081e3001c56980f1167a50cc0ef8bf9041f4a8c00a40f181e20edc4ee41df87de2fda078c1df01e1080e7dd871c83bf2fdc0d880d703be2fac1018649048a39445e6420397ee241c0158203179a451c1f78be3000a2fe2101cbf70056077c5f581b100a604d47688bf683bf06c402a8bf6821b1c5c1c340f1800e2b4a071c24d22c902d604b80b51de2038c27384e101b203a412440e3816a1bec1a481df021a03c407184111de2025c232833f0406001c1e2420383be043407880e308223bc404b911d0ab1077e05a866924ba) (ReplayFast.packedGroup 6 0x7d2045cc6f18b204e45b2404392320222007c0890086003c62780890086003c04580ab189102de6208889173502ae0038aff012f4a9c046c0231501022e06c8bda8093027c75f400f801e022c024894f000a001c5ab8afd20c209349518073188d0126003804901862b2a024c007011a025c02480d916a90126055871504f60122055c09720c209349518017032230fc4a5802b0e42170c60c850f01c1025e05b8097283a492c1268017078602aa05bc02b04f6059a04bc0070119022e04580dc811b221428e408b812e022c8de855b09da4bbc05b8f86801f003c04680dd802a031405b8112818b04ec623408d801e023404bcef901e102361db90dd011723dc28e400f8046044c0c8800f2546093400391b515f9003e04b8a7f188e253c002800e8087008c044808d0086022c5cd8a8111d62a0462083b72276280a045c08901be022a047c6cf0225022e04581ef0029010e04580c50086023c54092a71891010e04580c5011e03749268b9912922d5421380431889037653e8a390d0602ac1aa859306da1c842cc910d14dd02ae53080dd0b25023e951824d01562a045ac8b9b064e4ee40478c4c818b022c061cb35018350cc107408d8112023404540aba546093413180ab0405023e1318649011e4482046c0a3011902ae01580590c92023e0be8451021502360478c4901123e2c046802a811f04c449e408d8d9e14d4399942907c224ca045c00715fe2b2c046800700561a0c0458af91df208ea046c00715fe1c54003871d15fd022e367802a8113314c044808b03de312a045c023150600eca0e808b17ba00ac341811f18a1022e6298fc118a6022c62589550b8a02c460f408b800e2c04629868700aa50741e18a828113001c58040878a52051a040c6bf015501ee57289ad013e28ca006d35715ad002e0e1807b0102002c38a871d0d12003404383d9199e120c42240878112021c00681c326ba21aa044c07b01f21c5438e8087024e0934006808103863e543568197236a023a043c00d001601ec07c87150e3a1a0c04081c310b60f648b392ad12e5003607c91ab001703e404383d51f2a070c347800d0016031406080c30d721fac3b9879904fa05841c2408780f602040e1808712fe001c29a801104f24b441e383dc810f070c03d8081010e033428e886b01124a9c0f78972810301ec07c808101161c5438e88cb011a0fec1e38129204e230a094c07b0102022c38a871d1196070c34188bd27aa109a046c1c301f201ec18e93f111860c9c341883d26ba22f2045c08d1f6e03e2040c081011602341ce80f8810301ec07c83ef251217b47ca86ad03860fdc0e781290c92463c9f9805901ea3bc47a781e7101e474c3c181a30dc6024404041e780f63f040e180870c52079445982750b864d9c0d141cf80f603e41f78f950d5a070c1fb86830102320c0734129800e04a20e1c11300f50516069848314cd03e607c83b1000e022c046814510e20d641cf414580f603e40988ca7000e01ec07c8131028a008c38a80f900f61c74075802a828b01ec0e187130252051403d41c3993e232a094cca7111d03e607c807b0046210495381ef11b9023e00388388113001c451408181160234461839d11c501ee044808100f620ca044c0811066022c0448951037e04d404791951281023e045808f22ad03e600388768103001c44f8c9f076e231a03dc07b000e227a03dc08b01120204433916b128206fc03d82b88103022c04683b522c2231a03dc433011e02240468c9112de47d422d892280e7008c01d816700e607cc529407381f200ec03d816700aa196404081e700e6070a040c5ed00aa1964094808100be0c3452e41298cb2020400a40f9807604ec01188491f1501ee07c82c902ce044c01d865900f604a4529407b8d0e01ea094c1c3019a017a07cc1cf0b860da40e781670276196409490d701f104a60e785c30251073e0e781670276101c5da41cf8102059c089803b0cb2070c02f80cd149d059e06f8167046a073c089806d04621c4c153423184624cb461d4231887e164c34184bd046108d602a900f02ce037c0898131046a2e945ca84370d0601b45d84235826208d414893531721099e1db8054846b04c408990d700da4d4c5d0416780aa403c06f811300da059c09d823507de46043418480846b300c2e185c904610776341823682cf037c09d8113181a01b49a98c0881bf504c08940dd886610fc8958a6e807704ec007c03b201e003c148800701ba04c40898055080209e47e081dd25a208d2007c00f02761a0c06e941d000e006c1f7828a801f001c06e92a7001d037632c80dd000e3e2c01586830322086a06ec1672839025e0c88112812b025404b80dd01be1332127c9eb170e081c60542498846397a120cb7f25122fea0bdc6a502f61aa20aac3b5151d036632380e08073036435b80390dae0b2a095c12b1d1d007600e80a680131174479826500a6116c0aa91bb001108de003821a829b18440a6936e80b7016c13040298a82099c1fd401d805e00a43b0801c81b3036406f86d5007108be03492a2815b0f543c183fd065602b210ec1d90585086e01a8b1a840b0b5475d41f5a7e60a8c7da41ef8e2a05168da824d028907b65bf832714b5077e2b88b7e839b50cc8b240ff81fe276c25181cd16f20f5438b83fd200e07f41c48bde81ff)) (q (ReplayFast.packedGroup 6 0x1c0608aff00ce025c62440e3800e2bfc0808a8080cf03040338c05000e2bfc5018c4319aa3072063c0e306dd019e06083bb1502280c0038aff00ce031c620854106a642d42198476818f0304501806707762a04003822d072203a460e84e9002a0214063815c81d341b489585390841030607480c101f209b400b40f98182023c044806707de1a2402c84510029032e38e8689019503a603380f90182001c365801501d200ac02c81270c9210cc2288447049a05ec15182d7236a1b9c4d190b515b503e600380f9145226347288a6e81f3030400393dd002a03e40f089a281f3019c34480c1011e022400381e11452310c00b8adb049a14fc8fc92db026e1ba2060c06700aa001c57c89fd06a638dc60c80c1221a1b2c00a40c1800e035c57c40678182019c6278055188d019e03381d301d3023c1f7808880cf03040338c49077624f2060c0a300cf001c57e8aff0e2a015457c80910036030457480e91df21d5c1dd8067005503a6003809100362ba42e183bb011e022444280170762488c074802a8183001c048801b077628a40478089110a268c6218adb0182171c08480148183030491180cb82ca0052060c53d216a04bc911405381960052026c055009a2724029811f000e0802029ce9f000e2af2026c05300aa044c7c580c101f20134636868904660052026c7150d7a4aec62d804d1cd6005207cc05500a6030400b824d000e46d458940f1800e2c4a060c1130d9e035432794270046495c21383a90e65014e38a871d00a61e0c18e83d51c624b52029c78307aa014c00383d50226086c3278353021a09e419a827080bf1c8c30c821b06a6043481682790226193c19a405da05a1ab4344804d0029000e092800280a71b8c816403795221a0c54c4015802a044c01b805f002900de003801500a601740f780371445017600a800700a603bc00c809100ba07bc00a8d451f81019e324866904c6469c07c8e4e80bb1924951824d0cce091421981ef133a0ad45634053800e192400a80f100a6017438a806701fe4a8c126871d00b209140e380c081ff014c0788067002a001c06a8f8b024e0934060c3f7236a0a5c8f24067802a001c0a7824d04da46d4511405d80a603c4003805d254609b403380131445019e00a800703de006c0618ac680bb005400381630e2a019c38f405380a6005400387150e3a1c7c02c812700ba116c03381ef15660ec414d906d04ea11b2033c1ef1a89017638a871d024e093402c84330c9201740f78ac7004a267202ec3bd03de2aca029c015000e19246fe81ef14450056083801513be07cc02980c117f5014e00a89df02a204445bf80f1078607b482c401580ba00545fd811103bd00560298bf3002a073402e405382222dfc0a880f100a62f9489d85a280a701741aa8e37179e1a3c00a81b106da04d40298bc10836169c14f8bda80bb2cfc0a8811101e20ed452d81ed23e6054408880f116fe44ec5f283531c6e2f3c0dc80ff00ce07ec5e0843323ea1e0c8b2805d08362fea088c3b915aa0ef44ef8203179e04f4835811084070ee456a83b10f0a2cfa0f9c3b7167d05460f983b502a107ce0f980ff14b6001c9538ad483e707cc1d8815083e7243428e809117ca07cc5ed8bfb0be209020a8cb3f121a054428e809117ca07cc5ed813917f507ce08381f3076e008c52d820301fe095c3a9420383e6243428e801883e7277c1a9836d1c6e04d48d98bce80bf03fc133805e81eb015411c40df9de21aea06ac0df0c8e044c36782a901aa463c3d4842b03e60b0407a41f584e64a8a0f9c113084e4f5406fc1c301be00540f3c1291f8107661db81130786109a094c5c50251073e2a793c90e85070e05c8112835b41845b441a18d9e1024399418596ca095c557415d830a05720cfc7350a6e1cca047c08f07c2008c2138112811f023c399419784b60a1a0cac3910ab202140c24191840a0dc205ac3ed016a4e1a0bec5c70b8230720bac18907e5047e5c9811f000e07bc55b411f971a2e4c066932d172103365c980cd02ea047c0894175972603340488b8d16e61a1c1f793471729033600388d50a3a23540ba8b8f22a643fc3278b9302fa03341608a4300762e3477880f581ea1aea0becb23156e2e4c03982d1171905d63478b95025a2e4a067c1d905f208743c680ce82c3317c54493b9034503460778c43225237ac8a080ef0122044c62191291bd64f7428e80d1008a24344a9897912c624942b684c90a7a3e9a077c6490cce0e8c9f08ef10d7e0684324864d01de067ca05831307d6117c16086ba8253171c164405b8d16016a04dc09b002d016e62d803b1515015e11f805b00ae16a2082c10502522e4c0038af3076e2d440a3c2f320c104164fb812917260414164820722760ff461c83c708061cd418e85ed220218c2082c12917260b343059125078e051c8f28c390c723e6408280910a7230040ba8bcf032a30ba0a3d08d0d5a44941e3812901722e4c1668147185e024498c4147986a19141db85bb0d2d04a60038147076204a461a800715e62d441aa81ad254630ba0a3c00715e6051c1d8938104ae45946174147800e0ec4094413ba486120c9758a40825309349c040f9876209da056c00723e62bca005c00b01590386005904081bb002c39f40cf8016033a06ccc1314d60ab45a340c38a824bf48b286ad049a) (q (ReplayFast.packedGroup 6 0x316448c811080a3035c1d88b65000e2c441dd8a8f00a2010c092c1b1232a1a8409a800f062206341ed916081af30441dd8a8f077a284c04f83b116ca01446358007162235e462c80d722ba30bc260813d228201d40074111800e2c4406dcf6b185d02260448a1280a3049408885ff00a2056c06d412586864fc4088cc6907ee0ec45b280f9000e2c445098511001e063447c83bb151d04360e0908502a9042e1de8ba9000e2c4408591750c2a2d9494e80fe821731bc1db8b65077a2ea40038b11079e03fe1aa83fb20c20e6416783c3151d00a60148b6481c34eac8304029805202261fb80f880532a3c0d88ba9078202245888c6f06aa4184014821707f502263918a8f07260f04588835520c20ef45d4821101120fea06bcc6b18220e4c0d880d701c2130423040e1800e2c443f784331f4646b206bcc6b18221504007818d01c242d406b40e18866038404f80d681c307140df4029951e30445d483cd07960f1c4b687330d5a409c635876925fa00a42a2853b01c100a6193802880872a3c63580ff14260edc5b283bd008503fe0038b11185e188c0d8813d01fe01e41d88b6500ea003c17e861518d2060c19640ff985e001c588813d151e31ac0dd818901fe0ec45b28075020f215400740ffa2762ea207cc3bd175103b629c918281c7160420a85a720122c42021c0431751037e0038b10819b2ea40668a132276035e0118a8e819b001c5888c591232449461783c723ca2a3c1e180cb94263dac1da8b64816f106c00740b1942601e480d8b6480c700ec04880b1002a04a403180978076193404b9164816300ec04dc1130c9a02c204bc26304da09cc32490ff01be039a01dc1ff0075023e82c8089859e4d82035c19304c100ee01d804d201e00ec00a804d00d64afc08f406b876e03547e085c5025230c40358b4c8077005401d81e7026200ec0448015045a0d347e085c50d9630b201dce9f007500060c6800081130ef406b803b877200ec0988715002a2c3c811808f1626171c00d83bd05360ec44d3800f02de2aa201dc131077200541dd803b0b8e171400d8aed077a141c04d912a80770ee4098808f162601bc07640118d5e03ea007c011001e00ec08983c3076e039a007c0070112003c6238afd012e4a9c53f400f801e3e2c01d400f80760224341800715f202dc5cc86890016003a044c007016e00ec04481ef1571022601d80110196076404440cb8076001c06581ef15f9032e1ea803b00220f0c00381ef23ca28a2062c64902f647a40f4806880cf192495191bd045e4484131810a8077008c0038aff00ce301401d8c491502095c1b583710e0a04d43318433087e16b460e40af84ae02ae8cb8662813b10cc21d85b7002900ee04b8a8100762d6404e8c4f016e010c5cd409d80220edc540895300222d6428e92a3011202bc7518c4c80cf00440338723013a313c05582af189102de1de8010813b004404e8c49076e2d64951824d000e418457f409d80ce02dc3428015012e2a0401d8b5904163134327809c816f00441e180e2812f0f0c008408d8d5a50a2033c067012e313a033c08d001e019c6248685000e040457f406780ce310405b800f00220f0c0a583bd15024aac5cd40b780ce003c6208097189e151c0be808900220f0c1de8a811736479497e83030c59025e00883b70786097c04440678112254c0024043864e508201dc3b70023004401d8097140602dc1a98e37183a313c033800b0085030629f8014816f001c01d8afe812f00ec0038aff00ce025c1588088812f4d1c008406780ce00ec5cd4081887a005201dc09703de00ec06a80890022001c0338ab900aa2be40488afd07aa47949ea8a288077015400380110e2a00ec57c809101962bf201dc0971886035a008c01100ce02045cb8b9b022602dc5cc803b0046291205bc067000e2ae44e29147019a03bc17680c08103001c0408c410036028c04b4081802203e40628a03040e02045ac800715fe019c1da8a8107fa02dc0c8813d183a034476f40f9818a312404680c501022d6407c80071fee2bfa07cc00715fe280c60e83b525962a02062c09702260314176840700290316008811301de022438980c501f248fc4f740f981de451c8649006818b044c00389a3040e004404b80ef1c5e0222040c007002203144d18aff040e044c04b839301024e2404440c5a866418406292a31892095c04640c5802e025c07c825901aa030600a87e30111025e033804c8023001c00880c1012e2bf45008b57189e451c60d9061049a005c06280f99f46351a04bc0c101f203fc033800f012e2e6a07fc0c101f2019c0038ab9138a2e6c8a38713023e032c02a8b9881f3004406080ff136e041c1e7802301f22632083c011018203fc0078097140503fe10380ff001e113c89d808c81ff081c9c4913b004628e2060c0c1187e015462040c180ce2e5c003801b13f600440d180c10ae20222060c111188100460338007020e030462780ff00210306033800701822ae45cd8b97228e01340f0811e818303041ea810d200e3102086c067000e01348e981ef003503060078067024a04340268c4918821a142a386ef064e0302092c0070d962bfa086c089021a04460f080d4821b310410383b50ed22a02083c067000e268c50180ff83de013207cc06723ca2712060c3b51501025e2e386e480cf) (ReplayFast.packedGroup 6 0x3457940ef801a2eb2074c00d1869038e0068c7081bf003462f40db801a29e206bc00d152d03560068a8881a7003452540d1801a2a52067c00d153503360068c60819700345d940c5801a31d205ac00d16dd026e0068c3c812f00345b4408b801a2d1a042c00d147901e60068b6a80e300345a84069801a2322033c00d163d018e00689ce80c300344de405f801a287a02ec00d1465016e0068c7280b300344d64053801a27da028c00d187100de0068c351c52285a019c023001a001c07d8a950066000412b83b1035900ce1de800d0762001c07d8033048641ac5b44033801a0ec44bc80330122042462f80151886003450b8a9516d2304c04f853d216a10cc0fb91a5035e003a019c00d142e2a546388c43182603a462f854b04b9005e0068037175a045c0068017000e03ec50b83930066008c0928a94806f003400380fb002e285c01b8e51186900de006891918be008c006800701f62a54026800d006e2a52026c00d06a64c1c000403b8ba2003a01bc00d002e285c103800701f6022489d824301a231c2019c00d000e03ec00b8a171ed630d200bc00d002e25e428e4017801a0ef45d683b70556003463891e507862a52008c00d163e004410d400d802e0034030809b001900ae30a800e804b160c0074017a01e003601180170146003200bc0d5006e00945398c31002e2e3401d83d5005601c48f28c2c8057009401b8017171a035461883d505ca0b2200bc037004a0ec45a6800d0076005c835813500a1005e01d8391010a001c015813b248605742298016804b00941db8025006600ec3b1805307de014c06a8037009a1864089800700ba017a029c0d5006e013430c803b006600945488bab0ec64794636404d877a0092019c033009a3f02028c0852869013601d8135006e0094006805b010a00aca1a817f1056057c8cd402581aa001c01b8025009a4604028404d809a00948bf404d826a00ec0268035810a17ba012c5c5002a00cc09a8024806748d40064025810a00ac0c3839100990036019800d0e26009401b82bb006a001c38f871d0b8a0054119813b002d00d6019802507760132012d3d5000e00d400d803300a6005c12680790c920034890843321ae009201ac03300a6005c12680790c9a1924006871301aa001c04880350e3a1a2402c80150866034c22380250116018c033800f02f607ac75882bf231e04d4356929f0bda1524099847e80cf06949db40638e26001c38e8059086600d4344801504c607d4326806700d202d411284c109ea1b8424e929e80a701e4006800700c6020c029803480f304b4006c1131f82035401b80f10c92001c4528145001900ce06a8007012e0f0c01988a500f2044c7e0800d2546020c89080d3088e066c1db80c480f3001c06a803315ea025c00380cb003500ce0038079006a0f0c0198a27077a047c19387828067025c03c8033025a001c01a83ef07861a2400a83b700cd00ce06680970c0604b49ac8de303ea0794019875a812f01e406a83bd006e001c55e80f1006a0f540a083ee80f301e40678763012d033e06a803700f2024409680f080f30ef406a803700f20aec07880cd800e435c00d4079878601e2065c5c30f25032607e80ce80b7035401b805a80c73be40314079822619240778063237a01e2058d45f001d022e116819480e746b4007403782a600da02ac5e3001d00de0988037254e0154058403780e6015432c80b11f161a0c045803680e7070c039405580aa196401d876300e502d65128ab51542110457340b183ba3e2a045c2b1254e292203cd165076e02d2012cad91342009451340518c4a2c4a015c051005608b4026402b80a200ac030c03b221a005c011804d077204ea015c05100aa001c07a829d00a2015400380f5005620a48a38934805700ec0428051009a0e4411482190912120ca0a9243023a040c01588b71eba36cc7b082bd1a290146110803b0446059c80780d503fa0edc30c83fd10563f02021c439002900a611e85bb26f604f432582428003018450980df00f2284c014805116ca010c5d4808b0002003a045ca1301162a3c0148043175241b429c80512376118421984fd216a3042045c04307762ea2014c02900a20184045800f14262d9406f877b01be01e602880db16c9018602180f880a34b1c021c0df008607f403c80e3185e01445098061069a0332021c0511426038c617813d021a010a03cc0511426038c617813d00462a3c1fb8c5900f20222030c02918de002c6354051876e010e01483f704222d9407f802918de15c450940298052403c028806100f2284c0148043182231645d48007162202c401184b9151e032404483e523e902c60288061142631645d480b104de31aa014c007162230bc01480cb185e0f0c014c04301ae284c1db802881af001c58880431822018462c80511752012454740cda39610cc9a5822a80c325c4002404392e200144b880430216018488685832376099492f801d0bce1a82030cc2f00a2042c03c8a13000e2c440ba88548087010c1db8007162201445d48c59142601e40308c2f027a022454783b5008502c602880cc8113421475d406180a201e4509800716222ea40119195151e04d41524043801e01440038b1116ca010c50980790162018409a9195185d010e62c8971201e0f0c28e804280a302241d88b6500a2)))) (q (q (ReplayFast.packedGroup 6 0x5bc1db80e50e521ab41de91db01f1039601180e500b906de02e872b01cb1c0407281b581ce00220d4c3c703521ddc07c41a980220f3c1db80f481ff062407f874d01e901f68b2824d226e01f48fc419d80c204f4038411b8086046a0cdc5810e9d05fe1ea80f882fb04a400b836a82e30ac4069412b835a04140e541238af2041406d411b835a4a5208ac4c90011031606280cb02ba479202ac0550109043e12680071ada10cc8728001087e005a080c0810001015604f808a805f35e402a83bd000e029c1d8802f01ea0ef400383df0e2e4c4c0b7402f877a001c02a80a707620ef409e80610236001c1dd8183005e3a8c004402f877a001c08d83bb030600bc1ef922b0e2e0a8c39486ad27e600040408257058e198a053c067027a017a02ac3b102360ef400383bb030635e404d80f100a6015418e807120ce06dc16e824d04ae0236951800080ab35e4003811b01e20ef41d8807106aa078c1e383bb0306026c903800921f200d6151808d285500be09a8034805b19143319253034a05d2010c1010bcd007e0f88021089a011400f8115021e13c4131802c803f007c010845b08aa191c2b78527083100860008021034a0114214875f04fe173a010c01f000e00040118175000e3d8c10d401f805e0114010801f0d3900be02a8007005e029c09186470589048e02a802f014e001c1628de700aa00bc0228091089a4a8c83e856d0ab2043c170812b02fd029e2c08045014e113432382e2814f16040148045014e43dc233847902e218ac3a080bf1bce1b242819301024606748454123874a066a072c0010c8a198c9038184805f1124022802f04fe1a72017c5810892403c0038045005e179c0c7804508b6112401785150de2160400383bb0722015c14c402f808a00bc34e408782fa033a02ac455221a008c22b84b1080a001c00085670aaa111429c80450866061c2d38055116e039413f842880ab066c02a8123010e0a041b1418785fe43fc00486450cc64b6400b4025804a169a0b2c187062a066c02a802f0f4502760948091000202740b2416f80224aa407c404f80ce1c5c39481bd02de0ec407a4011809e06ec00881a90435004601480671c5e008c02780910002004403d812903fa0f5c04b847509f50046027801104364b240fe86d308050046027802300ba00440df80278d5a4c3439b40118046017419386df004e013c02c81bf0022023415182d9036a1da20dfd2fd0a7245bc3b441bd8d5a00440c3914c804f013c013821b035206ee0fe863a8353008c3b4805c804f013c1fb802300b24b242ae81fd037a06ec04c81350a1213041e2802722ae4654078404f80b2006c02780f5037e07146cb8135038e08dc014806703a617c491485d7035203c20e9c02701260152013c187004d071e00d8059004644ec02e41c580b2006c011805d102a04a20e1c187016106fe0c481bf0383024c00741bf8046017402c801b040e06fc3b4821a837f0164103802900ce17d47ee404f80b2006c103802300ba013c9c48066809f0e4c00d8207005203bc10d812922e60c9c02783951029005624d8014837312a400a41af8a8e00520d6c5c1002906963428014833b1734310400f8bca003a0cdc5e9001d064e2f5800e830f136c00741278c06003a080c1a5001d03fe0ce800e8127162400740878126021a07dc2fd001d03be07782cd084d03be07a800901de1ab40088733078e0d6490340ef859a05ec004821b01ea03a400d9309000203bc1968ef90bda00546a2902081df4c24621800081d3019c0048ea301e9038e98482d701c34a44000401980520062044c129022e0444092818701110346081820701a5025e21d801480b746d40a9404b877a016201bc0f500ba00ce64b80f8805314740258349063a409c1e383fb0281005e094825702590026011803301de034401b80e301c203fc004800103720a52004c0e101fe002409380d1006603bc01b80e3064e00a400b83f10719005e07080ff0012049c068803301de00dc0718327002a14fc1c692f92169002601980ef002e016c00480ff01d20f3c04b40e9806e038c01980ef23ca0342004c007005200dc07180d1006603bc07d81b90012000206fc101000100de01980ef01c203fc068803701be081c00b8e2f00b500de014809100023fdc14a4029800e03ec01b80d1002e00cc0c980ff00b603bc2b88028806f03a40c980ff000e03ec01b91cb2596093421981958cde00020c9c3c301c3034404b8017006603bc02d83cf07f6001c07080fa812f0edc04b4029876a025a006c00d0051064600694408003003400040ad801a02b20c2c00d030905860068160820b003408240d9801a036203dc00d00f5061e006824e815300340544183801a08f20bec00d060100c6006803082f700349bd4175801a4d0a0acc00d02b1059e0068e3e82cb0034a294041801a01020b1c00d044d057e00685ba80ef003403b415d801a08520adc00d102105560068cd082a700344504151801a22720a7c00d105d052e0068834828b00344be4141801a23a209bc00d165904ce0068ba2826300345d7412f801a3002096c00d14d504a60068ae4824f00346094125801a2e1a08ec00d1829045e0068c0a822700344904111801a27aa086c00d1415042e0068a1a820700344ca40ff801a285a07cc00d158503d60068aae81e3) (ReplayFast.packedGroup 6 0x131430085770fb2064c3ac818911f20282010c1070056062494e9064800b00a40988029000a008c06b40058062001c01481470435000e0148003028a001406640038076000c0048025016e4f5400080450786001c094803120d600540104025800e00c400d9061049a02340208007003600c4830906b022e00ec00180090c8a197402a802507860642012c13500490156264817325b10106003801b00624184001800901c2494c00a80408077000c0188393000e00ec02a813301aa015c19380012522058202ac0310012016c039812d20d6005409a80b70992048c0ac8fc5044606240e8809900a901ce02d80b7001200c4156916126fe0f1c3c38fc70d32044c09284cb079645b43b482552531016e00380f9016e002409484c900620e4c0bd805d0d323c448f2403b80e6000c02d800900620354003801b06aa00ec87740738006016c06a811700db00242648031055a396c7e387030d5a0e5a02dc031000e002405b805b055a01b409483bd03560162036c031005e41aa034c3bd0221016e0178031000e41ac02e4057803648bc06a4003804600c402b805b1af20354027805700b635e41de801501aa045c086809f0322000a02dc0070172006a02bc057006200de003803701f1015e05c80d50266015c000825707563ed202bc1cd0063008c00b803080ab175427b85ed08e9000e00386490a2e000a018c0230052001c03c808b01ea021402b8055034600c4030805b009900c61de803080b701f408a91368063001c07a8023011600a402a8079010a068c2a08057026e44ec8f292fd00c20f1c35692a70002016c08d803080b71e2406181230012029439c405580ae022c0118085000e01a4014807900b6018402a806d00e604240c2838d064e01fc09b4073818242d427b8433012e130426480010012440c05d8791231d01b6011805b000e03d40ce807100c203d40878e2880b7008c042802900f20ef4475813680af022c011808500ae016a035c24d2546061202bc029016e01e40d18541077a04dc8f292fd078e015a02dc00701ea008c0458029016e01e404281a300c209742199235026a01cc0ce40578d5a00ac39c40458992425201ec43f02321fba018c01500e100760118017876e005c00a801d002e0d4c8da930701c10086097813d0221007e053809a803b056491a4017800e0ec402c805d01f2004407b80290c16086c89d801a802b16048c580070046016c0108015000206940228581003a00241298017232a099492f81350bee039c0a64017800e160402d80230042005402b80170002069480782930062086c08e817501ae042c135809f003e364c0dc8d9480631af405f806c803b0074011805b0002008400a81a501ae00a4067800700ba16042d2801f1c9e05c200ec00700b600040108015034a16042d2801f267a086c0148e4f201e016c0008645000e198c12b80f6802f0e442c0801724be09942d29195002a011480781570292179c0c740178042016c18340158046005402d858100d500560118021002a005c29c8007003a41b401880d7035e0352018c05b000e008400a80170a72007483680df003606bc10d401d80b600042a5900f24a60024011801d232a246409a80010cbe1bf491a8152803b016c00b900f002a14e4010858102c644ac13280e5232a00c492f801d1d6e075c043803c802f16048c580150a72001c011801700b61994000401780b60004010807b002e025c9298775001101ee02d802122561124219801d00b6160492f8155010e03ba00ac007002a016c000858100f60594895843309fa494c09d8009123202543278761240a1aa20b2c07b002a016c000912b086613f492990ff001104ee010922d0ec244ac219919500b60004929800903ae1aa41239256824301bc00440f780ce1c5c0a9407b80f603dc094407ba25610cc80780f7004601ec27d40f780b644ac2199195026a411400040ef80b6000492981b4810f17dc0c0403d8002494c00481650cca021c485805f016a48cc0334015802a001c01e80e580b6008c0149195026a0084895801d0866160492f800124a6002475b8761083a0d8407780e4807b008402d8015225600742c0925f201e09948ca81211d6e1d847b3817725ca05e47738ecd1c8e34fc07b803d217e1d2c3b7827f0b72437c2f383ed1e021db41c08e8682430e447b340878002021c12b818507be019a00ac05b004246548958fab04923e6c00a82091a7d01b602d80210335016e8ca912b089a05240ab92a3049a016c2ac4021a7ba4654003848d0b0242b40fc813b00da120c8078001221a008c014812102d205ac259919f25da11ec25d85390aaa22dc2198187217a09a401081a682a7019c07c817f2626004209dc581232a1054856816b03e205b424193dd004604ec97582a10852062c1d884b4829b00040ba8fa1043503be63f906b0109013e9178000806f0e4c1fb8427006e0022013c027009d0396072805c809f086c02e8067009e110407c404f80ce0ef402c83df009d009e02e839302a603bc013819701f1009e02e839301de182c10d802719420dfc004403380ba0e4c077821b02a600cc2f687310e6a1ab418d816f077a073c07c9355029900ce621805d072603bc05b8123035213041c180091af200ca0d4c5d5016d039648c80ee806b00d4915409d80ce13ac04e80910352)) (q (ReplayFast.packedGroup 6 0x1ac002c355000a0db4008800b005e0642002c01106ce0014004801f20d5002600983df0035001600583bb004200142f6800b0006004400986230dbe048c2eb85d5081a13040a78103001a0f1c1ca819f0e661ab400780010032002434b84cb01c6190c06491bd025618ba00cc391017a020c20b85bf0366050a007c6ad26121b3c004400d86aa43e490382a30a420022002c00b000600441aa87310e6a0f1c83280190002008c002818d0206481c0758008800b0044832818921f2188c1c98367038602c40078009001a057c218857726fe00142ce401980320eec00540198e6a0f1c87c82a30032509c004401980221cd41e39065031243e439886ad07260d9c3478645016640dc006815f0206130403a80b08027004c1c8800a8027007400c801100260934015401d80160eec00b401380160eec00b800b002601bc003800b00260eec00480f50052019c751805c8033004c005860f2546000400e808100320094017822d0c763ac4093402580020204003800b00260eec6a281cb04ae479c090401d8026002c1dd8017077a001c00080f101b6014c038803f02410066009800b0c1e4a8c000808107760ef400383490b42060c26c859b008e095c12886ff0e0e15ec2be815101ba0a643b882792819004e00583b1046e01e4028802500230ef4005c007001600740c7400b876e004c0ae8011006200641e18037005a004400c803100260f0c0ae80370016031406740378262006c065401380620064008801302620f0c016c14701ad004e0188019005a047c1e180db1f6e4a9c0af8013000100b6016803d00320134016803100320d4c01b80090006020c01c824d017610cc9a28b77252a03ea01cc01920c200c201bc14100060f0c06988f9240e0ab40c483c7006e00049518289049a0b6c04c81c90332087c2b9403784ae092c650402d80320d9c0188011006e0f0c1e491b5246a0ff4a10824d026a07f418e80a300024c9c040802c806f0ffc004403180320d9c1e1808500d646d200cc019076e001c07a4019800e006200dc7170e521ab4357922b00ca002200cc02301f2004410d83c923ca0172008c029000e00ec008801900ce006c01883b701ea04e494480ff006d00c600d802300ce016400b873d01e9006600c906100320e4c014815d004600ec008906521f241ac1fe83fb059e033c06a81390fe6466a00cc03b005200641db80308033008c00b801900e2472c0304031856202d2008c03b000e00a4008809b01e200c406d83b500e20f0c01c40318022001c07880910002006405740118076006400380290062019c00e80f5079e0104094855d0052019c07a83cf004602440db85ed26ce0042020c0290046019c048809d0bda06da018c0910002006401480310082472c830805f04ae0f0c0674041807600c41c9862300321b7c1e780430bfa0624022813d00960102022c59f1d6215dc37f9313001d010e04880010c461b7c0d8906104ae01061aa938920b217f49b080fd03aa0bd41978213041900c60488001003201041db83c3010a024401840418032001c8e580ab00c2095c1da80a8807700ec0488001003a04dc00380f9023e3dac830806304ae00f201dc0290196007409b813307be04e487a85b3012606242f6800e806302bc0004019800e006407c803101a60ed409b803b003200c401ec3c301a500c600c800701f210cc01883b7026e00f48304031800e006407c82cd023e018c7b58017026d0066219800700620edc00c80f10786036c038804f015a19ba00cc0310866010400c8043087e46dc0004043800e144c094401981020064000404180620f0c01480410562033a020c433236a00f61268257032900c6011803d008210cc0218007008a00c40248081035a0004337824d1de6005c09e804a806300a400b80308093001c0218045002e144c025813d00920222025c02900be01840158355011d011602c8011040e17b4317863101da06b2020c0410079010e003801b032241ac00b81a2808310cc048934b020100f601180070052026c02980f10ae2005c03840398ae2014a01bc5ed038100c604280d301aa033c0689388805741840ce8370800b46f40e54003800a0eec00140259ed6042a001c007002a000c09480f100ba0094004837f000a001c00a80f1006217b40159013031a012a012c031055a0cb42f691d90055000e0188037007a002400182ad056600ac1964003807a00240018039006e06c401880150c4600a4391812d01b601dc0ac802500ea024c01592b6807b00c400a803706aa00f471b80da807b00c400a8355020a04f41888257018e000201cc029006e00540d8816720d600c201bc005007200dc0344039800a00a41de810a806f00c400a8003000a150401b80530206052c1c880410012068401c85bf078e41940c4810702360cec01e404180621a3c9bf83c700da010201bc3bd000b00540028125006e00c41c98fb70046036201bc005006e00c41aa800720c209348b28001004605f201ec57906223ac471d824d0866000402280bb0011001600281050046036a002c031000600dc830824d008600142a08045007a0022022d2d9086610fc0ca403d839a00f400040438062008401b404180561cd201dc15b20d500de0188023006d009608d81ad00864c3c4b285a11b861fbc27d859b03b603cc2f6813f0982) (q (ReplayFast.packedGroup 1 0xcc01380008013008c00b8023000e001407a805d01d200d4033400580160024002801d07760212004c2cd002e00240028071002238a4030400986ce) (ReplayFast.packedGroup 0 0x54011800500261b7c00380090006000400b80f48003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34918 : (runProg 6 (evenMask 217) (s34918,get4 s34918 0) p34918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h107 h108 h115 h116
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u43 := (R u107 Z2189 107)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u124 := (R (R (R (R (R Z3118 u108 108) u116 116) u122 122) u123 123) u128 128)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3958,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z768,Z5033,Z768,Z768⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z5715 u124 124),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R Z2427 u43 43),(R Z7159 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4272,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u115 (R u84 Z950 84) 115),(R Z5290 u124 124),(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,⟨(R u115 Z1797 115),(R Z6721 u28 28),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R (R u115 Z2665 115) u123 123),Z7362,(R (R u115 Z2665 115) u123 123),(R (R u115 Z2665 115) u123 123)⟩⟩,⟨⟨(R u7 Z344 7),Z4500,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z5396,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,Z6836,Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R Z7625 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4728,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u27 Z1358 27),Z5597,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6934,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3446,(R Z7789 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),Z5195,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1680 u161 161),Z5768,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2451,(R Z7238 u28 28),Z2451,Z2451⟩⟩,⟨⟨Z268,(R Z4308 u124 124),Z268,Z268⟩,⟨(R (R u84 Z1022 84) u116 116),Z5329,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1831,Z6755,Z1831,Z1831⟩,⟨Z2764,(R Z7419 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z415 65),(R Z4545 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1186,Z5509,Z1186,Z1186⟩,⟨(R u7 Z1996 7),(R Z6852 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7655,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z638,Z4942,Z638,Z638⟩,⟨(R u94 Z1475 94),Z5635,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6973,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3517,(R Z7830 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4203,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z5236,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,(R Z5821 u124 124),Z1732,Z1732⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7276 u116 116),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4408,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1067,Z5349,Z1067,Z1067⟩,⟨Z1871,Z6786,Z1871,Z1871⟩,⟨Z2854,(R Z7464 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R Z461 u12 12),(R Z4583 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1222,Z5531,Z1222,Z1222⟩,⟨Z2044,(R Z6878 u108 108),Z2044,Z2044⟩,⟨Z3321,(R Z7701 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4979,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5661 u124 124),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2253,(R Z7018 u108 108),Z2253,Z2253⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4241,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),Z5260,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1758,(R Z5850 u124 124),Z1758,Z1758⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7314,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z327 71),Z4456,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1104 94),Z5369,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1919,Z6811,Z1919,Z1919⟩,⟨Z2884,Z7531,Z2884,Z2884⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4666 u124 124),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u121 Z1279 121),Z5571,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2072,Z6896,Z2072,Z2072⟩,⟨Z3385,(R (R Z7757 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),Z5001,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1583,Z5689,Z1583,Z1583⟩,⟨Z2336,Z7070,Z2336,Z2336⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4058,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z778,Z5039,Z778,Z778⟩,⟨(R u94 Z1635 94),Z5735,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u107 Z2432 107),Z7181,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4286,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5296 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1818,(R Z6727 u108 108),Z1818,Z1818⟩,⟨Z2683,Z7370,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z364 71),(R Z4505 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z5401 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6840 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7634,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z599,Z4925,Z599,Z599⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),Z5609,(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6940,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3470,(R Z7799 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4100,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z801 76),Z5200,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1695 65),Z5773,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,(R Z7250 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z272,Z4372,Z272,Z272⟩,⟨Z1028,Z5334,Z1028,Z1028⟩,⟨Z1835,Z6764,Z1835,Z1835⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7430 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4558,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,Z5515,Z1198,Z1198⟩,⟨(R u71 Z2012 71),(R Z6861 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7671 u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z647,Z4948,Z647,Z647⟩,⟨Z1484,(R Z5641 u124 124),Z1484,Z1484⟩,⟨(R (R Z2186 u108 108) u122 122),Z6986,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3524,(R (R Z7838 u108 108) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4210,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z5244,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R Z5826 u124 124),Z1743,Z1743⟩,⟨(R u121 Z2538 121),(R Z7287 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4416 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1074,Z5353,Z1074,Z1074⟩,⟨Z1879,Z6795,Z1879,Z1879⟩,⟨(R u115 Z2858 115),Z7474,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨(R u76 Z470 76),Z4625,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1226 84),Z5543,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2052,Z6884,Z2052,Z2052⟩,⟨Z3326,(R Z7716 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u94 Z684 94),Z4985,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u27 Z1554 27),Z5666,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z7025 u116 116),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4248 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),Z5265,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1762,(R Z5858 u124 124),Z1762,Z1762⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7328 u108 108),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4464 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1113 94),Z5374,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1923,Z6818,Z1923,Z1923⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7561 u108 108),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z573 76),Z4683,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1296,(R Z5582 u124 124),Z1296,Z1296⟩,⟨Z2076,Z6900,Z2076,Z2076⟩,⟨Z3412,(R (R Z7763 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z733 71),Z5009,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1595,Z5694,Z1595,Z1595⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7078 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4068,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z783 u12 12),Z5044,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u94 Z1644 94),(R Z5741 u124 124),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2437,(R Z7198 u108 108),Z2437,Z2437⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4292,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),Z5302,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1822,Z6741,Z1822,Z1822⟩,⟨Z2735,(R Z7379 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z368 71),Z4516,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),(R Z5406 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7646 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z618,Z4931,Z618,Z618⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5614,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u121 Z2128 121),Z6953,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3489,(R Z7808 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4114 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,Z5205,Z808,Z808⟩,⟨(R u65 Z1704 65),Z5778,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7258,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z294,Z4382,Z294,Z294⟩,⟨Z1041,Z5339,Z1041,Z1041⟩,⟨Z1845,Z6768,Z1845,Z1845⟩,⟨Z2828,(R Z7446 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z431 65),Z4565,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),Z5521,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2019 71),Z6866,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7682 u108 108),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z652,Z4966,Z652,Z652⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5651,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u107 Z2228 107),(R (R Z6997 u28 28) u108 108),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3548,(R (R Z7851 u108 108) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4224,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z871,Z5250,Z871,Z871⟩,⟨Z1750,Z5836,Z1750,Z1750⟩,⟨(R u121 (R u115 Z2547 115) 121),Z7298,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4424,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,Z5359,Z1079,Z1079⟩,⟨Z1898,Z6800,Z1898,Z1898⟩,⟨(R u115 Z2863 115),Z7494,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4643 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1235,(R Z5549 u124 124),Z1235,Z1235⟩,⟨Z2059,Z6888,Z2059,Z2059⟩,⟨Z3355,(R Z7733 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z700 u110 110),Z4990,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u27 Z1558 27),Z5671,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2310,(R Z7049 u108 108),Z2310,Z2310⟩,Z3727⟩⟩,⟨⟨⟨Z141,Z4259,Z141,Z141⟩,⟨(R u84 Z905 84),Z5270,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1787 u43 43),(R Z5869 u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u115 Z2651 115),(R Z7343 u28 28),(R u115 Z2651 115),(R u115 Z2651 115)⟩⟩,⟨⟨(R u7 Z335 7),Z4472,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1125 u118 118),Z5379,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1931,Z6823,Z1931,Z1931⟩,⟨Z2914,(R Z7608 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z578 76),(R Z4688 u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5587,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2080,Z6917,Z2080,Z2080⟩,⟨Z3424,Z7771,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),Z5015,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1603,Z5702,Z1603,Z1603⟩,⟨Z2404,(R Z7124 u108 108),Z2404,Z2404⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z790 76),Z5053,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1659,Z5762,Z1659,Z1659⟩,⟨Z2441,(R Z7223 u108 108),Z2441,Z2441⟩⟩,⟨⟨Z247,Z4303,Z247,Z247⟩,⟨(R (R u84 Z1018 84) u116 116),Z5311,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1826,(R Z6746 u116 116),Z1826,Z1826⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7393 u108 108) u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z387,Z4540,Z387,Z387⟩,⟨(R u71 Z1174 71),Z5414,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),Z6848,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3079,(R Z7651 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z626,Z4938,Z626,Z626⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5626,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2151,Z6965,Z2151,Z2151⟩,⟨Z3501,(R Z7823 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4191,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z5227,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5786 u124 124),Z1723,Z1723⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7268 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨Z298,Z4394,Z298,Z298⟩,⟨Z1053,Z5344,Z1053,Z1053⟩,⟨(R Z1867 u116 116),(R Z6775 u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2848 u51 51),(R (R Z7451 u28 28) u116 116),(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨Z450,Z4579,Z450,Z450⟩,⟨(R u84 Z1215 84),Z5526,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2030,(R Z6870 u108 108),Z2030,Z2030⟩,⟨(R (R Z3263 u123 123) u125 125),(R (R Z7695 u28 28) u116 116),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨Z663,Z4972,Z663,Z663⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5656,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z7003,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4228,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z884,Z5255,Z884,Z884⟩,⟨Z1754,(R Z5841 u124 124),Z1754,Z1754⟩,⟨Z2560,Z7308,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z322 71),Z4442,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5363,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1903,Z6805,Z1903,Z1903⟩,⟨(R u115 Z2868 115),Z7513,(R u115 Z2868 115),(R u115 Z2868 115)⟩⟩,⟨⟨Z484,Z4651,Z484,Z484⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5564 u124 124),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2067,Z6892,Z2067,Z2067⟩,⟨Z3373,(R (R Z7744 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),Z4995,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1563,Z5684,Z1563,Z1563⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7059,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3752⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4264,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z917,(R Z5275 u124 124),Z917,Z917⟩,⟨(R (R Z1791 u43 43) u51 51),Z6715,(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨(R (R (R u115 Z2660 115) u116 116) u123 123),(R Z7355 u28 28),(R (R (R u115 Z2660 115) u116 116) u123 123),(R (R (R u115 Z2660 115) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z340 7),Z4486,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z5391,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6830,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7616 u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4716 u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u94 Z1326 94),Z5592,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u57 Z2089 57),Z6923,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3430,(R Z7778 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z749 71),Z5020,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,Z5706,Z1614,Z1614⟩,⟨(R Z2423 u43 43),(R Z7148 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3966 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z772,(R Z5034 u124 124),Z772,Z772⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5716,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2428 107),(R (R Z7168 u108 108) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u84 Z186 84),Z4276,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z997 84),Z5291,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u115 (R u107 Z1799 107) 115),Z6722,(R u115 (R u107 Z1799 107) 115),(R u115 (R u107 Z1799 107) 115)⟩,⟨Z2677,(R Z7366 u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z361 71),Z4501,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z5397,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,(R Z6837 u116 116),Z1963,Z1963⟩,⟨(R u57 Z2945 57),(R Z7627 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4732 u124 124),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u27 Z1360 27),Z5598,(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨(R u121 Z2115 121),(R Z6936 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3447,(R Z7791 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z797 76),Z5196,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1689 65),Z5770,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z7239,Z2454,Z2454⟩⟩,⟨⟨Z269,Z4311,Z269,Z269⟩,⟨Z1023,Z5330,Z1023,Z1023⟩,⟨Z1832,Z6757,Z1832,Z1832⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7424 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4547 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1191,Z5511,Z1191,Z1191⟩,⟨(R u7 Z1997 7),(R Z6854 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3211,(R Z7656 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z641,Z4944,Z641,Z641⟩,⟨(R u94 Z1476 94),(R Z5636 u124 124),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2171,Z6976,Z2171,Z2171⟩,⟨Z3519,(R Z7832 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4204,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z5237,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1739,Z5822,Z1739,Z1739⟩,⟨Z2507,(R Z7279 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z309 7),Z4411,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1070,(R Z5350 u124 124),Z1070,Z1070⟩,⟨Z1873,(R Z6789 u108 108),Z1873,Z1873⟩,⟨Z2855,Z7469,Z2855,Z2855⟩⟩,⟨⟨(R Z462 u12 12),(R Z4584 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1223,Z5532,Z1223,Z1223⟩,⟨Z2045,(R (R Z6879 u108 108) u116 116),Z2045,Z2045⟩,⟨Z3322,Z7704,Z3322,Z3322⟩⟩,⟨⟨Z679,Z4981,Z679,Z679⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5662,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2254,(R Z7020 u116 116),Z2254,Z2254⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4243,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),Z5261,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1759,Z5851,Z1759,Z1759⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7316 u108 108),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z328 71),Z4459,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1107 94),Z5370,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1920,(R Z6814 u108 108),Z1920,Z1920⟩,⟨Z2885,(R Z7535 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4668 u124 124),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u121 Z1280 121),Z5574,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2073,(R Z6897 u108 108),Z2073,Z2073⟩,⟨Z3386,(R Z7758 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),Z5002,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1588,Z5690,Z1588,Z1588⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7072 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4059,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z779 u12 12),(R Z5040 u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1637,(R Z5736 u124 124),Z1637,Z1637⟩,⟨(R u107 Z2433 107),(R Z7184 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4287,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),Z5297,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1819,Z6728,Z1819,Z1819⟩,⟨(R (R Z2689 u20 20) u51 51),(R Z7373 u108 108),(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4506 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z5402,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6841 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),Z7637,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z603,Z4927,Z603,Z603⟩,⟨(R (R (R u27 Z1365 27) u28 28) u155 155),Z5610,(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R (R u27 Z1365 27) u28 28) u155 155)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6942 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3471,(R Z7801 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4108,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z802 76),Z5201,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1698 65),Z5775,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,(R Z7251 u28 28),Z2472,Z2472⟩⟩,⟨⟨Z288,Z4374,Z288,Z288⟩,⟨Z1030,Z5336,Z1030,Z1030⟩,⟨Z1836,Z6765,Z1836,Z1836⟩,⟨(R Z2771 u125 125),Z7437,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4560,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1202,Z5518,Z1202,Z1202⟩,⟨(R u71 Z2013 71),Z6863,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7672,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z649,Z4949,Z649,Z649⟩,⟨Z1485,Z5642,Z1485,Z1485⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6988 u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3545,(R (R Z7844 u108 108) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4212,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,(R Z5245 u124 124),Z859,Z859⟩,⟨Z1744,Z5827,Z1744,Z1744⟩,⟨(R u121 Z2541 121),(R (R Z7288 u108 108) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4419,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1075,Z5355,Z1075,Z1075⟩,⟨Z1885,(R Z6796 u28 28),Z1885,Z1885⟩,⟨Z2859,(R Z7475 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z473,Z4628,Z473,Z473⟩,⟨(R u84 Z1227 84),Z5544,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2053,Z6885,Z2053,Z2053⟩,⟨Z3351,(R Z7719 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u94 Z686 94),Z4987,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1555,Z5668,Z1555,Z1555⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z7031 u108 108),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4251,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R Z5266 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1763,(R Z5860 u124 124),Z1763,Z1763⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7333 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4468,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5375,Z1114,Z1114⟩,⟨Z1924,(R Z6819 u28 28),Z1924,Z1924⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7562 u108 108) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z574 76),Z4684,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5584 u124 124),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2077,(R Z6907 u28 28),Z2077,Z2077⟩,⟨Z3413,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z736 71),(R Z5010 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1600 u91 91),Z5695,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2347 u125 125),Z7081,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4072,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z784 u12 12),(R Z5045 u124 124),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u94 Z1646 94),(R Z5748 u124 124),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u107 Z2438 107),Z7208,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4298,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1010 84),Z5307,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1823,Z6743,Z1823,Z1823⟩,⟨Z2738,Z7383,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z369 71),Z4524,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z5407,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),(R Z6845 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3019 57),(R Z7647 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z620,Z4934,Z620,Z620⟩,⟨Z1447,(R Z5615 u124 124),Z1447,Z1447⟩,⟨Z2136,Z6954,Z2136,Z2136⟩,⟨Z3495,(R Z7814 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4115 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z5206 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5783,Z1712,Z1712⟩,⟨(R (R Z2479 u64 64) u176 176),(R Z7261 u108 108),(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩⟩,⟨⟨Z295,Z4383,Z295,Z295⟩,⟨Z1044,Z5340,Z1044,Z1044⟩,⟨Z1851,(R Z6769 u28 28),Z1851,Z1851⟩,⟨Z2829,(R Z7447 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z436,Z4567,Z436,Z436⟩,⟨(R u84 Z1209 84),Z5522,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2021 71),(R Z6867 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z7683 u108 108) u116 116),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z653,Z4967,Z653,Z653⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5652 u124 124),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u107 Z2230 107),(R (R Z6999 u28 28) u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4225,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,Z5251,Z873,Z873⟩,⟨Z1751,(R Z5837 u124 124),Z1751,Z1751⟩,⟨(R u121 (R u115 Z2548 115) 121),Z7300,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4428,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,Z5360,Z1082,Z1082⟩,⟨Z1899,(R Z6802 u108 108),Z1899,Z1899⟩,⟨(R u115 Z2864 115),Z7503,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4644 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5550,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2061,Z6889,Z2061,Z2061⟩,⟨Z3357,(R Z7735 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z705,Z4991,Z705,Z705⟩,⟨(R u27 Z1559 27),Z5680,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2313,Z7053,Z2313,Z2313⟩,Z3729⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4260,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z906 84),Z5271,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1788 u51 51),(R Z5871 u124 124),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u115 Z2652 115),Z7344,(R u115 Z2652 115),(R u115 Z2652 115)⟩⟩,⟨⟨(R u7 Z336 7),Z4474,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5380 u124 124),Z1129,Z1129⟩,⟨Z1937,(R Z6825 u108 108),Z1937,Z1937⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7612,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z580 76),Z4691,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u94 Z1319 94),Z5588,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2081,Z6918,Z2081,Z2081⟩,⟨Z3425,(R Z7772 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),Z5017,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u91 91),(R Z5703 u124 124),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2405,(R Z7128 u28 28),Z2405,Z2405⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4082,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z791 76),(R Z5054 u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u1 Z1663 1),Z5765,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2443,(R Z7228 u28 28),Z2443,Z2443⟩⟩,⟨⟨Z261,Z4304,Z261,Z261⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5312 u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1827,Z6748,Z1827,Z1827⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7404,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z389 1),Z4541,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R Z5415 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),Z6849,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7652,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z632,Z4939,Z632,Z632⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5630 u124 124),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6967 u108 108),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3503,(R Z7825 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4192,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z5228,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z5787,Z1724,Z1724⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7273,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4396,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,Z5345,Z1058,Z1058⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6777 u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2850 u51 51),Z7454,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨Z457,Z4580,Z457,Z457⟩,⟨Z1217,Z5528,Z1217,Z1217⟩,⟨Z2033,(R Z6872 u116 116),Z2033,Z2033⟩,⟨Z3317,Z7697,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4976,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5657,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z7005 u108 108),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4231,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z885 u20 20),(R Z5256 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1755,Z5842,Z1755,Z1755⟩,⟨Z2564,Z7309,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z324 71),Z4444,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5365,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1905,Z6807,Z1905,Z1905⟩,⟨(R u115 Z2869 115),Z7516,(R u115 Z2869 115),(R u115 Z2869 115)⟩⟩,⟨⟨Z486,Z4652,Z486,Z486⟩,⟨(R u121 Z1268 121),Z5566,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,Z6893,Z2068,Z2068⟩,⟨Z3375,(R (R Z7750 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),Z4996,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u27 Z1564 27),(R Z5685 u124 124),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7062,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3753⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4265,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u27 Z928 27),Z5276,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u107 Z1793 107),Z6716,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R u115 Z2661 115) u116 116) u123 123),(R Z7356 u28 28),(R (R (R u115 Z2661 115) u116 116) u123 123),(R (R (R u115 Z2661 115) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z341 7),Z4488,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z5393,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6832,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7617,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z589 76),Z4720,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u94 Z1331 94),Z5594,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u57 Z2091 57),Z6925,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3441,(R Z7780 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),Z5029,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5707 u124 124),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2424 u43 43),(R Z7154 u108 108),(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z773,Z5036,Z773,Z773⟩,⟨(R u94 Z1633 94),(R Z5730 u124 124),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2430,(R Z7178 u28 28),Z2430,Z2430⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4284,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z998 84),Z5292,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u115 (R u107 Z1805 107) 115),Z6724,(R u115 (R u107 Z1805 107) 115),(R u115 (R u107 Z1805 107) 115)⟩,⟨Z2678,Z7367,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z362 71),Z4503,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z5399,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6838,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2946 57),(R (R Z7628 u108 108) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4921,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R (R u27 Z1362 27) u28 28) u155 155),Z5605,(R (R (R u27 Z1362 27) u28 28) u155 155),(R (R (R u27 Z1362 27) u28 28) u155 155)⟩,⟨(R u121 Z2117 121),Z6937,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3449,(R (R Z7792 u108 108) u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4097,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z798,Z5197,Z798,Z798⟩,⟨(R u65 Z1692 65),Z5771,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z7241,Z2459,Z2459⟩⟩,⟨⟨Z270,Z4312,Z270,Z270⟩,⟨Z1025,Z5332,Z1025,Z1025⟩,⟨Z1833,(R Z6760 u108 108),Z1833,Z1833⟩,⟨(R (R Z2767 u118 118) u125 125),Z7427,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4548 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,Z5513,Z1196,Z1196⟩,⟨(R u71 Z2007 71),Z6856,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3231,Z7659,Z3231,Z3231⟩⟩,⟨⟨Z644,Z4945,Z644,Z644⟩,⟨(R u94 Z1479 94),Z5637,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z6978 u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3521,(R Z7833 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4207,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z5239,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1740,Z5824,Z1740,Z1740⟩,⟨(R u57 Z2512 57),(R Z7283 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4412,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1072,Z5351,Z1072,Z1072⟩,⟨Z1874,(R Z6791 u116 116),Z1874,Z1874⟩,⟨(R u115 Z2856 115),(R Z7470 u108 108),(R u115 Z2856 115),(R u115 Z2856 115)⟩⟩,⟨⟨(R u76 Z467 76),Z4588,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1224,Z5535,Z1224,Z1224⟩,⟨Z2046,(R Z6880 u108 108),Z2046,Z2046⟩,⟨Z3323,(R Z7708 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z680,Z4983,Z680,Z680⟩,⟨(R u94 Z1547 94),Z5664,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2256,Z7022,Z2256,Z2256⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4244,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z5262,Z897,Z897⟩,⟨Z1760,(R Z5852 u124 124),Z1760,Z1760⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7322 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z329 71),Z4460,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R Z5371 u124 124),Z1108,Z1108⟩,⟨Z1921,Z6815,Z1921,Z1921⟩,⟨Z2888,(R Z7553 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4672,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1282 u91 91),(R Z5575 u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2074,Z6898,Z2074,Z2074⟩,⟨Z3388,(R (R Z7759 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),Z5005,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1589,(R Z5691 u124 124),Z1589,Z1589⟩,⟨(R (R Z2344 u110 110) u125 125),Z7073,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4060,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z780 u12 12),Z5041,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1638,Z5737,Z1638,Z1638⟩,⟨(R u107 Z2434 107),Z7185,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4288,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1004 84),Z5300,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1820,(R Z6729 u116 116),Z1820,Z1820⟩,⟨(R (R Z2691 u20 20) u51 51),Z7377,(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4508 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z5404,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6842 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2962 121),(R Z7639 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z609,Z4929,Z609,Z609⟩,⟨(R (R (R u27 Z1366 27) u28 28) u155 155),Z5611,(R (R (R u27 Z1366 27) u28 28) u155 155),(R (R (R u27 Z1366 27) u28 28) u155 155)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6950,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3472,Z7802,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4112,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z803 76),Z5202,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1701 65),Z5776,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z7253 u28 28) u108 108),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z289,Z4376,Z289,Z289⟩,⟨Z1032,Z5337,Z1032,Z1032⟩,⟨Z1837,Z6766,Z1837,Z1837⟩,⟨Z2825,(R Z7440 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),Z4562,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),(R Z5519 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2016 71),Z6864,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7674 u108 108),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z650,(R Z4950 u124 124),Z650,Z650⟩,⟨Z1487,(R Z5648 u124 124),Z1487,Z1487⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z6992 u28 28),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3546,(R Z7845 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4215,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,Z5247,Z864,Z864⟩,⟨Z1746,(R Z5833 u124 124),Z1746,Z1746⟩,⟨(R u121 Z2542 121),Z7295,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4420,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,Z5356,Z1076,Z1076⟩,⟨Z1893,Z6797,Z1893,Z1893⟩,⟨Z2860,(R Z7481 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z476,Z4636,Z476,Z476⟩,⟨Z1228,Z5545,Z1228,Z1228⟩,⟨Z2055,Z6886,Z2055,Z2055⟩,⟨Z3352,(R Z7727 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z690 94),Z4988,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1556,Z5669,Z1556,Z1556⟩,⟨Z2295,(R (R Z7032 u108 108) u116 116),Z2295,Z2295⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4252,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),Z5267,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1764,Z5861,Z1764,Z1764⟩,⟨(R (R Z2611 u118 118) u122 122),Z7336,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4469,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 Z1116 94),Z5376,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1925,Z6820,Z1925,Z1925⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7571,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4685 u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5585,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2078,Z6910,Z2078,Z2078⟩,⟨Z3415,Z7769,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z739 71),Z5011,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1601 u91 91),(R Z5696 u124 124),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2401,(R Z7091 u108 108),Z2401,Z2401⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4074,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z785 76),Z5046,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1649,(R Z5750 u124 124),Z1649,Z1649⟩,⟨(R u107 Z2439 107),(R Z7211 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4300,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5308 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1824,(R Z6744 u108 108),Z1824,Z1824⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7384 u108 108),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z370 71),Z4528,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),Z5412,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R (R Z7648 u28 28) u108 108),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z621,(R Z4935 u124 124),Z621,Z621⟩,⟨Z1461,Z5616,Z1461,Z1461⟩,⟨Z2140,(R Z6955 u108 108),Z2140,Z2140⟩,⟨Z3498,(R Z7819 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4116 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z5207,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1713,(R Z5784 u124 124),Z1713,Z1713⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7262,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z296,Z4384,Z296,Z296⟩,⟨Z1046,Z5341,Z1046,Z1046⟩,⟨Z1857,Z6770,Z1857,Z1857⟩,⟨Z2839,(R (R Z7449 u28 28) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z440,Z4568,Z440,Z440⟩,⟨Z1212,Z5524,Z1212,Z1212⟩,⟨(R u71 Z2022 71),Z6868,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z7691 u28 28),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z654,Z4969,Z654,Z654⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5653,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u107 Z2233 107),Z7001,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4226,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z881,Z5252,Z881,Z881⟩,⟨Z1752,Z5839,Z1752,Z1752⟩,⟨(R u121 Z2550 121),Z7301,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4432,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5361 u124 124),Z1088,Z1088⟩,⟨Z1900,Z6803,Z1900,Z1900⟩,⟨Z2865,Z7506,Z2865,Z2865⟩⟩,⟨⟨(R u76 Z481 76),Z4648,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1242 57),Z5560,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2062,Z6890,Z2062,Z2062⟩,⟨Z3359,(R (R Z7737 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),Z4992,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u27 Z1560 27),Z5681,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7056,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3732⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4262,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z910,Z5273,Z910,Z910⟩,⟨(R (R Z1789 u43 43) u51 51),(R Z5872 u124 124),(R (R Z1789 u43 43) u51 51),(R (R Z1789 u43 43) u51 51)⟩,⟨(R u115 Z2655 115),(R Z7349 u108 108),(R u115 Z2655 115),(R u115 Z2655 115)⟩⟩,⟨⟨(R u7 Z337 7),Z4476,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z5381,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6826,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7613,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z583 76),Z4692,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u94 Z1320 94),Z5590,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2082,Z6920,Z2082,Z2082⟩,⟨Z3427,(R Z7774 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),Z5018,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1605 u91 91),Z5704,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2409,(R (R Z7133 u28 28) u108 108),Z2409,Z2409⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z794,Z5055,Z794,Z794⟩,⟨(R u1 Z1666 1),(R Z5766 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2444 107),Z7231,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z265,(R Z4305 u124 124),Z265,Z265⟩,⟨(R (R u84 Z1020 84) u116 116),Z5327,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1828,Z6753,Z1828,Z1828⟩,⟨Z2757,(R Z7407 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z392 1),Z4543,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5416,Z1182,Z1182⟩,⟨(R u7 Z1993 7),Z6850,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7653,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z635,Z4940,Z635,Z635⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5631,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6971,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3505,(R Z7827 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4199,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z5233 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R Z5788 u124 124),Z1726,Z1726⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7274 u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4399,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1062,Z5346,Z1062,Z1062⟩,⟨(R (R Z1869 u108 108) u116 116),Z6782,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u115 Z2852 115),(R Z7457 u108 108),(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨Z459,(R Z4581 u124 124),Z459,Z459⟩,⟨(R u84 Z1219 84),Z5529,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2041,(R Z6874 u108 108),Z2041,Z2041⟩,⟨Z3318,Z7698,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4977 u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5659,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z7016,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3645⟩⟩,⟨⟨⟨Z87,Z4232,Z87,Z87⟩,⟨(R Z887 u20 20),Z5257,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1756,Z5847,Z1756,Z1756⟩,⟨Z2576,(R Z7310 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z325 71),Z4447,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5366,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1911,(R Z6808 u28 28),Z1911,Z1911⟩,⟨Z2875,(R Z7518 u108 108),Z2875,Z2875⟩⟩,⟨⟨Z491,Z4660,Z491,Z491⟩,⟨(R u121 Z1270 121),Z5569,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,Z6894,Z2070,Z2070⟩,⟨Z3382,(R (R Z7752 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),Z4999,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u27 Z1565 27),Z5686,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2332,(R Z7064 u108 108),Z2332,Z2332⟩,Z3754⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4267,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z940 u20 20) u51 51),Z5286,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨(R u115 Z1794 115),Z6719,(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R (R (R u115 Z2663 115) u116 116) u123 123),(R (R Z7358 u28 28) u108 108),(R (R (R u115 Z2663 115) u116 116) u123 123),(R (R (R u115 Z2663 115) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z342 7),Z4492,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5394,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1951,Z6833,Z1951,Z1951⟩,⟨(R u57 Z2939 57),(R Z7619 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4724 u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1338 u122 122),Z5595,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2093 57),Z6926,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3443,(R Z7783 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z758,Z5030,Z758,Z758⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5711,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2425,(R Z7156 u116 116),Z2425,Z2425⟩,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4057,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z774,Z5038,Z774,Z774⟩,⟨(R u94 Z1634 94),Z5732,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2431,Z7179,Z2431,Z2431⟩⟩,⟨⟨Z194,Z4285,Z194,Z194⟩,⟨(R u84 Z999 84),Z5295,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u115 (R u107 Z1808 107) 115),Z6725,(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩,⟨Z2680,(R Z7368 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z363 71),Z4504,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z5400,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1973 u118 118),(R Z6839 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2947 57),(R Z7633 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4924,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),(R Z5606 u124 124),(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R u121 Z2119 121),Z6939,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3469,Z7797,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z799,Z5198,Z799,Z799⟩,⟨(R u65 Z1694 65),(R Z5772 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,(R Z7244 u108 108),Z2461,Z2461⟩⟩,⟨⟨Z271,Z4370,Z271,Z271⟩,⟨Z1027,Z5333,Z1027,Z1027⟩,⟨Z1834,(R Z6762 u116 116),Z1834,Z1834⟩,⟨(R (R Z2769 u118 118) u125 125),Z7428,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4552,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5514,Z1197,Z1197⟩,⟨(R u71 Z2010 71),(R Z6859 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7663 u108 108),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z646,Z4946,Z646,Z646⟩,⟨(R u94 Z1481 94),Z5640,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6983,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3522,(R Z7835 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4208,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z5240,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,Z5825,Z1741,Z1741⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z7285 u116 116),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4415 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1073,Z5352,Z1073,Z1073⟩,⟨Z1876,Z6794,Z1876,Z1876⟩,⟨(R u115 Z2857 115),(R Z7472 u116 116),(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨(R u76 Z469 76),Z4624,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1225 84),(R Z5540 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2047,(R Z6883 u116 116),Z2047,Z2047⟩,⟨Z3325,(R Z7714 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z681 94),Z4984,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1553,Z5665,Z1553,Z1553⟩,⟨Z2259,(R Z7023 u108 108),Z2259,Z2259⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4247 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,Z5264,Z899,Z899⟩,⟨Z1761,Z5857,Z1761,Z1761⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7325,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4462 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1110 94),Z5372,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1922,(R Z6816 u116 116),Z1922,Z1922⟩,⟨Z2897,(R Z7559 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u107 Z532 107),Z4681,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1288,Z5576,Z1288,Z1288⟩,⟨Z2075,(R Z6899 u116 116),Z2075,Z2075⟩,⟨Z3390,(R (R Z7761 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),Z5006,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1594,Z5692,Z1594,Z1594⟩,⟨(R (R Z2345 u110 110) u125 125),Z7076,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4067,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z781 u12 12),Z5043,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u94 Z1643 94),Z5740,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2435,Z7195,Z2435,Z2435⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4291,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5301 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1821,Z6730,Z1821,Z1821⟩,⟨Z2719,Z7378,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z367 71),Z4510,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),Z5405,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,(R Z6843 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z7643 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z615,Z4930,Z615,Z615⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5613,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u121 Z2126 121),Z6951,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3473,(R Z7804 u108 108),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4113 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z804,Z5204,Z804,Z804⟩,⟨(R u65 Z1703 65),(R Z5777 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7256 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z293,Z4380,Z293,Z293⟩,⟨Z1038,(R Z5338 u124 124),Z1038,Z1038⟩,⟨Z1838,Z6767,Z1838,Z1838⟩,⟨Z2827,(R Z7444 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z430 65),Z4564,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),Z5520,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2018 71),(R Z6865 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3257,(R Z7678 u108 108),Z3257,Z3257⟩⟩,⟨⟨Z651,Z4951,Z651,Z651⟩,⟨(R Z1499 u125 125),(R Z5650 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2226 107),(R Z6995 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3547,(R (R Z7849 u108 108) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4216,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z869,Z5248,Z869,Z869⟩,⟨Z1749,(R Z5835 u124 124),Z1749,Z1749⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z7297 u28 28),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4422,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,Z5357,Z1077,Z1077⟩,⟨Z1894,Z6799,Z1894,Z1894⟩,⟨(R u115 Z2862 115),(R (R Z7484 u108 108) u116 116),(R u115 Z2862 115),(R u115 Z2862 115)⟩⟩,⟨⟨(R u76 Z478 76),Z4640,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1232,Z5548,Z1232,Z1232⟩,⟨Z2058,Z6887,Z2058,Z2058⟩,⟨Z3353,(R (R Z7728 u108 108) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u94 Z692 94),(R Z4989 u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1557,(R Z5670 u124 124),Z1557,Z1557⟩,⟨Z2308,(R Z7033 u108 108),Z2308,Z2308⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4258,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z5269,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,(R Z5862 u124 124),Z1765,Z1765⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7339 u108 108),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z334,Z4471,Z334,Z334⟩,⟨(R u94 Z1119 94),Z5378,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1928,Z6822,Z1928,Z1928⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7574 u108 108),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4687 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5586 u124 124),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2079,(R Z6913 u108 108),Z2079,Z2079⟩,⟨Z3422,Z7770,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),Z5013,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1602 u91 91),Z5697,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2403,(R Z7114 u108 108),Z2403,Z2403⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4076,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z788,(R Z5052 u124 124),Z788,Z788⟩,⟨(R Z1657 u128 128),Z5751,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u107 Z2440 107),Z7220,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4301,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5310 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,Z6745,Z1825,Z1825⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7392 u108 108),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z386,Z4532,Z386,Z386⟩,⟨(R u71 Z1172 71),(R Z5413 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),(R Z6847 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R (R Z7650 u28 28) u116 116),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z625,Z4936,Z625,Z625⟩,⟨Z1464,Z5625,Z1464,Z1464⟩,⟨Z2145,Z6964,Z2145,Z2145⟩,⟨Z3500,(R Z7821 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z4120,Z35,Z35⟩,⟨(R u1 Z823 1),Z5223,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,Z5785,Z1720,Z1720⟩,⟨Z2489,Z7265,Z2489,Z2489⟩⟩,⟨⟨Z297,Z4392,Z297,Z297⟩,⟨Z1049,Z5342,Z1049,Z1049⟩,⟨(R (R Z1865 u108 108) u116 116),Z6772,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2847 u51 51),(R Z7450 u28 28),(R Z2847 u51 51),(R Z2847 u51 51)⟩⟩,⟨⟨Z446,Z4576,Z446,Z446⟩,⟨(R u84 Z1213 84),Z5525,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2023 71),Z6869,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7693 u28 28) u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z657,Z4971,Z657,Z657⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5655,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z7002,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4227,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,Z5254,Z882,Z882⟩,⟨Z1753,Z5840,Z1753,Z1753⟩,⟨(R u121 Z2551 121),(R Z7303 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4440,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5362,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1902,(R Z6804 u116 116),Z1902,Z1902⟩,⟨Z2866,(R Z7508 u108 108),Z2866,Z2866⟩⟩,⟨⟨(R u76 Z482 76),Z4650,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1245 57),Z5563,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2064,(R Z6891 u28 28),Z2064,Z2064⟩,⟨Z3372,(R Z7743 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),Z4994,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1562,Z5683,Z1562,Z1562⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7058 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3750⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4263,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z915,Z5274,Z915,Z915⟩,⟨(R (R Z1790 u43 43) u51 51),Z6713,(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨(R u115 Z2658 115),(R Z7353 u28 28),(R u115 Z2658 115),(R u115 Z2658 115)⟩⟩,⟨⟨(R u7 Z339 7),Z4484,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z5390,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6829 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7614 u108 108),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z584 76),Z4712,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1322,Z5591,Z1322,Z1322⟩,⟨Z2083,(R Z6922 u28 28),Z2083,Z2083⟩,⟨Z3428,Z7777,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),(R Z5019 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R Z5705 u124 124),Z1606,Z1606⟩,⟨Z2411,(R Z7141 u108 108),Z2411,Z2411⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),(R Z5056 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u1 Z1672 1),Z5767,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2446 107),(R Z7234 u108 108),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨Z267,(R Z4307 u124 124),Z267,Z267⟩,⟨(R (R u84 Z1021 84) u116 116),Z5328,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1830,(R Z6754 u28 28),Z1830,Z1830⟩,⟨Z2761,Z7416,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z398 1),Z4544,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1184,(R Z5417 u124 124),Z1184,Z1184⟩,⟨(R u7 Z1995 7),Z6851,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7654,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z637,Z4941,Z637,Z637⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5632,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6972 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3506,(R (R Z7828 u108 108) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4200,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z5235,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z5817,Z1729,Z1729⟩,⟨(R (R Z2505 u108 108) u128 128),Z7275,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4400,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1064,Z5348,Z1064,Z1064⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6783 u28 28),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2853,Z7461,Z2853,Z2853⟩⟩,⟨⟨Z460,(R Z4582 u124 124),Z460,Z460⟩,⟨(R u84 Z1221 84),(R Z5530 u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2042,(R Z6876 u116 116),Z2042,Z2042⟩,⟨Z3319,Z7699,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4978,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5660,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7017,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3647⟩⟩,⟨⟨⟨Z88,Z4240,Z88,Z88⟩,⟨(R u84 Z891 84),Z5258,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1757,(R Z5848 u124 124),Z1757,Z1757⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7313,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z326 71),Z4448,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,Z5367,Z1103,Z1103⟩,⟨Z1914,Z6809,Z1914,Z1914⟩,⟨Z2878,(R Z7522 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z493,Z4664,Z493,Z493⟩,⟨(R u121 Z1271 121),(R Z5570 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,Z6895,Z2071,Z2071⟩,⟨Z3384,(R (R Z7755 u28 28) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z5000 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u27 Z1566 27),Z5687,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2334,Z7067,Z2334,Z2334⟩,Z3756⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4268,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u115 (R u84 Z947 84) 115),Z5289,(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,⟨(R u107 Z1796 107),Z6720,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R u115 Z2664 115) u116 116) u123 123),(R Z7361 u28 28),(R (R (R u115 Z2664 115) u116 116) u123 123),(R (R (R u115 Z2664 115) u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z343 7),Z4498,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),(R Z5395 u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1954,(R Z6835 u108 108),Z1954,Z1954⟩,⟨(R u57 Z2940 57),(R Z7623 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4727,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u27 Z1353 27),(R Z5596 u124 124),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u57 Z2100 57),(R Z6928 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3445,(R Z7787 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z761,Z5032,Z761,Z761⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5714,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R Z2426 u43 43),Z7158,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3934⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34918 ok34918)
