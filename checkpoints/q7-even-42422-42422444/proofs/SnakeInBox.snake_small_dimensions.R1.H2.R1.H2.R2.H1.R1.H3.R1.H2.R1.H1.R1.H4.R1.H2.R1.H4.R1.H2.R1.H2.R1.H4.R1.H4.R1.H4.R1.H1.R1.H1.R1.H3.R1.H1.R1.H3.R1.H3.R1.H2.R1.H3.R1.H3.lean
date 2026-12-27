import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s21643 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918828890037256236) (lf 57349) (lf 57349)) (node (lf 10773348927598900822020) (lf 6494001586253917896712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 132505178579089) (lf 3473749)) (node (node (lf 79174032212100) (lf 1026922976333332538) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739076749) (lf 891813890684928012) (lf 130303739076749) (lf 130303739076749)) (lf 127008828350631) (lf 112159246352408)) (node (node (lf 14026940553) (lf 8634103167064992415834) (lf 14026940553) (lf 14026940553)) (node (lf 172627285393450) (lf 891813891356016662) (lf 172627285393450) (lf 172627285393450)) (lf 991349) (lf 981890280943468608)) (node (node (lf 8043492070650799079562) (lf 1103496269055787046) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 44535120453641) (lf 882796792738512934) (lf 44535120453641) (lf 44535120453641)) (lf 3244321) (lf 94566053412888))) (node (node (node (lf 1597573) (lf 1026919677798449204) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 882806691161735176) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1728663) (lf 3457381)) (node (node (lf 81000834017453136196747268) (lf 981890277923520576) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174686381) (lf 6051225691885624573972) (lf 16174686381) (lf 16174686381)) (lf 15772442795) (lf 837755301926486044)) (node (node (lf 12013723795) (lf 1103473177297993736) (lf 12013723795) (lf 12013723795)) (node (lf 105565600006302) (lf 828753601236353050) (lf 105565600006302) (lf 105565600006302)) (lf 3162371) (lf 128651921014856)) (node (node (lf 87971467575444) (lf 1103496271203270726) (lf 87971467575444) (lf 87971467575444)) (node (lf 8634004080183119200394) (lf 7453376415266868084784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3457325) (lf 112158239719448))) (node (node (node (lf 1409392645) (lf 1035926878395613236) (lf 1409392645) (lf 1409392645)) (node (lf 1450121) (lf 6051198665889813790732) (lf 1450121) (lf 1450121)) (lf 1712289) (lf 3252619)) (node (node (lf 385035) (lf 119852807913544) (lf 385035) (lf 385035)) (node (lf 12282388643) (lf 7674584206371291693076) (lf 12282388643) (lf 12282388643)) (lf 1974479) (lf 94567060668460)) (node (node (lf 98966516703378) (lf 1103496267310956556) (lf 98966516703378) (lf 98966516703378)) (node (lf 13624713411) (lf 7231916398394055458848) (lf 13624713411) (lf 13624713411)) (lf 3260681) (lf 126450682986507)) (node (node (lf 1302679) (lf 6493920521460625080328) (lf 1302679) (lf 1302679)) (node (lf 130306155323589) (lf 936856480941473860) (lf 130306155323589) (lf 130306155323589)) (lf 3440955) (lf 8633895967397272535068))) (node (node (node (lf 73735) (lf 1053942375477051446) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 828747003226963980) (lf 1417261) (lf 1417261)) (lf 15369789637) (lf 3539325)) (node (node (lf 1140957193) (lf 1080976068271833164) (lf 1140957193) (lf 1140957193)) (node (lf 1098977826827436180) (lf 7453376399873705295892) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 16174948529) (lf 98964099989515)) (node (node (lf 18143619768329) (lf 1103478676466827296) (lf 18143619768329) (lf 18143619768329)) (node (lf 125358017388738) (lf 7674728330355460833316) (lf 125358017388738) (lf 125358017388738)) (lf 3211543) (lf 1053967664244621323)) (node (node (lf 864779649745649808) (lf 828747002958528520) (lf 864779649745649808) (lf 864779649745649808)) (lf 14027448523) (lf 3342663) (lf 8634103132980131954716)))) (node (node (node (node (lf 548869) (lf 94566053740588) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 7674593206973476683784) (lf 12148121765) (lf 12148121765)) (lf 6107603027) (lf 3391835)) (node (node (lf 352267) (lf 102262635135034) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 882782499087351820) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1974501) (lf 125353386082328)) (node (node (lf 7674638256168252833928) (lf 1080983765390327898) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824091) (lf 882787996645490710) (lf 12550824091) (lf 12550824091)) (lf 2007269) (lf 1053947873035026443)) (node (node (lf 18143888236565) (lf 1103489672657010736) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663051) (lf 7305703380186586021930) (lf 1663051) (lf 1663051)) (lf 3162407) (lf 918834384642424856))) (node (node (node (lf 1204363) (lf 8412634130898297126964) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 7305793433487435923464) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 52232909840411) (lf 3359083)) (node (node (lf 95118293049477) (lf 8634058116775067467840) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460881) (lf 7305604288900155785236) (lf 12953460881) (lf 12953460881)) (lf 15906726117) (lf 1035913683047514123)) (node (node (lf 7748434236364146507923) (lf 1103489669972656136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926222913568) (lf 7305703371390492999706) (lf 175926222913568) (lf 175926222913568)) (lf 3260675) (lf 8053653515)) (node (node (lf 1302559) (lf 5534653800828964536328) (lf 1302559) (lf 1302559)) (node (lf 44535388921925) (lf 891820490707484740) (lf 44535388921925) (lf 44535388921925)) (lf 3211569) (lf 126451891093528))) (node (node (node (lf 4630814725) (lf 864791188845625398) (lf 4630814725) (lf 4630814725)) (node (lf 32438747504683) (lf 828743704692031500) (lf 32438747504683) (lf 32438747504683)) (lf 7181475939) (lf 3449251)) (node (node (lf 81605370723245044590002182) (lf 8053751880) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6863008549520194945170) (lf 7305658332095684329492) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1892559) (lf 837768496066019380)) (node (node (lf 1237015) (lf 1103489670777962516) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 936849888300892192) (lf 14161600707) (lf 14161600707)) (lf 3195149) (lf 9060679764)) (node (node (lf 35736342749209) (lf 7453151213295266594824) (lf 35736342749209) (lf 35736342749209)) (node (lf 1062963875027697860) (lf 936859779476357194) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3350935) (lf 864776898415689756))) (node (node (node (lf 1122439) (lf 981884782378696758) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 6272613637970259607564) (lf 26941055082509) (lf 26941055082509)) (lf 9003074083391570215076) (lf 112159246352395)) (node (node (lf 2214731785) (lf 1035940072535146572) (lf 2214731785) (lf 2214731785)) (node (lf 101717107957911) (lf 7305604289999667413014) (lf 101717107957911) (lf 101717107957911)) (lf 811091) (lf 100064618512438)) (node (node (lf 50031738724379) (lf 1103496268653133856) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026932878448541828) (lf 7674755351953225105444) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3326231) (lf 1053968763756265483)) (node (node (lf 2886000675) (lf 6493974564656153624584) (lf 2886000675) (lf 2886000675)) (lf 1695947) (lf 3375437) (lf 1053928082765594652)))) (node (node (node (node (lf 286739) (lf 1053936878858616876) (lf 286739) (lf 286739)) (node (lf 15369412773) (lf 7231889363602151653384) (lf 15369412773) (lf 15369412773)) (lf 1728659) (lf 3162463)) (node (node (lf 1400971) (lf 918839882200711232) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 5903633724897170210836) (lf 3154468903) (lf 3154468903)) (lf 199018786078762) (lf 128652189450264)) (node (node (lf 1812127763) (lf 1053968764695822438) (lf 1812127763) (lf 1812127763)) (node (lf 12953542839) (lf 936831192174034966) (lf 12953542839) (lf 12953542839)) (lf 7986798647) (lf 112159246352456)) (node (node (lf 1279039888305635348) (lf 134703329247300) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 120410416455883) (lf 7674737340853250474026) (lf 120410416455883) (lf 120410416455883)) (lf 3309863) (lf 102262634922008))) (node (node (node (lf 1597587) (lf 1035926877187506228) (lf 1597587) (lf 1597587)) (node (lf 1368201) (lf 7453376393276635529224) (lf 1368201) (lf 1368201)) (lf 14698561738) (lf 3506539)) (node (node (lf 7526974222789667537028) (lf 8634112159970596012096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3959857203) (lf 6493974571253223391252) (lf 3959857203) (lf 3959857203)) (lf 16175177933) (lf 819749699509993516)) (node (node (lf 46731190542357) (lf 134699301978120) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460897) (lf 7453376403172240179226) (lf 12953460897) (lf 12953460897)) (lf 3449251) (lf 1026932871938015243)) (node (node (lf 2080595991) (lf 828739306377019400) (lf 2080595991) (lf 2080595991)) (node (lf 1495239061920104460) (lf 909835988728627270) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3391797) (lf 8633850931400998748188))) (node (node (node (lf 13221568645) (lf 100061195862070) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 7674512144379207122956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15504007363) (lf 3187075)) (node (node (lf 1695889) (lf 1053967664244621384) (lf 1695889) (lf 1695889)) (node (lf 1387172460461588500) (lf 7305703368091958116372) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 24696987696) (lf 98965106884660)) (node (node (lf 10256524826167014998022) (lf 134702523662358) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8338874188302428700867) (lf 882793494203629600) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3162383) (lf 1035947767908483083)) (node (node (lf 10625612834976808796176) (lf 6051207670890045292552) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1062963875027648652) (lf 3473729) (lf 85769960620060))) (node (node (node (lf 1122313) (lf 8634112154473037873206) (lf 1122313) (lf 1122313)) (node (lf 1351106279510409228) (lf 7305649320498383061004) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1612353544697692230) (lf 9060679691)) (node (node (lf 5436088337) (lf 119854821228628) (lf 5436088337) (lf 5436088337)) (node (lf 12282388631) (lf 7231862349700968775702) (lf 12282388631) (lf 12282388631)) (lf 2007267) (lf 100063611633675)) (node (node (lf 102815008792731) (lf 1103490771363348516) (lf 102815008792731) (lf 102815008792731)) (node (lf 56630151028807) (lf 7305703377987562766374) (lf 56630151028807) (lf 56630151028807)) (lf 3277083) (lf 128651921129578)) (node (node (lf 11476983971) (lf 7453205256490795139080) (lf 11476983971) (lf 11476983971)) (lf 62127843385361) (lf 3178833) (lf 8486322023603420708908)))) (node (node (node (node (lf 1106053) (lf 819754096281436212) (lf 1106053) (lf 1106053)) (node (lf 56628540137507) (lf 7231916385199915925512) (lf 56628540137507) (lf 56628540137507)) (lf 1531287650685304852) (lf 3342687)) (node (node (lf 80999653353768227677749252) (lf 105561169920064) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 828744804740546580) (lf 62126769446957) (lf 62126769446957)) (lf 15906726091) (lf 9329115160)) (node (node (lf 10403094675) (lf 1103463281693196296) (lf 10403094675) (lf 10403094675)) (node (lf 1581215) (lf 7231844337501482516506) (lf 1581215) (lf 1581215)) (lf 25233924212) (lf 125351037042699)) (node (node (lf 88521223397525) (lf 1103490773510832196) (lf 88521223397525) (lf 88521223397525)) (node (lf 120410416439491) (lf 936849889374634032) (lf 120410416439491) (lf 120410416439491)) (lf 3244331) (lf 125351037042712))) (node (node (node (lf 872488965) (lf 8486529193584326639668) (lf 872488965) (lf 872488965)) (node (lf 1515685) (lf 936823495592640520) (lf 1515685) (lf 1515685)) (lf 120410617757850) (lf 3457393)) (node (node (lf 253969) (lf 981896874993221704) (lf 253969) (lf 253969)) (node (lf 12550840499) (lf 6125057704176870785044) (lf 12550840499) (lf 12550840499)) (lf 15906480301) (lf 94563637493771)) (node (node (lf 99516339626131) (lf 1103473177566429196) (lf 99516339626131) (lf 99516339626131)) (node (lf 4765294659) (lf 7231871362397781671968) (lf 4765294659) (lf 4765294659)) (lf 3383707) (lf 112159515148364)) (node (node (lf 10805829783) (lf 630578720930889736) (lf 10805829783) (lf 10805829783)) (node (lf 130306155323595) (lf 114361558089808) (lf 130306155323595) (lf 130306155323595)) (lf 3522869) (lf 8412526031313100505116))) (node (node (node (lf 11074183301) (lf 8486421108292781178934) (lf 11074183301) (lf 11074183301)) (node (lf 1053936882281627786) (lf 7305586270103599759372) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1876069) (lf 3416479)) (node (node (lf 1695879) (lf 126451891093576) (lf 1695879) (lf 1695879)) (node (lf 101716973625493) (lf 936849887495585812) (lf 101716973625493) (lf 101716973625493)) (lf 1974481) (lf 1026919680415924276)) (node (node (lf 12282224791) (lf 765696606900404250) (lf 12282224791) (lf 12282224791)) (node (lf 46734412161093) (lf 828753601907441700) (lf 46734412161093) (lf 46734412161093)) (lf 3293455) (lf 119854821228555)) (node (node (lf 12953329823) (lf 7231799291609604079624) (lf 12953329823) (lf 12953329823)) (lf 6376005711) (lf 3211591) (lf 85769960718364))) (node (node (node (lf 79791760533807327459983364) (lf 1080963974181027894) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 828759097855049740) (lf 95119232770189) (lf 95119232770189)) (lf 1892551) (lf 98965375057944)) (node (node (lf 11879456909) (lf 1053968763756265556) (lf 11879456909) (lf 11879456909)) (node (lf 12953526453) (lf 7305658333195195957270) (lf 12953526453) (lf 12953526453)) (lf 1859763) (lf 102262634921995)) (node (node (lf 120409073885339) (lf 101166210785318) (lf 120409073885339) (lf 120409073885339)) (node (lf 15503843527) (lf 936849888703545382) (lf 15503843527) (lf 15503843527)) (lf 3490077) (lf 131949449314315)) (node (node (lf 1351717) (lf 6493992579054663139336) (lf 1351717) (lf 1351717)) (lf 14027448525) (lf 3342673) (lf 864785694508711980))))) (node (node (node (node (node (lf 90117) (lf 1026915279752036396) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 828753600028393480) (lf 11611185315) (lf 11611185315)) (lf 16174948497) (lf 3490133)) (node (node (lf 1138699) (lf 1053944574500208698) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 909828289194442764) (lf 792728653582860428) (lf 792728653582860428)) (lf 16175128805) (lf 9060384792)) (node (node (lf 11879587985) (lf 1026940569861783642) (lf 11879587985) (lf 11879587985)) (node (lf 172627285393434) (lf 936849887629803542) (lf 172627285393434) (lf 172627285393434)) (lf 958565) (lf 1026926274868150283)) (node (node (lf 8043618172539944263818) (lf 134701315244070) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 44535120437257) (lf 7674737338654227218470) (lf 44535120437257) (lf 44535120437257)) (lf 3277089) (lf 98960878764056))) (node (node (node (lf 1204359) (lf 1035926877187407924) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 891813890416492552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630359) (lf 3506533)) (node (node (lf 95118293082253) (lf 1080969471202066496) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 6272586620770541846548) (lf 106114751766673) (lf 106114751766673)) (lf 15772246187) (lf 85770967351324)) (node (node (lf 14161207443) (lf 1103478674856214536) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 7305658335394219212826) (lf 1581121) (lf 1581121)) (lf 3195139) (lf 128649974579211)) (node (node (lf 87971467575436) (lf 134703462727750) (lf 87971467575436) (lf 87971467575436)) (node (lf 8634058124478226456714) (lf 7674737344151785357360) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3506477) (lf 8053751832))) (node (node (node (lf 2483134469) (lf 1053941276905127988) (lf 2483134469) (lf 2483134469)) (node (lf 1515657) (lf 6124985642184786214924) (lf 1515657) (lf 1515657)) (lf 1704096) (lf 3375481)) (node (node (lf 385031) (lf 125351037141064) (lf 385031) (lf 385031)) (node (lf 12282388627) (lf 6494001592850987663380) (lf 12282388627) (lf 12282388627)) (lf 1925351) (lf 94566053412875)) (node (node (lf 98966046916740) (lf 134699570413580) (lf 98966046916740) (lf 98966046916740)) (node (lf 14161584323) (lf 7305703374689027883040) (lf 14161584323) (lf 14161584323)) (lf 3293449) (lf 128651921014868)) (node (node (lf 1318945) (lf 828743704423596040) (lf 1318945) (lf 1318945)) (node (lf 114912724033677) (lf 7674755370644922777670) (lf 114912724033677) (lf 114912724033677)) (lf 3473723) (lf 819740902141902876))) (node (node (node (lf 188423) (lf 100063611879478) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 7231817308207136849932) (lf 26941055131685) (lf 26941055131685)) (lf 15906676933) (lf 3383707)) (node (node (lf 2214731789) (lf 112158239785036) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296204436) (lf 7674737328758622568468) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 974947) (lf 98965375615028)) (node (node (lf 18143619751945) (lf 134702523744288) (lf 18143619751945) (lf 18143619751945)) (node (lf 112163408068740) (lf 882795693226885156) (lf 112163408068740) (lf 112163408068740)) (lf 3227927) (lf 1080989262411497483)) (node (node (lf 1335331) (lf 7305604282303086018568) (lf 1335331) (lf 1335331)) (lf 14027448519) (lf 3457353) (lf 1026906485001322524)))) (node (node (node (node (lf 155659) (lf 981879284820557868) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 747672311242735624) (lf 11611185285) (lf 11611185285)) (lf 5704933395) (lf 3473755)) (node (node (lf 614411) (lf 1026922977675739194) (lf 614411) (lf 614411)) (node (lf 1062946280693858444) (lf 7453376395475658784780) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16108011748) (lf 125351036649483)) (node (node (lf 1204243) (lf 8634112179761805312100) (lf 1204243) (lf 1204243)) (node (lf 12550758555) (lf 7453376400973216923670) (lf 12550758555) (lf 12550758555)) (lf 2007221) (lf 105562176946240)) (node (node (lf 18143888236557) (lf 1103490772168654896) (lf 18143888236557) (lf 18143888236557)) (node (lf 58829979623499) (lf 792726999214194730) (lf 58829979623499) (lf 58829979623499)) (lf 3211559) (lf 100061195714584))) (node (node (node (lf 1335435) (lf 8633995059783214399540) (lf 1335435) (lf 1335435)) (node (lf 12416508069) (lf 7453367386077380771848) (lf 12416508069) (lf 12416508069)) (lf 50033349713947) (lf 3391851)) (node (node (lf 112711552835717) (lf 981890279936835648) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174817457) (lf 6051252713483388846100) (lf 16174817457) (lf 16174817457)) (lf 15906726093) (lf 1053928084040663068)) (node (node (lf 1220629) (lf 1103490769484300296) (lf 1220629) (lf 1220629)) (node (lf 175926222913568) (lf 891813891624452122) (lf 175926222913568) (lf 175926222913568)) (lf 3318163) (lf 9329115208)) (node (node (lf 2214846491) (lf 5903588682303826657288) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 909834889216999492) (lf 44535388921869) (lf 44535388921869)) (lf 3244337) (lf 128650914381848))) (node (node (node (lf 9463472261) (lf 8486367065097252634678) (lf 9463472261) (lf 9463472261)) (node (lf 58826892337187) (lf 7231790286609372577804) (lf 58826892337187) (lf 58826892337187)) (lf 6778806339) (lf 3473785)) (node (node (lf 1187979) (lf 1026940568519524424) (lf 1187979) (lf 1187979)) (node (lf 1482805) (lf 7674593213570546450452) (lf 1482805) (lf 1482805)) (lf 131957100691662) (lf 98965106786356)) (node (node (lf 30238247673875) (lf 1103490770289606676) (lf 30238247673875) (lf 30238247673875)) (node (lf 15235342531) (lf 7305793446681575456800) (lf 15235342531) (lf 15235342531)) (lf 3244301) (lf 8053751819)) (node (node (lf 35736342732825) (lf 7674512142180183867400) (lf 35736342732825) (lf 35736342732825)) (lf 936861435992506508) (lf 3375425) (lf 918820090991411228))) (node (node (node (lf 1237127) (lf 8486529194683838267446) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458404) (lf 828750301761896460) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1892455) (lf 125353386082315)) (node (node (lf 3288473609) (lf 1053954471044661324) (lf 3288473609) (lf 3288473609)) (node (lf 12416639143) (lf 828750302432985110) (lf 12416639143) (lf 12416639143)) (lf 811059) (lf 1026920779659116598)) (node (node (lf 85231410240267290920763402) (lf 1103473179177041956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125358017388676) (lf 936838888755429412) (lf 125358017388676) (lf 125358017388676)) (lf 3424537) (lf 1080990361923141643)) (node (node (lf 11476967587) (lf 828750301493461000) (lf 11476967587) (lf 11476967587)) (lf 1695943) (lf 3440973) (lf 1080949680529866780)))) (node (node (node (node (lf 548883) (lf 819754093060210740) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 7305676339897124077576) (lf 125906229502117) (lf 125906229502117)) (lf 14698569923) (lf 3244383)) (node (node (lf 1663115) (lf 105558754000960) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 6051207677487115059220) (lf 1450033) (lf 1450033)) (lf 199018785882154) (lf 131950455947288)) (node (node (lf 3422740499) (lf 1080990362460094566) (lf 3422740499) (lf 3422740499)) (node (lf 12953542815) (lf 6051252716781923729434) (lf 12953542815) (lf 12953542815)) (lf 206716307161204) (lf 9060384840)) (node (node (lf 1279039888305635340) (lf 134703463465030) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 120410282221763) (lf 7674755355251759988778) (lf 120410282221763) (lf 120410282221763)) (lf 3326247) (lf 105557948629016))) (node (node (node (lf 1597603) (lf 1053941275965423668) (lf 1597603) (lf 1597603)) (node (lf 12416589989) (lf 7674737322161552801800) (lf 12416589989) (lf 12416589989)) (lf 14698561690) (lf 3539307)) (node (node (lf 7527046280383705464964) (lf 1035933475465379904) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 828750302298767380) (lf 3557187603) (lf 3557187603)) (lf 16175177901) (lf 864785690750451723)) (node (node (lf 46732801155093) (lf 1103463281961631756) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288670369) (lf 7674737332057157451802) (lf 106115288670369) (lf 106115288670369)) (lf 3482023) (lf 1035940071326973963)) (node (node (lf 6375596059) (lf 7231754255613330292744) (lf 6375596059) (lf 6375596059)) (node (lf 1495237412451287052) (lf 936857586492899398) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3424565) (lf 774704905868115996))) (node (node (node (lf 10000375941) (lf 1026920777310076982) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 666609716973174796) (lf 102815948431523) (lf 102815948431523)) (lf 15504007331) (lf 3219847)) (node (node (lf 1302667) (lf 1080989262411497544) (lf 1302667) (lf 1302667)) (node (lf 101716973740197) (lf 7453277320681902964756) (lf 101716973740197) (lf 101716973740197)) (lf 202317723467824) (lf 98965375320116)) (node (node (lf 10256632915856673923078) (lf 1103489670912180246) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1613893) (lf 7453376406470775062560) (lf 1613893) (lf 1613893)) (lf 3211535) (lf 1053962166686400523)) (node (node (lf 10625612834976808763408) (lf 6124994647185017716744) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 1695823) (lf 3522881) (lf 8412634117704157593628))) (node (node (node (lf 40133852209157) (lf 8855473083357955145782) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292645) (lf 828753600296828940) (lf 97318390292645) (lf 97318390292645)) (lf 1892579) (lf 85771235328024)) (node (node (lf 5436219409) (lf 1035953265466703956) (lf 5436219409) (lf 5436219409)) (node (lf 828762948696850582) (lf 7305649325995941199894) (lf 828762948696850582) (lf 828762948696850582)) (lf 2007251) (lf 100064887242806)) (node (node (lf 120407194837147) (lf 1103496268921569316) (lf 120407194837147) (lf 120407194837147)) (node (lf 12027628456416746422278) (lf 882806693175001126) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3375389) (lf 128650914381835)) (node (node (lf 12013887651) (lf 7674566185375712411656) (lf 12013887651) (lf 12013887651)) (lf 12396576851988690042896) (lf 3211601) (lf 8633895976193365557292)))) (node (node (node (node (lf 1138821) (lf 837768494790950964) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 7305703361494888349704) (lf 56628540203047) (lf 56628540203047)) (lf 12544308434414017740820) (lf 3514795)) (node (node (lf 81000833945388945089052676) (lf 918839882737614912) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 7231799298206673846292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15906726059) (lf 810733703893778460)) (node (node (lf 12013707411) (lf 1103464381204840456) (lf 12013707411) (lf 12013707411)) (node (lf 1532087) (lf 7305631313796454940698) (lf 1532087) (lf 1532087)) (lf 3113076) (lf 125353654517832)) (node (node (lf 88521223397517) (lf 936856482484977732) (lf 88521223397517) (lf 88521223397517)) (node (lf 129207314800843) (lf 7305793455477668479024) (lf 129207314800843) (lf 129207314800843)) (lf 3309867) (lf 126450682888216))) (node (node (node (lf 1409359877) (lf 8634103146174271488052) (lf 1409359877) (lf 1409359877)) (node (lf 1351817) (lf 5534689831825006821388) (lf 1351817) (lf 1351817)) (lf 1576312102422429726) (lf 3482023)) (node (node (lf 385041) (lf 1026932871938015304) (lf 385041) (lf 385041)) (node (lf 12148170915) (lf 6272631656766815633428) (lf 12148170915) (lf 12148170915)) (lf 8855504637150434525356) (lf 1035922479140667403)) (node (node (lf 99516339626117) (lf 1103475376589717516) (lf 99516339626117) (lf 99516339626117)) (node (lf 5033730115) (lf 7305658338692754096160) (lf 5033730115) (lf 5033730115)) (lf 3178761) (lf 119855827861588)) (node (node (lf 1319071) (lf 5534689829625983565832) (lf 1319071) (lf 1319071)) (node (lf 114912724082829) (lf 7674737355146901635140) (lf 114912724082829) (lf 114912724082829)) (lf 3522871) (lf 8633886960198017777692))) (node (node (node (lf 13221666949) (lf 8633995060882726027318) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578930204810) (lf 5903651734897633214476) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1603345245797105732) (lf 3441021)) (node (node (lf 1695903) (lf 128650914381896) (lf 1695903) (lf 1695903)) (node (lf 1098979476296319140) (lf 7305793440084505690132) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1974449) (lf 1053941275965161483)) (node (node (lf 819742003734659206) (lf 134702523695130) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55530505183301) (lf 7305658340891777351716) (lf 55530505183301) (lf 55530505183301)) (lf 3326223) (lf 119856096542810)) (node (node (lf 10805813393) (lf 7305586267904576503816) (lf 10805813393) (lf 10805813393)) (lf 5302214727) (lf 3227975) (lf 8634058096983858167836))) (node (node (node (lf 9740205138888510980100) (lf 864793391090106426) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 7305703363693911605260) (lf 130303739125901) (lf 130303739125901)) (lf 1892519) (lf 100064618266648)) (node (node (lf 14026940557) (lf 126451891093588) (lf 14026940557) (lf 14026940557)) (node (lf 105565532897460) (lf 7231916392896497319958) (lf 105565532897460) (lf 105565532897460)) (lf 1728691) (lf 102263910498362)) (node (node (lf 120409073901723) (lf 134702523793446) (lf 120409073901723) (lf 120409073901723)) (node (lf 1035941177349128326) (lf 101166210596902) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3522845) (lf 131950724448368)) (node (node (lf 55528894341157) (lf 7231862342004387381256) (lf 55528894341157) (lf 55528894341157)) (lf 16174948559) (lf 3375445) (lf 1026915279751938092))))) (node (node (node (node (node (lf 155653) (lf 1035922479140995116) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 7231871349203642138632) (lf 12148056227) (lf 12148056227)) (lf 1080978823360118928) (lf 3539285)) (node (node (lf 106507) (lf 102262635036730) (lf 106507) (lf 106507)) (node (lf 1062946280693907620) (lf 936849886958714892) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1892581) (lf 9328820248)) (node (node (lf 14027071633) (lf 1035947769116541018) (lf 14027071633) (lf 14027071633)) (node (lf 1414162721943142426) (lf 7305793441184017317910) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 958549) (lf 1035933474257109003)) (node (node (lf 8043618172539877081226) (lf 1103478677137915946) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1477224663142154308) (lf 891803991993270310) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3195173) (lf 918833285130780696))) (node (node (node (lf 1335431) (lf 1053941275965325364) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 936849886690279432) (lf 15503515811) (lf 15503515811)) (lf 14094483606) (lf 3539301)) (node (node (lf 112710479126669) (lf 105561170018368) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607917) (lf 6493947549655459119124) (lf 132504104607917) (lf 132504104607917)) (lf 1062978719843958954) (lf 85767544340491)) (node (node (lf 12013756563) (lf 134702523547656) (lf 12013756563) (lf 12013756563)) (node (lf 21475369008) (lf 6494019610548032061466) (lf 21475369008) (lf 21475369008)) (lf 3227907) (lf 131950455947336)) (node (node (lf 86321998758028) (lf 1103496271471706186) (lf 86321998758028) (lf 86321998758028)) (node (lf 8634058124478159274122) (lf 891809489551409200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3522861) (lf 119854821228568))) (node (node (node (lf 4630618117) (lf 1080962874669400116) (lf 4630618117) (lf 4630618117)) (node (lf 828759099600830600) (lf 6272559594774731063308) (lf 828759099600830600) (lf 828759099600830600)) (lf 1859683) (lf 3408249)) (node (node (lf 385055) (lf 126450682986568) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 828753600833699860) (lf 12550824099) (lf 12550824099)) (lf 15772475599) (lf 94567329103916)) (node (node (lf 810733704834072708) (lf 1103475377126588436) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15235326147) (lf 882806692772347936) (lf 15235326147) (lf 15235326147)) (lf 3326217) (lf 128649974677515)) (node (node (lf 18144022470681) (lf 7231790284410349322248) (lf 18144022470681) (lf 18144022470681)) (node (lf 130306155323533) (lf 909835982688829510) (lf 130306155323533) (lf 130306155323533)) (lf 3506491) (lf 837755300651417628))) (node (node (node (lf 319495) (lf 8486484158687564480566) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 7305604284502109274124) (lf 26941055131661) (lf 26941055131661)) (lf 15906676901) (lf 9059893259)) (node (node (lf 3288473613) (lf 981896877006602316) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 891794096388620308) (lf 1499191) (lf 1499191)) (lf 974931) (lf 837769595577647158)) (node (node (lf 1261025489527668744) (lf 882793495747133472) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1026932878448541828) (lf 7674737337554715590692) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3277079) (lf 125352379449355)) (node (node (lf 2617548835) (lf 693629115714191368) (lf 2617548835) (lf 2617548835)) (lf 1712335) (lf 3162443) (lf 8634112140179386712092)))) (node (node (node (node (lf 286731) (lf 1026915281094344748) (lf 286731) (lf 286731)) (node (lf 15369347237) (lf 6494019600652427411464) (lf 15369347237) (lf 15369347237)) (lf 1794259) (lf 3490139)) (node (node (lf 1155211) (lf 1035930176930496570) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 7674737324360576057356) (lf 3288719403) (lf 3288719403)) (lf 1925227) (lf 125353654517784)) (node (node (lf 1543675923) (lf 1035953266674679908) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 7674737329858134196246) (lf 102816351084699) (lf 102816351084699)) (lf 8121147495) (lf 105561169854475)) (node (node (lf 15944730714125) (lf 1103496269726875696) (lf 15944730714125) (lf 15944730714125)) (node (lf 99739700883462732043010058) (lf 891813892698193962) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3227943) (lf 981884780365135896))) (node (node (node (lf 1597579) (lf 918833288083767348) (lf 1597579) (lf 1597579)) (node (lf 1368229) (lf 7674728314962298044424) (lf 1368229) (lf 1368229)) (lf 1558295504352788506) (lf 3441003)) (node (node (lf 112711552966797) (lf 8634103152771341254720) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564863632) (lf 6125039689778361270292) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 15906726061) (lf 85769960259595)) (node (node (lf 29139004465171) (lf 1103492968507588616) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526449) (lf 7305793443383040573466) (lf 12953526449) (lf 12953526449)) (lf 3350935) (lf 112159246417996)) (node (node (lf 2214846487) (lf 6124949611188743929864) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 936856486981271620) (lf 42336231399437) (lf 42336231399437)) (lf 3309873) (lf 131949449314328))) (node (node (node (lf 10000343173) (lf 864791192066850870) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 7305577262904345001996) (lf 58827831877675) (lf 58827831877675)) (lf 7181492323) (lf 3506553)) (node (node (lf 1187975) (lf 119854821228616) (lf 1187975) (lf 1187975)) (node (lf 1387172460461703204) (lf 6494019607249497178132) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1974385) (lf 98960878764043)) (node (node (lf 30238650343447) (lf 936830094205911060) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161633475) (lf 7453367399271520305184) (lf 14161633475) (lf 14161633475)) (lf 3260685) (lf 9329115220)) (node (node (lf 87045020344130017658339344) (lf 666607517949919240) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1062963875027697804) (lf 3408193) (lf 981870486714122268))) (node (node (node (lf 1368199) (lf 8634103147273783115830) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458380) (lf 7231844329804901122060) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 56631493189671) (lf 126452897726475)) (node (node (lf 5435957257) (lf 1080976068808933452) (lf 5435957257) (lf 5435957257)) (node (lf 12416639127) (lf 7231844335302459260950) (lf 12416639127) (lf 12416639127)) (lf 679987) (lf 1026920779927552054)) (node (node (lf 85232590831888008332066826) (lf 134702523777060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1630279) (lf 828755801064947750) (lf 1630279) (lf 1630279)) (lf 3195163) (lf 126453166309478)) (node (node (lf 12013838499) (lf 7231844327605877866504) (lf 12013838499) (lf 12013838499)) (lf 1712209) (lf 3457357) (lf 8633886968994110799916)))) (node (node (node (node (lf 548899) (lf 8412535051706494795828) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 765686709752250376) (lf 125906229436549) (lf 125906229436549)) (lf 14698569875) (lf 3277151)) (node (node (lf 1155085) (lf 1026926274868215872) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 6124994653782087483412) (lf 35737416622125) (lf 35737416622125)) (lf 1630361895557480490) (lf 9060679704)) (node (node (lf 5570224147) (lf 1080992561483350122) (lf 5570224147) (lf 5570224147)) (node (lf 1581243) (lf 6272613645666841002010) (lf 1581243) (lf 1581243)) (lf 206716307161204) (lf 119855827861576)) (node (node (lf 1279038238836817932) (lf 134703731900490) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 129206375243971) (lf 882806693846089776) (lf 129206375243971) (lf 129206375243971)) (lf 3162411) (lf 105561169854488))) (node (node (node (lf 7158066364012550996100) (lf 98964100251700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 891787499318853640) (lf 11879620745) (lf 11879620745)) (lf 14698496154) (lf 3285391)) (node (node (lf 7527046286980976582794) (lf 1053947873974894656) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 7231844334202947633172) (lf 3959873587) (lf 3959873587)) (lf 15906676941) (lf 94567060275244)) (node (node (lf 46732801187861) (lf 1103464381473275916) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115221553312) (lf 7305649331493499338784) (lf 106115221553312) (lf 106115221553312)) (lf 3514795) (lf 1053954470104891403)) (node (node (lf 6375596055) (lf 7305541231908302716936) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920055308) (lf 108863999950918) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3473717) (lf 810733699665920028))) (node (node (node (lf 11074117765) (lf 1035927976699035702) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 5682272791614206427148) (lf 129205167038635) (lf 129205167038635)) (lf 15772442819) (lf 3375485)) (node (node (lf 1695883) (lf 125352379449416) (lf 1695883) (lf 1695883)) (node (lf 101716973740181) (lf 7674638249566820237332) (lf 101716973740181) (lf 101716973740181)) (lf 1974509) (lf 981883684142137396)) (node (node (lf 10256632915856606773254) (lf 1103490770423824406) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 46734143692867) (lf 7674737335355692335136) (lf 46734143692867) (lf 46734143692867)) (lf 3244303) (lf 1053962168901124186)) (node (node (lf 10625612834976674545680) (lf 6493929528659879837704) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 5436465227) (lf 3547567) (lf 8633995046589074866204))) (node (node (node (lf 40133852274697) (lf 1035927977907241014) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 7305658327697637818380) (lf 97318390292621) (lf 97318390292621)) (lf 15504007367) (lf 94567060045848)) (node (node (lf 9731940489) (lf 1053967664244621396) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 828753600967917590) (lf 12416639157) (lf 12416639157)) (lf 2007219) (lf 864793387331960843)) (node (node (lf 102814874558611) (lf 134701181026340) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027736546106338197510) (lf 891813892429758502) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3440925) (lf 128652189565034)) (node (node (lf 15235113123) (lf 720650713478463496) (lf 15235113123) (lf 15235113123)) (lf 12396716465226540220432) (lf 3244369) (lf 819749698234925100)))) (node (node (node (node (lf 1204357) (lf 864790092555223092) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 7674638242969750470664) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1531287650685190164) (lf 3391845)) (node (node (lf 81000834017446539126980612) (lf 8486421113790339317824) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460909) (lf 7305586274501646270484) (lf 12953460909) (lf 12953460909)) (lf 130307900137643) (lf 810733704162213916)) (node (node (lf 14161191059) (lf 1103469878763061256) (lf 14161191059) (lf 14161191059)) (node (lf 1532063) (lf 6272631660065350516762) (lf 1532063) (lf 1532063)) (lf 2007277) (lf 126452897726536)) (node (node (lf 86322065875085) (lf 1103496271069052996) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314768067) (lf 7674728336952530599984) (lf 129207314768067) (lf 129207314768067)) (lf 3375405) (lf 8053653528))) (node (node (node (lf 2483101701) (lf 1026919679140855860) (lf 2483101701) (lf 2483101701)) (node (lf 12416589961) (lf 5682263784414951669772) (lf 12416589961) (lf 12416589961)) (lf 192420910841886) (lf 3359091)) (node (node (lf 647185) (lf 1035940071326974024) (lf 647185) (lf 647185)) (node (lf 12148170899) (lf 6493992585651732906004) (lf 12148170899) (lf 12148170899)) (lf 1974507) (lf 1053936877918584843)) (node (node (lf 810733704834072708) (lf 134702523580428) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 5033746499) (lf 7305676353091263610912) (lf 5033746499) (lf 5033746499)) (lf 3211529) (lf 125353386082388)) (node (node (lf 10671579287) (lf 5903624711100845686792) (lf 10671579287) (lf 10671579287)) (node (lf 112713566560397) (lf 891820484667686980) (lf 112713566560397) (lf 112713566560397)) (lf 3359035) (lf 810733702887145500))) (node (node (node (lf 13221798021) (lf 918834387595395126) (lf 13221798021) (lf 13221798021)) (node (lf 8633913990596238000266) (lf 6051225687487578062860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1603345245797105700) (lf 3473789)) (node (node (lf 927828394321723526) (lf 131949449314376) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1098979476296319124) (lf 7674728321559367811092) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16174948529) (lf 1053941278180196404)) (node (node (lf 18143619768341) (lf 1103490770692259866) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042054213) (lf 7305676355290286866468) (lf 55531042054213) (lf 55531042054213)) (lf 3195157) (lf 1035953265466703883)) (node (node (lf 12953329821) (lf 7674521149379438624776) (lf 12953329821) (lf 12953329821)) (lf 6375989323) (lf 3260743) (lf 981870488727535644))) (node (node (node (lf 9740205143286557491204) (lf 102260219117626) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 7674638245168773726220) (lf 97318390243469) (lf 97318390243469)) (lf 15503777959) (lf 102263909990424)) (node (node (lf 10805715081) (lf 128650914381908) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 7305703369191469744150) (lf 1531963) (lf 1531963)) (lf 134155586912434) (lf 105562176553024)) (node (node (lf 120409073868947) (lf 1103489671985922086) (lf 120409073868947) (lf 120409073868947)) (node (lf 44535120453701) (lf 7305793449980110340134) (lf 44535120453701) (lf 44535120453701)) (lf 3178785) (lf 85766739034136)) (node (node (lf 10773132750418740527108) (lf 7305649318299359805448) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16174948557) (lf 3391829) (lf 94566053642284))))) (node (node (node (node (node (lf 286725) (lf 1053936877918912556) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 7305658325498614562824) (lf 125906229436579) (lf 125906229436579)) (lf 1728595) (lf 3359067)) (node (node (lf 221195) (lf 918836586618650682) (lf 221195) (lf 221195)) (node (lf 1062946280693907596) (lf 7305793435686459179020) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1974503) (lf 119856096296984)) (node (node (lf 14027202705) (lf 1053962167626055770) (lf 14027202705) (lf 14027202705)) (node (lf 12550824107) (lf 7674728322658879438870) (lf 12550824107) (lf 12550824107)) (lf 958517) (lf 1053947874981527616)) (node (node (lf 1286173) (lf 134702523875376) (lf 1286173) (lf 1286173)) (node (lf 1477224663142137864) (lf 7674755353052736733222) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3227941) (lf 98964099989528))) (node (node (node (lf 1597575) (lf 98964100153396) (lf 1597575) (lf 1597575)) (node (lf 15503646887) (lf 101164197330952) (lf 15503646887) (lf 15503646887)) (lf 1794139) (lf 3424615)) (node (node (lf 112711552868493) (lf 8486484164185122619456) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 7231817312605183361044) (lf 132503030833297) (lf 132503030833297)) (lf 16175177963) (lf 85771235786780)) (node (node (lf 14161240211) (lf 882780301607600136) (lf 14161240211) (lf 14161240211)) (node (lf 21475368992) (lf 7453250302382673575962) (lf 21475368992) (lf 21475368992)) (lf 3252619) (lf 9060679752)) (node (node (lf 87971467526284) (lf 5460866824533992112136) (lf 87971467526284) (lf 87971467526284)) (node (lf 1679437) (lf 7674755358550294872112) (lf 1679437) (lf 1679437)) (lf 3178801) (lf 125352379449368))) (node (node (node (lf 4630683653) (lf 837769594302578742) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 6493920523659648335884) (lf 1400875) (lf 1400875)) (lf 6913040483) (lf 3424633)) (node (node (lf 647199) (lf 128649974677576) (lf 647199) (lf 647199)) (node (lf 12550824083) (lf 7231871355800711905300) (lf 12550824083) (lf 12550824083)) (lf 1925327) (lf 819754097556504628)) (node (node (lf 98966516703364) (lf 134702523645972) (lf 98966516703364) (lf 98966516703364)) (node (lf 13624729795) (lf 891813892027105312) (lf 13624729795) (lf 13624729795)) (lf 3178765) (lf 131950455947348)) (node (node (lf 35736342749213) (lf 7305577260705321746440) (lf 35736342749213) (lf 35736342749213)) (node (lf 130305886822541) (lf 936857580453101638) (lf 130305886822541) (lf 130305886822541)) (lf 3522875) (lf 864776895194464284))) (node (node (node (lf 581639) (lf 8634058111277509328950) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 7453178237092054122508) (lf 24741897609229) (lf 24741897609229)) (lf 15369543845) (lf 9060286475)) (node (node (lf 5435957261) (lf 1026932873280389196) (lf 5435957261) (lf 5435957261)) (node (lf 1396180759362289686) (lf 7674755343157132083220) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 974899) (lf 100064618414134)) (node (node (lf 1269787) (lf 891800695001890848) (lf 1269787) (lf 1269787)) (node (lf 125357547602052) (lf 891802892481642532) (lf 125357547602052) (lf 125357547602052)) (lf 3293463) (lf 125353654681700)) (node (node (lf 2885984291) (lf 6125039683181291503624) (lf 2885984291) (lf 2885984291)) (lf 13893198023) (lf 3195211) (lf 1035913684256079900)))) (node (node (node (node (lf 548875) (lf 1035922480349102124) (lf 548875) (lf 548875)) (node (lf 12148056197) (lf 828755799051681800) (lf 12148056197) (lf 12148056197)) (lf 1728707) (lf 3539291)) (node (node (lf 1269899) (lf 1080966173204283450) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 7674755338759085572108) (lf 3288719399) (lf 3288719399)) (lf 199018786078794) (lf 128649974185995)) (node (node (lf 1812111379) (lf 1053967665184194660) (lf 1812111379) (lf 1812111379)) (node (lf 102816283967642) (lf 891795195900248086) (lf 102816283967642) (lf 102816283967642)) (lf 8121147447) (lf 105562445381696)) (node (node (lf 18143888187405) (lf 134701986332720) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291179273090748661770) (lf 7305793452179133595690) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3260711) (lf 100063611633688))) (node (node (node (lf 1335443) (lf 1026919677798547508) (lf 1335443) (lf 1335443)) (node (lf 1515687) (lf 882780300064096264) (lf 1515687) (lf 1515687)) (lf 120410684874907) (lf 3457387)) (node (node (lf 6346382602072256233604) (lf 1026926276210622528) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 6272613642368306118676) (lf 3691421747) (lf 3691421747)) (lf 16175177957) (lf 85771236081692)) (node (node (lf 29139004497941) (lf 1103496267042521096) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526433) (lf 7674728324857902694426) (lf 12953526433) (lf 12953526433)) (lf 3416479) (lf 1026932874287022156)) (node (node (lf 6375612447) (lf 6493884492663606050824) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 107764488323140) (lf 44535388872717) (lf 44535388872717)) (lf 3375413) (lf 7527046286976412385308))) (node (node (node (lf 11074084997) (lf 918834384642572342) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 7453151215494289850380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15772459235) (lf 3539321)) (node (node (lf 1302673) (lf 1035953265466703944) (lf 1302673) (lf 1302673)) (node (lf 1387172460461703188) (lf 7231916391796985692180) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 24696987728) (lf 918833285130780683)) (node (node (lf 84022336846697872777953286) (lf 1103496267847827476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235375299) (lf 7674728328156437577760) (lf 15235375299) (lf 15235375299)) (lf 3326221) (lf 1026940571136852058)) (node (node (lf 10625473221738958618640) (lf 5903633718300100444168) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1062962225558880396) (lf 3440961) (lf 1026906483658915868))) (node (node (node (lf 1630343) (lf 1026920778652483638) (lf 1630343) (lf 1630343)) (node (lf 1351104630041640972) (lf 7305631306099873546252) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 65427854647335) (lf 128651921014795)) (node (node (lf 3288604689) (lf 1035947767908483156) (lf 3288604689) (lf 3288604689)) (node (lf 101717107859607) (lf 7305631311597431685142) (lf 101717107859607) (lf 101717107859607)) (lf 13651122103079349665842) (lf 1053942377423388726)) (node (node (lf 85232590957989897410068490) (lf 1103489671851704356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56629748359235) (lf 828759099599880230) (lf 56629748359235) (lf 56629748359235)) (lf 3244315) (lf 1080992560946429963)) (node (node (lf 15235063971) (lf 7305631303900850290696) (lf 15235063971) (lf 15235063971)) (lf 62127843418185) (lf 3490125) (lf 810742498980167724)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633895980591412068404) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 828759097586614280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1531287650685304900) (lf 3318163)) (node (node (lf 42334217805837) (lf 1035933474257174592) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446959) (lf 6493929535256949604372) (lf 62126769446959) (lf 62126769446959)) (lf 15906726115) (lf 8053260299)) (node (node (lf 10134659219) (lf 1103458883646619656) (lf 10134659219) (lf 10134659219)) (node (lf 1581239) (lf 6493974574551758274586) (lf 1581239) (lf 1581239)) (lf 206716307161204) (lf 125353386082376)) (node (node (lf 1279039888305586188) (lf 134704134553680) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 129207314784459) (lf 891813893100847152) (lf 129207314784459) (lf 129207314784459)) (lf 3195179) (lf 112155286896664))) (node (node (node (lf 1089541) (lf 981883682867068980) (lf 1089541) (lf 1089541)) (node (lf 1450149) (lf 909801897828368392) (lf 1450149) (lf 1450149)) (lf 120410617757850) (lf 3408241)) (node (node (lf 7527046286980775231620) (lf 1080969471739166784) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 7305631310497920057364) (lf 12282405043) (lf 12282405043)) (lf 15906676909) (lf 918828887084204043)) (node (node (lf 83418980732527781374738436) (lf 1103469879031496716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1597507) (lf 828753601639006240) (lf 1597507) (lf 1597507)) (lf 3547567) (lf 112158239719435)) (node (node (lf 10805829787) (lf 7674476113383164837896) (lf 10805829787) (lf 10805829787)) (node (lf 114912724082885) (lf 936859785516154954) (lf 114912724082885) (lf 114912724082885)) (lf 3506485) (lf 7527082315773431414812))) (node (node (node (lf 13221601413) (lf 100063611781174) (lf 13221601413) (lf 13221601413)) (node (lf 837764100167843978) (lf 7231799293808627335180) (lf 837764100167843978) (lf 837764100167843978)) (lf 8634112179769926238370) (lf 3391869)) (node (node (lf 1302663) (lf 1053968763756265544) (lf 1302663) (lf 1302663)) (node (lf 99517816152213) (lf 891813891221798932) (lf 99517816152213) (lf 99517816152213)) (lf 16175177937) (lf 1026919677798285323)) (node (node (lf 12282159251) (lf 1103496267982045206) (lf 12282159251) (lf 12282159251)) (node (lf 55530505150531) (lf 891800693458386976) (lf 55530505150531) (lf 55530505150531)) (lf 3260687) (lf 119855828107354)) (node (node (lf 10805829789) (lf 828744803935240200) (lf 10805829789) (lf 10805829789)) (lf 5436465223) (lf 3162439) (lf 918820093944234012))) (node (node (node (lf 9739988966106397196292) (lf 1053942376416755766) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577771) (lf 7453250294686092181516) (lf 130304007577771) (lf 130304007577771)) (lf 15504007335) (lf 98965106622488)) (node (node (lf 10805715085) (lf 125352379449428) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 7231871356900223533078) (lf 12953526455) (lf 12953526455)) (lf 1859795) (lf 1053944576715079738)) (node (node (lf 120407060603027) (lf 1103478676869480486) (lf 120407060603027) (lf 120407060603027)) (node (lf 15503777987) (lf 909828290939273254) (lf 15503777987) (lf 15503777987)) (lf 3473693) (lf 131950456012912)) (node (node (lf 8338730055520019054755) (lf 6125057697579801018376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12396716465226540187664) (lf 3260753) (lf 837764096744439852)))) (node (node (node (node (lf 1335429) (lf 981883680853655604) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 792708307516522504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1728711) (lf 3424613)) (node (node (lf 81000834017453136398098442) (lf 918839885153534016) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879686289) (lf 7674521155976508391444) (lf 11879686289) (lf 11879686289)) (lf 15772442827) (lf 819740903416971292)) (node (node (lf 10403111059) (lf 1103472077786349576) (lf 10403111059) (lf 10403111059)) (node (lf 1499295) (lf 6493992588950267789338) (lf 1499295) (lf 1499295)) (lf 1999084) (lf 126450682888203)) (node (node (lf 88521223348365) (lf 134703328510020) (lf 88521223348365) (lf 88521223348365)) (node (lf 8043708269824413548682) (lf 882802290296651824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3440941) (lf 112155823800344))) (node (node (node (lf 4630585349) (lf 8634112153373526245428) (lf 4630585349) (lf 4630585349)) (node (lf 1515697) (lf 5903624713299868942348) (lf 1515697) (lf 1515697)) (lf 1576312102422429726) (lf 3506547)) (node (node (lf 253963) (lf 112158239719496) (lf 253963) (lf 253963)) (node (lf 12550856883) (lf 7305649324896429572116) (lf 12550856883) (lf 12550856883)) (lf 1974503) (lf 1080958476085461003)) (node (node (lf 85771907383428) (lf 1103490769752735756) (lf 85771907383428) (lf 85771907383428)) (node (lf 13356277955) (lf 828759099197227040) (lf 13356277955) (lf 13356277955)) (lf 3227913) (lf 125351037141003)) (node (node (lf 1302683) (lf 6124985639985762959368) (lf 1302683) (lf 1302683)) (node (lf 130305886871693) (lf 7674755369545411149892) (lf 130305886871693) (lf 130305886871693)) (lf 3391803) (lf 7527091322972686172188))) (node (node (node (lf 1105927) (lf 1035927976699134006) (lf 1105927) (lf 1105927)) (node (lf 1053944578863022218) (lf 6272586616372495335436) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 13134604253569890156580) (lf 3506557)) (node (node (lf 1187857) (lf 1053954470104957004) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 882786897133862932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16175177937) (lf 1080962874132037643)) (node (node (lf 13745439023113) (lf 1103472079396962336) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 7305793448880598712356) (lf 55531042086981) (lf 55531042086981)) (lf 3162391) (lf 1053967666190827620)) (node (node (lf 12953329809) (lf 675614717204676616) (lf 12953329809) (lf 12953329809)) (lf 6375989319) (lf 3293511) (lf 8486529180390187106332))) (node (node (node (lf 9740205143287027277830) (lf 981886979388538938) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577741) (lf 882806691430170636) (lf 130304007577741) (lf 130304007577741)) (lf 15504007367) (lf 105562176487448)) (node (node (lf 11879456905) (lf 131949449314388) (lf 11879456905) (lf 11879456905)) (node (lf 32439015923739) (lf 882806692101259286) (lf 32439015923739) (lf 32439015923739)) (lf 2007157) (lf 105562444988480)) (node (node (lf 6862900449933387776138) (lf 1103490771497566246) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 40136939708425) (lf 7674728331454972461094) (lf 40136939708425) (lf 40136939708425)) (lf 3211553) (lf 85769960259608)) (node (node (lf 10773348923200854310916) (lf 6272640657369000624136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14027432081) (lf 3424597) (lf 918828887621337132))))))
set_option maxRecDepth 524288 in
private def p21643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276042809c814302140504251811209420b6c08702d905be043816e8133021404c438f81160e3a1b9c06706e50dd6033837484470194111422180ca08820aac06302a90546031815082a7018c0a9414f80c6053a1c6c08b0719026e042809a813f021404f42cf8a0e0b3a168c50705a11076282841c8837141420d44198a0a106228cc5010a31105e282841688b7140c22d445d8a06117230fc6490c4d15ae324856a8c37192430f45258c8214922c3c6410b0d17963288c2e8a43194429045d58ca217922e9c5d50ba5171e2ea85c68b7317542dc45a58baa16922bdc5d50af5183630d860c8c07186c30145ef8c3617ba2bcc61b0af118a631d862e8bdb18ec2f645e38c76178a310c63b0c4114a633185288c33198c31445c98b9218622fcc5c90bf1185631a86148b0718d42c145238ca6148a2c2c6530b09146e330851a8c7f197c28d463d8cba146a277c63f09dd14a631e84ee802f14a400b45258a4a005a291c523002d14862908016987f04440318c3e991f06ac64745cb8a0e172a605c09118150e7e049839e816f023405b40b3811a02ca16fc50b05bd0b8628582e08743024c1d0422980da08a212fc09104bd095e048825684b3024412c425d812209721bdc06f06f5056e035815a8163023405840af811a02ba05ac08d016911a6284846885bb142c16e42e38a160b8a16dc50b05b50606047818082ff023c0bf4bfb8a162fea64ac05117e107c603681f097bf14445ef4c93896a147a648c1b9186301ac6184c8f810e043c0c4816a991b09bc2da85a18c76168262cc0eb18b1322e1e2851e991303dc643c08d01622f64057455180d606e40ad40c981920f642a886510afa17c40e9829907e932162568286990702140728269008602625f3c05117cd087e032821e819303cc1ec80c88aaf155c0644c81820e0f8c06e4c5198a2027263fc0fb034d31f619e8c3a98f7175c29d4c77874e10122f3c6530bcd176e04880dc8747024c1d142a7854e03722aac0c90aa2155432886410a76176c63b8372874b024c1d24c7987060fca63bc00900f531d601c809c98e714fc2cc455b8ab60322638c0c90aa2194429d807a98df01840b08150988b14fc2fa42ff85fe2f7a617c55101913096612821e8c2f018430b45ab8a7e16aa03fc0e900c201fa30bc03d00ed16460b080e9051e159e03085670c2e164410e8011000e30ba2b3c0610a86159c6224c39802e032461c85228b37185c2cd4c6d822e318a2f0c5c90bc1314662880c88aa7154c06446598a7e152a127c089049d16fe32c85be98d717e42e4854e98ab023407c827d18a931a632385ce8a5b14b42fc45158a2a195e28d86450cb2195a28bc5010812145a29ac5350c051936283864c8c13196430446478c92191a2acc559019117f632c85fc8b970ac416745bd864a172c2de4c6785620b3628382cc8c7303dc31c4c6587ca0372627c0f5189d318e03581c105da056a326c2b10c99165632885948b1b19042c64c618b0214fe320853e98b3019462c4c5f82c20732293c0630a4d1936166864d0605158e33185bc8a4f03242aa85270ac6055262ec2390509316e0268bf098b300ec03b45498ca615225efc4ef0a362f7c31e4c5797ee117262ac055015d165e329859698a7077419a4c518aa219442a34c4f811a012c0574c4d809601340d2452d819214b42ad4c4b8aaa0322624c6410bb5311e19e8374988b01dc002814e8b53026414d85490ca616a2621c09307c203722d6c6410ac514ae29585ac8c7302340cf86388abf19442af4c3580c630d2620c063007a03a40b08c2b80ee306e0648c1b0a7515c631a85708b1330ac2c44c3f8362053a61ec6510b1115b6329856c8baf19442eb4c3b8192155429385db06e530e63298552986f15f40e74183811e060a61ac111186703242aa85270ac60542618c11702b530be0a78077185b157c615c6510a751576329855c84b7024412d4c298a561642613c449091e14e629c86288c5719643154c258b2203242958558830b023c08f81848b4f0a6c06485a7183719442a8463980a602ba299c5330c7116ee04781848a6f14dc2dd464d983616f228bc4190c06145c29ac5350c99308e05283d0984314342894c1f82d206422d8c6590b6119562858654983b0a4c1924655856e0b7229cc5390bff195428d41ef83de00d22e5c5390b9514c62ff85310cb7196c28d4c1b8cc616ba60cc12b17eb0b3c2d9c51b17ea16ca60bc3270b9a14be29786570a3515d62ba8c158c9217fa2fdc5fb0c0f198c3034c138aea304632485b2981f00bc0188456981b02940ed81a2981707d412c4c09803a00c41b14c07861e301604881eb04b12fb61a38bec9807024c1f383470749300608b813c8acb18d42b24bff86f62ff623a84fc97f70ae416d4bf981aa036401a4bf78a36187c5fac6490cb507be0f681ef09f92fce1ea83f497e303f4040c06901011846328861097df175c32885f097db024c1f3839e97cb024c1a08be497d70f8c5f4c06f067e0dea5f3c069020202025f2c3b707c20e7a5f1c51b064a195c32c85cc840f0854103803497c313cc28f4bdf8cc619525eec38b0925187632c861c97b713cc5ecc4b90a3d2f5e11382f297ab0e2c2164bd38a022f462878516979f140428b84e705992f3614c84d297970ad418041f183e208a2289c5010a25) (ReplayFast.packedGroup 6 0x245230fc61f0dd215ac37784190c0218a42488bdd089a23a2377c50510162424375c29917c51ba637488a70dd622aa374c4190c0218a42488bdd089a227230fc61f1142226c44988a307160fbc5c38b69174e30bc547461f8dd2187c47788f10dd711345e98d0909211ba63ff88e111c60a645e984d10a66192a30fcbdd0c5a18ac323863717a62024464886711fd15ae6348bd282cb135424d82470dde15ac2458165096a1e343c587890a0a0e2c681456b848e132423c84850bb6109437586e90dce101c224835d0922106c238cc150c59059624584b7096a1fc40b2886510be145c43a4165889a1244316862b0c8e15ac30f86370a26059423887f510ae21e4426838117991fc627184910c5618dc3f8850d0fea217442b887910ce21323f8c85510b21fc4439884b10cf0fbc5e646ef8dde218443388770bb6145c264850d10e135c615c8d669adf041407b8a509adb00e41d5809a9ad710a41c64d6980b2050a6b3c1bb0641359619781bb05ca0c8415c82fa9ac7322c2a54d61821a044451e4d5f824a16ea6aec5cd064d30ce0318c3298e731cc1274d5b84ca31d60f4824e82d706c463a856f02d5356622884fc9aaf0a8c25c8d55814e0a1a6a9c28d03ce098c1284d4187ce35026a8c1bf06160c826a7c30b04ad353613f80f90165352e05681a69a93111c22e4d47853a0cd26a2c20905b5051e08c817e8283051c00e81409a1718a46854d43894e147a6a0c34706f534fe25b851e9a7b141431e4d3b88b634e630d862c86d7141c31e436186c200841b544d38c7a14cc2694d3781f602ca69ac5b9059934ce27c84689a63182c2f683b29a5f022c0428c2586be30941d94d2d85720c3a695c5fd0c3a116c694c4e9082d347604280891a45345615c82e09a0717fc30c8492992718f431484948ed718642ce47698b8230442e5475d84aa0c3a3a8c5010a291d061cb84308e6705e4219471f982a1062382c6450a251aee2848c928d5305e4336c40d08650fee336876b07f6182c31485ed0c1a022c042871f0ed2343c3ae8705096a12dc39986bb07620fb4354471f8e3e1ccc1fd860b0bda022c042866d0ed60ec41f6860d0e0a1aa425686ba8e3f0fec30684ab0e0b345428f46a987f6183c2bd860b0b42021c042808904da0a643828443038607740c986a88cdb0fec30586291a050fee043808b07f6101c336842d0ea119b620683fb810e022c3a08d010ea20fec354871f0cda020c21981731a0f130406e8d270aef100c22143fb8e3e19b40418d1d0ea210cc2bb83fb080606fc06e45778e3e110c0e185771a0e147a2bbc71f010e0214284875d097a064c3b485770c52343a634cc69064d349e0ed81d701b9341e043808b010a12c468387330c6618c42bd85ef0762064c1f68d258386110a691c29904d934362d085c28e3f34743a8876b1a1a1ccc3a085050e3d348609a81948e3f14bc31b84cf07de1c7a686cd0d1a4210c2686cd0d1a430e5c1c884ca9a1b101c3a0808b011234843b484cb09260f943168629182a105c1a98d0d079134862798c9e9a3f126428f4d1d810e022c68087408ae7158c2b94d1b8a12147a68cc57b0a35345e28385ff0562158c1824d1589fe18fa689c2b1060934462f785030c7d343e04580891a09343625a875d1a17140c31e4d098c8e18b2681c08b011212f46814d078116022425784a70eba1da4682c4490929340e24987689a0310242164cff80ca177c6248c291896003410f4cfd811a03dc06e4cfb80ae02c267cc5490bb129f607680e101d629f267bcc7b00f533d62af854699e7063c04c4cf1809602c226ec4dd19df0f942654ced837a047c0bf4ceb89720f3a674c4db0559332604c8cc9039d339e0de815a998b10342184bc981ce01141d7809c978b12a4662412782fe060c0938430978702b40d1434b86960f641ef8bc286972f241eb8bc486930d2c1a484fc99cb17841b94ce387c60dea653c27f194d16260f286170b120872670c2b705b5337e1ec85e499bb01ac0e080dc99b700e41c183af00f2336632c809a99af12ac2524c378abe30da66ac0e1007201da189c31301b9334e258851e99a304fc0a3811b05b5333e19c8372999b07040358c649997073c04d8cc98a9215fa628cc5106cd331e17884fc998b113c2524c6198c2073a64dc0f51935330e158830099830ebc04d4cbf82a2159400b4cbd997603dc3314cbb89be147a65cc2810a3d32de2b185fe996b0cfc1b14cb38bca30da658c5b3059932be2ab8615087932b617e816a995714fc03d4ca98a160bea653c3c5016532960e08c30994706c4088815099430fac06e4c9f8956147a64ecbf708bd326e02580809933119c1b34c9785fa0c8c1904c8b8a7e01da644c0fb078602ca640c33f06cd31e629d855f0c5d31d62d6815098df30b403b4c51868a0d0c27e405580aa0a041e380b2988f06cc2f24c3f80ee30b461f4c418abe0542617c28f01ca010c13485a8984b17bc31f4bff8b1e15940aa466399161012330c053033e322232fc11102a9032607980c88b5302142d4465d810a3142329c065184919460378bfe8c9306b4620464181da31e21fbc3d907ed18ee1ee8c468c6b01bc640462f835a31ba2c8c1ad0b21189e0428c7480f7018403d407780c201da03ec06100f901e6030807888bf140c22f416b810e05aa10ec0650439)) (q (ReplayFast.packedGroup 6 0x35e62d98686958308e45604d77804e00642848367129135d657f8161168932665d9837f17592c6e0138019193129965328b1b031a29ba532c18f031229926b9c06f00d62bbc0af8ab69ae3122c11f823908d628644fd8d5d83ca2e1a69dc33d071930d60d88c349a6b13ec2124d33804e0064258846306c9342625884a70741285e14784db142d33e6223845a996f0e0c5824cab80d2288261cc06f18720e041c18ada987301bc03489c706fa2712559c06b00d22aca0a5c14d029630e2636c38107062ea2634c53b0bae0dca617ccf9013530b6013801908c60d9a10dc6170a76086c2f24bff8c4a3522559ca991566270c035806915d705744eb4ab380d62a6403489ea95332acc0b0816315312ace559815f15d5088e5ff82229833057c5814bd182f206825e7c10d18652f36037806b00d22c045118161168d2f1625b82131a660b6a5dfc06d00d60adc1794ba78a8217741c08373001201e20a9cc2d02a52e1e147865296d313dc27d81f6964b0fcc65585f4963f0fac1bd4b1d877a2c5e1a0839e962b043c0c6816c82df10a40b7465f8362197a589c063036a1562557c40f069e13f2552c19d028d2a8e63485189543077c1ff8442951f02b425c83cc94d303ec530c1a3034e04642dd4a5d8a5e072c6ae4a5b87d2127c1a783a094ab349c22146d18c52123a351c6290c151a6e368869b02661a8a368c131025e1b424d5c6450c3a116a4acc35d0c9b112422d44e789ca139c32648b1881a10c46a08424914f0d6c22d48938bde188a1dac0970c7a17b41da4859889234ec24747ff889a123a3aac4b9015a0a1a3a7c507114d1bce5018b7306fe2dd2376c44908ba189669a86248dcb304416646dd86660234048829d0db3082414146d584120b8a199c3330df6195c37243338cfa1b1c34f83330d8a1abc36a88b10d8a19f435782b502d21a8444987748dab02340478739012e10e43ad816914c11b261f784ce8d8f1a7c37946a1812602445e2808d005a006c25586a08d630d7c22d44ef89de1aae30184168d4f12bc28f469f8a0219ce29786450a31193e28987ff0c890cce19986730c9e1a7c32b86b08d430d9c1e7469f853a02340488287050612b425b81f905f21a7c28986450c3a16c463386dd10961b6234fc4e30a1e1b1c3768c670d3b1174348c6210b69193e32783328d1b0abc09782ce8d0f0abc1674673866619cc327c64f0dc919f6046808f12b1193e28082f90cfa1b2415786870d4204bc32782ce8d0f1b241578501011a023c5e886450b621a14167467386660be433986570a021b1c35388668ce70cbc33946799822319a339c2f9066619e434f869d0a0219cc2e5864f8b72193c5e846798052006c17c813d04c22164049808d012200ac0478755049a1a1c4d58a6914aa296c0ae86910cf22f1410b868d03f62972343c2f902d210e436a81690052006c09e8755049a0984049808d012200ac3558687178a04bc10b874f03f62aac0c58a4094d30994133818f162e08cc58949ab811a023c51e826504ce2a941198aa0914f16cc6334893849a229a3aac09111261d540c5818d155d1d56449808d012229140c48a688d571d54355495983ba068a470c38b091d1b4e20484188d4f0234047868582560692339c6730d4e19e409a86848d4f04c409786d28ce719cc34e81330d4d0cce37d833312b2238435749598de60ad4046808f05f21b8c2838c19034923be20481330c9b106416786058b721812199c08d011e23bc35782f90dc619344ac86c50666024c0468091011e26ac0fd8767178a1dd41268a5f04d22c924d5c08d0122023c52e8b1d04ca2c7a326c2f90dc607e43264959811a0244047828306670ccc0d148ef91de25640c3808d0052006c048808f05f21a6409e86e3025e28f45508267154525660c3808d0052006c048808f04660be434c813d0dc604bc51e8aa504ca2a8a477c6f3056a1b14046809106061704608829d050607e463382f90dc511ce23984fc91c305a4458c4390eb522a61f6863d0a66133a453c091011e0c144ac8cb6914712cc14348a1849a0c14248889d8c52170a44dc63d0c42116a449c08d0122023c52f8b15031e2a8a439c629092121c61268b148eab05a43aa484b88921172173c50f05cd14de2dc884a85cf0b9c28985370c9d219e1588bf48873024c047843890cb142c28f485f811a023c0d248598052034c0ad471f8e3e196a298c531082d212e32785128873103421c47ff8a0e14ba3f8c24d0bfe158c180478d83e607d427e478b81120a342ac452180ca079429047898cda0e923b8c08b07ba17923abc0e501de26aa3a3c0f904ea02ca3a1c1bf0e770c2c0bf472f82061c1e0dd80dc8e0306ec19883208b9f0c9c2e685cf0b62191c5e746ef8892117a374c5db01ba023c187461f8c3e1c441ae872e8c3f0d7c1ac871682cb0bec6b881bb03c2142c1908187038608fc11c822f05c204ac63681990276067c18782470cda147c24d84d50882059430f84c908f212142ed8425004a009c203825906ce0e945ed86e90e021bbc383856b0ee11c063ab856b0e011bbe20c86010c5212445ee84490e5d1ba638987430e7a1d1c396873b07de0d6c1c58bbe8c3f1354265848b07d60fa425b84b5084a101c30f86e911fa195e280865717a51ba637488a9116222d428885168dd314142b588110dd6) (q (ReplayFast.packedGroup 6 0x5842054219819201cc037806b160a11045a5816107da0e142f186950c961462039c0c900de01ac1bf838105aa01cc64c869315fd01ce1c0837f019211bc16a837f019201ac22080731536058455a4073888214b416a807500e60dfc0648643137a04541bf80c908820b540b0806d1672259432181b507be2c445a6808b067a08fc10c8b40937b0e9c036806b00be2bdc57681af022a0f1452b8239047e2bc41b88afa88df11bc56e49bb847e2e7216ac64301920dfc16a83df081706d434a86830a3219142fe841b081610244cdc151129b10ec2e4856885ab01ac57f895315361a5428c86450bfa008c00c81430d060b545b5841b080e13f2349c1610b0f11045a2452d87020dfc06486430a5a0f7c06c80cd00da01ac02f8d7715ba2a6c5638405036a11042708a15156a2b3c5258161010a2d9a296c46d08df0e041bf80c900d62c1c0368b7f175a008c00c813f0286061c16c8b6103ca11bc5a78161139911be321838106fe03240358b07036a2eb40368b7f13360f7c0cc819f047e2cbc53e8b9d010e08641b78b8688db2d5c06c80cd1415032600c802701920d8a1f8c06f00d61092064ca2b019108060358069035e06d44e740c98c86032456b83f107be01a423689cb0b0e0f0c22089a7137a038c100446d95ae190c06483f108de06d41ef806d047e11b429683c3077a2b2c4a68ad515ce022c19e82188a5b01b402f8a511486291c1db8441149e28fc045816116cd11b61ef83a708de06d411f806d00be0214070846d076e110411c869315862ac455e852d02c2185c10d81528d27038401c808500da017c349816116ce01dc55c853d04d2152404e469380da017c5568371155514b602f8ab115a62af40b0863b18f6185a236c46d15a911be1d3806b153e0f0c2208a3b152206bc237823f152d11be03580691376038401c806d152a017c1b882391525086614780eb00be2d9c62580731892044c1ba80110432149a236c0e1007201b4565805f06e22b021f8c64301920f7c56b838100d2161c237806b137606d41d3805f07e214b4079846c8a5b14b41fa43f187e208022c3c0850116269c1de89c8840301a4237806b137606d402f8cae81932b5c321806f15b228ac571806f00d2271c5d7806b153a06d41ec80ed00da2b2402f8027003203245cf8c4b0ab6161c2c685f904020d941d383f5099a122c2358239043e079455f420188b2119c55f803d03ca0804324821d05962adc172832f05f503260378069138e01ac54e8aa9156e0584349806f00d62a7403489c702c22ebc0da80ed00be0e9c0648a4d077a2b843b8853b1636185c55f40c980de01ac54e8069138e05845d781b507b203b402f8085007219740648ad09553109c0378069138e2ebc0358a9d036a0f64076805f15522ef62ad85c908752aa6066806f003202140458087149a2b84554819b077a02c25d7c06d00de2b241478ad1847e2b425cfc0d900de02140458a4d163a2b825b5c06f00d613dc2124ad98cea2b6256bc67515ae2b6651b851e95af2b5c5158ad895af2b5c00c806900de01ac011838113862c6c5b581429717172421e4ad780de28ac56b4b6b9a6a0b6a29ac535082d2d9e075828f16c71794619853b000a01da5adc9a10706266256fc1e90ca528de06c80cd078234cc2024a1f81d601bc0368b5b14ea00f41348d630c4d285600c8d3713ff12cc28f4371851e0794134865d013a0dc42a5858d043d26e60368069051e0a344ff45378a1e14dc3434675804e006428483668c87190c034867515be110451389f500d226e411f8a1e937301ac03489df035a03bc034893101b203344dc8a0b997610124dcc069126228ac517851f074e01a40368a0b051e01bc51a805f004a2c4425c84ab078a28dc12c89b907b6285402282650cb92b7e33a864300d22b7c51c837d145e28ae6168114893b0f5c034805f093a284404482910bca151c5b18a2b09aa35c2515c0d9019a01a40138019096a12dc23280b3074227ec4d98a2b04ce0eac04e4b63894e12a46b8449d80d200945b18259094e12a424e8d71011628aa5b1c4b7096609ec6b8808513652d5e01180190a16050a39ec0230032050a396c61f0e5a0d6c39e4adf8cea01a40378a348ceb2b7c33a4b1181b2033426f83b908092b7e1bf838301b20334037806b15be11045878b5713460584341851f19760d7420284b50d112b7e0378bc68ceb19d432149cd81d201ac5838b61035a27324dfcb4b07022d3a33ac027003219d456f8381137e2b965e0844116a12b7e037802700322ef44dfc36706c612d408a4675937e01bc0358023003203a433a8bb5161e06b40a1813f05b2061c4e68b668ceb26fc1c0867515bd2a2611f8b9e8ceb03640668023003200944e0899f175e050c65d851f05b210141e284b909562d8c544867504b208fc134826717152706013801913812b7e074806b004600645e08b11035a2c6c09f8b6b030e27366308616937f009c00c89bf13830d9c35d8362937f01bc03589bf07022ef24dfcbc108822c240b08b508d2730e4013801906ca1a041f784890d25190e0378ae50c860dfc6bb855915bd190e03489cc8ab330b428f446f80d201b44df828f08db08fc4e0414b84d2197208ac023003221940a14113851e017c2a98559170e148c614846f08da044c08a821d0a52052c32185130d29) (ReplayFast.packedGroup 6 0x1b400c858d16ea29d45be80b1015e0f1c185823f18b91636024810d030e05940c7816300de1634540823f14f61d5e63c8c588b1b052c0b28757019a006405880af097201bc1de858c8eaf033400c80b1015e12e41e486938cea147a338c06f00460a3c14887431711190e0c4818702c603a403780cd00da01ac02f801914ca2c8c5958ae9165a02c40d683bd166208fc04583d5165231641478c1a877f06b41df449d835a11b607483be8297052c0d6806b00de06bc587414b82ca01240b180e90076052c205cc8b0b01052e0b2804902c603a40e7806f00920594236818f00d62964086806d14ea2a040b180e90076127451b8a8702962c4411c8485151601dc538840b0676148429d449d80de24fc28f446d8312061c06b80cd0046006405883bb08da33140c0446d80de25741b8416580de01a4024806b1256288c4ed810d02ca27bc0ae81ad02a216b42c0846d1466190c071849c8c8701a4037806b13b606b40ae892b039e063c24ec371136911b6034806f00d6276c0d6810d02ba05442d685811256033400c80f1039e061c0c78c87136911960c780e3013505960378069088201ac4ed8a35036a28cc1ec810d08ca0774066846d13c6021c24e823f143603cc29382e502c91276034806f00da281c147823f143511b6034806f1466061c0368a071256017c0cd89b50a3e021402080e7185a28a4660823f0a8e286c14785e488cb035c066832f03c10dbe0c78cca83d301bc03489ed13e60df44f7411386fa2822064c9b706fa26ca039ca1906fa2872024c0730192190c037806b00d2017c0128049022611b40f4836f145227bc4ed89c70882147c0da8a330cc20f644da804501ce0ebc11f8a1b051e197413082651426126c12c436f83d201ac03483df06de27144ec89ed036a110428f8a2d0cc226cc04280e7093a010c4fd84d508ca35c21b7c06906de1104338823f13d119c61b7844103d218ee28f828f00d208041ef805f0432052c588875708d627c467f863a86df0df41ef81e900d2017c1b7866b13e606d433089b7047e2874337cb8b010a0a3c072855a88db044c03980c900de01a45118a2113d60ee61be84411449044e02480730192190c0378069035e044c4928a2314420f7c1be8a2504660ee41b889b08773153c06c80cd00d2017c011808501c601142ad8a170522101450783a70136061c0c5874313c108ce034806f14460f7c5c54113809201cc064864303d2044c037806914520ee44da804501c606bc0e18443197608cc28f43b98386110c1b8c2190a3d08ce06c80cd00de01a402f8025080a0e9c25c84ab077209645188a1307ba0a4432e826504ce286c11989fc8433036406683c5142a1012089c1c3019201cc1b8844300d208644e2866f078a044c4d34219838603240398371088601a410c846d078a044c4d9421980e6190c02481c306e2110c1ef81af019a009419c866f07fa12e425a84ab078a102c12c867104320cb41564219838601a402f82190ab61d5c07189ae84330a3c10c467187be070c2f0837508d6052a337c0d9019a1014257872c8cd701ac03489d906fa27721b8c07303d2147a1b7c0691872272a0f4c0690046006428581431231044e0718085019201cc0248643035e04541ef806903d2249c11c823f13f628640f28043170e0dbc08941e98c8601cc024823906fa038c04281af07be070c06c80cd00d2009411f81e9124628744fc81e51976147c202814b097212ac23582590ca608661488a0c83d3038c04283df035e017c1478cae82970364066851d088632ec20284b50915045606c80cd00d601a402f891b13b226a41be804501c6277465d8405047208fc1d389d106e22752024c0730192190c037806d00d601a45038a0313a628141ef81b506fa282422089e700d201b449080d9019a017c012851f1976101411c823f074e12e425583c513ee280412c89ad009203bc4dc814a80e70364066806f00da01ac0398219070604545ba8af9170625fc2208b3b02c2147c65d8405047208fc1d383c5143e2dc208ac07303d201bc08a894b0a3d16365ad851e877f058416acc6100ed07a610c838300e601bc1df82d503d207942c6823916c9163606c80cd00de009426f8405047212e4255825916b90efe10c803f070601cc064864301b20334037806b00be009464c8b0109be2c4422081b5080a2ec45e68b47097212ac04583dd01d209645c6829118550d2e29d807685ab086401f80730c860364066806f00d6009411c823f05aa110c26f8b11080a0e9c25c84b509560f1412c848b081611ac1a58afd16862e245d081b501d20a441ee8652869701bc03580eb051e087c2c58c3d1852152429d807706962bcc2378a5886972c4c0b083dd16a50b5610c838300e601bc2208b65174608641c1806b00e601bc2208b0d007e190c06c802701d60a3c26a82d508d6121410f858b185215242058b1307ba0d2c24c83a1074e0efc546846f84d20272205c6710cd60d6c28c86690c8a12ac3158d0f0cdd0b5606c848b0952132a10cc0730192190c066806f00da01ac5d48adb13322c145be81b504322eec07683d905aa2d2c28f846f047e2e6c147840b043a0b94296c32f02c911be037806d16fa079411c8b5e881701bc0368b7d051e017c2c68c2918961e2c0428b8f150e09ec31c42d580de2eec1ec806b160a)))) (q (q (ReplayFast.packedGroup 6 0x23a20e3c0f519e104de2298034822b0cec1d4838c819b11e458f40c9823e318a04cc255050901d619c83d71792152c039cc4906e501b6028808080bf143422389ab0a25012602f8075009201cc036837f013200ec220806b01b2033428f8371146e2bb45848a5701d2058c0d784df18ee0dba04cc06b0cea254a036c07300d601a402f809900ea246c28f844100d601a44ef8201139e01b44e9891b146e086408a407380be01d40398c2d00be01d4349807380d619ac1bf8381160d017e03a89c100e60dfc1c0805f15ca06d4064405f813201d4039837f0702270402f806d16fe01240af858d1375017e220804900e6057c332807506fe00ec4e0810d013201b402f81ad01922e042c681c681930124039815f00ea0dfc08683df029615a434185c90d2a04dc21d405f80da017c5a88b39036a0f7c11f8b67168101ce024809900ea01b4034838702ba01cc22089f5123a08fc4f3863b13d101ce037806b069601a403a89c100e60322089c40d08490326517837d147101ce0248075013227041c381e90a3e01d41ef81b51382044c04c806900be08fc03982210cde0322110c0cd00d2006405984b704f612cc140872d091628b450889fb08d603cc0448d5c83d304ac086815d03d2044c06c806f00d601a4013851f096208fc25a84ab00e6122c147846b0472109427d840d05c20e94295869b07960b940cd82210b1e15941c24521833602c21c3c6951382012408680750d06146432285fd070e0df41eb83b900d228bc0da899a870f146432585e3070e1a0c1ac868106ba1aec34443b98812105a1c2c65f02aa06d44f2434b89e6109206bc1ad01ad08ce1728d50822701b403481131409071e0748ad918de052c54441378a32102429a40d781de30ca04cc04902560264559806900ea01ac06b89d70702110460c40d7809202640af80d700d201240958099156601d41dc8caa81af01a404c804902be04da04cc0690132035c512807506fa288409bc9250ab1035e034806b0132275c06b8569088227ac0d68233144d035e22080690132012403589d7021a27ac0d68150813304dc07480eb01c201d41c0837f01ae2e645ca8a7901322cfa06bc13701d2038403a837f01b2033406b84e1080a071c1e18586838f110453540d780de01d41c08c99026e0384542899701ae0f1c28f4137809200ec03b853b0abe01d41c0804900d604dc581810d02962ee209bc13708822b64024806b0a76157c03a838116922c0c0b2c1ad029f04340a8414b836a054209bc53b0abe01d41c0837f009201ac5d68aff021a11043178b4480eb01bc0b2813700ea052c63684411765052e024806b00de01d4580816502be04dc01d8441176603b41a5807502ca01ac0378b01026e11045d980ed176a06d41ec8993029e2e5c198814b0a3d053e037806d16ea01a402f802505260a3c2f28089010a021c5c68a811656091413c8d4e81af009c00c8362813319d406c8cbc80eb071c0248165026e08fc01d806f025601ac0a7815f00ea2bf4035806f00da2be411c8af303ca0a3c33a80d7019a009c00c832f0a5607841728187043a162c2a4809914b2147c23183c706c902661348098829f05940248137047e01bc11c803b025601ac1c280ed00ee14ec2af85430a422bf4086852b05ca2e940da814e8a8701bc11c803b025601b40358af9021a03b403b853b0abe01ac037806d15f214ac172814f036a2e12290c0ed0d2a070c095828f04721484172852b81ae0cbc1908d1505f5148633d858905ee0bd433f85cf0ced0e160b2813700de071c220869506a608fc0368b8317460e1414780eb0bc6192c11c851316ca143c2c441c782ca012409b8441038e057c1dfc69f0d290d5611c82e085ab0a6419541c780de01ac65b8b0c8297033401380191a660ab425c84b706c904de037814b168e04dc11f8b42826f0124037814b00da2cec5a3812b02ca35cc06b802318b20a3c29d8595026e061c0e38a6f14ca1d0c0bf8b3d05fa356a0e3c04902ca052c0378b47026e061c0958d7300da2cec62c85430a560a3c07580cd003202bc130829b064e174c03789670a3504de037806b15de04340958d7300da2cec62c853b0a7a16142ae854901d600ec09b81c716aa0b545a5835906aa026c5378239166a1484045866907762d4a16ac06f004e00641b183a70786026c53741c780da01bc59d80eb019a009c00c802507da0e0c4df8b1b06c60d9c59a83a708b2079404d81ff14de098413180af167a353c0d0414b8092059401d806f00da01ac07481630296071c1df82d5018e06b457c8b0d15fa0e0c62c8b050a7a15042a285850b0617e40ea806b00de01b457c802700322c6c1b1836715e60e9c22c81e507ea0a640ff458d821a1d5a16ac1650092058c074803b05a90efe0e3816501d2012401d806f00d608fc1df8b00838f052c0b2804902c603a406b80cd00de01b40118019030e063c0c481c717062a3459980af02fe098417e858d18aa09d45b28b910c2e07941488c728b1b008c06b817f05fa01bc0368b83174619c462c853b0b2a1d0c63a8b90838f01240c7818702ca058c074806f019a01b4035805f00320e0c321858d16022be452c8b05016202bc1de8261047e2c2c57e867101160f5462c853b0a86179429581c705351636011818701ae01240b283830c8605fc0c7806f019a) (q (ReplayFast.packedGroup 6 0x1f543d887e50f821f841af81fb088e0abc312845e8dfb0e2418d825d097e1c0c37e84490f5e1efc0fd82af0da20b32381c5050c861f7a22dc50504ba1edc3dd845b0f7109761d884c104b9080618d802704021cc438147358766224c22f4703826a14141c487350e7e16cc34387f3012e1c0a39fcd7910b51cd66bc886c8e63009c100831b071217ae36f85ea8e43188432646d18da216d22f5c5050a3616e461381350d0e21ba100c4bf07121c8441587ed107620fc1af8097088e0ecc10085ea8e430e2428284bf0e421bf4391c64310711c8661388288e33141c0fd86be8e130abc16647038a0a309237ec50508b70d7c1f8c4491135080630d845a804f0fc4100831d004d1bd628685130daf1914315848e8d1f11243584027812613041d0802701ba0a9c201828719fa110a33bc63f0b660b3c30184ed0835080624482008bd310540be843289d30f841d04201848e0fc43678389063612fc2f482010b9e13a447e88df11f2017c1ad88c689d3173c28384e906be1a3c3f4867710ed1a3e25f85cf09ce017c3474201897e17a436b820111e91b5e28386d709be23ca36bc50709be1f7c33b886a8bd317a436b85050dea173c415883f06be017a37ac83b09be20e2274c8eb0dbe1f52100c6f50402243c36f87e08403141c649863f09d2180c20b841906b2080237ac8e70fa61b7e09a84e789ce193a36dc34707ce0e8236bc83d0b9e210a367c17917c210ca337c3410cdd1b2e1f886cb01b60e941a68c030d9b070421246cb804a1b2c18784f50a3d1b2e1f88181006213041d246bf8892315a1f8c391004a024c18e851f09e60fc41538d5501b91af6316861b0c991ae6280850310791ade02487268d67012437e46a580921c821e8c02707a11a6e20780348c1310243044693806200840a146098a2619142fe860908323404095816703490f4606c83a4804b00941e886928d2b141c433469387d2097c01983a485cf06f408f818082d71fa43ed82fd06361f041578bd305ce19142d886091a020b3c099816a87a3009418e83e9074a1a4c1a083ff014e0f42238c47108311a4e1d280270bb51a3e09a87e48d17111c44d46898812111c1578bde8d0700d41638681882213f233fc4091a0217ec20b417b8822055c212402582f602b43548025034a10cc20a825f003e050a012c6a9072205cc056867f0516009414f85da804b009412f467f83d6097a0bdc17b0cd919ee14e828a8cef04d46bc45ef8a02141441a4393836e03720bdc093072205ec31385ee82f710bc1c88393012605f412983f102f600d41ff80a708860f44081805d051519d60fc82d08ce3141409a865e8cdf0834234466b8a02190a334c0490d95199628685148cbf16cc16846438a721ffa31dc0490e25189e067825f005e05fa0bdc17b01b917be3a181bf004603722f4c82f1066173e28185ce8bc7304460a841909da0b3a2e7c449192516a60768b248b1b038c664458981ca16a22a1c0ed174d0266256809888df010c237416f836605ba257c0e7198105ae088816a89370104679446581ce336a1fbc0f107ed04561ea811487f70104232438d823e339a1c3c0fb194d0e16070862684df1284605401984de129c00c84a90ec60e1425686bf03f6021404485430d7d09be1c2801904de0e1c1d38507071a0fec24d425d87460e84019834d0e6609721fdc38500320fec13743b182f210cc27d830e871b09bc28383b084df0e1c045808501121dbc1c684af0ec207ec13785a30bde0ecc1af87448abb021c0448d1287f7141c0458089090e0fec26fc44d1925126e25d863d011602243148495089a12141fd43b1896e12cc26f8762871b1dbc25986bc80330e142ae83b100320e34043808909361c2437a84ad09520ac42c68d0d0609126e2e7849b095a12a41c3808b010a0ecc2c486b906d6168468e43b1870e141c043808b010a126c25485cf07660ec41f68443038616243528d190325163604280890d66161c381449b871a0e1c2c6874480331aa41c383a70032126a2c4c35f0b11126e1c68507010e022c3a9863f0c1a34043a24019810e022c042808900320fb42218499093629dc0cd8b26803312b404180870116021404484990936131c5c98a77164e34dc07d8171003203722e7c5ed06d515762ae83848b0f07ec137455d871a0e1c2ae85870b1212a42c6c723011602141f78359076217ac60a841d02661a3a2c4c08b010a1c641f78359076217ac60a841d02661a2a2c3c3870a0e34ba2aec387010e022c04280890e8a12b425486b90e7e07ec13785a30af217bc1d883ed0886070c0ee81930d49156609582d089270774221438d8a0e0e321c3c507011602241c384a9096a340c39a4387870e141c39884ab0ec20e3629c838c870f141c2ac8493095a12e41c34559811202140fd854384de14d62d2852b8a0e146a249c5070d6e12ac26f86bc870f137c39a4385870e1b3c25a84ab070a1b5a1c3c6cd070e1b7c29584930dad14ae04580850d9a0e1c36f83ef076217a430c84a9071a1b6a249c08b010a0fbc24944df8a72343a249cd1107610e36045808909250e1e25386db095e1b5c68786310bde022c04284b10d9e0ecc1ad86cc870b1b6c6858d0e86e3003c1b9436f81f602d2140c3e90946132a110c35f0ddd08661878273180d080641088c3026a1f3a0f4c8fb06be) (ReplayFast.packedGroup 6 0x27ac57589c2907f023c048830e9063024c41846a385821d820bbc1770d4520ee1268300895f0114257483985720b72419c1bf0b7520c61a08034854b0a9412f828486a313ec27c83508bdf141c2f7482f856e13f2415c411025120a620a843108660e840bb8bf8900b05cc2194207840e1c8c09c82dc8fdb00ec03c47d385621fc23dcc2f3024613f23bbc13900691c8e15d82bd00690b0616087228edf015c644474985d213f2391c2c300691c2e0328b66882f139420b46ef88220b0c27e46c18236047427e46bf9a4e03740518a608d471054219466f84aa0ec433784ad04aa02b410682888cdf095422784ad094a0fa4337839e8d1312b428f462581460a8c143462388260e82110c029044117ae02486b48ba3091c1c484948b4b203c0fd884086a30d441624531875216a2238c449091d00ae401802a857f205c16d402b80560afc29842c786be20a215fc4f50a3e0afc15c82c709f6135c18e844303b611c2298c02b09ea14c425d851e8a630afc15c82c709f60c741848c0d08e308840ad84250d6e3282110c01b0286217a015c02b0d5211c4110890708121c8a110c02b08e21aa411085eb0f7222fa110c5031016239432d8221182a07ec35f883688e300ac47e88e30d5223c4194c38b08b500ae01586a9063a0c541948471120e1ee446d447180560c7418a831b06521aa423885d1081214c431187fc8a631024224831d005616940b386a3071214c41a9835d0e4e1bba2d2c68902d60c3c00f824702861f6c0d2862d0c66025460a85a50b0e1f4a2e8c80b106e21a446681fb055e0d7431244718a16334c354831b063a00ac18a83a70a06174420484710e92110c1f683f90e161b043b787768e93076c0cc852d05b91746285880511561fb4405432990121d244528d0707f223fc2218299038613442e8832890530d7445f482586be2092391c8fd0e4623aa412c35d11711bbe1fc83cb0336110a1fcc3ff07f20372228c4fd026f114409b46258c4a1bba166c2af0599205e102820f00691f4e3e98826902b103c6ac434986921092403cc6b07e51f7e2ea85468d7f0d7c11087df083911c615c8c07061e0b84123812b08e118de281852f0bfe1afc31b861909a2098c3ed48059212334c47248038a0619ca35ec6bd0fb51fce37588fe8c0b181420d4689805e1a223f6c5030dd51f961578133059d1f860b381a08fbf04ac0fc82e08bc704cc2f1865a88e311c43ed42d58a5e173416a42cd83f60b323edc44909211f5669b81a28fa70d741dc46ed83f61bb23e0c5d106491efe1ae84090d951eee22488728d473404351848e8f730d7437e467f82661c0a2f5c38b06be0ee433f860102ce18a42f5830e8f6f0d7c37e47b18a061afa110c50517ee08823d7c0530285174e15788ee8a2b174c28a45d18a6617423c5c40f09f91aae35587508edf0a64269476382660f423b0c40d09f91c0e15783d08dcb17b430046d78342069407b80b28da310245ea46ab89ca14c2166cc8d059900ae047802b02d51a260ba816a8d0b070c60b42c5858a0b1c01a46778bfe181c5ea4675825619d2216c167085913ae27586e48803025434241978802065a321c29909a1182613482d089cf14343a844018a0e34621e8c50717e9097628183f082d7096418740a589c61d42013c0ef1ab9009624480a5004e009425f831b0ced00960128762804f12240b580a5004e1d84012864282d7029441a8389097e19ac41840a58912009c25f831b0da21d8c12e8505014a05ac48888770d12241a0b5c0270da21d8c25f831b04ba0f441c484c1074a0d0420084e7026a05aa052c4bf07a2024c1c48901121e242c36f850d0fc2182418e84c1014a037212ec83b108620fc12e88168c470d744ac86ab0c451b4624486d7004e1d8c260831b097e14141e88389074a0d042008c270da21c0a200c4b10a3e13d418e86e90802308a368c1350dbe1b4236bc5050712309c36b40258962009236bc31b097e0e2441e8839102a113436b8bd28ec7009c3b0c4c107451d7e282852e8e7f04cc20c472386be14c2390c05d06cd1bf620485308d9f0d7c365c7210c02105a012c6cb004a1b3a37ac13309cd1b3e15087548d3b03dc0574677900e1cfc419434d855e141c6584027804e147425884c10742296c1a68433061213f22f5c2471a0908062828676804f346c2f58201063612fc01386fc8c8712fc1c4869d0a0e190c22481fb091e34e4425469d9006202440284490de917ae10084bf071220cc418844d091e18b432384bf1062308441a42019a361b3c18d84bf004e08042f587bb0f621f843f2869d0f8117ae36783890a0a12fc613870284030804013872307120c542f5839101261d7c09a875709ce20423afc135063622b43af886d0d0e16c418e85cd01ba0c9c2008d248bd70c6c2f54529855e144429446d1921a21bc22686d10d0d1c8e25f8723107620fc421805f06ba2092391c505097e0e2461387228d231a44168442f885e13f2298c5050a611d5e0fd86708ea714142d9474587fa110a28ac1c306550806013848904020c6c25f85150dfb1bf4403873f91f2218447a869d83f6111c34e87088e6307ec15786ec8dfb141c1c486fd0a0e309a37ec4bf0712190e32188f28a2b12241008389106620bc22dc503184d097628885030a290806013825d063612fc100845b0dfa))) (q (ReplayFast.packedGroup 6 0xf9c1f18a53149e29440da808b152e149a0aaca8905d6291c1398a5100620dec0918a3b0216294c0da81550aca14940b08441147d1496545846b0182149230ac5650a4b14bc23bc47d14850bae1398a51005206a431a427394a62a5c018837b08d610440918a3b0182042c49981b507b2149c0438223147a290c0928272800f001c03d42199336001e003821c824700a401181a908ee037406f82191486019408f8a3d010e048c09080c1006224cc27e8a5303660bac52783dd08522ef2175c49f05d511de23b848187d6293223bc48114a20864521847707a6019408f8a3d010e03041f48a53149e06cc0b78c7c894331244d5448181a200a466644779466269c0758a7a85d710cc1d242a7804600a40d480df152e03741f28a5084330bbc10c4273890213f210cc123024200bc114893308ee13f2060c02f0182086423d822884330bac060416f87022a22060c0bb021600c400e8023005200bc0d48a43051e0a445238a4501821cbc5378a3f134e09cc17e82c5061628f4250825904320a9c52084cb14a61494091841514760e940b08a4f0c2e21b40b74525926611ca250ca430522291413980310052008c00e802f12661284341427394860a3c52381a90052030401180dd05222914017893304be095c25082a30dde0c82060ca4307d2293c1f58a4d067a294c1488a45051e291c06180c1021600bc263825904be09cc17e830b148228f40f2816f0ade149401e8a8881930f6449980c918c628f409084110846293427e8381153e293c21489ab0bba185421f4a9f98c600c40648a9d87d2127c3c44a9b884e10ea54ccbe303a52a5e0768a8895270df46674a9187be2a5c52641a9951206ec0e081bf147e28ec6b081a9151b159431741a994a62a340df81bb147e03a45498a4d152e28f40438a37148601940d485410c2e29045488556952f0f7454a8a4e952328dc521828f15212a4e0df8a3d010e06ec51f80e914a6070451d8d61151a28dc52181a907be052c3858565148e150430b8a92952b0d1c0664a93846e2902548c237148d2a360dd81c1147e058451d478d8f1a097a545c0eb151328cc4d34a87845e290a540c423149929f607689ae94f7291c53cc23f1491088e005800d044529de0838a5114eb0f645294a7182c2112e0ad8a3a84c70a34131844b192e093a115ca4904562902008c011043d29be03480ff01b929ae1ef8a5294cb03b403d4a6387020df44d38c9514950bbe1778a4885d70bac5244a6181122b7a52cca451aa228f252bc22b149128e65218a37845e292251aca3d0366294a519c24314911da63b4895c946309f43b74a2f8146069a516c2db0caa016409f4a0789660a845034a2b81d2317a514c1350e0528866ba8a20828b014c0a249eb80ae14241a089ea93c3015c4f04a27837e0c3a164c2c909f92896092817e9447040448348e1889a23822dec2990b79287e204813108311bde1268093011a0244047809714ee297c1c581690ded099e133826515791b7650886dc9147023404888a2943b141c5f14a1b8a0e1baa50cc315053a0cca50bc0d306660c8250ac18b039d284e19e83db06e92846048808f1a59283e6a08ce307990b260198031059128361c884309413095404c828901f202c2503c2090509196632c83849403280441a4a05870225c2500c35f105927f60c389e693f703b4075898c93f331ec4d549f7877603ec1f0840493eb2fdc6a449f383ca27c6147821e93df08e449249ed87860d824f5c3bd06d127a61e18cfa93cf039c4d583ab185d163e076858e93cb0eac2d449e389ea20fc19049e18a1232024efc78703f61e9a4eec50b05f626424edc7d902661ef24ecc50b0f5204cc42049d785620c16126830493ab1b0401a47059a561c1244dc0eb0c2d02de02980b690ef0184075828d0aad112e14d8616885f012c43b4357885e0c3a0ffc269002a00242c585490b0a11bc0ff844b06ae226a4e9c119023a10ca4e8c2f519c1273e070807a8b7b16f45e549cd939a06340c48a6c939b298c0c78b1893972a9c0c58ab4939304440b6440b837e0c2c09341d5881607522d5c78d04ad0a6e2d5829a938f00e403c49c5819e036c2024303856a0c0a4e1c56d0afd27060ae8a488b4f022414682630b4d26fe0268142937b003c00a86528a5716e429549bb993609124dcc4b3050926de6098c1e9233091c661439d873a10c222ec4490c4218a448c845c936b017441849b1836e05fa4d7c06118e126b60da814e93570f6c19e83729353043c0d5816c8b7f16fc2e6499b81d601ea4b3cc130321259625183a08b7f16fc4ae40d981b212b425984ca92bb0ac41814959826a0f42493c4f905e524663ed81f9048e0a122a1c3d70a8505960ae81648d7302b4675446f81ca11ba24dc0e30935182628386b88437019410d458f870600fc03c452f8b1e150403b8007043d0cae297865b0b9a3044304832a922304c438f490f80b6302409f490b839615d2483c04d0101240609a85ca91f30af416e48f5983e23ce60985ca91df077c45c48df898203722bac409026210642ba8c1e91730c6406e43cf811a024c1e74437811e024c21b48ad82ae0bca449c3dd085234ea43bc0f5016521b62b6853c90d707740d348698812106a433c1b70b7521860d381a3023235a210ac05b0285081e10a820684d70934135485b9532) (q (ReplayFast.packedGroup 6 0x95a064c4ad04aa0a22063c13b1a2902fe10489d0804712e414540158062008409e4011896612e4202400d85222982005c4ad04aa1292004c39719ad001e0788cde800b28e45248005051e08fc5234005800e00340028a751add00160068a330016293c51f8a6b149a002451d89a7002a290c002853b0abe30f46a0846b002218ba005c3dd14a5001651f80151486002451d8a33134e058405f80070212008c0068a6b149a037c03b800b000a292c5f5846b151a14ba00ac22b001228ec51989a702c202fc5238023000e037c0d486170a76165406380151489031e011800d14d6293423e81f0817f003453b8006804700341728023148629d40048a3b000e28cc4d38a511ade041c51f8591148d008e17280c7001228ec00380df1466269c52b8a4114ea35bc51f816102a6185a006c00d147100560f38262801b002451d800701be28cc4d380230352032452081e502a214ec2a08595187a160c10e82e51492003400a8a4704c6291405f8323065e28fc0d68a2b0c92061c043823c817f28cc4d381a9019229040f2800701be054429d8c3d043a0b940068595002a291c1318a45043e002451d80bf1aa2086c0d88a3c801b002451d80c9148207940a8853b187a0874524800701be28cc4d3806102c2053451f85e5065e00320a8c0c91482079451989a7007a002451d800701be0344499807702c2292451f8d6f02060dd41398a47149629341b6833f17d2107c2358651170e359411140c984722922006c089010e00345228a3d0466087205fc0091476001c06f8a33134e022404380bf148a28f41198566802b002451d800701be28cc4d38103147e06b42b38a4905ca0cb400a8089010e296200ac0091476001c0818a3f035a037c51989a700c22d8a005ca33134e00fc00380df1466269c01181a906ea01dc6b7816e8013001c0048103147e041c5288a33134e294c0d780c914910026540800b001214ec2eb8151148e0bbc521828f1466001c61e802314a204241eb8373002a0874172855082a328cc4d3838105d1002601181a902b6291c1778a4305ca294c1478a33134e001c1ef8151035e28fc6b78a6304e608640048ce50b25054600380df1466269c030800b14a20e040a842ef804606a4177815a82a315540018272800f0d540a8800715010e961f38be886ab0d545228007149a01bc0d485db000e12021aac00b14a20d540038a4d14f628dc521828f1466269c545806101122984625846b0a7e0dd4525833f163d0dd601f838314c90db6211815182a228ea1aac007149a01bc0d48a5307b20f745288c43149d05361728023035205342254007800e0ba60058a50800f0db453d8a3714860a3c51989a7151606a4003838107ae0d54522809101ba01ac51d81510cce0ba21aaca3714f60db4003835502a228ec66e808f14690d5651b8a4301120f5c51989a7070229ec1478a8b05d301842aa42a7876e1012139c38114c905be5388a3e800f2934521828f00ce2a5c1e983e9149e294c045833d02de30ec01181a9036a28ec51989a71356177c2f08c290a8a09cc003407b81be01ea139c2e502b5048e2278468801729e45238a49024608bc52182390202269c5208441147e13641f28273051e2a2c01181a912660a9c23584cb0916113c1748a3b02c2192430b800b18f10ba60ad84210e910a9e0f2828f1516008c0d4821f187a14ec30b816114e20bb451d42739522294a091ca49150e29e45238a49048608e44d38a41007a0a3c2208a3f0046294c54881af024628ec324846d0112021c0c38a45047b1d0c51e412389b20f942028023035224cc035815b05d210842398122824b0cfc066412389961a8406e410b867a0dd2060c1af0ee102f60838c64804702f45268a6b14a604945238123147606d40118a3d0182042c0d482a704e6149c11e82e5147e0cc4081832102ea0782139c023147a00c40178272847b049452382a7024628ec0da80c1021630cc0b089c1047a269a092c12515110bae251825e824b2a2c0118a3d006200bc09282738112022c5228a4f07d2128c12f817d074904960918a3b018206d45248023147a04940858c330a4e05841728a3f065e0d5417d415599fe26f41ba402382aa048c51d8087017a29340608023005206a4153827301ba29bc0818107134e28fc528816107ae30d2139c123147606c404380bd149a018c06083d307d20f942ad8a4f14a217841754155824628ec0d88087017a293403180c1148e2a2c0aa855b0bc209cc1f483e5149e2944175c33d02de0dca139ca471516048c51d81b10182021c03181550ab617245298123147606c40188933087e109c2148a4f1a3e0e920aac0bd14d6293205ec27308ee048c51d80bd02a306d452940bd806200a4011801d02460554060827308d602f417281a914920544523832d06420b1431a8a51152e29845228d51105505460608a8b017a09cc2358a61148a09cc23a8031003a008c014802f1266104434185ab0d12097a05eca8904e605541728123147600c400e8023005200bc0d48933017a05845248a3f08fe0cbc3418320817b02f4063827308d6048c51d80c1021618540a8407d8aca150403e427380620dec0aa82e5024628ec060810b003a03441e983e707c6294c5278a51036a022c54b8a491866020429689a702c228fa0aac12314760304085815507a6) (ReplayFast.packedGroup 6 0x1436224824d0a190c96192824705261d522dfc38908b5138e32d87510c36138c28786b1109d139e17f844b0ce6112c16385ab0cb6236430d84c30c9a236a216c049099222e2011c023014b1a7c4644023814a008c205842d05fe12c443288030b7e209a216c40b0046029426884e7085a233440f86df0f9910b6225842c89cf0a842fe875503d612f412f442d88121bf42ff871f06a6181c095842d09ce0ac44ac8644885b02b435c81a5071210b2322c69f0fa1139e413875f0c8a308425f882289a312c443240238046134427345d3853a17f2273c8c9062e195c42844d18046029426884e70cca174a2dfc5bf0ff919a6240895c8b7f0ac40fd86ed17fe16fc46d45d3904e233418b88570ba61e72332c8dd0a162f643fe863711b612ac432450d856a0872273c80309a3008c46a87510a1e0c5c42940238046112c33988c88047112c01186731199008e22580a50046102c17f84df11b61ec40fc851b0b8e139c42b81f90c7e180c268882708121cfc3ce44d18d161342273c2b517960c0c3f8824702d21ff43e88289897202b414442ff8d3e2352011c0230d3e2332011c44b014a0bfc01185bf09bf112c339402389be139c31e86211a9207e433288dd00462262268c2b705c1008e31f85790c7a14cc37584d10ffa0a4c2fe80230fa2025405f81691a42209a273c4e70a1a195c2dfc4c311b11436261885489cf102422384e7056a2f7a273c4e710ad137e339888485ff0bfc26188ce85ff139c46a40a5814a0bfc24388bf09ce22f217fc2ff1196230446688250d55129e1c5885885ff029422582ff07e3232433284bf11890bfe052848705fe112c1af865b0c361ac467c84e3094e236217fc3f1014a112c46188d5081212f4468838b0cee12fc467850d089a0bfc26f43f1910221fc3db887c814b029445f8803117502962df80a51182231c19488c2814b112c2df86690cd61a941af83f1014a236a352c8d11196102433b81690f9e012438d84c914aa349c4e28a69080919ae441888110fe102436746698cd20d7c2d583f111ad19a646588d111aa233c1c5866a814b18f431080a50d61192e0e083208c870d7c2d5440b9102200c4424397872e00242058434858f232416388d4873b0124415839d0069127e27b849f08610afe02482be8c770124102881708aa20ba315c64305321f0230fc66d071a22c230ec80506410ec602483b10e66094c41545eb90ce069a28cc1b703320782247c30b030501a6024813b0eed012635b80490e260c5c034445d87ae0dca1dfc2091a29036611c8d1480d301241df850b08ba1c7403480490e4e334c24887170c3e017a034c069009211741df87270d660bd43738bd30c9614cc28587250a3e036432185ea877f01243938669077e1bd431d445d80921c9c235806900921acc243823f0e2a1c9428c86450c96187431585330986190c26780490d4a1c5c35a84490c9a123c38884b908b91c56242871c8e27195c37345fd815a008a089c7530d0d01be05c807880d706bc0e740698e261cb431d806902561adc024806f00d61cf432285fd0da6044c38a473d80922f4c5df86e68e5b1c4c39e80688e271adc35981c3154501a6035806910b60efa30fc61f0e5a1c4a345c12b0da516ae281868a861b13f418685aa870b0eac1c24393811e0e4a436c0850116299a421c5030a0a23da417c4fd105710542098034825313dc094482982060cc415647e187d2002a3dcc25519091e361f489648ee3021c6234763837e0c24512448f8752123a3a4c069009a2752133c267000901de01d80e902c601da383c089051a312a382c5030a351bbe1f48b16864f059c19344ef86ba13ba2dfc4c309150c9e2df83268d4f0d4c0914283811a0a0a0fec13503f9082e02e84671901080e101820b00691a6e2e581cb136d04de09b89db026204bc41a41378f461dfc09a8786825304a409b4691825e11dc27683d08d070ac43b141fd91e607f2333ca5b086119464588ced0cd9192627a84fb0f1914be0d5852e856704141594635869e2a722b3c08910ed1166017856680571164015462f87b634ea30ac3d71525178e25c88648bbf034c4f145db81c2271a2c8c039139d16160c489a88353067c0d44219833208620c2c1bd030915ce07d89e8854b12cc15244ef8a0a13ba03ac37d00e90b0e16187b88acf0074414452d83b614b22adc50b105d15564a6814e8aa303dc67d452181ee14820f7c05903dd14be0718a14854f0f841534527837e176a292c66d17d9144e19f8364894f0d7c38244a58d3e210a248c5090d4d120609587e088ef1414488446d8a1234fa159c3e50e0d07fe281844717ee229a0fec135032104b60fd8bfe80cb07940328269008602142c581ff0a9216142918c8303fa0acc09683d088d3131c45c444b8a061414461443f80b60d9a20fcc49199d105e3488d4888232cdc57a816114050f4e114824486db05a40e58c1f0ae60c0a1aac4470d610cbe282871e824712a40914301881a1d02177c5070bc50ba6154833485cb06b40e7429180b61a4c1b3401f803e00bc09f4263827604e409b423d81ee02d2119c4170a2508ae1f0839e84470f746b5421f8346014c0d0411d823a1a6a10ec491113a0c0210dc1190301086608c81b7030106a607b816f80a602c20a9c4a505120fa458e4151894e12b4156414d8066))))) (q (q (q (ReplayFast.packedGroup 6 0x170402c85ea8ce7132c06d832088eb1bac23a8c168b8312f4245850b0952147a15ec85f057915d63f5888f0f5a15d445b436d8ff21fdc3c087f50f660db4405457590f20db44844183837e060a23ac4750f0113763358053019109ce01e827289ab099c55d44b1863e12c2262c4d510c9127e1a98cf8873b10e40bb8667006600841ce4397893e0e5a0b5c16b04360964513445391b622fc1c588cc84a7114c129447583961eca20ec2b91422082404c8255053e289c26243fd8fc6297445743f18f4e23dc481888b0fc6242c45743d38f5a1bac3ca42d788821f5215ec2bd07e20b5c36b80b3019e16ea0f8c48703e10e5647e86b7111107c610481f086ef0ddc47b835906ba239a1bbc35b06ba238a16bc2b9083a053416b43358a06315a17ccce904890ba60b4867285af13e4052841c855715ac44387d711c615d447241df89f61b32052c39519ad016617c8059047601641718c5b04820cd202cc31705f20aac19a81df00b211d405242ab85560166174820905d20be437283d3066a0764340805905ba13ec15e842504220ff41bb848a80b30f4c37282e900b20be419a81d90d020844102811d05ae122a1e9c23705d30be41e9829d05d10f4e36e82db09f60b8c19a83d319220b5e16b842485d30be419885c105d2121426e844285d31b74174848a8b83170435f44759422228c19942d78a161bd402c82d7040a11d420746f588fa0912340cc9111f2056a207c681081e00d2376c03106cd1ba623d82448d731ae450146e78ad623aa372ca1106651b7e256867a8d9f29f44d780e115091afe263844a8d732dd41c08b7887a70b6c15d83d2827f00c4010813e80cb079403289f08d6f093440444ef889213ba112c1f913e9084e5e28213044a0b8a35ac31f06360e241f483a10b9e1ace018817e8d630c3c513821a8d572ff4212439b873604fa2f5c4cb07ca17aa0f8c2a109660a1414581f113751a2e21c868a88970c5422543b188720ec221ec3d90879074607881d0891f06fc247445980621162352c08710d9140628088428c930c1c324432b8a0e0caa0eac0e903a9001e0d78006887b06bc21e466b895a2822294c5070a5107460d781d0840f081c33545d18512174435c422580b633420fbc22503ed1a8e27d876308650da602d83688d230c741df4253844a094a182c2b506091a2e264850e85d30be426482e884a7094c0fb417582ea080a339c2b5114117ae2f58442828f1d8c0df814705b9199e335820f040a199a335c2db05c604ec20e466780d2107416e466580b200d21c9c2bb0725195e37283b28c9f20cc0b983208c9b050400246479542137a174c4df09a20ba2273c6a909cd191627b86668a4f149c2184605842227422bbc29d18a50e6e60786c082f70adc0bd8a2c858315dc02f413d858222b409e4399886228342498399073613a2228c4c900bd103e20784508b83077c17445a1881218142e544c5898a017a24ec03d0939125622485c10b86186c2d0862908be161c1d684948c7f1a7c46e4623853e017a300c443138a0c822f5c0d101b607822b5c56b0b7f16fc1d583a914fd16fe5d583af150515ae5428bb7075a2eb2225c317142e137a1f8c5eb03490b2616483a08603143c06e8c7f00bd009606980db037e06ec180850f078a068a011c023062a00921c9c01f05c1029626084de804b0094052844b07e1012602483928a4f01244154129809204a20f7c04903dd080e02482028567012415945178092149a234c04908d10476024811c8a1f012452a445180921142131c04904c513960248c4289c701244da40bd809202f226fc0491171134602488ee8963012446f435180920d4223bc049106111c602486a2840f0124103431380920c4a20ec0490e450fe602483f885830124160440b80921afa1fec049102d0b1602482c4877f012437442ff80921cba098c04919f903760248d2680bf012406e4035809200d2012c0a50046017c44a82ff0f8e04c402484d107fa12c42608745063a12f467e8025079904c63c9889106be04c420e86010c4212fc67c889685ff1bfc119405f85fe017c1df879d0f061b7c3be43bf80460bfc02f83bf0fa21a4441343bf8dea1ed40e5831b0ad6204a17fc023014a017c110823380920bfa02fc0a50046142c66983bf081608cc3ce879706be12fc02f879a84670efc225863f0cb615e4301864704660b1c3e881310396106c0c884070812059c21988cc846708cc3a8835f09ca11dc3e5440b8a1627fc205802a877f008c46a83bf0f9e1e640e5831b0b7d0efe052802300921c6c17fc31d1a0d029617f80a4877311543c542ff80460c6c17f88990cae212217fc04905fe008c18e844b09be1cac1fc868508850bfe17f80230636112c1dc889509c622621dcc44b09be1f4452e879c85ff0124011831d06360ee417f861d0bbe0fe452a83e9098e2a3c01543b980460c6c354844b06c20efc27188dd113222fc16388cd0772277437586010a3e1ff431484ad11b60e2c23843bf80460c6c22588d511a6225446588530a1e193c37588210ff6145c09583be8c3b2f6464f802a8b9f10cc31184348b7f15ac42944e7881a1872205c50b1a850e2609384348603012406d89c514a9008e205802305fe139c26f838917b20c021c4c4f30e8210c42df88da86031ff420683010862236c1c4824d0b9d) (ReplayFast.packedGroup 6 0x23a4171890d0f6e23ea171c2e11166141c284849112261bac69f880e8543141c17088b30542244c375880f0a0e305c50e851b03860a4c2dc8d4b0cea17f2150c507059607a42488cd3121a23ec2d289d90cbd08ce11987e7003e210415883d1025e1ea2119c2e11166007c42085070a3608262dc85c70412305a0d2c1a50256172c2d785b10ac617341928cc2834b02b46a581a503860c9a104c1c3041107a647d82330fce07a400f831b108228a443a423383d21db411941e98966223417a89ff10ca11b4420890d054223ec4ec85cb0b5e158c661824713721d540fc81e905c50bd647d87e704a6223448085af0ac625740b381690cda2412170c2e104a50b8e2da85b70c42180c694845e85c323ec283831710ea16cc3f287a885bf0bdc6a34253803e2102101c67b0d26080a111c69f026d084e233836082730e5c25c84f3086606fc10983f9014e189c2218103050d048e19d83ad04461f7c04d411d84a61352004c4b7089e19bc12a81230272002408e42dd88e2056a16dc06701160f6c62542d999c2085216bc1a7034604644df42d383d6007c10b42c7849a09ac3b587da84bb140c12e87b10c7a0d4c0fc86290ba1002e3ae84f900150b1627a830e857f07ec15f42c18a0e197a15fc01f103103960728706857b0f541d4864085770c246af42b9936210ca09ec01d0dd9005600a813c856b12744a842ab93be1e02141cb7507be2dea137c5070fa5099e158821c84c70d4c0fc812284bf23ec09a87e684a700141338269159908a62108cc682f705a44ae402d849a05ec4eb401b803600b41b383ce842710dc506805e84230244141420f8c4a0c4a104c6690b9508161a8830e8157095406480ab014e029404682c5144e02da04cc1f9013107de25c86a10a3e13c412a87e11aae0c4a0b5c2b904aa1d740b58a27006206020f8c35f0835026660e809883bf111c0fd8334830b0aa450c805e814b11540524183811e0b020bdc1fb092905be35984e882d7002c3f0839e82af1b44252415388ee149a0a3ccef088504fe2548d1a82771b4424086d2827309540a941298cb2335208ec66b00ae0322084c8e3012e202206cc1b50aa9031e3d2838b0f4102fe26e8d14816f131c02f4069863205fa00fc01f016e284409480b70572284400f850b102a036405f80c70412094c0348d14818f142c00f80b70572205450880d9017e199c18e81091a2a031c131806903ee1324296830b0a1e068c1fc8d36821302dc50882390ccd0366336850b016e0ae4206801f071a1aaa05fc0bf194a007c06c84850a1602dc15c88151422082412985010d3e107402c848709921aac18e83bf0c46178c27b811d0e92014c05a86b1048e0ff409c86bd021222a448a413987fa1a1409d40d9816e0ae400f84c302d502fe05b80d9107102de05b80bf087204e205fc01f016e0adc28582f5102a121405f869f027e199c3628767098612fc3ba86370ef504fe05b82f5056e007c11382f3030a056405f869f00b204e404880cb0d5e1b1437d870f0d321d6c26181e1039605a443887748273007c094c2b70a160bd411382f3102a055c15f40b780b205bc05b8059003e121c19081bb0bc6180205bc0b70256007c34f80590a1612fc2618321027e077c2808183027102de05b86d5003e01641908a17038206fc0a3801f0a160b7c102820f025102de02c80b702df19b40df8320816f007c02c850b097e130c19080cf02f60b640ef839304be02dc2f1816f047e1b6205bc0590d3e04ac2ba80b7027e0db428286eb0271077e012851e830711d42ba417b80b20c840e080d3037e007c285817b040a083c16981298252103a0bdc0590642007c170814788f2077a09fc485003d04ee44f88ab094e22d209cc7f9115e213443d850d1169007e00f850b19a6122c35d801e816f222443188a5101223fc1ca85bc803f007c2e080b7107204e45fd820f040a0ae450886670a160c7418d815b023a0d2205bc5c1016e051c2858d3f091502de05b850b0a3e04ec30284c5097504ee285801f0a3e02dc09d82110976130426b8a170a1d04ee2e0801f00b2142c17182db027604e415d82290c9e359c28f813f034502de00f850b0b821a7c1ce851f098e12b425484970bd602dc28786c1027620cc16b4147817e07c209fc42f1a9a091205bc2dd05c6083c15e401f8b82007c5fd820f016e084441c850b0736083c15c8a110a1617a431d40b78b82007c5fd8205142220e4107811d05723514358850b04de13f205ac377058d01362818c9c803f170400f8d45057601340bd825f140d013600f84bd09161704109401f8b8201640bd84c1097a007c2068147086a1b6c3c4834f084a156c325401f82f61a7c25e8511091213041d185c100b2008c1b08377016a02dc02684b10806007c09f844308ae070c2ad83f10556101c37386cb0f45013602c850b06420e6c00f80cf041e013411482f8816b170432a817b0d3e12f4244802306ee0d840c180590642359c15a80cf016a13ba0bdc5c100b20ee433984cb07d605ea1dcc5c10d6e142c15b83b9098e0dec0bd46b780b2359c30045eb8e9a1db439c86430ecd14463ba86af0df61b1439c86f70eb505ae00f816a89df27344e58004856b1f0c3f387c50fb21f743f487e30a220ad420484ee87fb0ff43d345c1898a0bd42e085eb0d0333bc29684428bd7)) (q (ReplayFast.packedGroup 6 0x3042d4810316de03f4501808500ce01ec5bc83d90182037c06880cf019625ec1d383af0502296c5b98b6d06822c5c14683a1091a03942cc85970b3614fc2a98b1304e606cc57a805d1642047c16e40e584ca0a3403382511aa6078c5ac84e305c203940d981b51642047c57a4073810a019c03d8b7907b2030406f80d1035e04540038c4b0aa617c4039859707e6280c1d383ab075e03fc5bb8b7316de01440fa411580f62de41ec80c1022a280c07f8b6f051a2db40f785f50be631242a481eb13562dda0f5c07b16f2037c251828108de2d640f58c0505d60984185826b013d0a061d383af0f1a0d045b941ef818201ec5bc80df12f60fcc1d383ab05c62dda08ac1af00f62de41ec80c101be034403985f50c260fcc1d383ab075e2ddc5b98a9b162d01ce03881c3018201ec5bc80cf019625ec624853f0bb610440b1825f158a045c210861508ba2dcc19b81ef05b1003e0018b7516f6003c5bb80f5140601ec5bc8b7b018204540398b72822b0f6401f853080e72ddc19e80f7166e06bc07c8b6f00ce01ec5bc83d90182037c08a8b6d00e61c1a08ac05716ee03d403d8b79022a09cc13c846705a509ce501827316b1045619e807b16f20f640608c68801f03dc59b81af01f22dbc033807b16f20f6406080df001e14ec2a2853f0bae17e4383828107e62db419b83a70f19003e07b8b37035e03e45b7806700f62de41ec80c101be25ec08a83f3074e0b8c5b6828d0e0e003c624828085c72abc3c6400f81f22dbc03380df01a2003c19c855316e6165c02b81f48503030403d8b7907b20dca08ac0f7166e019c03d8b7907b203042fa85f1189204541b88006822b03e45b780d112f60a345b684a3022a2abc1d0411581ea280c03d82f516f1000e03d8b7916f60f64001811516ee0d1c1718a7301ea03e45018b6f051a0a045b685f50f1a14fc17ac3bd05e90b8e5bd8003022a2ddc03d8b7907b20b8c2a785f905010b8e5bd8003022a2ddc1a380cb05c6280c07f80fd16de2cdc1468b6d0f1a128c1d38c0308de0fec5ac8ac513a607ac33242e3822a2ddc03d8b7907b2030414085f505c314fc2c8426b83162c8208ac07b16f20f6406082e30bea17cc29f85e70a9204545b780f9020603fc5398a0305c2176a08ac0c100f62de44bd828d16da0be453983ab08de2d640f5811516e601742c88a0301fa0c241358b36822b045425784270852061c2478b2086130344065833f006a0dec23f86c085f303d4501807b16f2049417ac37516e50b8e060807b16f2037c1f983a9024a2dca001c07b16f22dec1ec810114e603d407b8a0300060a045bb8125057a2dca001ca03166e01ec5bc80c101be0b840014281818201ec5bc80df07e60e9c140400380c217d42f8853f000e000c03c428197da25ec52d8760820301ec5bc8b7b07b2030406f808508462bd403181b50201098e501803900f62de41ec80c113c904062f28bbd0be2109c1f983a707562fb45bb40c1818201ec5bc80d1024a11e41318d4116f603fc07a80fd0b7e2dbc5398b370202151c308843c839b063c61b8164818301ec5bc86b916ea0df45b98b7b01fe2dbc07a8a7300a201ec5bc80fd166e07342a385950502153c2fc83d701be06bc1fa84cd01810a0603d8b7901a20e9c1d58b7703eb0d043c683a106ca2db424684671aa62d620e6c05102020e9c1d58b77020b0d041b1410188de08ec5ac40c180f62de41eb806702022ddc02880f514e6021407e8b3701fe2dbc06f823b16b2010c13480c10a8e027424d8c83074e2b140c3890e8183037c4bd85e5051a2db425180c10501040602880f514e603fc5b7807b16f20f5c03380df01a225ec1d5833d04762d64021846f04d2151c32e85d5051a0e3c5b6848d09960306324848518a101ee07d810114e6280c03d8cd500f604040828b3701f629cc0838b6f01be034429d853d0a7e17542a480c105420b8c5628b7b039a04945b984d908f203346a084cb066e2ddc24683ad07ba0e3a0e6ca0300c200e4379828300b603945b681cd16b211bc64183a7030e062c6048743164107361098467074e0b4c130809c818307345bb80c116f507360828b3705422a540fa40c1820a2cdc15080df020e2dbc07d8a730202280c03d82e3158a15042c1853b00c2033c060828d16da0bd40e6818703162c8408c873a85eb041c5b78297080618fa171c5410b06063c0e741f596ea0404501806101f629cc0838b6f050614ec2eb853f01ca2db41b98ccf13560cdc5b98b77076e1e3203dc1011406018407d8a730072041459b810716de033c065897b0822058c12f8ac5022e108c5ba828316f606bc171807b0a7614fc2eb80e5199e0dcc5b68b73066e08a40fa805b00690b8e0808a03020a2cdc2088163158a108c08b86f3003e0852170c42308210a860d78b7a84d70fec562426394062de435c838317d22dca12fcb37140610440b18c311589097613586790b3d07a62848bd8832f065c23681e911f6243400f884104be08041ae88d8832f007c420880f05c222cc0f487e704be065c0f487e705c222cc0e587a884a708041318670832f0cac0cb4233889209720f4c25305c222cc2838233111a0a84482817903d2244c375880f182e070c10f83b083d30a844828233111a0b8445981e90922203c48681fb0a0e305c28d81c30b7215645e842a18542) (q (ReplayFast.packedGroup 6 0x67459081ab0006061c5bc80f1039e160c1058054808b061c0228b7300ba280c02d8b37013a2c840478119013e01ac35c833f087e081c10a406b81c2000c2ed854116f6160c035409f808a2dcc4bd851f0782118c1b0407587c601d204ec05b012a059c0d14075880a2fac241851280b701745018039008a2dcc02d818700060664590809f15ea32442208b7900ea02e404e83a706c502e621186b8813f000c0d8809f16f6328c2b0856d1392109c2148be516ed027e08881b1000631045bc8a03007203842a38d6d01362ddc1d3810480bb0174022c04501ce03845bc8a23140501160228353030e000c000897b16f6241c501846516f2110459b81af039e16042bf853f0a92176c04d86f3074e0f8c505409d8bb6038466c408199ea328a03dc283199d01562a080e90006185c5ac401588822de2001c01516f2000c027c441166d005602a804f16ea0f5c00a83ed00062cdc000897b013e0784040807b0d7202e404e800100aa000c59b809f03c201ec05c80c5064625ec00a8081009e2dd4130851f197209fc5b7829b04e5027e00a8c9b00062cdc0dc8af500aa0054501815f158a06a431c85e3028101ee02a804f16ea0f5c00a83ed00062cdc4bd808114061ae4076807b013b08f434e83a700ae0fcc5b9841f0be901ee4bd801500aa020450180ed0646013c5ba83d700ce32e428f8b5904f609fc03d4081838e2f64627407b96de169c5b64055802a000c59b807b140603b40cd8b21009e2dd41eb8067000225ec5bd851f036602045b9805700aa0f1c6a680b304e62dbc13d853f0e0e2db2040c01500062cdc0cf8ac500f6280c0af8af5037200ec02783ed0d722dd41eb85a9075204c41f48b7680f7326c00a404f802a326c00a8003166e25ec02786611589013e0278a0280bb2dcc014c00100d9005600a8b7300ba00a40408af500062cdc000897b00da280c0af8ac506621c0400f8519042a147c017811b02a201ec187408195ea00044bd8927003e0b0c03682150242280a03dc27704b100a62118a7300062cdc0dc807b18622b14020838d1642063402e815b003a0fb40008b7500522ddc4f380810d7100a60018b370372056c01483e905fd01ee539801516e60fb4000897b00da280c21184210d720a0c663846100f60e9c1b04075940600e402d83ed06860d141a0833f0ab62ddc5ba86b913fa300202ec01516e60004036801516e60914233805d140601d400f8a7305222b140af8af508462dd41eb807b074e0eac0fa836480f700e42d4407587da000403686b904160912027c15f02290056000801506fa0e0c5ba8a0301020084066401594e6013c50183af008a00542d4404f94e601d4010804f16b20ebc1208b6f08de152c62480cd0c2a2dd203ac001010100561ec8b7a800700040018a03002a2bd40ae8907158900560018a03002a2de4021c00100da2dcc211823b04822dd464d8b5916de29cc1348074802b00540478001199900560018a0300020054021801d0101010e5bd8ac5000201b45b98047164206244bd8c9b14e6038c0918b770382056c31a8228802b045c0018a03003e26fa001c1c300e210442118002800f007c0a0400380e2070c1418b7502c62b14208811701d2007c10a8b730de600fc67b8cce8003032c0678003013a2cdc0008a7301ea280c00381870086058c12f8ac5056e014c00a4043800229cc07a8a0300c203e45b78b7b013a2cdc0d7807b16f204041ec80030182037c067807f0a7615042a285830bf20aec0e983f716420a5c3b84007800203dc539400196f6027459b807b16f20f6406080df010a03941f985f30be217dc2a4858301fa074404d8001008600e40038b59140608d45b78295013d03f607e8ac5013a2cdc08080cf030e062c07f40e580f62de41d780e516e503f603d8b7916f6027459b83d90182037c020818f03d62dcc072880701350396080807b16f203441d383ab162e2dda04ecb7b000603440678131020629cc5b781ed158a03942b7809d04c209940f78b6d164206cc0f98257031a043c656409d81ca152c06780d1026229cc07e8a030072040403d8b7901be2f241c2809d16e62ddc1d38b1681cb07b456280cf01a204c453980fd14062dec0608c490a7e176c0af8af508462dd44d580e483db04045bd8219164206cc001821b03da033c068813114e6021407e8a030072040c5b7807b16f22dec1ec80c10b221b3c29e828d0a922db4324830704ae128c130838516ed086e06780d1026229cc04280fd140600e40818b6f00f62de45bd83d90182037c5ac85910d9e09a429e828d0a922db41c2809d05022dda080c00309f6109c2198101030e1d8c001412182be2b1208ac42315e9040608a8b3701fa03dc5398b7b02420314080826316ea03960728b76824301ec5bc80c116f60f6407b8a73022a2cdc07e8a0308760b84309411581ee29cc03d8b7916f60f6400180c101be033c0d7812115ea07ac5b9843b0c2616b40b2811483d70ebc40384ae81ef000c06780f702430484178815a81ef03dc59b80f501be2bd420882e50b0214fc0f541f586822dda0f7c00309f213ec4bd826104ca0c345b641eb9406030403f4115958a007c08d821481ff086c590407398921852007c3f317de1852001cb7b00062dd40078a7300e62cdc07e80e504c62dda072c0fd140600e403d8b7907b2) (ReplayFast.packedGroup 6 0x3c40078b7707ba06bc045803f158a000c0258c4b0aa632cc2cb818703122c8402d801700922dcc5bc80f1001e2ddc5bd83dd035e022c01f8ac500060cfc01a8bcf15e900d60008017002629cc0248b7300ae02bc130808d023e33b401a82fd0616078c1278b6c809701245b9804b15ea0144092805b802e004c5398b7500b6326c35c405b801e2ddc19e8c49002e11745bc4051802e004c539804916e6015c0468b7b16f203c40d7800f16ee00fc5628003000216042fa81cf03a62fcc0c38189052e02bc5908b6f04ea09f408f82e702a62da4218404b802e2dec5bc80f1035e000c4bc804b00a216b42c08a9880a300fc0b28ac4809700fc5628b7b002e2de4078800f16ee0f7402583f5013a17d2025c03f158a04345bd801716f203c40d78003052e074c2c085ad0295012600b801314e62de40078b7700060114023cc9b1405005e0248b7316f6003c5bb803f158a005c53983ad07f6152c2a485ad00b601545ba40178092005c5ba805d19361bca00bc051001e2ddc0248b73067600fc562804716f60f740d7808b0006108c02a8af50ac21594031810d0bce155c00b80d701d22dbc0258a0280bb01445bd81af001e2ddc04d84a105b500461e280111a6d016e028800f16ee2dec1ee81af0116019c04d855280a302ec01f8ac500922dcc023800f16ee000c02d8af500ba280c2118b750de6014202ec05b15ea01cc000828d16da0244666405b8186003c5bb804916e60cec01f8ac5008e2dec1ee81af0116000c0868165197e15842f3805b140601ec539804b00ba2dba025c04b03c6003c5bb823516b2079c5b682750e8e09641d3848d071d01760078b77051a01745b6405b8aca150403f404997ce280c074803f158a012403b80710a81012601f8ac5030e063c2b98a72802700fc562818f0051003e007801316f5003e0078a7300922cdc01f8ac5031e00a403a806a8027012459b81af001e29cc01f8ac501c6000c21181cd15e9003e02d83bb16f2012459b8b7b001e2dd402a85690b9210f2007c05b07762de40098b7306fa0f5c0248b3701e20e9c007405b80922cdc04f8b7901e2004c5b9800316f606bc05981cf030e071c501858f00b614ea059c05b0af9027e0248b3712f60f840358347013e27da024c44116f2004c5b9800300b614ec2c780491405016e0098b730bae157c30a8b7500aa2dea024c049193629ca024c01316e601245ba844116f2039c1d7861507ae0df462485f507e501262118af516f60f9c0098b73007e2b1402d818d08822c845bc83af0091016e22080288027016c0098a72813f342428f409b81d203bc040ca0300e709045b7405193f201e2014cb7901ce00fc5628041000600a4501805116ee358c6b6405180260142014c02900a32de45b9800308ca280c039805116e901ce25780730a950146073803f158a01045bd80550ac21524257809b16e60e9c0288cb480ab00fc56280030846015202dc3bd00ae0412009c03f158a000c00080130102108c5bd8af5036a053c2b285410bb6016a009c01316f20edc035804e8027004c0148a028027039c04f8b75007e2b1402080030a8601e42b8853d0a922dec0098b210366063458a809b084e0e9c377401396ea027c0738003007e2b14020807907ae14ec2eb8373002602cc57a81bd012600041f4805e8167000c2a185650163052c5bd409f87da000403686b8813b16b40b2408180022dec04e806d010102766a08001013a2fb4213809f16f20a9c2418360813f00fc562800307b2108c06c8af4813b0f9c1d383bd14e60454024c03f158a000c00081b5029e1584024854907f62cda040ca03007e2b1401d8003164214941d383b7077a2de405c8a7301ce2bd40c68081013501ee0d6803f158a038c00181cc80eb00fc56283bb013a29cc2a680e3031e01c62c1809e80d70f84000897b00d601c4501840516f601d4539804b13fe02ca038cb75007e2b1403880e900fe14ec2a085d70b06027c0c3818f14e615cc5b986f300f5027e00182a1039d01fe01f8077158901ae5ba81c3007e2b140018b21021e06240d5806b140600ec074809f0b0215fc29f856d00f205b403f86f2813f070c5ba806b140603a401f8ac5164206ac0c48003039d01ae590803f00022dec0358a7300960684058409d807e2b141d383bb07f629ca03fc42717c901d6027803f158a000c00081af01c6063c0e7858109ca16b40de814f15e901ae01f8ac5008202141ef80670006043c0d9818d08822cdc071852f0b1a32cc2bf82610ada05b4647842705fa0924115814d16d90176000809116f600fc562800305660f9459b851701de06bc59081890852073c4e1858480ab26b457a4053874e0eac1b1805714e501162c78c45057900fe00380030002061c0228a73033e067459b8b210356014c5b9803f16f203c40e785810a7e163c4838a02807f014c5b9804514e6067c59b819d164206ac0c38003000225ec5118a03007e03a40e785810a7e01e43798cbb07c6198a029c04514e6067c59b819d164206ac0298187000201541e1807500b6000c4bd80e9039e16042c1853f00ba2d6444d8b6f070e147a02ec76f146209e45b78b6d0506159a02ac04514e6067c59b819d164206ac0c3800316f203c40e785810a7e01540148a030d7201fa02ac00100aa016e0368a0280ab0114539819f166e)))) (q (q (ReplayFast.packedGroup 6 0x2b43aa82890f4e0a4c43085150e0901b600f803b0a0e0954375878080d71e8c3bf801f007601ac3d387570ebe1e042e680990ce101ae00f803b026a094a034c4890f59019e00f852b0075018e242819680b71e843d387ab0a0618f4310868f0f45015e41687bd012e1fba00cc69f0032141c02d40199a32006438680570d5a021c042819303961a5a02bc0870116015c2ce8607000e019c3ac405780ae1b0c00c870d010a0224691877909121d942c3805a80af001c031873700ae022c042875900d2182c2f6862900d61dcc337876507660d6c394406b9a1e11b43b2406380ae020c0438085011202b40f4876500c61d64034860b0c52343c3b982550192297c052817480c702b40418179181a2f0c35281d70722017a02bc6f900c6158c02b874a80d3021c04580679a021d2a02ec31d016d015e28285fe803300643b2850900ba147a00cc05d00321dcc687863100d21d2a00cc05b0596006402b86c30a3e0214044850b0a3a1424370874b0eca01a42d1858680af015c3568085011212b43a580690b8a019c37c81f704aa01ac28f850b058a24ec370817d028a04d44a2406b8e6e1ab4043808b010a1d64680860f0af63484370816b017e111422781f90eca0d7c39a40678aba019a034c0570d5a021c04285791a42019e43286e080af020c043808900ce007c37080690ee61a2427880570fc212b412a820e80d3007c370806b0eca343c31985c70aba01a2035c46d00cf1b0c0338773010a022400f86e100d616742d7826d0526314c17b86970de21f943a5406b810e158c4eb8069862a1be2033c6c3010a022409f8765003e0c5c37082cd0de1018e2ae805a80bb007c00c405b803e1b8202bcd170df1015601d85cb0095014e4a3851e80a3212c00f81fb0075013e00f82fa80971a7c3c840498912008a023c507143a1d3c28d829303f2171c48c8284808b1a7c3ce40438d3e211201ac13502d21da2017c53503f60a6413885070b660b440c782d4803b07ec224824d18ce21cc2da40078d3e01240238045003e001c26184c9097e00d421c840d0866059c0df805f07f2010c22181c3026204dc02780510572096c017801d0d76085c025811d0fee1fbc0fe880880a300d400380470d46011400f831b05f6251c239404f808e007c0248137006a0114027831b17b20bec4a3404f8092103400384c3087210cc0df83f90992110c09884b9008e017c0218627050d012e3e287c90fd61ef43f487e30f660a640fd82c68093331400384c90986173c02386b5006a06fc190869f1aa219143518045003e0d5c09b8ca9128d011e02280070872132406e868b198a011c1dd81a6808f001c02284c3099210e42e781bf0601011600f8141008a00d4273404588720c7c02283f9003e001c261869309d23312022c01f000e1a2c0a04043820600fe0838442800f187c01f8443063e10e418d83e5000e0c043284007800e00fc22183e5081a10c421988050306051c24c851f00831424245403f8872187c18d803f01ba194201fc3e9198900d621c804109a2010c2218041062a00fc0678aa1008a130c01a85ce808b010c18a8650807f010401f844a8087331421c804106320c0401f844b00b22a8418b84430d26187c26184e8808301041f284428083036c18a81dd07d20e2201fc315007e011c020843107d20c5401f8047008210c421c8045008611a426884a30546110c07d8c84808f10342188439092600fc0b98315062e0f941808aa500b20fe43228177008e147410140478d120b22022c31502722f62021c315007e010421883a1006205fc06784de80831054034403f886610d4279841317b60fa434483a0802b00543fa403b8d3e1e1a01ac16f024d00a606387aa802f007c4134015857e21ba009c1370c9900460d1821f01f60042007cc9b05ad00261068008800700cc01082168003003c5018013166e005c5b9800107060052000cb7b007e2b140078a0300760004001807d00a9005e0928000801f00d40098b37001e00fc5628003192a326c539856b0796007c0148785026a1e7a000c0350002005c0098b37030e00a4539819b0d7231345f8400196f2000407680f3010100060078b7716ea26ac2f0854516f200fc562800300021fb45018041075201b45b9404180262cdc0078b7716ea26ac00b8187005229cc2ec85e703362c844498b7a802f00d45bc8017008600d45bc800f16ee2dd41ed8a030d72004c59b800f16ee00fc5628003007603b4022807916e615142fc83f3074e0eac2a88a72802f011c00b803f158a2bd4086800f16ee2dd419e83db00ce004c59b808b009215842f385490c5e0e3c213848d16f610a4590804b030e066c53980410142148c13081e3049609645b6404b80262cdc0db8181003a2fc2024caf5007e2b1408680030161011e57a8b75001e2ddc01f8ac50006280c01d8049008e26aa024c013166e110435c40478bba17842b2854500de053a00bcaf5002e2de401ac013009d005e1d3800f16ee004c59b83ab075229cc5b980570aa214840c38b21036200fc562810d001e2ddc00b85610ada05b42148b7a802f06c401f8ac50006053a009c00300022dec0d7801716f2004c0788a7300922dcc01a83a719f6061c0e7858100b6005c5bc804916e600d40078b77067e014a01ac017002629cc01a8061008d00d65bd801716f2) (q (ReplayFast.packedGroup 6 0x6e0a0819f12d100360208039000611f4117800c803328144b9400d8046005a001c00300761424006848b00521ba4176834a801b00f41f280190882005c001803b0a1213d428e848b005211ec23584c30dd2006c4c5896112ee0dfc1ef80e9035e26240068361130a0ffc1e186910516096a00dc0070986006c235844101d600bc4af897112d606bc1ef828f02a900be07583e50d3e005c01780fb09be32a2017c03b0a3a0a2c01f8269127224dc49f828f03ca06bc1ef802e807f1424408880b10121efc406403d8032000c00b803b0a1213fc4ba898f091600a423d846b1346260c1bf8065133e27b44a14019888224744988039035e1424245846b0006247c01d892309fe24840328019122e0f744fb892c807308bc492401b89ea20fc01d821109e610dc284851d0a16006c110869f0a21000e11c822d007e264449280610076261c07585090a160004147820b04261c844c983a7076e00f40018995007209841ed8441025219744b181c50392162201fc029124a264c1bf801680531424014403d93220f0c49e403b80760cc401e803f02b2136c02c403f807e00f401d84f5065a0bca01fc03d044e011a01ec241008e005c01e80d501b60de405e823f008900f601d818501a6090401d82a903b208dc11f896d124a00f44b1818719ba0ad201ec51d0a160504028403b808e121c01d8829007e0ab201dc04700a6177c02a81c1037e06ec11b823f0482142c4a8896d124a258c4ad8161007a03a424e801d007630fc0c4853680ab1324311405380aa056402384f500a5015602a8487008d0156023850b00b2040c00b805503c2088402f8379047e0904022405988860156284851d020e02f406a801b0809014e11f8bd6808f14242458241008d01461118052808f08fc284851d124a13844cb801707060e044c8899306c20e944f083cc808b2494011c9970702264a00bc69f002e008c022889900aa12dc02880471109014628380510fa218f4314805500b219bc46d805b00a21aa43e8405580aa1ff202dc45300d90156024863f008a015202cc045009218fc01181e90ffa015650d889880a30154158805080ab221402a831b10ad015615789591191014602883d0808b016441380450fa2141c28d85b9062e215c346801c80a304bc00e4045808a04fc011404580b2209c022888503ba236c028826f05be1ff2028c8db00b2209c022888503ba215c011800708da1aec46687fd117e01442da85c30b9612041824051849a18a45ee40458622215c02c8827008a19fc464400b80aa1ee414f80510016024c02e405180aa1ee414f808f00a1015604680a300b901460b880b6809714e447040378d3e229201ac3d109da0cba013c035004e229401b84bd0c5623fa01bc8a5003e20d42f78261006e23dc24487f2806f23f4224802b11120e5413340358f46001c4788027114a007c41a85ef0fb204dc0e586eb11ea23fc4448489097a0c6c47b88fd0e62218a013c01f106a0c5c43182af004e130c0cb812d027e23da013c01f106a0c5c43182af000e23c418a888904c21d3447e8395107608742e1844d0c52065c5ee84c90c8e238a00cc019004d00ce00c870a805f0064329402d81a2102a014c4790915007600387a500de001c016801d0f4201543d5802f0f2a1e9401487a300c607743ff862d0c623054306813a805b00b409587a7005e1e540ee801d0f4201543d587a306be00cc04a81a302ce00d43d288690bf61b4201ac02f0f2a007400f802d0d26015466284e9092500ce016801d003e1a4c1b487a70f421e8c1af812b005e1e540ee818700aa00cc22c87af137e050c53689b3006e0752019c7a100aa1e94014865710d100b602a87ab0f4e00bc3ca81dd003a1e8443581a1012a059c0168a2f00961e8c01987a5005200d2019c02f0f2a007402d8055081a3314249839909d2101401982a4809700bc3ca81dd0342059c4358095003a1e8402a87ab17a21e9401487a3006b0d7c69886d0805b00bc3ca81dd0342059c02a87ab0f4e00743d0801f00761e040168072803b016c017879500aa1eac00f803b006a174c3c086bb0f4e00ac00e403580b600bc3ca80550f56007c01d8069006a012c35d87a700a212e414e8311050a1e3c12382af059e1eec2da405180aa1eac35d87a700d2007c01d878105560b442da862100a1007600e804a80b7019c00f803b03f200bc3ca8709062e1e3a02ac055027e1e9a02ac4c300aa1e3c0cb801f00760abc01787950d3204b45ff878103f21b7c23487a3014e190c3d04055805e0c5c3ca402f80d61eac01787a700aa016c11980070f4a01be00f803b0a0e196c60a80690da61e8a034c01f026d00be017806880ab00bc3d6806b0f5612243c0801f00761c643d3402f80d61eac00f803b00de1e9c03880550f020aac14c802f04ba1dfc039c02b009501c6037806b00b5015602a801f026e01bc3d3806b04661eaa02ac01f0076141c28d85b900aa1c0c18d878e80df11b43c0801f143600ea036c7ff00c501ae261801f007601ac3d0806d0f4e141c32d861b032e0d543d1406d80d61e843d184890f5a34f429986c90f3900d63bf8007006a1e92035c06b0096001c3d2806d0efe00d600f803b006a1e8a036c06b097a012c00f803b0646141c0d283d30f0101ae03584bd0f5901ae035801f007601b450d878103d2) (ReplayFast.packedGroup 6 0xc542f7809100e1006600c800900e1006602a85030dd6010a009c01d071601ac20485ef0bfe18f432d86770c3217b460a81670ffe021c2428019008d001609f8001803e00e4009803f008e000403580050df9000618d8015008e07ec1a6800100d100661af81f108020eca00ac00b002a0c6c02d40158016007c02a80670cfe00ba009c00b095600aa000c00103f60d3403e835f0051003e013806680170c6c007800b08da08cc0234011807a0122007c01f000e11b401c803f063a0c54023800b091a0884009802f009e003c0ed80dd088211441f5808700222384316861b093e15ac054852104f60812008c07d0cfe01fa007c315009e00bc00f803908da110c1f2801906c2003c008838d1441002e005801c80270fa40464009801201040288025005e026c01f8315062e017c2d785b70ac6180c0bd8063143e009a004c0090082009400f809280132a8400f802501360c5c00486c7085a021c35d80328013007c012804100a2004c5508015062e00fc00e802f01361a1c2da85af0c520c54199842d010e11342948009038600b421587fe801300940098aa1062e0c54199842d0012110a00ac317007e0074041805500da10b4043844d05d20252009c03b062e010402880250136004c1f6836f0046141c029805b00fa0b041da81f90d4e0052029c02500820dbc04e80238082009400f8056802700940208051088608f40e18317003e026c2f7801300460214089805b012e01f2020c319092600e40ee83e50022010408c808880a3007c029809b062e0142012c01f004a026c0478315062e017a047c01f0a56009601285ef011d027604d870280a31c0c028405f80be0b3a044c03f062a022202bc0570025026e00f8223025621ac0ee844301f6000c01c83c507ca101204cc043003601e2011c65b0a3630542bd805300d6088c20c86d30322101c011409380f20c5c036805500a6025c0498095862a01ba049c03f00a605a418185c50af2088c0ca40918122000c0214091811e1bac02a402382ce008a047c03f000e01bc0298169001a01e42ff860700d600c40ab408d884e0e8a044c4270b75008e2198022807b05e40114009800633ba003c00d00f2002400e800700460e2c01e804b88b6011a01ec08900f217bc004801d000e012c0114009807a130c0048087008e00142d5403d8986021c0f480ab008e182411240218e0601f2001c021007a1224023801f090e021c001807903be01ea001c489008e121c001808680bf0ac4157805e81171c0c02d4089890a021a023c69f008d00ce34f8032804f1a7c01340578d3e015a00ac69f0029004e34f8012810f1a7c0cb40858d3e0422041c69f0dc5020634f887a80ff1a7c471407d8d3e217203dc69f100101e634f882c80ef1a7c44f40758d3e23b2039c69f0fad01c634f881c80df1a7c40d406d8d3e2062035c69f106901a634f886280cf1a7c40440658d3e221a031c69f0fed018634f888e80bf1a7c423405d8d3e222202dc69f0fe9016634f87c480ab1a7c3f740538d3e1ef2028c69f0f85013634f87d8805b1a34097896680571a7c01586bb008d007634f801f094a23f4177801c802f0d6400b4025807a00e4012857703ba0b7c018867d000e0c54016805f09921a02023c0470f4d01263368022808f23dc00f82ef1079011634f88fe808319f426f80fb10d500fe00380228003000430e403d800227fa01dc001193d00e6000851e806700544378417103100c6000868880471a7c01140298a06196c275804c8047007c41b801d05de23c2010c00119a5006e1f78016801b00045ec400383fe0122000c0010486000a000c03b130e0034001850909fe122c118823b08d600044b68065193624f2006c4d9000600344c980cd00422fc4221400d8006005c4cb837d1322325422140038006136400d89250036003448d8423125624bc001802312520df402440238036003448d85090061006e00680030a1200a401980490706006c09e812518c6008a019c423134201244cb850906fe2674018c13d18c5006e211801a8053255c1a58017024a0e0c4a9401b933226741c08928801b1474001848702920d2c6a081250792142400680198d3e02d2006c03b02920d2c0668021006204944ce89291312267c1ec81b5001a00cc4be822f13210036285815f02862522002c69f1401000e00b8039001a000c28484ff000a24bc49080191252006c48f848b03ca11ac4f880650b26245c2f089e113d624ac49683d70215006e00289ee8033000c002892f06fa00a4495400580720034001803b0a1213fc28589fb000a260400c899d06fe2684245846b132e08e4211897312ae27cc0328c3d128214ec30b815f02c2006c4a740198006001400c8239132d00662848003091611ac00c89a1001a260401c84ff12e627cc0328593128217844f58a13134900662848361000600344c0803909fe147419f89e10e42283c4a0897308d60192002c00d07060e04002897d024a25fa002c3810706001411c89910416264a002c03907060034001803b0a1209142458005003204944b7400588d60e0401d89fb13e6162c61e85490a76185c002847916b50016284850b06c204f414883a708de00144a5815f18c62552002c50b0a120a444f080050846057c49a4039800600ec4c68923002e0e0c1c08989024a262a017c69f0039))) (q (ReplayFast.packedGroup 3 0x7c03c800500521a5200ac003003e0062009c03100230024008801f000601c402a8299013217bc26940118026004403b4013943601ec008c36b0a66006c2674005800a000400f806f0a0e0014031800300c20024005c6eb01010016018800500ca007400f806f0a0e00fc1c585ff0c321ffc04384850095001e099802e800b00fc005801f000e007418d8039096e011c19480290041000601180050072004400084b5002a007c0098078802b008c01c8001096a0054017802d0636009c03e8133002e0802016c023002a00bc33f802680470c6c0168023011600d4013402d80460b2c111402980fe04d40394023803e) (q (ReplayFast.packedGroup 2 0x88c01f802f000e141c341805914ba0202003c05d006e1a6c0264003805e00140068009001e001400680070a0e000c34180610016018a003c03b005500160028003003e004403a8043007e011400380170b41004600880250022004c00e801f007e11b40238609065201dc002801f00f2006410487048033) (ReplayFast.packedGroup 0 0x1401c84b90002005435d8046800300240028003001a0002001c01f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21643 : (runProg 6 (evenMask 217) (s21643,get4 s21643 0) p21643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 33] [57] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h94 h107 h108 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u112 (R u108 (R u107 Z2269 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2273 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2274 107) 108) 112)
  have u111 := (R u127 (R u112 (R u107 Z2433 107) 112) 127)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s21643 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5266 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z888 u20 20),Z6807,(R Z888 u20 20),(R Z888 u20 20)⟩,Z2072,Z3712⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z5526 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1121,(R Z6994 u28 28),Z1121,Z1121⟩,Z2655,(R Z4006 u76 76)⟩,⟨⟨(R u71 Z367 71),Z5824,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z7250 u28 28),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R u62 (R u57 Z2966 57) 62),Z4438⟩,⟨⟨Z647,Z6430,Z647,Z647⟩,⟨Z1825,(R Z7609 u111 111),Z1825,Z1825⟩,Z3471,(R (R Z4782 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5357 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),(R Z6840 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u108 (R u107 Z2219 107) 108),Z3780⟩,⟨⟨Z272,(R Z5609 u106 106),Z272,Z272⟩,⟨(R u84 Z1221 84),Z7054,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u119 Z2758 119),Z4068⟩,⟨⟨(R u65 Z427 65),Z5978,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 (R Z1600 u87 87) 95),(R Z7322 u28 28),(R u95 (R Z1600 u87 87) 95),(R u95 (R Z1600 u87 87) 95)⟩,Z3317,(R Z4498 u100 100)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6634,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1920,Z7712,Z1920,Z1920⟩,Z3531,(R (R Z4857 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5410 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6887,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u112 (R u108 Z2498 108) 112),Z3854⟩,⟨⟨(R u7 Z309 7),(R (R Z5664 u100 100) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),Z7090,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u127 (R u119 Z2859 119) 127),(R Z4246 u124 124)⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z6082,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u65 Z1692 65),Z7436,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3355,(R Z4571 u106 106)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z6737,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1962,(R Z7809 u111 111),Z1962,Z1962⟩,Z3593,Z4962⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5469 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z6922 u28 28),Z1076,Z1076⟩,(R u116 Z2589 116),Z3879⟩,⟨⟨(R u7 Z335 7),(R Z5714 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1339 u94 94),Z7152,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u116 Z2923 116),(R Z4307 u124 124)⟩,⟨⟨Z551,Z6306,Z551,Z551⟩,⟨(R (R Z1759 u100 100) u106 106),Z7541,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,Z3424,Z4679⟩,⟨⟨(R Z805 u76 76),(R Z6769 u28 28),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u71 Z2007 71),Z3651,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5275 u106 106) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),Z6813,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u57 Z2089 57),Z3735⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5549 u106 106) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R Z7013 u111 111),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u116 (R u84 Z2705 84) 116),(R Z4026 u76 76)⟩,⟨⟨Z386,(R Z5835 u124 124),Z386,Z386⟩,⟨(R u95 Z1485 95),(R Z7269 u111 111),(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R u126 (R u121 Z2996 121) 126),Z4455⟩,⟨⟨Z653,Z6502,Z653,Z653⟩,⟨Z1871,Z7636,Z1871,Z1871⟩,Z3498,(R Z4802 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5367,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u87 87),Z6856,(R Z969 u87 87),(R Z969 u87 87)⟩,Z2310,Z3801⟩,⟨⟨Z290,Z5628,Z290,Z290⟩,⟨(R u84 Z1225 84),Z7061,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u126 Z2803 126),Z4103⟩,⟨⟨Z436,Z5998,Z436,Z436⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z7346,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,Z3323,(R (R Z4507 u100 100) u124 124)⟩,⟨⟨Z705,Z6714,Z705,Z705⟩,⟨Z1925,(R Z7741 u28 28),Z1925,Z1925⟩,Z3546,(R (R Z4896 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5431 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R Z6891 u28 28),Z1025,Z1025⟩,(R u57 Z2512 57),Z3861⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5670 u100 100) u106 106) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1282,Z7100,Z1282,Z1282⟩,(R u127 (R u119 Z2868 119) 127),Z4260⟩,⟨⟨Z493,Z6138,Z493,Z493⟩,⟨(R u65 Z1700 65),(R Z7448 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3373,(R (R Z4582 u106 106) u124 124)⟩,⟨⟨Z764,Z6742,Z764,Z764⟩,⟨(R Z1971 u110 110),(R Z7834 u111 111),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3613,(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5486 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z6934,Z1088,Z1088⟩,Z2611,Z3931⟩,⟨⟨(R u7 Z339 7),(R Z5745 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1370,Z7181,Z1370,Z1370⟩,(R u57 Z2945 57),(R Z4330 u106 106)⟩,⟨⟨Z609,Z6330,Z609,Z609⟩,⟨(R Z1763 u106 106),Z7552,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z3430,Z4695⟩,⟨⟨(R u1 Z823 1),Z6782,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u119 (R u71 Z2019 71) 119),Z3671,(R Z5052 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5308 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z905 84),Z6821,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u121 (R u107 Z2125 107) 121),Z3750⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5587 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z7038,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z4036 u76 76)⟩,⟨⟨(R u1 Z398 1),(R Z5864 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u95 Z1580 95),(R Z7284 u111 111),(R u95 Z1580 95),(R u95 Z1580 95)⟩,(R u57 Z3033 57),(R Z4470 u100 100)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z6538 u28 28),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1899,Z7668,Z1899,Z1899⟩,Z3505,(R (R Z4824 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5377 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6863,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R (R (R Z2342 u110 110) u111 111) u125 125),Z3808⟩,⟨⟨Z295,Z5643,Z295,Z295⟩,⟨(R u57 Z1242 57),Z7071,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2812 126),Z4196⟩,⟨⟨Z453,(R Z6018 u111 111),Z453,Z453⟩,⟨(R u95 Z1640 95),Z7377,(R u95 Z1640 95),(R u95 Z1640 95)⟩,Z3333,Z4531⟩,⟨⟨(R u7 Z716 7),(R Z6721 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7748 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3564,Z4933⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5444 u100 100) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,Z6896,Z1046,Z1046⟩,(R u121 Z2547 121),Z3866⟩,⟨⟨(R u71 Z322 71),(R Z5694 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z7121,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z4274 u106 106)⟩,⟨⟨(R Z515 u43 43),(R Z6194 u28 28),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1706,(R Z7465 u111 111),Z1706,Z1706⟩,Z3382,Z4631⟩,⟨⟨(R Z782 u48 48),Z6750,(R Z782 u48 48),(R Z782 u48 48)⟩,(R Z1976 u110 110),Z3617,(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨Z141,Z5499,Z141,Z141⟩,⟨(R (R Z1102 u30 30) u54 54),Z6952,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R Z2634 u52 52) u55 55),(R Z3967 u124 124)⟩,⟨⟨(R u7 Z343 7),(R (R Z5766 u106 106) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1379 95),Z7207,(R u95 Z1379 95),(R u95 Z1379 95)⟩,(R u121 Z2951 121),(R Z4363 u124 124)⟩,⟨⟨Z628,Z6374,Z628,Z628⟩,⟨Z1771,Z7581,Z1771,Z1771⟩,Z3446,(R Z4714 u124 124)⟩,⟨⟨(R u65 Z849 65),Z6787,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2049,Z3689,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5325 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z6831,Z932,Z932⟩,(R (R Z2159 u44 44) u46 46),Z3757⟩,⟨⟨Z268,(R (R Z5596 u100 100) u124 124),Z268,Z268⟩,⟨Z1197,(R Z7043 u28 28),Z1197,Z1197⟩,(R u119 Z2748 119),(R (R Z4044 u76 76) u124 124)⟩,⟨⟨(R u65 Z418 65),Z5958,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z7299,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4491 u100 100)⟩,⟨⟨Z679,Z6602,Z679,Z679⟩,⟨Z1908,(R Z7692 u28 28),Z1908,Z1908⟩,Z3521,(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5403,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z6875 u111 111),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R (R Z2347 u111 111) u125 125),Z3829⟩,⟨⟨(R u7 Z304 7),(R Z5655 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1268 121),Z7082,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u126 Z2818 126),(R Z4215 u106 106)⟩,⟨⟨Z472,Z6050,Z472,Z472⟩,⟨(R u1 Z1663 1),Z7415,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3341,(R Z4548 u124 124)⟩,⟨⟨(R u71 Z736 71),(R Z6728 u111 111),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1953,(R (R Z7760 u28 28) u111 111),Z1953,Z1953⟩,Z3570,Z4946⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5459,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1072 u87 87),Z6910,(R Z1072 u87 87),(R Z1072 u87 87)⟩,Z2560,Z3875⟩,⟨⟨(R u71 Z329 71),(R (R Z5700 u100 100) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1328,(R Z7132 u28 28),Z1328,Z1328⟩,(R u119 (R u116 Z2910 116) 119),Z4292⟩,⟨⟨(R u107 Z538 107),Z6245,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1723,(R Z7491 u28 28),Z1723,Z1723⟩,Z3388,(R Z4643 u124 124)⟩,⟨⟨(R u112 Z794 112),Z6756,(R u112 Z794 112),(R u112 Z794 112)⟩,(R u7 Z1986 7),Z3644,(R (R Z5019 u106 106) u124 124)⟩⟩,⟨⟨⟨Z163,(R Z5506 u124 124),Z163,Z163⟩,⟨Z1108,(R Z6982 u28 28),Z1108,Z1108⟩,(R u119 (R u116 Z2645 116) 119),(R Z3988 u76 76)⟩,⟨⟨(R u71 Z363 71),(R Z5779 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1431 84),Z7220,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2962 121),(R Z4415 u124 124)⟩,⟨⟨Z635,(R Z6409 u28 28),Z635,Z635⟩,⟨(R u107 Z1808 107),(R Z7592 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z3456,(R Z4723 u124 124)⟩,⟨⟨Z864,Z6795,Z864,Z864⟩,(R u112 Z2058 112),Z3696,(R Z5245 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5271 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z891 84),(R Z6808 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u112 Z2076 112),Z3713⟩,⟨⟨Z194,(R Z5528 u100 100),Z194,Z194⟩,⟨(R Z1123 u94 94),(R Z6995 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u116 Z2693 116),(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u71 Z368 71),(R Z5826 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z7252 u28 28),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R u62 (R u57 Z2970 57) 62),Z4447⟩,⟨⟨Z649,(R Z6438 u111 111),Z649,Z649⟩,⟨Z1831,Z7613,Z1831,Z1831⟩,Z3472,(R (R Z4787 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5358 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R Z6841 u28 28),Z943,Z943⟩,(R u108 (R u107 Z2224 107) 108),Z3782⟩,⟨⟨Z287,(R Z5614 u106 106),Z287,Z287⟩,⟨Z1222,Z7056,Z1222,Z1222⟩,(R u119 Z2761 119),(R Z4082 u106 106)⟩,⟨⟨(R u65 Z428 65),Z5986,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,Z7325,Z1606,Z1606⟩,Z3319,(R Z4499 u100 100)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z6642 u111 111),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1921,Z7713,Z1921,Z1921⟩,Z3533,(R (R (R Z4866 u76 76) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5413 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6888,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R (R u112 (R (R Z2504 u110 110) u111 111) 112) u128 128),Z3858⟩,⟨⟨(R u7 Z312 7),(R (R Z5666 u100 100) u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1277 121),Z7096,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u127 (R u119 Z2862 119) 127),(R Z4247 u124 124)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z6090 u111 111),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u65 Z1694 65),Z7437,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3357,(R Z4574 u106 106)⟩,⟨⟨Z758,(R Z6738 u28 28),Z758,Z758⟩,⟨Z1963,Z7818,Z1963,Z1963⟩,Z3594,(R Z4964 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5471 u106 106) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z6924,Z1077,Z1077⟩,(R u116 Z2598 116),Z3881⟩,⟨⟨(R u7 Z336 7),(R (R Z5715 u106 106) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1340 u94 94),Z7153,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u57 Z2939 57),(R Z4308 u124 124)⟩,⟨⟨Z557,(R Z6310 u28 28),Z557,Z557⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z7543 u111 111),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,Z3425,Z4683⟩,⟨⟨Z811,Z6772,Z811,Z811⟩,(R u71 Z2010 71),Z3656,(R Z5045 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5290 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z902 84),(R Z6815 u111 111),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u57 Z2093 57),Z3738⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5575 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),Z7016,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R Z4027 u76 76)⟩,⟨⟨Z387,Z5853,Z387,Z387⟩,⟨(R u95 Z1487 95),Z7272,(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4462 u124 124)⟩,⟨⟨Z654,Z6506,Z654,Z654⟩,⟨Z1879,(R Z7640 u111 111),Z1879,Z1879⟩,Z3500,(R (R Z4803 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5369,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z998 84),Z6857,(R u84 Z998 84),(R u84 Z998 84)⟩,Z2313,Z3803⟩,⟨⟨Z292,(R Z5630 u124 124),Z292,Z292⟩,⟨(R u84 Z1226 84),Z7068,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u126 Z2806 126),Z4108⟩,⟨⟨Z440,Z6002,Z440,Z440⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7355 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z3326,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u7 Z707 7),Z6716,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,(R Z7742 u28 28),Z1928,Z1928⟩,Z3547,(R (R Z4899 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5438,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,Z6893,Z1030,Z1030⟩,(R u57 Z2515 57),Z3862⟩,⟨⟨(R u71 Z318 71),(R Z5681 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1288,Z7102,Z1288,Z1288⟩,(R u119 (R Z2874 u87 87) 119),(R Z4266 u100 100)⟩,⟨⟨Z496,Z6142,Z496,Z496⟩,⟨(R u65 Z1701 65),Z7461,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3375,(R (R Z4583 u106 106) u124 124)⟩,⟨⟨Z770,Z6743,Z770,Z770⟩,(R Z1972 u110 110),Z3614,(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5494,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z6936 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2613,Z3951⟩,⟨⟨(R u7 Z340 7),(R Z5748 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u95 Z1372 95),(R Z7192 u28 28),(R u95 Z1372 95),(R u95 Z1372 95)⟩,(R u57 Z2946 57),Z4346⟩,⟨⟨Z620,Z6350,Z620,Z620⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z7558 u111 111),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,Z3434,Z4699⟩,⟨⟨(R u65 Z843 65),(R Z6783 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u119 (R u71 Z2022 71) 119),Z3674,(R Z5054 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5315 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,Z6822,Z908,Z908⟩,(R u121 Z2126 121),Z3753⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5588 u100 100) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z7039,Z1182,Z1182⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z4038 u76 76)⟩,⟨⟨(R u1 Z401 1),(R Z5866 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u95 Z1582 95),Z7293,(R u95 Z1582 95),(R u95 Z1582 95)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z6542 u28 28),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1902,Z7673,Z1902,Z1902⟩,Z3506,(R (R Z4826 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5378 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1007 84),Z6864,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R (R Z2344 u110 110) u111 111) u125 125),Z3809⟩,⟨⟨Z296,(R Z5645 u124 124),Z296,Z296⟩,⟨(R u57 Z1245 57),(R Z7072 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u126 Z2813 126),Z4203⟩,⟨⟨Z456,Z6030,Z456,Z456⟩,⟨Z1649,Z7378,Z1649,Z1649⟩,Z3335,Z4535⟩,⟨⟨(R u7 Z720 7),Z6723,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7749 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3566,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5448 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,(R Z6898 u111 111),Z1054,Z1054⟩,(R u121 Z2548 121),Z3868⟩,⟨⟨(R u71 Z324 71),(R Z5695 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1316,Z7122,Z1316,Z1316⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4276 u106 106)⟩,⟨⟨(R Z518 u43 43),Z6202,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1712,Z7468,Z1712,Z1712⟩,Z3384,Z4635⟩,⟨⟨(R Z783 u48 48),Z6751,(R Z783 u48 48),(R Z783 u48 48)⟩,Z1977,Z3619,Z5006⟩⟩,⟨⟨⟨Z156,Z5500,Z156,Z156⟩,⟨Z1103,(R Z6961 u28 28),Z1103,Z1103⟩,(R u119 (R u116 Z2640 116) 119),(R Z3976 u76 76)⟩,⟨⟨(R u7 Z344 7),(R Z5774 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1391 u123 123),Z7208,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R u121 Z2952 121),(R Z4364 u124 124)⟩,⟨⟨Z629,Z6382,Z629,Z629⟩,⟨(R Z1787 u43 43),(R Z7589 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3451,(R Z4715 u124 124)⟩,⟨⟨(R u65 Z854 65),Z6788,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2052 u48 48),Z3690,Z5218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5338 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,Z6832,Z935,Z935⟩,(R Z2161 u46 46),Z3763⟩,⟨⟨Z269,(R Z5598 u106 106),Z269,Z269⟩,⟨(R Z1203 u20 20),Z7045,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u119 Z2749 119),Z4058⟩,⟨⟨(R u65 Z421 65),Z5962,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z7300,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z4492 u100 100)⟩,⟨⟨Z680,Z6609,Z680,Z680⟩,⟨Z1911,Z7705,Z1911,Z1911⟩,Z3524,(R (R Z4844 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5404,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6884,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R (R Z2423 u43 43) u48 48),Z3830⟩,⟨⟨(R u7 Z305 7),(R Z5657 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1270 121),Z7083,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2821,Z4235⟩,⟨⟨Z483,Z6054,Z483,Z483⟩,⟨(R u1 Z1666 1),Z7416,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3351,(R Z4558 u106 106)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z6731,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1954,Z7798,Z1954,Z1954⟩,Z3579,Z4948⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5460,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1073 u87 87),Z6917,(R Z1073 u87 87),(R Z1073 u87 87)⟩,(R (R Z2581 u52 52) u54 54),Z3876⟩,⟨⟨(R u71 Z331 71),(R (R Z5703 u100 100) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1336 u94 94),Z7145,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u119 (R u116 Z2911 116) 119),Z4299⟩,⟨⟨(R Z540 u76 76),(R Z6254 u28 28),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1724,Z7494,Z1724,Z1724⟩,Z3390,(R Z4644 u124 124)⟩,⟨⟨(R u112 Z799 112),Z6757,(R u112 Z799 112),(R u112 Z799 112)⟩,(R u7 Z1990 7),Z3645,Z5032⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5519 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1112,Z6985,Z1112,Z1112⟩,(R u119 (R u116 Z2646 116) 119),(R Z3990 u76 76)⟩,⟨⟨(R u71 Z364 71),(R (R Z5781 u106 106) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1443 u76 76) u124 124),Z7240,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R u121 Z2963 121),(R Z4416 u124 124)⟩,⟨⟨Z641,(R Z6410 u28 28),Z641,Z641⟩,⟨(R Z1814 u100 100),(R (R Z7594 u28 28) u111 111),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3458,(R Z4724 u124 124)⟩,⟨⟨Z882,Z6798,Z882,Z882⟩,(R u112 Z2064 112),Z3707,(R Z5252 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5272 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z892 84),Z6810,(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z2079 u100 100),Z3715⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5530 u100 100) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),(R Z6996 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u116 (R u84 Z2696 84) 116),(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R u71 Z369 71),(R Z5830 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7265,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u62 (R u57 Z2971 57) 62),Z4451⟩,⟨⟨Z651,Z6450,Z651,Z651⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z7615 u111 111),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3489,(R Z4788 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5359 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z947 84),(R Z6843 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,(R (R (R u107 Z2241 107) u111 111) u123 123),Z3783⟩,⟨⟨Z288,(R (R Z5615 u106 106) u124 124),Z288,Z288⟩,⟨Z1223,Z7057,Z1223,Z1223⟩,(R Z2770 u125 125),(R Z4083 u106 106)⟩,⟨⟨(R u65 Z430 65),(R Z5990 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z7332,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,Z3321,(R Z4502 u100 100)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6654,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1923,(R Z7715 u111 111),Z1923,Z1923⟩,Z3534,(R (R Z4881 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5415 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),Z6889,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2507,Z3859⟩,⟨⟨(R u7 Z314 7),(R (R Z5667 u100 100) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),(R Z7097 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u119 Z2863 119),(R Z4248 u124 124)⟩,⟨⟨(R Z491 u106 106),Z6122,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u65 Z1695 65),(R Z7445 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3359,(R Z4575 u106 106)⟩,⟨⟨Z759,Z6740,Z759,Z759⟩,⟨Z1966,(R Z7820 u111 111),Z1966,Z1966⟩,Z3595,(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5483,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z6925,Z1079,Z1079⟩,(R u116 Z2599 116),(R Z3895 u76 76)⟩,⟨⟨(R u7 Z337 7),(R Z5730 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z7155 u111 111),Z1341,Z1341⟩,(R u57 Z2940 57),Z4316⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z6317,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1761 u100 100),Z7547,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z3427,(R Z4687 u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z6776 u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u119 (R u71 Z2013 71) 119),Z3661,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5301 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z903 84),Z6818,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u121 (R u107 Z2121 107) 121),Z3739⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5579 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z7017,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2719,(R Z4028 u76 76)⟩,⟨⟨(R u1 Z389 1),(R Z5855 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,Z7273,Z1490,Z1490⟩,(R u57 Z3020 57),(R Z4463 u124 124)⟩,⟨⟨Z657,Z6514,Z657,Z657⟩,⟨Z1893,(R Z7645 u28 28),Z1893,Z1893⟩,Z3501,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5371 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6858,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R (R Z2320 u46 46) u61 61),Z3805⟩,⟨⟨Z293,Z5639,Z293,Z293⟩,⟨(R Z1232 u87 87),Z7069,(R Z1232 u87 87),(R Z1232 u87 87)⟩,(R u126 Z2807 126),(R Z4115 u124 124)⟩,⟨⟨Z446,Z6006,Z446,Z446⟩,⟨(R u95 Z1637 95),Z7370,(R u95 Z1637 95),(R u95 Z1637 95)⟩,Z3328,(R Z4514 u106 106)⟩,⟨⟨(R u7 Z710 7),Z6718,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,(R Z7743 u28 28),Z1931,Z1931⟩,Z3550,(R (R Z4901 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5441 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z6894,Z1032,Z1032⟩,(R u57 Z2518 57),Z3863⟩,⟨⟨(R u71 Z319 71),(R (R Z5685 u100 100) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z7107,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2878,(R Z4267 u100 100)⟩,⟨⟨Z499,Z6149,Z499,Z499⟩,⟨(R u65 Z1703 65),Z7462,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3376,(R (R Z4584 u106 106) u124 124)⟩,⟨⟨Z779,(R Z6745 u111 111),Z779,Z779⟩,(R Z1974 u110 110),Z3615,(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5495,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6938,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2629,Z3955⟩,⟨⟨(R u7 Z341 7),(R Z5750 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u95 Z1373 95),Z7194,(R u95 Z1373 95),(R u95 Z1373 95)⟩,(R u57 Z2947 57),Z4348⟩,⟨⟨Z621,(R Z6362 u28 28),Z621,Z621⟩,⟨Z1765,(R Z7568 u28 28),Z1765,Z1765⟩,Z3443,(R Z4704 u124 124)⟩,⟨⟨(R u65 Z845 65),Z6785,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2030,Z3675,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5321,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,(R Z6826 u111 111),Z910,Z910⟩,(R u121 Z2128 121),Z3754⟩,⟨⟨Z247,(R Z5592 u100 100),Z247,Z247⟩,⟨Z1184,Z7040,Z1184,Z1184⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u1 Z402 1),(R Z5869 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z7295,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4482 u100 100)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6546 u28 28),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1903,(R Z7689 u28 28),Z1903,Z1903⟩,Z3517,(R (R Z4836 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5380 u106 106) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1008 84),(R Z6866 u111 111),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R (R Z2345 u110 110) u111 111) u125 125),Z3823⟩,⟨⟨Z297,(R Z5648 u124 124),Z297,Z297⟩,⟨(R u57 Z1248 57),Z7074,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2815 126),(R Z4206 u100 100)⟩,⟨⟨Z459,Z6034,Z459,Z459⟩,⟨(R (R Z1658 u94 94) u128 128),Z7404,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z3337,Z4539⟩,⟨⟨(R u7 Z723 7),Z6724,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7751 u28 28) u111 111),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3568,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5449 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,Z6901,Z1058,Z1058⟩,(R u121 Z2550 121),Z3873⟩,⟨⟨(R u71 Z326 71),(R (R Z5696 u100 100) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1317,Z7123,Z1317,Z1317⟩,(R u119 (R u116 Z2905 116) 119),Z4284⟩,⟨⟨(R Z519 u43 43),Z6206,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1714,Z7469,Z1714,Z1714⟩,Z3385,Z4636⟩,⟨⟨(R Z784 u48 48),Z6753,(R Z784 u48 48),(R Z784 u48 48)⟩,(R u7 Z1981 7),Z3620,Z5008⟩⟩,⟨⟨⟨Z159,(R Z5501 u124 124),Z159,Z159⟩,⟨Z1105,Z6964,Z1105,Z1105⟩,(R u116 Z2642 116),(R Z3982 u76 76)⟩,⟨⟨(R u71 Z361 71),(R Z5775 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1422 84),(R Z7217 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2953 121),Z4371⟩,⟨⟨Z631,(R Z6390 u111 111),Z631,Z631⟩,⟨(R Z1791 u43 43),(R Z7590 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3454,(R Z4716 u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z6790 u111 111),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2054 u48 48),Z3691,(R Z5220 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5350 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),Z6834,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z2162 u44 44) u46 46),Z3776⟩,⟨⟨Z270,Z5603,Z270,Z270⟩,⟨(R u84 Z1219 84),Z7046,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2755,Z4060⟩,⟨⟨(R u65 Z422 65),Z5970,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z7308,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,(R u126 Z3204 126),(R Z4494 u100 100)⟩,⟨⟨Z683,Z6610,Z683,Z683⟩,⟨Z1914,Z7707,Z1914,Z1914⟩,Z3527,(R (R (R Z4847 u76 76) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5406 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),Z6885,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R (R Z2426 u43 43) u48 48) u63 63),Z3833⟩,⟨⟨(R u7 Z306 7),(R Z5658 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1271 121),Z7084,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u127 (R u119 Z2853 119) 127),Z4239⟩,⟨⟨(R Z487 u76 76),(R Z6062 u28 28),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u1 Z1672 1),Z7427,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3352,(R Z4566 u106 106)⟩,⟨⟨(R u71 Z742 71),Z6733,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1957,(R Z7800 u111 111),Z1957,Z1957⟩,Z3589,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5462 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1074,Z6918,Z1074,Z1074⟩,(R (R Z2582 u52 52) u54 54),Z3877⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5705 u100 100) u124 124),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1337 u94 94),Z7147,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u119 Z2914 119),Z4300⟩,⟨⟨Z547,Z6266,Z547,Z547⟩,⟨Z1726,Z7505,Z1726,Z1726⟩,Z3413,Z4675⟩,⟨⟨(R u112 Z800 112),Z6759,(R u112 Z800 112),(R u112 Z800 112)⟩,(R u7 Z1992 7),Z3647,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5522 u100 100) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1114,Z6987,Z1114,Z1114⟩,(R u116 Z2649 116),(R Z3996 u76 76)⟩,⟨⟨(R u71 Z365 71),(R (R Z5784 u106 106) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1447,Z7241,Z1447,Z1447⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z4422 u100 100)⟩,⟨⟨Z644,Z6418,Z644,Z644⟩,⟨Z1819,Z7605,Z1819,Z1819⟩,Z3469,(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R Z885 u20 20),Z6799,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u112 Z2070 112),Z3708,(R (R Z5256 u100 100) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5273 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,Z6811,Z899,Z899⟩,Z2083,Z3733⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5540 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),Z7009,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u116 (R u84 Z2699 84) 116),(R Z4020 u76 76)⟩,⟨⟨(R u71 Z370 71),(R Z5833 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 Z1484 95),Z7267,(R u95 Z1484 95),(R u95 Z1484 95)⟩,(R u62 (R u57 Z2972 57) 62),Z4454⟩,⟨⟨Z652,(R Z6494 u28 28),Z652,Z652⟩,⟨(R (R Z1844 u44 44) u52 52),Z7618,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3491,(R (R Z4797 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5361 u100 100) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R (R Z6845 u28 28) u111 111),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2295,Z3787⟩,⟨⟨Z289,Z5627,Z289,Z289⟩,⟨Z1224,Z7060,Z1224,Z1224⟩,(R u126 Z2800 126),(R Z4084 u106 106)⟩,⟨⟨(R u65 Z431 65),Z5997,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z7337,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,Z3322,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6713,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1924,Z7718,Z1924,Z1924⟩,Z3545,(R (R Z4892 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5429 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z6890,Z1023,Z1023⟩,(R u57 Z2509 57),Z3860⟩,⟨⟨(R u7 Z315 7),(R (R Z5668 u100 100) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1280 121),Z7099,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u127 (R u119 Z2865 119) 127),Z4256⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z6130 u28 28),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R u65 Z1698 65),(R Z7446 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3372,(R Z4578 u106 106)⟩,⟨⟨Z761,Z6741,Z761,Z761⟩,⟨Z1969,(R Z7824 u111 111),Z1969,Z1969⟩,Z3596,(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5484,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z6926,Z1082,Z1082⟩,(R u116 Z2602 116),(R Z3927 u100 100)⟩,⟨⟨(R u7 Z338 7),(R Z5741 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z7158,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u57 Z2941 57),(R Z4322 u100 100)⟩,⟨⟨Z599,Z6321,Z599,Z599⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7549 u111 111),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3428,(R Z4688 u124 124)⟩,⟨⟨(R u1 Z817 1),Z6780,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2016 71),Z3663,(R Z5049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5305 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z904 84),(R Z6819 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u121 (R u107 Z2123 107) 121),Z3741⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5584 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z7022,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z4035 u76 76)⟩,⟨⟨(R u1 Z392 1),(R Z5858 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7275 u111 111),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z3022 57),(R Z4464 u124 124)⟩,⟨⟨Z663,(R Z6522 u111 111),Z663,Z663⟩,⟨Z1894,Z7660,Z1894,Z1894⟩,Z3503,(R (R Z4811 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5376 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z6860 u111 111),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z2339,Z3806⟩,⟨⟨Z294,(R Z5641 u124 124),Z294,Z294⟩,⟨(R u57 Z1239 57),Z7070,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2809 126),(R Z4116 u124 124)⟩,⟨⟨Z452,Z6010,Z452,Z452⟩,⟨(R u95 Z1638 95),Z7372,(R u95 Z1638 95),(R u95 Z1638 95)⟩,Z3331,Z4530⟩,⟨⟨(R u7 Z714 7),Z6720,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,(R (R Z7745 u28 28) u111 111),Z1937,Z1937⟩,Z3563,Z4926⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5443 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,Z6895,Z1044,Z1044⟩,(R u121 Z2538 121),Z3864⟩,⟨⟨(R u71 Z320 71),(R Z5693 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7120,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),Z4271⟩,⟨⟨Z514,Z6150,Z514,Z514⟩,⟨(R u65 Z1704 65),Z7463,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3380,Z4628⟩,⟨⟨(R Z780 u48 48),Z6749,(R Z780 u48 48),(R Z780 u48 48)⟩,(R Z1975 u110 110),Z3616,(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5497 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6939,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2633,Z3959⟩,⟨⟨(R u7 Z342 7),(R Z5763 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1375,Z7195,Z1375,Z1375⟩,(R (R u57 Z2948 57) u61 61),Z4354⟩,⟨⟨Z625,Z6370,Z625,Z625⟩,⟨Z1768,(R Z7578 u28 28),Z1768,Z1768⟩,Z3445,Z4711⟩,⟨⟨(R u65 Z847 65),Z6786,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2042,Z3677,(R Z5206 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5323,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R Z6829 u28 28),Z915,Z915⟩,(R (R Z2157 u44 44) u46 46),Z3756⟩,⟨⟨Z267,(R Z5593 u100 100),Z267,Z267⟩,⟨Z1191,Z7042,Z1191,Z1191⟩,(R u119 Z2746 119),(R (R Z4043 u76 76) u124 124)⟩,⟨⟨(R u65 Z415 65),Z5954,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z7296,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4490 u100 100)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z6550 u28 28),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1905,(R Z7690 u28 28),Z1905,Z1905⟩,Z3519,(R (R Z4838 u76 76) u100 100)⟩⟩,⟨⟨⟨Z35,(R Z5395 u124 124),Z35,Z35⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z6871 u111 111),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R (R Z2346 u110 110) u125 125),Z3827⟩,⟨⟨Z298,(R Z5650 u124 124),Z298,Z298⟩,⟨(R u121 Z1265 121),Z7075,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2816 126),Z4211⟩,⟨⟨Z462,Z6042,Z462,Z462⟩,⟨Z1659,(R Z7413 u28 28),Z1659,Z1659⟩,Z3339,(R Z4547 u124 124)⟩,⟨⟨(R u71 Z733 71),Z6726,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1951,(R Z7754 u28 28),Z1951,Z1951⟩,Z3569,Z4941⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5452 u100 100) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u87 87),Z6909,(R Z1070 u87 87),(R Z1070 u87 87)⟩,Z2556,Z3874⟩,⟨⟨(R u71 Z327 71),(R Z5698 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1322,(R Z7130 u28 28),Z1322,Z1322⟩,(R u119 Z2907 119),Z4291⟩,⟨⟨(R u107 Z535 107),Z6214,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1718,(R Z7471 u111 111),Z1718,Z1718⟩,Z3386,(R Z4642 u124 124)⟩,⟨⟨(R u112 Z788 112),(R Z6754 u28 28),(R u112 Z788 112),(R u112 Z788 112)⟩,(R u7 Z1984 7),Z3642,(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5504 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1106,Z6976,Z1106,Z1106⟩,(R u116 Z2643 116),(R Z3986 u76 76)⟩,⟨⟨(R u71 Z362 71),(R (R Z5777 u106 106) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1425 84),Z7219,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u121 Z2961 121),Z4408⟩,⟨⟨Z632,Z6406,Z632,Z632⟩,⟨(R u107 Z1805 107),(R Z7591 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3455,(R Z4722 u124 124)⟩,⟨⟨Z859,Z6793,Z859,Z859⟩,(R Z2055 u48 48),Z3692,(R Z5233 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5355 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R Z6836 u111 111),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u108 (R u107 Z2217 107) 108),Z3778⟩,⟨⟨Z271,(R Z5606 u124 124),Z271,Z271⟩,⟨(R u84 Z1220 84),Z7048,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u119 Z2757 119),Z4064⟩,⟨⟨(R u65 Z424 65),Z5974,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z7309,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z4495 u100 100)⟩,⟨⟨Z689,(R Z6618 u111 111),Z689,Z689⟩,⟨Z1919,(R Z7709 u111 111),Z1919,Z1919⟩,Z3530,(R (R Z4849 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5408,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6886,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R (R Z2427 u43 43) u63 63),Z3840⟩,⟨⟨(R u7 Z308 7),(R (R Z5661 u100 100) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1274 121),Z7088,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u127 (R u119 Z2856 119) 127),Z4243⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z6074,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u65 Z1689 65),(R Z7434 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3353,(R Z4567 u106 106)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z6735,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1960,Z7803,Z1960,Z1960⟩,Z3591,Z4955⟩⟩,⟨⟨⟨Z88,(R Z5468 u106 106),Z88,Z88⟩,⟨(R Z1075 u87 87),Z6920,(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R Z2585 u54 54),Z3878⟩,⟨⟨Z334,(R Z5713 u106 106),Z334,Z334⟩,⟨Z1338,(R Z7149 u111 111),Z1338,Z1338⟩,(R u116 Z2916 116),Z4303⟩,⟨⟨Z548,Z6294,Z548,Z548⟩,⟨Z1729,Z7539,Z1729,Z1729⟩,Z3422,Z4678⟩,⟨⟨(R u112 Z804 112),(R Z6761 u111 111),(R u112 Z804 112),(R u112 Z804 112)⟩,(R u7 Z1995 7),Z3649,Z5042⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5524 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1118,(R Z6993 u28 28),Z1118,Z1118⟩,(R u119 Z2651 119),(R Z3998 u76 76)⟩,⟨⟨(R u71 Z366 71),(R (R Z5786 u106 106) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1464,(R Z7249 u28 28),Z1464,Z1464⟩,Z2965,(R Z4424 u100 100)⟩,⟨⟨Z646,Z6422,Z646,Z646⟩,⟨Z1822,Z7607,Z1822,Z1822⟩,Z3470,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R Z887 u20 20),Z6806,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u112 Z2071 112),Z3710,(R Z5258 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21643 ok21643)
