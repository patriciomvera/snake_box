import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s23754 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 112159246712908) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 8053588022) (lf 11208532131) (lf 11208532131)) (node (lf 12101532530700077023300) (lf 936849886690279432) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 3383707) (lf 7453376415266868084784) (lf 3383707) (lf 3383707))) (node (node (lf 352267) (lf 954846689523843096) (lf 352267) (lf 352267)) (node (lf 12550774955) (lf 954865383637680186) (lf 12550774955) (lf 12550774955)) (node (lf 941365585509941392) (lf 7453367388276404027404) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3408193) (lf 909835983359918150) (lf 3408193) (lf 3408193))) (node (node (lf 5570224147) (lf 837764092986343468) (lf 5570224147) (lf 5570224147)) (node (lf 169328347856932) (lf 954873078608461896) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701855) (lf 12349259798) (lf 69825498701855) (lf 69825498701855)) (lf 9060483083)) (node (node (lf 828750302635278472) (lf 837768494790950964) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13624729795) (lf 1026938371241181270) (lf 13624729795) (lf 13624729795)) (node (lf 15973761194) (lf 107762877497376) (lf 15973761194) (lf 15973761194)) (lf 116553870131211))) (node (node (node (lf 1335435) (lf 1026940571136852058) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 1035940071326974006) (lf 15369281699) (lf 15369281699)) (node (lf 13758980291) (lf 111059801817096) (lf 13758980291) (lf 13758980291)) (node (lf 3211543) (lf 104465953521726) (lf 3211543) (lf 3211543))) (node (node (lf 918828891648401546) (lf 83569326686232) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390292621) (lf 102263038083130) (lf 97318390292621) (lf 97318390292621)) (node (lf 186922681647172) (lf 7231817312605183361044) (lf 186922681647172) (lf 186922681647172)) (lf 3375445)) (node (node (lf 46732801155093) (lf 7896107278036934131756) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503480342) (lf 109959619280968) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1859683) (lf 6272613645666841002010) (lf 1859683) (lf 1859683)) (lf 1026904286984699928)) (node (node (lf 2214813709) (lf 900818889574252596) (lf 2214813709) (lf 2214813709)) (node (lf 117111747322053) (lf 125352782102624) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958065) (lf 891813892295540772) (lf 1958065) (lf 1958065)) (lf 102263910039610))) (node (node (node (lf 11074084997) (lf 9060728928) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 119854821228598) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362968260748) (lf 82472767504396) (lf 114362968260748) (lf 114362968260748)) (node (lf 3260711) (lf 114361558171728) (lf 3260711) (lf 3260711))) (node (node (lf 1695879) (lf 963853891597418520) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 112158642372672) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 7453277320681902964756) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3440993)) (node (node (lf 30238247673875) (lf 954857687056285740) (lf 30238247673875) (lf 30238247673875)) (node (lf 855786745484361882) (lf 112158239883340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258149) (lf 7453340374375221149722) (lf 7047258149) (lf 7047258149)) (lf 1035922481624170540)) (node (node (lf 6375596055) (lf 981883681256456244) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 828743704423596040) (lf 1630279) (lf 1630279)) (node (lf 2023543) (lf 909828290939273254) (lf 2023543) (lf 2023543)) (lf 109960223064128))) (node (node (node (lf 1368199) (lf 6862963498122637312024) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 981886979388473402) (lf 12416491657) (lf 12416491657)) (node (lf 13893198023) (lf 7010528436916257636364) (lf 13893198023) (lf 13893198023)) (node (lf 3522869) (lf 8191264200311683235902) (lf 3522869) (lf 3522869))) (node (node (lf 10805715085) (lf 7896017206044386557996) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 119855223881792) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224209946) (lf 6493974572352735019030) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408249)) (node (node (lf 13745439023113) (lf 98960341909556) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015844126878) (lf 1035944469373648980) (lf 105015844126878) (lf 105015844126878)) (node (lf 127008828350631) (lf 91270202834976) (lf 127008828350631) (lf 127008828350631)) (lf 1026919677798285323)) (node (node (lf 6509830169) (lf 954865381221548086) (lf 6509830169) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 87970057289736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 25233924200) (lf 909828291207708714) (lf 25233924200) (lf 25233924200)) (lf 9329164352)))) (node (node (node (node (lf 286739) (lf 116554675683339) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 963880277192015926) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614601) (lf 7231979435594699227144) (lf 114912455614601) (lf 114912455614601)) (node (lf 3260681) (lf 111062486171696) (lf 3260681) (lf 3260681))) (node (node (lf 1400971) (lf 83570937217048) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 981886979791339578) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107619411) (lf 891789699013197836) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 1071965570348154950) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 837764096744439852) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 8412679177889687191624) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451359) (lf 104463671476246) (lf 69825364451359) (lf 69825364451359)) (lf 83572212285464)) (node (node (lf 6107389979) (lf 954862082686713908) (lf 6107389979) (lf 6107389979)) (node (lf 15235375299) (lf 1026940568519573594) (lf 15235375299) (lf 15235375299)) (node (lf 827437) (lf 111061412429856) (lf 827437) (lf 827437)) (lf 6442893319))) (node (node (node (lf 1597603) (lf 119855828156506) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 116554675683382) (lf 11611185285) (lf 11611185285)) (node (lf 14698504387) (lf 114358336749576) (lf 14698504387) (lf 14698504387)) (node (lf 3326231) (lf 936856486981271620) (lf 3326231) (lf 3326231))) (node (node (lf 385041) (lf 7527172385566955733016) (lf 385041) (lf 385041)) (node (lf 96768634470540) (lf 981894675969933376) (lf 96768634470540) (lf 96768634470540)) (node (lf 117112149942421) (lf 828750302298767380) (lf 117112149942421) (lf 117112149942421)) (lf 3539285)) (node (node (lf 117108257235091) (lf 900814491527741484) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115739) (lf 109959619477576) (lf 34638576115739) (lf 34638576115739)) (node (lf 15369789635) (lf 7305631313796454940698) (lf 15369789635) (lf 15369789635)) (lf 83571944390680)) (node (node (lf 156132798840844) (lf 918833286473154612) (lf 156132798840844) (lf 156132798840844)) (node (lf 117111478853765) (lf 1035953266674679908) (lf 117111478853765) (lf 117111478853765)) (node (lf 974931) (lf 7453367401470543560740) (lf 974931) (lf 974931)) (lf 102261024309255))) (node (node (node (lf 13221601413) (lf 125352379449355) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8053850166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 7305604284502109274124) (lf 5436465223) (lf 5436465223)) (node (lf 3244331) (lf 122058139566174) (lf 3244331) (lf 3244331))) (node (node (lf 7600842271574581133446) (lf 1026904284635856920) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 1026937269984591936) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068439) (lf 12349243412) (lf 135804653068439) (lf 135804653068439)) (lf 3457381)) (node (node (lf 84023517438318590189256710) (lf 981879283209945132) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244511) (lf 1026932873683042380) (lf 35738356244511) (lf 35738356244511)) (node (lf 125909316706469) (lf 7674755346455666966554) (lf 125909316706469) (lf 125909316706469)) (lf 94566456066055)) (node (node (lf 12819112095) (lf 1026919677798645812) (lf 12819112095) (lf 12819112095)) (node (lf 47834057990211) (lf 828744803935240200) (lf 47834057990211) (lf 47834057990211)) (node (lf 8121147447) (lf 7453340380972290916390) (lf 8121147447) (lf 8121147447)) (lf 119855827861568))) (node (node (node (lf 9739988966106397196292) (lf 8043555118842196099096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 102262634971194) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040714439) (lf 7305703363693911605260) (lf 16040714439) (lf 16040714439)) (node (lf 3522871) (lf 936853183077679166) (lf 3522871) (lf 3522871))) (node (node (lf 11879456905) (lf 810742499382820908) (lf 11879456905) (lf 11879456905)) (node (lf 1450129) (lf 8456503360) (lf 1450129) (lf 1450129)) (node (lf 120410684874907) (lf 87970996813846) (lf 120410684874907) (lf 120410684874907)) (lf 3506553)) (node (node (lf 84122774184073) (lf 963869282075590708) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028272) (lf 1026937271326900308) (lf 175926223028272) (lf 175926223028272)) (node (lf 1071983720075411622) (lf 96767761055776) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 98964099989515)) (node (node (lf 53330676293649) (lf 1026922976333217846) (lf 53330676293649) (lf 53330676293649)) (node (lf 8486466157489704943750) (lf 6272640657369000624136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1720444884563509310) (lf 855777394668585002) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 981894679258415176)))) (node (node (node (node (lf 1138821) (lf 116557561659476) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1035937872303685686) (lf 1351717) (lf 1351717)) (node (lf 110514207752328) (lf 104462731952136) (lf 110514207752328) (lf 110514207752328)) (node (lf 3244301) (lf 122057602613296) (lf 3244301) (lf 3244301))) (node (node (lf 81000834017446539126980612) (lf 7527109335172172431384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703019) (lf 1026922976333529146) (lf 3288703019) (lf 3288703019)) (node (lf 14295916739) (lf 122055186694156) (lf 14295916739) (lf 14295916739)) (node (lf 3227975) (lf 130855440597066) (lf 3227975) (lf 3227975))) (node (node (lf 14161240211) (lf 954857684640202796) (lf 14161240211) (lf 14161240211)) (node (lf 828761849185206420) (lf 981894676372734024) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610177982622) (lf 891795196571336726) (lf 122610177982622) (lf 122610177982622)) (lf 900803497686532120)) (node (node (lf 120409073901723) (lf 1026919677798383668) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042054213) (lf 8486529214475047567450) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438291503) (lf 130852622024736) (lf 69826438291503) (lf 69826438291503)) (lf 126450682740743))) (node (node (node (lf 1409359877) (lf 125353654517856) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 116556688949302) (lf 15369281669) (lf 15369281669)) (node (lf 5436448781) (lf 7010429357724455305228) (lf 5436448781) (lf 5436448781)) (node (lf 3440925) (lf 13289062470) (lf 3440925) (lf 3440925))) (node (node (lf 1302673) (lf 900803496411463704) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 109959619084352) (lf 3288719399) (lf 3288719399)) (node (lf 117112082825364) (lf 7453205263087864905748) (lf 117112082825364) (lf 117112082825364)) (lf 3359067)) (node (node (lf 117110136316053) (lf 8043699245025388494892) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414164371814563866) (lf 954875279644983372) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007331) (lf 7010510430214329516058) (lf 15504007331) (lf 15504007331)) (lf 94561624227851)) (node (node (lf 2214846491) (lf 918833288486420532) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 5460866824533992112136) (lf 125907840311429) (lf 125907840311429)) (node (lf 1666396739890462770) (lf 111061680865316) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026922978950807610))) (node (node (node (lf 7231862348606289805445) (lf 126453166309478) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 125352782102582) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 7231844329804901122060) (lf 6375989323) (lf 6375989323)) (node (lf 3211569) (lf 7674728344649111994430) (lf 3211569) (lf 3211569))) (node (node (lf 3288473613) (lf 1026904285978066968) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 981902372551442496) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568553951382) (lf 108861583835156) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3342703)) (node (node (lf 118207768879251) (lf 1026915279752134700) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823350956087) (lf 8043744303011894837332) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369535652) (lf 8781559990880253329434) (lf 15369535652) (lf 15369535652)) (lf 837768496066019380)) (node (node (lf 14966579355) (lf 1026919679140855860) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 675614717875765256) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798679) (lf 7674755353052736733222) (lf 7986798679) (lf 7986798679)) (lf 125353654517824))) (node (node (node (lf 13490004101) (lf 774702707247513624) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 8412616119798322495546) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 12349177868) (lf 53331750395977) (lf 53331750395977)) (node (lf 3506491) (lf 7453376426261984362564) (lf 3506491) (lf 3506491))) (node (node (lf 14027202705) (lf 918828887084285996) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 126451891093568) (lf 3557187603) (lf 3557187603)) (node (lf 120410617757850) (lf 90170020102166) (lf 120410617757850) (lf 120410617757850)) (lf 3416479)) (node (node (lf 101715094462601) (lf 1035926877187260468) (lf 101715094462601) (lf 101715094462601)) (node (lf 1597507) (lf 8412697199984778100822) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 12349341728) (lf 66527500755045) (lf 66527500755045)) (lf 98965375664180)) (node (node (lf 10805821584) (lf 109955995140150) (lf 10805821584) (lf 10805821584)) (node (lf 40136939708425) (lf 8781397851398063046664) (lf 40136939708425) (lf 40136939708425)) (node (lf 3195139) (lf 909820590197129258) (lf 3195139) (lf 3195139)) (lf 1035937874518523976)))) (node (node (node (node (lf 1204359) (lf 1026938371845161046) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 963882476215304246) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 7453376393276635529224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3260687) (lf 909831590682116158) (lf 3260687) (lf 3260687))) (node (node (lf 112711552835717) (lf 900803493190172696) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288703013) (lf 1026922977675739194) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 7453160227091591118868) (lf 14430134419) (lf 14430134419)) (lf 3457353)) (node (node (lf 3556941843) (lf 1035922479140831276) (lf 3556941843) (lf 3556941843)) (node (lf 11437260579116744491030) (lf 981894678385999944) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 193520556818512) (lf 909809595080851478) (lf 193520556818512) (lf 193520556818512)) (lf 981868290710913048)) (node (node (lf 981886983952621706) (lf 7527172400960118521908) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 125907571876035) (lf 1035947769519194202) (lf 125907571876035) (lf 125907571876035)) (node (lf 1958063) (lf 7010528450110397169700) (lf 1958063) (lf 1958063)) (lf 8456159239))) (node (node (node (lf 2483200005) (lf 8053850119) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 117656200593462) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 5903633720499123699724) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227941) (lf 13557497930) (lf 3227941) (lf 3227941))) (node (node (lf 1433739) (lf 954846691940007960) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 112156629106752) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 7453232284685629177876) (lf 47834326425623) (lf 47834326425623)) (lf 3539291)) (node (node (lf 954862087250813074) (lf 918828890037256236) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 104466155454634) (lf 8412697194487219961932) (lf 104466155454634) (lf 104466155454634)) (node (lf 7047258211) (lf 855785094605422618) (lf 7047258211) (lf 7047258211)) (lf 918828891312324652)) (node (node (lf 2080595991) (lf 8043744285419708792884) (lf 2080595991) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 7453115184498247565320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859795) (lf 7453250308979743342630) (lf 1859795) (lf 1859795)) (lf 102263910498362))) (node (node (node (lf 319495) (lf 9060728952) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 900822184887844922) (lf 12416589991) (lf 12416589991)) (node (lf 7449862223) (lf 7010501415318493364236) (lf 7449862223) (lf 7449862223)) (node (lf 3391797) (lf 7674737351848366751806) (lf 3391797) (lf 3391797))) (node (node (lf 3288604689) (lf 810742495222071340) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842879504) (lf 117656200593472) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1794139) (lf 9932963860) (lf 1794139) (lf 1794139)) (lf 3424627)) (node (node (lf 963857191877664902) (lf 1026915281496997932) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 96114251522628260181950494) (lf 981901273442500692) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731273252903) (lf 90170691190816) (lf 57731273252903) (lf 57731273252903)) (lf 963869285364187188)) (node (node (lf 8191210140627843104918) (lf 98964503199796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127007083520195) (lf 7453178234893030866952) (lf 127007083520195) (lf 127007083520195)) (node (lf 16577773782) (lf 11140923430) (lf 16577773782) (lf 16577773782)) (lf 9060679744))) (node (node (node (lf 7379382255801213173892) (lf 810731503863889944) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082665643) (lf 918836586618650682) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448521) (lf 7674701295563557027852) (lf 14027448521) (lf 14027448521)) (node (lf 3277119) (lf 114362363281476) (lf 3277119) (lf 3277119))) (node (node (lf 1812111379) (lf 94564442882092) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 8412634141893413404744) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701915) (lf 7453250300183650320406) (lf 69825498701915) (lf 69825498701915)) (lf 3441023)) (node (node (lf 101715631349897) (lf 7896044232040197341236) (lf 101715631349897) (lf 101715631349897)) (node (lf 13356277955) (lf 1035945568885276758) (lf 13356277955) (lf 13356277955)) (node (lf 16040878283) (lf 104464342564896) (lf 16040878283) (lf 16040878283)) (lf 4295409675)) (node (node (lf 2885984291) (lf 119852807749686) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 855785093397463048) (lf 57729796874309) (lf 57729796874309)) (node (lf 3326211) (lf 7453340386469849055280) (lf 3326211) (lf 3326211)) (lf 109960223506504))))) (node (node (node (node (node (lf 286725) (lf 112158239719435) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 8456241206) (lf 11476967587) (lf 11476967587)) (node (lf 12101532530700077006856) (lf 12349145096) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 3178761) (lf 108863462883376) (lf 3178761) (lf 3178761))) (node (node (lf 614411) (lf 83569326604312) (lf 614411) (lf 614411)) (node (lf 11745452195) (lf 954865384040333370) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 107761535320076) (lf 1728595) (lf 1728595)) (node (lf 3440961) (lf 114362497499206) (lf 3440961) (lf 3440961))) (node (node (lf 10134659219) (lf 7379535393577343860780) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856916) (lf 954873080219074632) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909938767) (lf 999900282413105174) (lf 52232909938767) (lf 52232909938767)) (lf 9060679691)) (node (node (lf 828750302635262088) (lf 837768495193604148) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14161600707) (lf 1035945570093285462) (lf 14161600707) (lf 14161600707)) (node (lf 15973564586) (lf 7453376406470775062560) (lf 15973564586) (lf 15973564586)) (lf 117656804573238))) (node (node (node (lf 1597579) (lf 119855828107354) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 112158239719478) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698520779) (lf 8191264170624869285896) (lf 14698520779) (lf 14698520779)) (node (lf 3227927) (lf 1071961177267748926) (lf 3227927) (lf 3227927))) (node (node (lf 918828891447050372) (lf 1026904284635594776) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 918844280247222336) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647124) (lf 7305604288900155785236) (lf 186922681647124) (lf 186922681647124)) (lf 3391829)) (node (node (lf 3556941829) (lf 900814489917128748) (lf 3556941829) (lf 3556941829)) (node (lf 12416622745) (lf 1026930674257133640) (lf 12416622745) (lf 12416622745)) (node (lf 6913040483) (lf 828750302701420570) (lf 6913040483) (lf 6913040483)) (lf 1026904287253135384)) (node (node (lf 1812111373) (lf 900818889976905780) (lf 1812111373) (lf 1812111373)) (node (lf 125907840344261) (lf 126451891093600) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040730801) (lf 909828290805055524) (lf 16040730801) (lf 16040730801)) (lf 900822189115768890))) (node (node (node (lf 13221568645) (lf 1035953267681312868) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 119855223881782) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713499443340) (lf 5903651734897633214476) (lf 112713499443340) (lf 112713499443340)) (node (lf 3309863) (lf 1071971072872398928) (lf 3309863) (lf 3309863))) (node (node (lf 1433759) (lf 981868288093667352) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 963886874261880896) (lf 12819243183) (lf 12819243183)) (node (lf 118211661586583) (lf 855785094202769428) (lf 118211661586583) (lf 118211661586583)) (lf 3490145)) (node (node (lf 30238650343447) (lf 954857687458938924) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 112158642536524) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 104463939911706) (lf 57731139018789) (lf 57731139018789)) (lf 94567060668460)) (node (node (lf 6375858207) (lf 8486484157588052852788) (lf 6375858207) (lf 6375858207)) (node (lf 56629748359235) (lf 7453151213295266594824) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523817079) (lf 12349390886) (lf 8523817079) (lf 8523817079)) (lf 116557292929088))) (node (node (node (lf 1630343) (lf 7379472332187444281368) (lf 1630343) (lf 1630343)) (node (lf 12416589961) (lf 102261024358458) (lf 12416589961) (lf 12416589961)) (node (lf 14966972619) (lf 7453250294686092181516) (lf 14966972619) (lf 14966972619)) (node (lf 3359031) (lf 909831585313407038) (lf 3359031) (lf 3359031))) (node (node (lf 11879456909) (lf 810742497369554988) (lf 11879456909) (lf 11879456909)) (node (lf 1450159) (lf 125351037239360) (lf 1450159) (lf 1450159)) (node (lf 122610245066955) (lf 828750302432985110) (lf 122610245066955) (lf 122610245066955)) (lf 3424633)) (node (node (lf 18143619768329) (lf 900818886352879668) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819218590) (lf 116556286394452) (lf 12819218590) (lf 12819218590)) (node (lf 135805189808295) (lf 7453250305681208459296) (lf 135805189808295) (lf 135805189808295)) (lf 1026919680415924276)) (node (node (lf 4362346513) (lf 963872580610506806) (lf 4362346513) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 720650714149552136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438225983) (lf 12349423658) (lf 69826438225983) (lf 69826438225983)) (lf 963880277192015879)))) (node (node (node (node (lf 548899) (lf 1026937272601968724) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 981894675969933366) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 7305766411889671651336) (lf 114912455598217) (lf 114912455598217)) (node (lf 3293449) (lf 8191264192615101841456) (lf 3293449) (lf 3293449))) (node (node (lf 1663115) (lf 83571339870232) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 8412697184591615311930) (lf 1417261) (lf 1417261)) (node (lf 5839151171) (lf 8781541968785162420236) (lf 5839151171) (lf 5839151171)) (node (lf 3195205) (lf 114362765934666) (lf 3195205) (lf 3195205))) (node (node (lf 10403111059) (lf 837764097147093036) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 8486466154184659615816) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245099727) (lf 7305793441184017317910) (lf 122610245099727) (lf 122610245099727)) (lf 837753102903230488)) (node (node (lf 85232590957989897410068490) (lf 963869282075672628) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 1035947767908532314) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 630829) (lf 909815092638990368) (lf 630829) (lf 630829)) (lf 9060483126))) (node (node (node (lf 7158066364012550996100) (lf 125351037239303) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 1026937269984591926) (lf 15369347237) (lf 15369347237)) (node (lf 8043708269824413548682) (lf 122054918258696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3277083) (lf 13154844740) (lf 3277083) (lf 3277083))) (node (node (lf 81605370723245044590002182) (lf 8043681219631762702360) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119165653132) (lf 1026930672914726976) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295908548) (lf 7010483405318030360596) (lf 14295908548) (lf 14295908548)) (lf 3359063)) (node (node (lf 117110136283283) (lf 900814491930394668) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 954875277631717452) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 7453205266386399789082) (lf 15369789603) (lf 15369789603)) (lf 83572212826136)) (node (node (lf 156132396138508) (lf 8412634130898297126964) (lf 156132396138508) (lf 156132396138508)) (node (lf 125907571875973) (lf 1035953267077333092) (lf 125907571875973) (lf 125907571875973)) (node (lf 974899) (lf 107763145932836) (lf 974899) (lf 974899)) (lf 102261024309259))) (node (node (node (lf 11074183301) (lf 125353654681700) (lf 11074183301) (lf 11074183301)) (node (lf 11745419427) (lf 8456503350) (lf 11745419427) (lf 11745419427)) (node (lf 6376005711) (lf 7453178237092054122508) (lf 6376005711) (lf 6376005711)) (node (lf 3260715) (lf 1071978769453793374) (lf 3260715) (lf 3260715))) (node (node (lf 1187857) (lf 1035911484024815640) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 1035944469373550656) (lf 16040452267) (lf 16040452267)) (node (lf 135804116066455) (lf 7453340371076686266388) (lf 135804116066455) (lf 135804116066455)) (lf 3506533)) (node (node (lf 84023517546408279848181766) (lf 8412697176895033917484) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956091) (lf 1035940072535146572) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369781444) (lf 111061009776666) (lf 15369781444) (lf 15369781444)) (lf 94566456066059)) (node (node (lf 14966595743) (lf 1035926877187604532) (lf 14966595743) (lf 14966595743)) (node (lf 56630151012419) (lf 7010438362724686807048) (lf 56630151012419) (lf 56630151012419)) (node (lf 8523800679) (lf 104464745218086) (lf 8523800679) (lf 8523800679)) (lf 9060483136))) (node (node (node (lf 9740205138888510980100) (lf 774702705234247704) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 102263037624378) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040845519) (lf 7453277316283856453644) (lf 16040845519) (lf 16040845519)) (node (lf 3359035) (lf 122058542137406) (lf 3359035) (lf 3359035))) (node (node (lf 14026940553) (lf 837764092583657516) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1035953265466703936) (lf 1466419) (lf 1466419)) (node (lf 122060489244874) (lf 720658410730946582) (lf 122060489244874) (lf 122060489244874)) (lf 3539321)) (node (node (lf 101715094462613) (lf 981883680853508148) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028256) (lf 1026937271729553492) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108012517094375590) (lf 855785095008075808) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 98965375615028)) (node (node (lf 88521290481808) (lf 1035930175722176566) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 7010510420318724866056) (lf 1646665) (lf 1646665)) (node (lf 1720444884026638398) (lf 7453376411968333201450) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 109960223260744)))) (node (node (node (node (lf 1204357) (lf 116557293273172) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 109959216431158) (lf 55528894275619) (lf 55528894275619)) (node (lf 114362699792520) (lf 855758702970912776) (lf 114362699792520) (lf 114362699792520)) (node (lf 3162383) (lf 11812012080) (lf 3162383) (lf 3162383))) (node (node (lf 95117487743109) (lf 8412553050711841521688) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 1035930175722487866) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 9396092940) (lf 14295916691) (lf 14295916691)) (node (lf 3260743) (lf 13959495760) (lf 3260743) (lf 3260743))) (node (node (lf 7748434236364146507923) (lf 981879282807078956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517749035156) (lf 8412697192288196706376) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610177917086) (lf 7674755344256643710998) (lf 122610177917086) (lf 122610177917086)) (lf 918817895927611416)) (node (node (lf 120409073868947) (lf 1035926877187342388) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681115943860034904068) (lf 1026940569861783642) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1648378493358686254) (lf 828753601907441700) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 126453166161974))) (node (node (node (lf 2483101701) (lf 126452897726560) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 117654187327542) (lf 125906229502117) (lf 125906229502117)) (node (lf 5167947789) (lf 7305577262904345001996) (lf 5167947789) (lf 5167947789)) (node (lf 3490077) (lf 999907981276201030) (lf 3490077) (lf 3490077))) (node (node (lf 1433745) (lf 900803496814116888) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 954875276826345536) (lf 4228259887) (lf 4228259887)) (node (lf 14295793812) (lf 87970862596116) (lf 14295793812) (lf 14295793812)) (lf 3391835)) (node (node (lf 117110136283269) (lf 918828888426643500) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414162721943142426) (lf 963882478497087564) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859779) (lf 7453232287984164061210) (lf 1859779) (lf 1859779)) (lf 900814492534374444)) (node (node (lf 2214846487) (lf 954862083492184116) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 5682227753418909384712) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023651) (lf 122056797306916) (lf 2023651) (lf 2023651)) (lf 1035930178205564986))) (node (node (node (lf 1105927) (lf 126452897923174) (lf 1105927) (lf 1105927)) (node (lf 11879637157) (lf 126451891093558) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 7305631306099873546252) (lf 7449731147) (lf 7449731147)) (node (lf 3244337) (lf 107764890763326) (lf 3244337) (lf 3244337))) (node (node (lf 2214731785) (lf 1026904286380720152) (lf 2214731785) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 117654187327552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108003719927611542) (lf 111060607123476) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3482023)) (node (node (lf 118208171548823) (lf 94566053838892) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638576148511) (lf 963886874932985940) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892455) (lf 122056126218266) (lf 1892455) (lf 1892455)) (lf 98965106720820)) (node (node (lf 12819095703) (lf 1026919679543509044) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768226848774) (lf 5903651732698609958920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7986798647) (lf 111061815083046) (lf 7986798647) (lf 7986798647)) (lf 126452897726528))) (node (node (node (lf 10268844169) (lf 810731499434704920) (lf 10268844169) (lf 10268844169)) (node (lf 10994466657705893576714) (lf 900822188109135930) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 53331750363153) (lf 999900281742016524) (lf 53331750363153) (lf 53331750363153)) (node (lf 3522875) (lf 108864805060676) (lf 3522875) (lf 3522875))) (node (node (lf 7674638256168252833928) (lf 954857684640120876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 126452293746752) (lf 3959873587) (lf 3959873587)) (node (lf 999919527894007962) (lf 7010510428015306260502) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359103)) (node (node (lf 88520954912905) (lf 98964100005940) (lf 88520954912905) (lf 88520954912905)) (node (lf 4765294659) (lf 8486484176279750525014) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 999900283084193824) (lf 57731273498697) (lf 57731273498697)) (lf 102258474139659)) (node (node (lf 88521290481808) (lf 112155286831158) (lf 88521290481808) (lf 88521290481808)) (node (lf 57729796874311) (lf 7010528434717234380808) (lf 57729796874311) (lf 57729796874311)) (node (lf 3227907) (lf 936842187961401386) (lf 3227907) (lf 3227907)) (lf 1035937874786959432)))) (node (node (node (node (lf 1335431) (lf 117656804851798) (lf 1335431) (lf 1335431)) (node (lf 10773348927598900822020) (lf 981896874993221686) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416455883) (lf 108860778528776) (lf 120410416455883) (lf 120410416455883)) (node (lf 3293455) (lf 936853188446388286) (lf 3293455) (lf 3293455))) (node (node (lf 774698310208405636) (lf 954846689523925016) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288702989) (lf 1026922978078392378) (lf 3288702989) (lf 3288702989)) (node (lf 14698569923) (lf 82473304375316) (lf 14698569923) (lf 14698569923)) (lf 3195211)) (node (node (lf 46732801122323) (lf 94566053576748) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 1026930672914923592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 193520556818464) (lf 8781559988681230073878) (lf 193520556818464) (lf 193520556818464)) (lf 981868290979348504)) (node (node (lf 981886983751221386) (lf 7896107282434980642868) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 117111747289283) (lf 119855224127578) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911055) (lf 7453250307880231714852) (lf 16040911055) (lf 16040911055)) (lf 9060728886))) (node (node (node (lf 4630814725) (lf 9060679776) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 119853210615862) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 6493929530858903093260) (lf 114912724033677) (lf 114912724033677)) (node (lf 3162407) (lf 999910180299456586) (lf 3162407) (lf 3162407))) (node (node (lf 1695883) (lf 8043744270026546003992) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 1026932871938015296) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 7453250299084138692628) (lf 52232641372183) (lf 52232641372183)) (lf 3318163)) (node (node (lf 954862087049461892) (lf 918828890439909420) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 104466155454618) (lf 981896877006602316) (lf 104466155454618) (lf 104466155454618)) (node (lf 6778806341) (lf 909828290133966874) (lf 6778806341) (lf 6778806341)) (lf 94567060471852)) (node (node (lf 4228112411) (lf 963869282746941492) (lf 4228112411) (lf 4228112411)) (node (lf 8412670170696942895236) (lf 76974940848136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1859763) (lf 7453277330577507614758) (lf 1859763) (lf 1859763)) (lf 102263037575175))) (node (node (node (lf 581639) (lf 8456699915) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 918836583665762362) (lf 12416508041) (lf 12416508041)) (node (lf 14027448523) (lf 7453223273088327909388) (lf 14027448523) (lf 14027448523)) (node (lf 3424565) (lf 108864402407486) (lf 3424565) (lf 3424565))) (node (node (lf 5436088337) (lf 7379508371979579588652) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 119853210615872) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909905947) (lf 5903651740395191353366) (lf 52232909905947) (lf 52232909905947)) (lf 3506547)) (node (node (lf 963857191810515078) (lf 1035922480349102124) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015844126878) (lf 981901275053113428) (lf 105015844126878) (lf 105015844126878)) (node (lf 56631493189671) (lf 828753601639006240) (lf 56631493189671) (lf 56631493189671)) (lf 98962489376775)) (node (node (lf 1318945) (lf 102258876825654) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 828750301493461000) (lf 127007486189767) (lf 127007486189767)) (node (lf 206716307161192) (lf 7010555475006696325162) (lf 206716307161192) (lf 206716307161192)) (lf 8053587979))) (node (node (node (lf 1138699) (lf 810731504266543128) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 918836587021303866) (lf 11745468587) (lf 11745468587)) (node (lf 14027432137) (lf 104463000387596) (lf 14027432137) (lf 14027432137)) (node (lf 3309887) (lf 13154189380) (lf 3309887) (lf 3309887))) (node (node (lf 5570207763) (lf 1026915279751790636) (lf 5570207763) (lf 5570207763)) (node (lf 12550824099) (lf 918844283200045128) (lf 12550824099) (lf 12550824099)) (node (lf 53332690001999) (lf 7453277321781414592534) (lf 53332690001999) (lf 53332690001999)) (lf 3506559)) (node (node (lf 6789122479188201341064) (lf 837768493180338228) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13624713411) (lf 117655798022230) (lf 13624713411) (lf 13624713411)) (node (lf 16040878251) (lf 855771897110446112) (lf 16040878251) (lf 16040878251)) (lf 9328656438)) (node (node (lf 2886000675) (lf 6442975286) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 882806691161735176) (lf 44535120437257) (lf 44535120437257)) (node (lf 3449251) (lf 104465416306736) (lf 3449251) (lf 3449251)) (lf 963882479503720524))))) (node (node (node (node (node (lf 548869) (lf 963886877550231636) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 918844280247222326) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 999900281473581064) (lf 114912455614661) (lf 114912455614661)) (node (lf 3211529) (lf 891809490222497840) (lf 3211529) (lf 3211529))) (node (node (lf 1155211) (lf 1026904284635512856) (lf 1155211) (lf 1155211)) (node (lf 12550791339) (lf 963872582892437562) (lf 12550791339) (lf 12550791339)) (node (lf 5839167571) (lf 7453376395475658784780) (lf 5839167571) (lf 5839167571)) (node (lf 3506497) (lf 122059079008326) (lf 3506497) (lf 3506497))) (node (node (lf 10403094675) (lf 7527109346167288709164) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 8043744296414825070664) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364451415) (lf 7305766419586253045782) (lf 69825364451415) (lf 69825364451415)) (lf 83566507786247)) (node (node (lf 1269787) (lf 900818886352961588) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 1035945570495938646) (lf 15235342531) (lf 15235342531)) (node (lf 15168258218) (lf 108862389141536) (lf 15168258218) (lf 15168258218)) (lf 119855827861558))) (node (node (node (lf 1335443) (lf 119854821228555) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 112158642372662) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893198019) (lf 909801898499457032) (lf 13893198019) (lf 13893198019)) (node (lf 3277079) (lf 891820490707484740) (lf 3277079) (lf 3277079))) (node (node (lf 139275) (lf 83570937298968) (lf 139275) (lf 139275)) (node (lf 96768634470564) (lf 954873077803057216) (lf 96768634470564) (lf 96768634470564)) (node (lf 1531270608053633044) (lf 7453178241490100633620) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3424597)) (node (node (lf 5704687637) (lf 8412616112101741101100) (lf 5704687637) (lf 5704687637)) (node (lf 12416614552) (lf 1026930674659786824) (lf 12416614552) (lf 12416614552)) (node (lf 15504023779) (lf 7010483408616565243930) (lf 15504023779) (lf 15504023779)) (lf 1035911486239457304)) (node (node (lf 2214764557) (lf 7822338320538517733428) (lf 2214764557) (lf 2214764557)) (node (lf 112713432342661) (lf 126452293746784) (lf 112713432342661) (lf 112713432342661)) (node (lf 1712305) (lf 7453340379872779288612) (lf 1712305) (lf 1712305)) (lf 900822189384204346))) (node (node (node (lf 10000375941) (lf 1035953267949748324) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 125351037239350) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114362968211596) (lf 7010456379322219577356) (lf 114362968211596) (lf 114362968211596)) (node (lf 3162411) (lf 14899675230) (lf 3162411) (lf 3162411))) (node (node (lf 1695903) (lf 981868289704280088) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 981901273039798336) (lf 16040468655) (lf 16040468655)) (node (lf 135804653068487) (lf 891813891221798932) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 47832447000599) (lf 963864886311043116) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 8486529206778466173004) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778560549) (lf 7453367395972985421850) (lf 6778560549) (lf 6778560549)) (lf 94566053412875)) (node (node (lf 10805829787) (lf 981883682867068980) (lf 10805829787) (lf 10805829787)) (node (lf 56630151028807) (lf 81372987424776) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121147495) (lf 999900283486847014) (lf 8121147495) (lf 8121147495)) (lf 117656804573248))) (node (node (node (lf 1122313) (lf 7527046284777389129752) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 1026922976333267002) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714443) (lf 93467883945996) (lf 16040714443) (lf 16040714443)) (node (lf 3408183) (lf 8781560010671462629438) (lf 3408183) (lf 3408183))) (node (node (lf 14026940557) (lf 8412526040109193527340) (lf 14026940557) (lf 14026940557)) (node (lf 1450157) (lf 126450683084864) (lf 1450157) (lf 1450157)) (node (lf 122610245066907) (lf 7010483406417541988374) (lf 122610245066907) (lf 122610245066907)) (lf 3449251)) (node (node (lf 18143619751945) (lf 918833285130797108) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015844126878) (lf 116556689047636) (lf 105015844126878) (lf 105015844126878)) (node (lf 1108016365720846534) (lf 7010555469509138186272) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1035926879670681652)) (node (node (lf 6510092321) (lf 981886979388424246) (lf 6510092321) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 7453223270889304653832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1720444884563640414) (lf 7453340383171314171946) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 963880280480464968)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035944471588290644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 109957605818422) (lf 15235113123) (lf 15235113123)) (node (lf 936859236700815496) (lf 7453340364479616499720) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3326217) (lf 909823888732012592) (lf 3326217) (lf 3326217))) (node (node (lf 1155085) (lf 837753097870065688) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 981886981401952314) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 111060070252556) (lf 14430150867) (lf 14430150867)) (node (lf 3162439) (lf 122059347443786) (lf 3162439) (lf 3162439))) (node (node (lf 12013723795) (lf 900814488306450476) (lf 12013723795) (lf 12013723795)) (node (lf 101167217918116) (lf 963880279473832008) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610245099679) (lf 7453376400973216923670) (lf 122610245099679) (lf 122610245099679)) (lf 83571943931928)) (node (node (lf 102815008776339) (lf 981883680853590068) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 119854821277786) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 122056528871456) (lf 1957999) (lf 1957999)) (lf 125351036895243))) (node (node (node (lf 1089541) (lf 125353386082400) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 1035944469373550646) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 9127657480) (lf 1679437) (lf 1679437)) (node (lf 3375389) (lf 909835988728627270) (lf 3375389) (lf 3375389))) (node (node (lf 1187979) (lf 900803494800850968) (lf 1187979) (lf 1187979)) (node (lf 96768634421388) (lf 1035937872303685696) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295908500) (lf 7231844334202947633172) (lf 14295908500) (lf 14295908500)) (lf 3424599)) (node (node (lf 99516071190661) (lf 7822338316140471222316) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414164371814629418) (lf 8412670172889455689804) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1892579) (lf 87971265249306) (lf 1892579) (lf 1892579)) (lf 83571944439832)) (node (node (lf 156132798791692) (lf 8486421107193269551156) (lf 156132798791692) (lf 156132798791692)) (node (lf 125908377247941) (lf 125352782266468) (lf 125908377247941) (lf 125908377247941)) (node (lf 811059) (lf 7453376408669798318116) (lf 811059) (lf 811059)) (lf 102263910301754))) (node (node (node (lf 13221666949) (lf 126452897874022) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 1035953265466703926) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 84671790792716) (lf 7449747535) (lf 7449747535)) (node (lf 3309867) (lf 7305793463174249873470) (lf 3309867) (lf 3309867))) (node (node (lf 1140957193) (lf 83570937561112) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 116556286296128) (lf 12819226791) (lf 12819226791)) (node (lf 1108007568553951430) (lf 104463537258516) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3285391)) (node (node (lf 84023517546408279781031942) (lf 981879284820557868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356211759) (lf 1035940072937799756) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369781412) (lf 8191264180520473935898) (lf 15369781412) (lf 15369781412)) (lf 98959670804491)) (node (node (lf 10671579287) (lf 98964100350004) (lf 10671579287) (lf 10671579287)) (node (lf 56630687883331) (lf 7453160220494521352200) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523800663) (lf 7453376409769309945894) (lf 8523800663) (lf 8523800663)) (lf 125353386082368))) (node (node (node (lf 9740205143286557491204) (lf 8412490000317058220056) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101166882275464) (lf 7896107285733515526202) (lf 101166882275464) (lf 101166882275464)) (node (lf 1712209) (lf 855785093665898508) (lf 1712209) (lf 1712209)) (node (lf 3391803) (lf 12751536190) (lf 3391803) (lf 3391803))) (node (node (lf 11879587985) (lf 94562295398444) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 125352379449408) (lf 3691421747) (lf 3691421747)) (node (lf 122060489244826) (lf 828752501456273430) (lf 122060489244826) (lf 122060489244826)) (lf 3187075)) (node (node (lf 88520954929289) (lf 98962489393204) (lf 88520954929289) (lf 88520954929289)) (node (lf 1441187619047604256) (lf 1035944470581657684) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365720617126) (lf 891813892027105312) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 98964502642695)) (node (node (lf 88521290481808) (lf 102262634922038) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535120453701) (lf 7305658325498614562824) (lf 44535120453701) (lf 44535120453701)) (node (lf 3162371) (lf 7674755355251759988778) (lf 3162371) (lf 3162371)) (lf 109960491696200)))) (node (node (node (node (lf 1335429) (lf 981902375571374166) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 109959619084342) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362699776136) (lf 7453367386077380771848) (lf 114362699776136) (lf 114362699776136)) (node (lf 3211535) (lf 130853695766576) (lf 3211535) (lf 3211535))) (node (node (lf 112709673787525) (lf 837753101628162072) (lf 112709673787525) (lf 112709673787525)) (node (lf 3020251149) (lf 102262635233338) (lf 3020251149) (lf 3020251149)) (node (lf 14698602707) (lf 130851279847436) (lf 14698602707) (lf 14698602707)) (node (lf 3293511) (lf 14899019870) (lf 3293511) (lf 3293511))) (node (node (lf 1220629) (lf 94564442964012) (lf 1220629) (lf 1220629)) (node (lf 101167217803412) (lf 8486484168583169130568) (lf 101167217803412) (lf 101167217803412)) (node (lf 122609909481630) (lf 111060741341206) (lf 122609909481630) (lf 122609909481630)) (lf 954846692946640920)) (node (node (lf 837756402512576650) (lf 98964100087860) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 112713432342723) (lf 1026940570264436826) (lf 112713432342723) (lf 112713432342723)) (node (lf 1958119) (lf 7010510435711887654948) (lf 1958119) (lf 1958119)) (lf 9060679734))) (node (node (node (lf 4630585349) (lf 126450683084811) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 1026938369496236086) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082885) (lf 7453151215494289850380) (lf 114912724082885) (lf 114912724082885)) (node (lf 3522845) (lf 108864000032838) (lf 3522845) (lf 3522845))) (node (node (lf 1695889) (lf 8412634115505134338072) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 963882476215304256) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 720657311219318804) (lf 1761367) (lf 1761367)) (lf 3440987)) (node (node (lf 810731505810817156) (lf 8412634126500250615852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 963882478899740748) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859747) (lf 7453250302382673575962) (lf 1859747) (lf 1859747)) (lf 900814492802809900)) (node (node (lf 4228128799) (lf 954862085102796852) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172896167502018) (lf 5903588682303826657288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2023635) (lf 130852890460196) (lf 2023635) (lf 2023635)) (lf 102262634921991))) (node (node (node (lf 73735) (lf 126452293746699) (lf 73735) (lf 73735)) (node (lf 12416508069) (lf 126452293746742) (lf 12416508069) (lf 12416508069)) (node (lf 6375989319) (lf 7453205258689818394636) (lf 6375989319) (lf 6375989319)) (node (lf 3309873) (lf 882809987549134910) (lf 3309873) (lf 3309873))) (node (node (lf 3288473609) (lf 83571340410904) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 1026938369496236096) (lf 1450033) (lf 1450033)) (node (lf 1108007568553853078) (lf 8191264177221939052564) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359091)) (node (node (lf 711652314142883974) (lf 94566456492076) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823216705591) (lf 8412679184486756958292) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616135) (lf 7010501426313609642016) (lf 61029942616135) (lf 61029942616135)) (lf 98960341893131)) (node (node (lf 14966579351) (lf 1035926878395613236) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 6125012661583527231496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986667575) (lf 8191264187117543702566) (lf 7986667575) (lf 7986667575)) (lf 126450682822667))) (node (node (node (lf 13490069641) (lf 810731500105793560) (lf 13490069641) (lf 13490069641)) (node (lf 10994520702001000833034) (lf 900822188511789114) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12396576851988690042896) (lf 7305766414088694906892) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211583) (lf 8781541999571487998020) (lf 3211583) (lf 3211583))) (node (node (lf 1204243) (lf 963864884029079596) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 8456699968) (lf 12550840499) (lf 12550840499)) (node (lf 1826911) (lf 7453232285785140805654) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 101715631349909) (lf 98964502659124) (lf 101715631349909) (lf 101715631349909)) (node (lf 5033746499) (lf 981902374564741206) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 7305766425083811184672) (lf 66527500755017) (lf 66527500755017)) (lf 102263909990454)) (node (node (lf 10805772432) (lf 116553870213174) (lf 10805772432) (lf 10805772432)) (node (lf 44535120453641) (lf 7453250292487068925960) (lf 44535120453641) (lf 44535120453641)) (node (lf 3260675) (lf 909828291610361904) (lf 3260675) (lf 3260675)) (lf 109960223457352)))) (node (node (node (node (lf 1597575) (lf 117656804900950) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 112156629106742) (lf 11611185315) (lf 11611185315)) (node (lf 13893214411) (lf 8781541966586139164680) (lf 13893214411) (lf 13893214411)) (node (lf 3326223) (lf 12752191550) (lf 3326223) (lf 3326223))) (node (node (lf 918813498284261508) (lf 963853888912883736) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3020201997) (lf 1035930176930496570) (lf 3020201997) (lf 3020201997)) (node (lf 14698569875) (lf 675621314945531924) (lf 14698569875) (lf 14698569875)) (lf 3342667)) (node (node (lf 3556974613) (lf 94566456229932) (lf 3556974613) (lf 3556974613)) (node (lf 11437512784544503578646) (lf 1035937872303882312) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401457250336) (lf 122055857782806) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 83571944194072)) (node (node (lf 8043618172539877081226) (lf 8412616116499787612212) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840311491) (lf 1035953265466703968) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911023) (lf 7010555471708161441828) (lf 16040911023) (lf 16040911023)) (lf 8456159243))) (node (node (node (lf 9463472261) (lf 8053850123) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137507) (lf 1026940568519524406) (lf 56628540137507) (lf 56628540137507)) (node (lf 114362968260804) (lf 7305586270103599759372) (lf 114362968260804) (lf 114362968260804)) (node (lf 3211559) (lf 111063023288394) (lf 3211559) (lf 3211559))) (node (node (lf 1302663) (lf 963853889584152600) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 1035940071326974016) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672326) (lf 93468420816916) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3375457)) (node (node (lf 954862087250813060) (lf 954857685445673004) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 104466155389082) (lf 981896877409255500) (lf 104466155389082) (lf 104466155389082)) (node (lf 6778806309) (lf 12349292570) (lf 6778806309) (lf 6778806309)) (lf 94564442800139)) (node (node (lf 6375596059) (lf 963869284357554228) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 5682263782215928414216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1728691) (lf 792724800862027814) (lf 1728691) (lf 1728691)) (lf 102263037575179))) (node (node (node (lf 1122439) (lf 9329164408) (lf 1122439) (lf 1122439)) (node (lf 12416589989) (lf 954865381221597242) (lf 12416589989) (lf 12416589989)) (node (lf 14027448519) (lf 7010510422517748121612) (lf 14027448519) (lf 14027448519)) (node (lf 3473717) (lf 7674755366246876266558) (lf 3473717) (lf 3473717))) (node (node (lf 5436219409) (lf 7527082324569524437036) (lf 5436219409) (lf 5436219409)) (node (lf 1369129474381430800) (lf 1026940568519524416) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1558297154224275530) (lf 7010456384819777716246) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3252619)) (node (node (lf 1253401) (lf 94566456688684) (lf 1253401) (lf 1253401)) (node (lf 12819316910) (lf 981901275455766612) (lf 12819316910) (lf 12819316910)) (node (lf 61029808136231) (lf 7010510433512864399392) (lf 61029808136231) (lf 61029808136231)) (lf 98965106982964)) (node (node (lf 4362346527) (lf 900822184887795766) (lf 4362346527) (lf 4362346527)) (node (lf 127008023060679) (lf 7010483398720960593928) (lf 127008023060679) (lf 127008023060679)) (node (lf 206716307161192) (lf 7453277332776530870314) (lf 206716307161192) (lf 206716307161192)) (lf 9329115200))) (node (node (node (lf 106507) (lf 837753097467379736) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 954865382027067450) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027432081) (lf 855760901994168332) (lf 14027432081) (lf 14027432081)) (node (lf 3350935) (lf 130855037943876) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 94566053494828) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 918844283602698312) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701911) (lf 96767089967126) (lf 69825498701911) (lf 69825498701911)) (lf 3539327)) (node (node (lf 720660063086346376) (lf 8412553066105004310580) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161584323) (lf 8486529212276024311894) (lf 14161584323) (lf 14161584323)) (node (lf 16040681643) (lf 8781505950983259668512) (lf 16040681643) (lf 16040681643)) (lf 109960223064118)) (node (node (lf 3422871587) (lf 125351036977206) (lf 3422871587) (lf 3422871587)) (node (lf 57729259970569) (lf 891813890416492552) (lf 57729259970569) (lf 57729259970569)) (node (lf 3514795) (lf 855780693203468336) (lf 3514795) (lf 3514795)) (lf 112159246516300))))) (node (node (node (node (node (lf 286731) (lf 116557293027412) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 954873077803057206) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 101164197412872) (lf 110514274869385) (lf 110514274869385)) (node (lf 3227913) (lf 7674755358550294872112) (lf 3227913) (lf 3227913))) (node (node (lf 1269899) (lf 1035911484024471576) (lf 1269899) (lf 1269899)) (node (lf 12550758563) (lf 963872583295090746) (lf 12550758563) (lf 12550758563)) (node (lf 6107603027) (lf 108861046964236) (lf 6107603027) (lf 6107603027)) (node (lf 3522881) (lf 13288407110) (lf 3522881) (lf 3522881))) (node (node (lf 12013707411) (lf 837764095133827116) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 963880277863219272) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364451407) (lf 7453340372176197894166) (lf 69825364451407) (lf 69825364451407)) (lf 83571943850008)) (node (node (lf 3959676955) (lf 918833285130879028) (lf 3959676955) (lf 3959676955)) (node (lf 14161633475) (lf 117656200872022) (lf 14161633475) (lf 14161633475)) (node (lf 827469) (lf 7674755349754201849888) (lf 827469) (lf 827469)) (lf 119856096297014))) (node (node (node (lf 1597587) (lf 119856096542810) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 981901273039798326) (lf 12148121765) (lf 12148121765)) (node (lf 14698537163) (lf 8781559980984648679432) (lf 14698537163) (lf 14698537163)) (node (lf 3293463) (lf 909834889216999492) (lf 3293463) (lf 3293463))) (node (node (lf 253969) (lf 83571339952152) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 963880277192015936) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681532436) (lf 84672327663636) (lf 186922681532436) (lf 186922681532436)) (lf 3490133)) (node (node (lf 99516071190675) (lf 8486403088396713525292) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 1035937873914544200) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 7231844337501482516506) (lf 1876195) (lf 1876195)) (lf 1035911486507892760)) (node (node (lf 156132798840852) (lf 7896125296833490157620) (lf 156132798840852) (lf 156132798840852)) (node (lf 125908377215173) (lf 8456700000) (lf 125908377215173) (lf 125908377215173)) (node (lf 15973613744) (lf 104464611000356) (lf 15973613744) (lf 15973613744)) (lf 981886982677020730))) (node (node (node (lf 11074117765) (lf 125353386246244) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 126450683084854) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 7231817308207136849932) (lf 1695823) (lf 1695823)) (node (lf 3195179) (lf 1507432) (lf 3195179) (lf 3195179))) (node (node (lf 1695919) (lf 981868290106933272) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 116554675683392) (lf 11745452199) (lf 11745452199)) (node (lf 122609976533143) (lf 909828289731313684) (lf 122609976533143) (lf 122609976533143)) (lf 3391845)) (node (node (lf 84022336846697872777953286) (lf 963864886713696300) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244527) (lf 1026932873280389196) (lf 35738356244527) (lf 35738356244527)) (node (lf 13134550210374361710628) (lf 7453376403172240179226) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 94567329103916)) (node (node (lf 10805829783) (lf 981883683269722164) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 666607518621007880) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147479) (lf 7305766428382346068006) (lf 8121147479) (lf 8121147479)) (lf 117657073008704))) (node (node (node (lf 40133852209157) (lf 7822194189957278826520) (lf 40133852209157) (lf 40133852209157)) (node (lf 101166882275492) (lf 1035930175722225722) (lf 101166882275492) (lf 101166882275492)) (node (lf 14966972615) (lf 7010555458514021908492) (lf 14966972615) (lf 14966972615)) (node (lf 3424567) (lf 114361960628286) (lf 3424567) (lf 3424567))) (node (node (lf 10805715081) (lf 810742498980167724) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 8053850176) (lf 11879686289) (lf 11879686289)) (node (lf 122610245001371) (lf 7453205264187376533526) (lf 122610245001371) (lf 122610245001371)) (lf 3473785)) (node (node (lf 88520954929301) (lf 954862082686631988) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356162593) (lf 8486529211176512684116) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846502) (lf 7453277327278972731424) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 98965107179572)) (node (node (lf 53330676293657) (lf 102261024309302) (lf 53330676293657) (lf 53330676293657)) (node (lf 8486466157489772093574) (lf 90169080578056) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1720444884563640382) (lf 104465013653546) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 963880277192015883)))) (node (node (node (node (lf 1106053) (lf 116557293224020) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1026930672914726966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 936859236700815496) (lf 7674701293364533772296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3195149) (lf 936845486496284720) (lf 3195149) (lf 3195149))) (node (node (lf 5167751181) (lf 7379535382582227583000) (lf 5167751181) (lf 5167751181)) (node (lf 26941055131661) (lf 981886981804605498) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 936825695286984716) (lf 14698586323) (lf 14698586323)) (node (lf 3211591) (lf 13556842570) (lf 3211591) (lf 3211591))) (node (node (lf 12013756563) (lf 918828887084367916) (lf 12013756563) (lf 12013756563)) (node (lf 101167217918100) (lf 963880279876485192) (lf 101167217918100) (lf 101167217918100)) (node (lf 122610177982670) (lf 108861718052886) (lf 122610177982670) (lf 122610177982670)) (lf 900803497418096664)) (node (node (lf 120407194820755) (lf 98962489475124) (lf 120407194820755) (lf 120407194820755)) (node (lf 46734412161093) (lf 119855223930970) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438291535) (lf 10738270240) (lf 69826438291535) (lf 69826438291535)) (lf 125353654517814))) (node (node (node (lf 872488965) (lf 125351037239307) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 116556286296118) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921869) (lf 130851011411976) (lf 44535388921869) (lf 44535388921869)) (node (lf 3391773) (lf 936857586492899398) (lf 3391773) (lf 3391773))) (node (node (lf 1187975) (lf 8412616101106624823320) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 109959216431168) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 7305631310497920057364) (lf 117112082825364) (lf 117112082825364)) (lf 3539287)) (node (node (lf 117108257235077) (lf 7896125292435443646508) (lf 117108257235077) (lf 117108257235077)) (node (lf 1414164371814629402) (lf 954875279242330188) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007363) (lf 7453223280784909303834) (lf 15504007363) (lf 15504007363)) (lf 83572212875288)) (node (node (lf 1302559) (lf 918833288083767348) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 126452293894246) (lf 117111747289221) (lf 117111747289221)) (node (lf 679987) (lf 108862657576996) (lf 679987) (lf 679987)) (lf 1026922976333217803))) (node (node (node (lf 13221798021) (lf 126451891093515) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 125352379449398) (lf 15503581351) (lf 15503581351)) (node (lf 5302214727) (lf 7010483400919983849484) (lf 5302214727) (lf 5302214727)) (node (lf 3178801) (lf 7453367415764194721854) (lf 3178801) (lf 3178801))) (node (node (lf 2214731789) (lf 83571340214296) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 116556688949312) (lf 16040452263) (lf 16040452263)) (node (lf 999917328870719638) (lf 7453376399873705295892) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309935)) (node (node (lf 87421443301523) (lf 981879285223211052) (lf 87421443301523) (lf 87421443301523)) (node (lf 35738356211743) (lf 112158642733132) (lf 35738356211743) (lf 35738356211743)) (node (lf 125909249589412) (lf 909811794104107034) (lf 125909249589412) (lf 125909249589412)) (lf 837768490630152203)) (node (node (lf 12819095707) (lf 98964503003188) (lf 12819095707) (lf 12819095707)) (node (lf 56630687948871) (lf 82472499068936) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523800631) (lf 108862791794726) (lf 8523800631) (lf 8523800631)) (lf 125351036977163))) (node (node (node (lf 9740205143287027277830) (lf 774702706844860440) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166882259080) (lf 900822186498523194) (lf 101166882259080) (lf 101166882259080)) (node (lf 53331750412361) (lf 909828289194442764) (lf 53331750412361) (lf 53331750412361)) (node (lf 3440955) (lf 130854635290686) (lf 3440955) (lf 3440955))) (node (node (lf 14027071633) (lf 900814488306368556) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 125352782102592) (lf 3959857203) (lf 3959857203)) (node (lf 122060489179290) (lf 7453223278585886048278) (lf 122060489179290) (lf 122060489179290)) (lf 3219847)) (node (node (lf 101715631349911) (lf 1026919677798301748) (lf 101715631349911) (lf 101715631349911)) (node (lf 175926222913568) (lf 116556689244244) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 909828290536620064) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 98965107228724)) (node (node (lf 10805821592) (lf 102263037575222) (lf 10805821592) (lf 10805821592)) (node (lf 57729259987013) (lf 91268592222216) (lf 57729259987013) (lf 57729259987013)) (node (lf 3187075) (lf 111062083518506) (lf 3187075) (lf 3187075)) (lf 1026930675532202056)))) (node (node (node (node (lf 1597573) (lf 117656804655190) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 954875276826345526) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 107761266884616) (lf 1663051) (lf 1663051)) (node (lf 3244303) (lf 891817192172601406) (lf 3244303) (lf 3244303))) (node (node (lf 112711552868493) (lf 837753102030815256) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 102263037886522) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 828744804740546580) (lf 14430134467) (lf 14430134467)) (node (lf 3342663) (lf 15972810856) (lf 3342663) (lf 3342663))) (node (node (lf 1677893651) (lf 1026915279751872556) (lf 1677893651) (lf 1677893651)) (node (lf 34638307581975) (lf 981894677983346760) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 8191264178321450680342) (lf 53332689952801) (lf 53332689952801)) (lf 963853892201398296)) (node (node (lf 981871590588432522) (lf 98964502741044) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 1035947769116541018) (lf 117111478853827) (lf 117111478853827)) (node (lf 1958095) (lf 7453232293481722200100) (lf 1958095) (lf 1958095)) (lf 9329115190))) (node (node (node (lf 2483134469) (lf 126453166162016) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 117655797940278) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912724082829) (lf 81373255860236) (lf 114912724082829) (lf 114912724082829)) (node (lf 3195173) (lf 936859785516154954) (lf 3195173) (lf 3195173))) (node (node (lf 1302667) (lf 918817894920978456) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 981896874993221696) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470487) (lf 7453223277486374420500) (lf 52232641470487) (lf 52232641470487)) (lf 3490139)) (node (node (lf 954846693886673028) (lf 8486421102795223040044) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816351084699) (lf 981896875395989580) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 7453277323980437848090) (lf 1876069) (lf 1876069)) (lf 918828891043889196)) (node (node (lf 6375612447) (lf 954862085505450036) (lf 6375612447) (lf 6375612447)) (node (lf 7822338331541218279556) (lf 7010393326728413020168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2023603) (lf 7010528451209908797478) (lf 2023603) (lf 2023603)) (lf 102262634921995))) (node (node (node (lf 188423) (lf 126453166358630) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 8456699958) (lf 11208532105) (lf 11208532105)) (node (lf 7449731143) (lf 87970325725196) (lf 7449731143) (lf 7449731143)) (node (lf 3375413) (lf 7453376422963449479230) (lf 3375413) (lf 3375413))) (node (node (lf 5435957257) (lf 810742494550982700) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 117655797940288) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798001593970114710) (lf 122055723565076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391859)) (node (node (lf 963853893275631750) (lf 1026915281094344748) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 96111964126363120197550110) (lf 963886876543598676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616103) (lf 7453223284083444187168) (lf 61029942616103) (lf 61029942616103)) (lf 954862082686615563)) (node (node (lf 14966841503) (lf 1035926878798266420) (lf 14966841503) (lf 14966841503)) (node (lf 118210990497987) (lf 7010456377123196321800) (lf 118210990497987) (lf 118210990497987)) (node (lf 16577781975) (lf 122056931524646) (lf 16577781975) (lf 16577781975)) (lf 126453166161984))) (node (node (node (lf 13490135177) (lf 810731502253277208) (lf 13490135177) (lf 13490135177)) (node (lf 10994520702000933650442) (lf 918836585008037946) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448525) (lf 7453340366678639755276) (lf 14027448525) (lf 14027448525)) (node (lf 3244351) (lf 111063828348996) (lf 3244351) (lf 3244351))) (node (node (lf 1543675923) (lf 981879282806997036) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 7896125307828606435400) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034775) (lf 91269531746326) (lf 53332690034775) (lf 53332690034775)) (lf 3408255)) (node (node (lf 101715094446217) (lf 837768491032854580) (lf 101715094446217) (lf 101715094446217)) (node (lf 5570617411) (lf 1026938369496318038) (lf 5570617411) (lf 5570617411)) (node (lf 66527500738633) (lf 7453340377673756033056) (lf 66527500738633) (lf 66527500738633)) (lf 9060220982)) (node (node (lf 2617548835) (lf 117653516058678) (lf 2617548835) (lf 2617548835)) (node (lf 57729259986953) (lf 96766150443016) (lf 57729259986953) (lf 57729259986953)) (node (lf 3318163) (lf 12349472816) (lf 3318163) (lf 3318163)) (lf 109960491892808)))) (node (node (node (node (lf 1204363) (lf 119855827910746) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 1026932871938015286) (lf 12148056227) (lf 12148056227)) (node (lf 120410282221763) (lf 7674755336560062316552) (lf 120410282221763) (lf 120410282221763)) (node (lf 3162391) (lf 999903583229689918) (lf 3162391) (lf 3162391))) (node (node (lf 7527046280383705464964) (lf 981868287690801176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1035930177333149754) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 7010456383720266088468) (lf 1744981) (lf 1744981)) (lf 3178833)) (node (node (lf 5704458261) (lf 7527172396562072010796) (lf 5704458261) (lf 5704458261)) (node (lf 11437512780695877238806) (lf 109959216627784) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193520556703776) (lf 10067181590) (lf 193520556703776) (lf 193520556703776)) (lf 83572212629528)) (node (node (lf 2214813717) (lf 8486403092794760036404) (lf 2214813717) (lf 2214813717)) (node (lf 125908377182403) (lf 125352379449440) (lf 125908377182403) (lf 125908377182403)) (node (lf 1958097) (lf 855785095276511268) (lf 1958097) (lf 1958097)) (lf 9329164342))) (node (node (node (lf 10000343173) (lf 9329115232) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 1035947767908483126) (lf 56628540203047) (lf 56628540203047)) (node (lf 936861435992506508) (lf 7453160222693544607756) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3227943) (lf 13960151120) (lf 3227943) (lf 3227943))) (node (node (lf 1433735) (lf 963853891194765336) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 112158239719488) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672278) (lf 828759098391920660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3408225)) (node (node (lf 1237015) (lf 8412670155297269645356) (lf 1237015) (lf 1237015)) (node (lf 102816283967642) (lf 1026932871938179148) (lf 102816283967642) (lf 102816283967642)) (node (lf 7047258181) (lf 7305766421785276301338) (lf 7047258181) (lf 7047258181)) (lf 1026915282369413164)) (node (node (lf 4228112407) (lf 963869284760207412) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167501956) (lf 5903624711100845686792) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135255098540210) (lf 855785095410728998) (lf 135255098540210) (lf 135255098540210)) (lf 102263910547514))) (node (node (node (lf 1237127) (lf 774702702415675416) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 963872580610555962) (lf 11879620745) (lf 11879620745)) (node (lf 14966989007) (lf 7453232280287582666764) (lf 14966989007) (lf 14966989007)) (node (lf 3506485) (lf 111063425695806) (lf 3506485) (lf 3506485))) (node (node (lf 9731940489) (lf 7822230229749414133804) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 119854821228608) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224275482) (lf 7453178242589612261398) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375481)) (node (node (lf 18143619768341) (lf 837768490630168628) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819316894) (lf 1026937269984690260) (lf 12819316894) (lf 12819316894)) (node (lf 65427854647335) (lf 7453232291282698944544) (lf 65427854647335) (lf 65427854647335)) (lf 98962489376779)) (node (node (lf 4362346521) (lf 918836583665713206) (lf 4362346521) (lf 4362346521)) (node (lf 118211393151171) (lf 7453205256490795139080) (lf 118211393151171) (lf 118211393151171)) (node (lf 25233924214) (lf 855785095679164458) (lf 25233924214) (lf 25233924214)) (lf 9060728896))) (node (node (node (lf 221195) (lf 83567179120664) (lf 221195) (lf 221195)) (node (lf 11611234467) (lf 8412670162993851039802) (lf 11611234467) (lf 11611234467)) (node (lf 14027399313) (lf 7305793435686459179020) (lf 14027399313) (lf 14027399313)) (node (lf 3375425) (lf 111063962566726) (lf 3375425) (lf 3375425))) (node (node (lf 3422740499) (lf 94566456148012) (lf 3422740499) (lf 3422740499)) (node (lf 1482805) (lf 7896161336625625464904) (lf 1482805) (lf 1482805)) (node (lf 69825498701903) (lf 909828289865531414) (lf 69825498701903) (lf 69825498701903)) (lf 117656804573195)) (node (node (lf 828750302635278484) (lf 8486340042399976734772) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15235326147) (lf 1026938370838528086) (lf 15235326147) (lf 15235326147)) (node (lf 15973761226) (lf 7453367399271520305184) (lf 15973761226) (lf 15973761226)) (lf 112155286749195)) (node (node (lf 6644097059) (lf 126450682822710) (lf 6644097059) (lf 6644097059)) (node (lf 57729796874249) (lf 909828288926007304) (lf 57729796874249) (lf 57729796874249)) (node (lf 3547567) (lf 107763951239216) (lf 3547567) (lf 3547567)) (lf 1026932874555457612))))))
set_option maxRecDepth 524288 in
private def p23754 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ac7cd83171a293e6e15d80591fd22f6469b8d3519be035404081fb037e3d6c79e86431a5618fc0b086dd194a19247c7828b04e518ae7cd862b1ba60c5c7f18cde8c573e6c3158f9b1fd2374a7f5c06307d13fa615d805900fe37bc19581fb1fcf09dc32486dd0c7e3cf233bcf550ced3e6e6e48df91a8237946068c77056201fc0fd80d5051e3dc2315cd331a6e312c69a8059057601f41478f9a8317062c31582769fcb144c28a8fa5892a13c2315cfa50c553f8e03f82bb062e33ec5e68cf9187e035419581fb051e3d6413b467b8d7619ea7f0c63f0dba19da7efcdc11fbb0c5c67f469d8cfa1a727edc47b08793f6607b815f028d3f5e01383bc9f0b071c0644eb19f0a09da021c0431d613cee14b80d11e753f5602c82429fa7037422580aa81e303c422e80c89fa303c422f80c88d1b0c5c79e46138d1a180a23ac0ab08ea184a7e7c2e301913f360b781ea8d370adc79e468f8d1e1bbc34d4fcb85ce03227a9c0ab1ea60522048c02f01213f267bf86488c3b18740554fc780aa058c0a44fbd816202dc7de4fc58c2602aa7e1c28b05b13cfe79f82428c33186405546d78de21b5c2d84fb580aa3ed27e0c32b06ad3efe7bf86529f7b10ec04e4fbb86f20f827dcc0d31f6f01540374fb5806601a27adc16301a60ac43214f4581aa1b361b382dc8c87015436686bb0c86090400480031e891b3602a860b0c4e3d6a30cc6190cf31b3433c4f49801a02ac7a485f08c9b1aec3264fb382063e2234bc67d0d2d3ec630a80aa9f5f3e8c1b746119efe18427d6c0fd028d3eae24484f709bd3ea627b8ba09f4f0d2c1b4466d8de219b27d2c6cd0c953d1e04280e305463d1a7d1c6e30d053e862438f348bfb17f43534edb9db6146a7cfc5c30bb93e7637b86b38de21aca782cf550c9119ae782866a8dc71b94371461b8c3602aa351c6f10d453b2e17783028c8b191476582d69f3707ec31ec63d1e793e6607081ea9e230da4788866a9f2f3c841804f958b9a13f42f44f9385de0c027c8c2f306aa0cba7c7c0e11e9d1bce37a86f31e493e36177832f0cd61bd436f85dc9f17037c2f74f37816202dc79b4f8980be074c0aa4f7b85de3dea7c3c2731f0b02ac7a486469f071bb43224f5181563d4479e4f818dba18fa7bfc6dd0c0d3dbe02c8f6e9efb015c0558f5302993dee1808ef9065d3de637a866a9eef0c047bacf210bb93dce1468f7184e63d663238f5905b13b1e01f8ec69edf00c40344f239e4617727b6c0d91eb9183e377860e9ed70ad47ae4f69810201640fd8f610c7b09cc31e8f678dde191a7a8cf510c7d18ee02c8f608bef0214072809a8bdf021401e809a800b18ec32185ef0bee180c34a80048c2f185c0554005800a01aa348c6dd0d213d9631d8f609ec7190c35d86948cab195416c4f6183f6090a7afc37509760f527aec0ab0c2617bc32782d89eb701a400081469eb31bbc3284f579ea602aa7aac6dd0c453d4e3118f518dba185a32ac5f70ca9001600283d09e9f021479b461f8dda187a79cc06901563ce43014f439e8618ea7a6c1b9028d3d2e376863a8d1b1bb43464f498dde18527a3c0470135190608181548c4b189436686409e8b051c034861f1e871bb43014f418bee190a79fc643015617dc30d4199810e066279ec1fb04813cee16b80ab0c9e3ce637686129e6f011404d4ead9d52176a0cec08703390d7e2e18eac86bb0d7c061835c8cd30e8425545ff8bfe19a277ccef90cd53cd62518f338d4e177c2fec5fd0dd1180630086f29e63078428d4f2f865e16bc26f451d88621472796c5c50aea176a795c189034d3ca635382ef0bfa197c1814f27822a05f2792c5c30bd13bb6776866a9e470c0c790c6e10cb31bc432c4f1f8dc2177a2fdc6e30bf61a0c1b446018c021b7c2ef469f85aa0da223ac5ef0d3e11d2077c0ef03e13c7624284a29e3717441e384bc9e33031c28a4f178b5e0c0a78ac5c30bbd3c4e760802a9e23180433f4f0f8a3612143608f0d8d4a128a785c6c30bfa1a141b54f098b9e17a2783c1e706d53c16300867f06d53c0e1b5831d1e0319fc331c6f50cc53bfe35186f10d7d3bf60f2836a8cb7196c1b585fb0d053bee3798ef98dea195a77bc2ed06053bd617a8131061d3bce0a2831c8db31b642d84ef18c621a9637286a49ddf1a84358c6f50d613bb637a86de9dd717ec333831c9dd312f435086ab8dea1aaa773c6311dcb1b9432d4ee3828a12fa770c2c905113b7e211843c9dbb146476dc6e30dca1b0276cc5cf06a20c6a76bc48509413b560098027076d37fe64182971bfd3b4e1028203067d3ace1c08eb29da3040c09a4ecf98520fcc60d4ecd85b218ec765c6ed0c9d3b2605880b50a253b1e02e80e702e601e2762c6cd0c493b0e17a830c9d83081410385be899f175c267806308c20f8a75fc06308c20f8275ec30b02693aee07381c702da07aa75cc46b01913ade2d985b909a13ad6081813683eb02bc05e81f083df07d405881ee9d67022c230842a89ab13542da84ce9d5f08bc2a8451181160dec757450f8a2203142874eb180ba03ac20580789d5f10d422d842a846f08dc112802a8413082414446c78de21b1a756c5dd1d57179c754c6df1d4f1bd43794ea58b8e177a751c111032d3a862e485de89271244249802a9d3f0bcc1a2832c9d3b082416382509d3713dc74cc48909b9) (q (ReplayFast.packedGroup 6 0x19f436846518d761b3a2f8c6ef0be1191e377868a8c6f1bbc31b45b18db616c22fcc6d50b6100362fc800c8beb17d400645f38be600322f8c5f1001917b62f6800c8c7f0cac0dd82b906ad185602c869a8c0f03f402b8f4c8bdf01247de450781123b82215c08b0855028e04280a2813f021404f425180c20942144c08905110826044820887c7018c1f1415580be05520acc05f02b1056e02f815a80f3017403c409d810a027204dc0850135028604280a082af017c0ab43e7810e3a8a0cbc087032d065604381948337021c0cd43e580c60f921f0c06307cd0b5e03183e082f305ac7d9416d87023afa06dc0611d3902ae72f817901b605b40558e08822f017c0e3816f02a902ae15980ab022e34cc6258d351a5601f414781fb0ca5045e08b8def00fe0acc19581fb04ee191c377865104860354646828f05b1090e5ef81a11771045e6af81a118bd02ae6f784c3038e0acc02f8081015632946998bd9189600c402c81fb01aa0a3c13986490c8e1b7437786070c7e194413a8f3d05ae057408b834f02aa009c12140ab8102130c0e382b300be0cac28381fb04ee192436e80ab02aa05740b785ee81570acc040832b03f609dc32386ef0c2a192436e863f0c0e17cc02c81bb004e03d432080d501563d8422385530cea068c018800d00d60f2c1f583e3190919d62a98447186a00bc006806b07960fac1f18cce8c832f0c0d18bb88a0f317c0d18cb88987071c02f81670c8105b60bc816d1a6e37d416d8d67033e33040b5819f1982040c02f850702a90b6e0e3816f1f3105b60b68dee82e314cc015416d81b605e40b681710cf60b6c5ec8d2b098632940b58d3a85b707ec04082b300be0cac33a82770c8e1bbc328868d02d60b6c6b7468d99620b6e14882da8cf734cc6af819f197205ac6e0417180be374c0b88bd91a56130c652810302aa34ec0818507808a04d479b830b0549130e06a82b302ca141c7b7417183f6016404082b300be0cac13b86470dde1854328867502e2040c0aa81570986035433d83671b1119ee15982dc89870754081804503760acc5ef8c2301b23f4c0558c1f08aa306426181371f7a12aa33ac2b3010207ec19582770c8e1bbc30a86490dba18fc30385f30376016407c819f17be035401880ab1ec2003403584470aa60dc41e183eb07c6360a0b8c2b3010207ec19582770c8e1bbc3288bc31e8a32c20b6c0810566036c0bc817103f605b40ae816f02ce17bc36e864904ee0cac69d45ef8c0e2ffc663827581aa3dba121c1fb00b2020432486470dba1bbc2f986070c7e1854006806b1ec202ac1e183eb0aa6111c1f18d4682e305e40b6816f1b8105b60e38f9881b705e41218d371b76036c635817102da06846b3416d80be071c0b6815482e3040c0d18cc081b7377415d807f03f60cac13b86470dde185432486dd0c7e06ec75d8d671bea00f406f805900be05c403c8f611c1a156470084091c0e036c055844b1c1607542638158848705e413a82431a6a3aec6b185ef0c47068463145ef9bc2098406f82a50bdd090e159808103f63aec1218623189634ac147865384e6191c377865105b5188e3118c6f0c8b06846b7463d820618ae31581a1033e30d2315cc55034632c2311c1fb0c460a3c146826118b5188e0b882b301020cac13b86470dde194432486dd0c720b6c62a81a30c4600fc65842db85660b6a311cc55034632c4081813505fe0c2c6ab8037042d090e3118d3b03f6020415982611a5e0a3412182728c4707ec04082b3065609dc06f81fb0bde0a2c12186470dde19441598d6f05b7036416d42438c8e1bbc32886490dba18fc01e80df00b20acc02f817100f2090c31180dd01b2361c6c584090ab2360a311c2b305b10fa6147828d18b509d66dc8d331d76357c1b380d906560acc6e0808104c2365c0fc828d0c8a09da0bcc3e904ea37246fc8de51c3235040bc8d7700fe18ac06c86228c570a341308da48c4707ec1588f7082f301fc0bc8c77056201fc0fd828f04e6191c37786510ca505e607382b100ba00f470c826102f2188c6d280791cc603741468e5d1ed210242ac8e568c4707ec15882611ee6369213ac2751a6e36ec6ee8cfb00fe06ec19580fd00b20aec0fd831704ee062c32486470dba1bbc31186750c3205347e0835902ba077c2828d671c16039c0e581ea84eb0acc31582750c7a33e463183170cf6366c1308de08cf7034402c81f7052e3b34120463d856602040fd863d19be30fc19582770c8e1bbc328828f0ca7034416c463d862e07ec04080590566194c625828f0c79194e18b81fb01020164159832b1fcd09d61598db91a6633d462f808103760cac02b80d1051e09d432386ef0c2a02ac0d081a31abe32e407381731d8e07ac0e58dd51fa611546e884091b9918ae6e98def056618ac66f831703f6020402c8f3d0c7e1b743248273051a34bc1308d3a8c5707ec040805905660cac13b86490c8e1b74377863f0ca218ac06e80d90d1a07ec02c803d01be0acc02e8cff1a26339c0bc80791a32102412185591a1918ae15980df1f8617ba30cc1bb00b20c5c7d642db86ce0b6a1f4c6191cbd01be02c806f07d2180c2a986ed1ec901be034806f006a0fac7dd8e4e831701fc0c546198c56374a283c6070dba194c36645038a063df40a685070c4e19ec1ac45038a0a140c30c83588c57) (ReplayFast.packedGroup 6 0xd401783eb078a154c6408dbb190901be0558dd3006e059c12182b7007601bc6bb819f1e9e332a037c08500be0adc0fd808100b2071c7c78ccb01f200c403486031e961a242f6863b088e0dc41e580c91cae0b140378e65098e11647304243856e07ec0408059065609dc3248f671e8e3dfc7c08fb11f6a01a47db863b088e00d41f583c50aa636a46dd8dac82cf0adc0fd82431a0e0cac13b86491efe3ed40348cef005e059a121c2b71d9a190c18b8e1901fa090c1e4c25d1b49090e15b8643062e07ec040805900663ed4301861f1e961a242f681490c76111c1b884b50792154c7f58e5682cf3d1c61f403b85160a8c37a8da4806f374c05580370076059a0b9c459089635442d18d48807700ec07480e301da090a01dc17300762f345ff81d302f22f0c0cf8fcd17bd00ee5ff803b177218ac0d08bde8c5707247058640807718ac5ef808503720adc0fd808100b23ae40cf8f4705162f0c5f28273008a3d9c04e8fb11832307c21d8c1500761b542a08c248c5707240f841738c5605cc131864497b3149c2a5417384c607240d181eb02e6331a31ec1d305860d6a315cdf51c7900de055803701d2038c076824317b100de055803702cf2f641318d3a806f374c0558c2302ce023415b81fb034218ac5ef8d77007e0cac13b86491eaa18e430c8ce70c7a05a412f81351aae0bfc01b8293042d059e04682b703f633fc6068641065609dc3248f550c322f340e3816703d533fe71d82b703f60cac13b86491f023aec1318c279fbe1852611c0ab1ba60adc0fd808100b23a7467f8ebf1c4e30345dc832b010a09dc3248f671eaa3ec430c8447179a017c06481d51846112c22c8c1f0b46309a713ce271c7b098c6374e279d7e0adc0fd808100b23e2c14582731ece3ec47138e3b84c63862713c05d010a111c06481fb056e3e2c14582730c923e0401e809d1e8e38ec21d82b704c6368c71e8e270a8600ec36a4e3b9dc207541318e3b089638da770c61504c63f7267fce9d1ba60adc0fd808100b233fc6068bb9065606ec04282770c923d9c7aa8fb10c32111c5e6805f1f0933fe6e982b703f602ac67f8c77065609dc3248f550c323aec61f4cff856e07ec7c5828b04e619247aa8ebb04c6386430c8cfe9d9b06ec0dc8d069d7f06ec0d88d769d733e2c04d8bdf008a067c5e14e9d81560b142c14e91819a382601780689bf3031c2404cfb83ae33ea36ac1f904e61b5410c4df585ca3e2a6eec137027a041c1864dd58a5a1612353c48d0cd10fa62cb80c8815702ac1f48df48c17040c0ad402d856e1a9c31d828b1e82026c305802d00d90fa605583e91bc133ee1688eb8996f149c2c246d99ec60f4a311ce9108b23a321f4cdd3196e33ea055ce090156374c67d83e901b234d40fd82b118960a3c36c43e987d2375431146b785de0cb21e7c16303f6016403486030c3e3d2c34485ed0d6e18ec2238371096a0f3c6ee43e98c4630840fd80d904c20fa2055c0ab1c11374622e82d69b9b0c0432c868106d1092631282488beb3b142fa4cb988ba1202055c0ab1bdd09d63018274996f0a4465c40ab996e34640554db982c6345269bc379076d346605880b306c533067008602996f374c0fd8ebf19f6036465b8bd91bf232940228dd0996f34dc67d815d1ba634646608045008e32da69bcdd31d7e02ac67d8d3717b237e4652817919be058c6dc8dcd1a5d37e60fd82af02ca09d46dc86031a5e3e0c0238e9c9a6f33ec6e980ab1a3234dc0098045008e3e2465b816502c63262660c1fb198132de6dc819f196d34de69b8df89d7f38246f780651a3132e606c8cb89a33374c68c8cfa998303646e84c19888e112c224844d1846306461381d700c63302751c44b1d153a7669b82729a3330841308db101b23462706c3791fd5382e0ba81ea9c0f01a40178c6e9c0307ec7c18277064e0d6a6fcc0d5197137762a98feb1909375606a829119713746157809b05161b626e6c30b064937062348dbb86f20f8a6dcc0d5055e0a3437a4d978bf2195a6b3c15d03d5357e74785591cfd33ee67d8d889a6f0a2c04d4d3388ba3faa67dc0ab039233ea635c10302a90fa61f48c6a9a3307ec157828d0db133ee376858299eb0094086830f0471333e30a86250c0d330616880c8997307ec635c2af0db1317e072843b013d30d632a860a8deb07e401982731f9201a2378c68706d51bbe1bf837d0b7d06f60de86888ddb0b441b146e5839207aa36ec6630cad1b6e157828d03f21b667ac82728dab18e432446d38d1a1462368c2471ec60f42281c1c30a051b3e03e8f3a8d9b016479f46c98b923e32002c05b0009133e26784d08d8b0acc36646c388a23d7a35dc1b31fb103c603180f08d6f06cc7e346ad83663d6a048c07d01211a9e15b8f6880d70154035406980aa01a2036c05500d9090602c824084e7020413943d180b60f421eac05b07a90f4e02d83d2848b0164122424980b20922123c059048d053602b814c8293015c0a4414b80ae052a0a3c057028d1066041841884ef020413b469b8dca1b6234cc6e50d59199e37286668c5f1bc431745f38dba17ca31cc6dd0c711a263768fc48bdb1bb42f646878d121a1a339c6890ce5198634486608c6b1a2431a468d8d8a1b0a345c6c50d6d19f636286a68c671b14319467b8da61a6233ac6d30d9117e637a85f88ca7))) (q (ReplayFast.packedGroup 6 0x1b8c2ef400780b21a543488f410c2e001c7ea41738106114c3444171810a0384064414d8092027207cc3d10c2601aa01ac03501aa0ff403540f18a5a15fa06bc03d013902ae285849509d502a60e6810b0329029e0df8317028d02960ca8199022213aa01bc6550c4d00b66f7802d006e0d4c06980cd1b1238e412280f105b6323201bcd4b014a0d4c01680a7029a02ac0168dd306a6029406b8e5f01523afc0fd8059006e168c31140d7814a00b41a980a701f2075406b41678a6a05c2054c0a9014e053606b81791c7102a60538ebf01f202a40ea8e5f03f6016401b8e8b08963a32054c0a701f23afc0fd805905aa02a40ec803709ea36e40fd82b7065609dc32586790c923d546c38ce7089203f418b818b029a18fc1ac85cd091212f41b786870d5d03e60ae8c6b01af36e46c440a99aee058c68340a799a605946c440a59ba600b40ae80ab014a035c0e481c70396350466f8d4d02e60adc02c8081037e0c5c7a840a5815603b4016815d0dca02ac0168dd3014a03e40d781c70396397c0fd8059006e029c68b84590b46346a053c1fb056e0cac13b86491f0202a2052c0ab005a374c1a980a501da057437280ed02ba059c6b381af038e072c0538e1882cf0adc0fd80590102035c0d781c70396029c72e8e610896186c326827305163e3c63b825d05263692053c2b703f60164195803704ee19247c080a9014d03e60768d66814b03b40ae86e5014903c60788cd2814b03b40ae81eb035e071c0e580a501e3058468a40a5856e07ec02c8081199632640528cd481af03b40f540a9862e1852053cea31a2d029619580fd062e140c0c5403b870a0e0c2df403781020ae41958eb0805b02ac6e98037019602a40168d3500762fd406980d7019a358c6f68c63014e3e3c15181f11b3607240e381f71bca029467c40a79a6a029c6cd825d1bc1029e65d8031010a07dc05382c3039203c46f58df100db0fdc2ac806d1e863f52053c1f71bca029467c81671bc1029618b86190c4a090201dc0ab007600b601b80a70152032c6e980ab03f60d4c06980d7019a00b46958d49189602946528f8f051609cc0f881ef0c9207240e381751f02309c6a040a5810a00c405282c3039203c47008d470c0601b41fb8d4e814b35040528cdf02ce34ea052c31701ee18543128146805b00dc1a980cd191a00dc1a980d701a6029405380a90196374c05580f9042e090c6c38d6f02f209746738d5701fa00cc0164243848638e210bc0f9006e0d4c0698dd303f602a406580ab06e235dc19582770c923d5431c861919ce040c6b7816b008a3d1c04d81351aae0a2c17f8033042d0dc60fd8f8f051609cc3248f810c2a130c1228fdf1c3109160ba81ee81f300dc1a98dd30156091406b80d3014a029c05480cb078632c46c3803101f200b61618d8b06e201b4016860319ce074c7004371810a0ff41fb8d7f1b0617bc078402d83f60164036802d0c06154c30f85ed1c0205241b880c5096a0f347f58d828787035c05480851d160b0c0e480f103920b0c0fd835b064e09dc3248f811abe18ea122c03706a6035c0698dd303f602940548059048a35dc6588d87065603e401882770c923dfc7c085f306e201b431d83eb0786154c1e78d82848b00dc1a980d7014a02a40658dd301560f2c1228cc701f200c470c81fb00b20cac13b86491efe3e042f9806d0c760dc41f583c30aa60f3c71642458196059c06580a901ae0f2c052824501f200c42238d07079207ec05280a701520164731845d002e012472783fd00da180c30f8f4b0bda052431d8373096a154c6998e5688bb02a4065809b013a0a2c21d86d50a86393a223c1fb00b20cac13b86491efe3d547c085f300da186431d837107d60f0c2a98d0d079f11741f142459996091464c43cb83f6397419582770c923d5430c8d1302ce38da1a9c35301550e4e24684aa86a730841318e38848b0c5c66742438392382a01bc0371bdd086e36c82448077098c6f040379ba602ac01b803b043634ec16182b704ba34bc7da82430c0606bc700424385860adc04080591f6a180c3448e0102e6075c6a6421b84360d4c12181af05860adc1e7421b86a6090c10d81af05860adc6608fb486a7090c0d782c3056e38043018fb506a5090e1c981fb056e090c13983cb052a31ba1e7ce010c06381a1e5c1fb056e090c13b83270c7a111c12e81fb056e090c13983cb056e02040198293187e315407e83ce888f0b0c0e4835a878b038c7a743938726180c15b81fb1f0609dc193835c87273ed410d835384ba36c210dcf471b4500ee01b8dd3015600ec6a0821b07260f141a98602878b38246254393806e00ec0558dd30436312c15b81fb048609cc1498d2f04ba34ea1a9c2b703f63d2c7c1861506a609da10dc0e3056e07ec7a38d2f0dea3ed414586050142026c31b8647085a01140248ca51a8a353c019854307fa086c0928392807700dc6e980ab0076038c0768447078a31da223cebf056e07ec195824304ed0f2e62d81a11aad059e0e38fcc80df07540aa403b806e374c15b81fb015601bc0dd803b18ee00bc0b3403b83763afc15b81fb00763e3c665803102cf01a43018f83030e09da037c0ab1ba600dc0b382b703f601bc1218277065631dc0d18ccb09860f160d08d7684870adc04080590c923d9c7bf8f811f6201a47db863b088e) (q (ReplayFast.packedGroup 6 0xfdc66c4da38cb20c1220cc375089e030405e85530a2a144c25a84d908320f522b6c06319a115a62b685b30ad136760318e3107ee391a694cedd0bc1314e1f88e289893312469481a318a531260d2819f1891326e0b18c9a8c2b123430a4d9b8b8617925e9c4230afd2ef65e983ff177a362a0a5c3170576052a6c5c0631d0d2f4e5de8bbf80ba018c60d4bbd87ea0fcc347c05d185910663478418976b0dd420c40bf817e02f41b147438e861d9c10a8846976719641804bb197662efc5d881a117792ece5d98bb503462f4a5d9c1a5033e2eca6b3c0bd015e05740f98d669b13361c5fe40f99dfe129a001c00b000603e26b3c05f00ba359a0a0c14302823d226c3c3f507f638926b7c2ed1b9933c606080bd00c6017c28a8d6f0a252f9e6788be702c635626c1c06100be01745f78cf702c635826bfc06300be12342694d7780ba30aa6b7c49509a5359e64b8d671782017c02e8bc982be2f226b3c05f192e01745ed4c979ace058c0b28c969acf32a40b08ce29ac7058c6b941ed817a02bc0f64d5f8dca1af26abc5e90da71b4c37d4d5186a23c241b48d4f8d0e1bf26a6c21105aa09a26a5c7eb0e1e079c3e04d498d561af2003c2b1000d351e15886cc800b00147ea4d45807a037c03c4d4388d20f8a6a0c4391a7b0dec21544e589ca067269dc0570382186a69cc0e10135106e1c485be8157106c0554d358766012c2a74d3385b61782352c6a50d0519c66998670910f221c2b888849a671a2c26f4d2f8b8a176a62ac5a90b563152695c4230885348e292854a8c7f15342a5804f0c7d346e293827b0b01345e20e84409a2b0be4095831289bb13e426e43ab87320eac0154d1380263f5a686c35106d5341e02480a299ff022c0448dd4897f1aac25f4cf98e8e022c0448cb719df16244254ce79d4e179a2d8c5b10cfa128266fc67d0b611ffe2c587fe99ab022c0448cb699a708bc2a64ccf8e7233060458089198133361818ccb8cc21bac2ef4cc18b0e32dc39f4cbd85da04741814cbb85da0474655c3030cc2319e3758ea085270a4c1468c66993f1b8432c8f9298b331641478d9c8fff022c04485890ffd323624384a28ea3022c043875098cb17547794c5589461f86181879f8cc21aa23c3c08501120aa23a8c48f09e105be04280890555045e3cf81170ea2007c05b815502b602e41ad879702de0bcc04580870f0e19cc19781891f4a209a3c3c0870dfa1e1c41381891a711e1e0458087092a13cc42e84f51e1105be0b7816b0f0d1e7e3a8877b8fc21e7c1a5877a8fc30d141aa87e08fff32dc3ff4c45844e0aaa3c3c085010e1dd66188c54822f02dc00f815b191a1d4409f8c45022e1e1c1798775068632c23baccab18ca1dd464f4c65810a02241958c65034632f2655c085197633340d18c7a986330c465581a3189d32ee0438d4299033bac37c4c559902349208bc01f188a02140438cbb022e31523bac01f022e1dd2652cca5063932ee62287510312327e0428087193e329a658c5c9063a177c652c5ff0dd5327e69681a51899311605b801f02aa05ac2618c44993313e426f4c8d8116021c7d24c5b8b920bcc1a28f028d371a6c37c47518ea2316a622c085010e1e8669e8c71034235c23bac085010e31523a8c7b9191a1d443ba82ed016e04fc05c8085010e17241ad87a118c60c7433286670cb21a0c181836b033e3112646c01f016e0c8c0aa4c81993e31160d28c449863067c0d08c3098ef068c62b4c638f42318c3ba47a789f21e9a62dc7a10eea02dc05c835b18b631be05b80ad03e1316e0428c5b18de0d146314c6f98da06846b54c6386a21efa62dc0871a4634e40f283450f5931566648d3d034631c2625c659053a0c12105c20b041a16fa61fce9b184f13dc35986bf0a35309604184510d11308e06880d91769307e09683149833038c150809e982b073c19a8194981b172c2f340ed81da07240644bff9c560fec71f429f857e0a7c5fac20305110106020807897cb16244ad46f38de61b7a5efc5751d2e37642ae8e868643017c1904bcd85b63a8234ecf9d09bd003634e800c8643018c26a4319863216ac1904bc38be218125dcc68106d5215602b8f52909f025c1544835839a042c0ad464388c2190a0a5c1b31eae052a3eac5190d7e1b0435186e3094e128c1f785a90bb51bd677286828dcb3a9c2f246d989fa3e5436ac51b0d1a1bea357c6a50df11a56113830c8cf3170c7d04655892a13b209ec105032904e609e801302711936293864b8746152a324c5b90a95191e24786688c8b0b241b1464387020f8a1dfc22b04890ed61da8017077d0a8e151884e8c83039404f463f86f60eda31ec4f90a3518ee24784ac8547215415186e11e290a8e31782a3106918e617a833e8c57121435184a08c47123c258461f8b1a179230ac3ad0961184e24684ae8be70bb41a8831c8bdf16e42a6854b009e0df41db45ed891a12b2281c3ad0a9d1386140833e898f149c2bf445d86860cea229c42309d511262938447874e152a1e8c52b00550f3627c84e0879701dc20a43c9890e3c3435a43c38a5614a4015437188da14621acc46d0a3d0d4e1708fca85b73e8c1b542b98dc63a820d5c12503550a8e0e387d484ef0a042c042458a4e1532121c2810671085e177833283ab05e431841c780fe01f40ccc1e50351062e7d586b502f3) (ReplayFast.packedGroup 6 0x16fa347c68f1085114622884a489bb137477784a096f314145bc4dcf83ca3bdc37a836e9b9b0dbc7d185dc9b5b12146d64bff97fe300a050c0a103011bce37985de9b77080c2a64db98d3212f26d8c3911dad36be3408efc9b5b04942e38f348fa71f4c7504cab85da04946554da983ca2f326d2c3b1046a153a6cec5751739362e2ac8c249aff19b474f4d4784561532696c1e1114534a60928d1188a2129a0d3c1e5034d342e082813a99eb101c1344cd9838a07c2668c44b1eb9332e78b84a298ef170c2e4897498b3040c67a429385263162406c5c718ed1f5640687d481db0b0c07646c581b21b125f7c1d117dd09d60e882748d87038c3614c2381aa308a660c3511e11322e0eb86ec8397072c07746bb80ae1aea048c0cd012113960e884e49913162c6604209858e08223d7c2170f5d321e13185a680071574001421780fe020410b4c8588d60b2c06445fd8bfa3a92305c1030026009c2f683ba82b30bd419d40a182b2182c0c1400581ca0282001c003000931fe35184a298ef12142604007800e31dc69645d18ba2171c2e68bae8d1f1a3c7674843985a1a3e421868e89cb0444272424183ee0aec12040d781be035a634c48f09d904f60e8813c989b16fc3778c3d8a6200aa612c5c31d5a1792610c3791ba12fbe23184e70a252f7e29984210afd2efe0e98362977b0804128470185020a92361c2a101ff012404d400180be03fc00086c307ee347a361c05f00ba2f3a348c4870941183e34886e88c0318042f2456d8b2a15a213ac4e7032d07fe0d980d910a9001e0d2819f189900060008275000e058408a805f00ba1ca40fa817c800303fc3618bbd00ba001c08a805f04ea058438e817d03b60fac307880d03fe1c041fb83f500c601846ec8e8f089e0dd42b68833078e2f7c2e285a30bb6384c37580010d0e1f2c0df836a977b13d425d8321102d1b0e30780ff04ea001c1fb83f50bc21ba4346880d02e6324c0d2851e8c2f017c03184d5018202f430b46918d1a147a30bc63b0a2509d602e800703ea2f8407f8bbd185a0fbc60b8173034a2eea11ec05f1a0107fe00e800f086a144431d83b682e702bc00781fe81ff07d407f414b84ba153207fc0ff00c6361207fc60f01fe06cc5df800700be018c1f580c1015e120468883fd1a1610ec0d28c3c81ff2efc00383eb018202bc240861701fe0594069803100c6014c2d2859f047a0ff40348603034a31a46458c7f056210d40b98c8481ff030405783eb090210ec21b816501a600c403180530b4a167c07f82bd04ea0ff4738814b00d109d615e816501a6018c0298e811c0a05cc13a461780c601846e7423d834a322207fce7507fa3a22033c321103500262dc84b080030ac406a83f700a6000430b815d00ce1a4407f83d5001208f47be44518d521984182401b83ca147a003c60f0036332c00384510d851bfe22a8053038212ec37f800181aa0ac434488550c060004034445187d60304057848100c2017c02e80530032003c22883f7101a33647098dd91a3e10d421d80d5056207047478c93184a00bc1348603061601a40ae813488a30fac06080af0902018c030805f00a600640078cd11c06343c6e787d501aa07041588435087639fc643808308a230940178f5d0c060a5c0348daf02ba3af2361cd9d000f332c00d83eb018202bc240806300c2017c02e805317ee306c5e78bef08aa070461683ef0ab2305c21a843b18422eec36180d1000d332e2d2860f977a210c3074bbd80c601747678c2c90870fd41fb8e928d9b07ec36646e584e23a7a307c0630d1d18163798f9e8ab701842ad455f8b9210667ba8ef6817f332c765401b817e006c20c83f507ee157c2b688328abf01842af8dd88833106400d883b00ba181441985751859181606080bd0c0a14546bb455f9076157c2ae85db0dbe1b944204419817e01744218419182e0fbc6164419803620ec403805d108630ac05f83eb00c60074007838d076e1064767860e883310b402e84351842018402e8bef185a10642ac88329087006c41d80bf07e20fdc403860f8c1e1782406c3f707e239ea3eace7307fa3a1a05fc01b1076018c74380bf0aea20ca3e9c6e10e87196477b468f9d060ffc743460f8dc21a8c25341ff887602720fec1ff03fa17e200dc01b00c6017460d801b177a0fac06080af00c201746148c2b17de1a3c24083ef0ab210b460b84351842106442687d50c1e0eb4406468f80361a3a30dc5250a99183e2ba8577108517c62dc85b309a5156e02e8268828300640078136820307943ec40ff8562014c7d8861b1a8e17c47a0855f0ab603fc08082410bf2050436f85db0e51052e0b9860280372ef400d814b0ada02fa302c5d71afd15b61f580c1015e0fc473d8e931d2a1204216843508323a3a0a5c3f7017f030405e80631d0a14542eb8cf0803715b46ce8bbd00c602fc6c5801b0296361200dc0d307fa0fac06080af00c6017c6878e731d06058c240842d0876321c01780690c0a183c04881e500361ca42ba872480370064007801b064604ea00dc28b00c6003c00d83ad026208e46d787430aea1f4a05fc3f107ee39ec1fb856d1b3a02fc6c7814b82ea07b205fc3eb07ee03040578bbd1d26120421d8c93019a10d4747844f010601846ec805f1a3e014c0b18d29078e052c05f8e6c9a5334a4426456d8ada)))) (q (q (ReplayFast.packedGroup 6 0xd441a588eaa0770d2c197503988be145281bc569099a05b2162cfe509dd0afe15f82c50b0140d6293861b0b2a0a7c2c05033857e0a2235ac0b10d6940c6027854aa05f0bd418741cd839a042c0aa4c9b86f600aa5e2c4f50c092e0e5c18cb319362f12816c0f702912e0e5c18bcf02ca33a25c1c15f02c22f821c3c3870855196e32d830089b719b436b84db065d17462e88b8288cf119c1f146ad9b1e30b47098d1f0d5a37622f9c5cf0be540ae550834514ad40a61a5836a8deb1bd47c950278a4e131c2c282032031409620f843ca047363473583671c2140864fc84f913f540361f78c1a9fd30f3c6a185a69e7f3fa479f8b5a8dbb3b3436e85f2994b170c6528f149fff3ffc806501f8696277280eca9509fa2a1280dd019098d2ff61f983ff17f940662c285990511405e3488948a02b0bdc17c802a98bf012462f5013818a0f8a808c955129e13dc4a3500f88be1202755c5c31d5518062e18600a01b29a41aa8a00a01711c428f4b5189fa2dd245ecb5111794026264817c9c87390c2f18e1a9053210441484f710393c6e24485051e3540162f390050bc9401e27a8c24a00b37d41a589e709f22792801c5eb181a2e5c27c8ba293c70d2c1a889e296a738746fb83671ae1231e1a2889691872fe466181651ad522f65a9850516b122ee45d88c30a0a22f2460c8c709ee2302800c5d90b7d297652e835513e93ffe1a8834b13d93ff656f84f915cd3fee33386f89ff3041c08485be821b04342df4fef8b863fba6f8cf93069637c27fbc2ef05da279a7ddc5dd1f3e3eea00ec00f003a017403183bd082113362eb856680df134c03784cc9feb16d42554b838b962e0a7f9c21104c937fe2828dfe9fe33f741864ee386a20da26ffc4891dc536ae6ff8daa9fdf17342e78a369fdb353c2f346f186a21bc46fa4fe9890e12245ab4fe78b0e24ea16bc5b909220b5a7f1c5d70b7e30f62978c3c9fb70e847ed4f458a0a3d127f0c39b09613f7e2eb8c4c9e8b1b8436f86b31d4e3d1426f46f38b861bca714cf951c521be225fc4bf0dbd3f561a88fd49fbb087c116802a9fb33b345004f6b81ba3daa79ec5c91e793f5e174847f0b4d3f560f38bcc9fa71e7c2524cdf99be129234ec5cd0912141434e85e88dab1b542f44eff9dfe1a426afcd5f0a353f3e6608efb1d9922ee27c84fd11752b4627c8ad09cef0e443484c838dea0c0a217c4f70a350e3e1c78e791cee10bc6414fcd816a1452755ceab0bbd062e2e3818a8d6b03142404519845e153a0bcc4f90b8605e435a86f919323c940c2834302b103e607c85189f970eac2a54645867e191419d4fc98b962c2a7e3c3dd1cc93b7676e85de9f8b005401483b69933121c64c4fc3846215427e0cfe106ad3ef617685c906353eee2e289d68e1f00043874fb780ba017c0c04fb59f3a0ce27d8c5c30b92171452a4db99b721b024dcc9b9138e13dc4df49b989fa13e44dc4faf86760cf40448f9c9f5b021c044833c9f3b0bec17e802a9f3717242e389f69f330ce42bd85be9f2f0bec29585be95a313f4568446985d60c0216bc56b0ace11a416b44dd890e13727c7c68106dd3e367c5840e9f130a647664f8589fa3cc234cc6990d693e0e27c8f8183ca146a7bfc3ad0a952dc627c8b709efb0d447ca4f73823a077c6ea4f7194822b7c1a88b9a9edf141427c8b7a9b9b07946e64f698a0a2dda7b3c5bb06713d9676d85de9ec7123c255863b1ec30dec7afc04d07713d6e08a8ef69eb314ac110854c9eaf123c2554f559582023c48e4f538a56088c2a64f518bae16fa7a7c1150c753d360f28d0c9e97123c7a3c04f009612c27a2cf25030a11722fdc5fb0bb93d0e1b183389adf0d446b74f3f890a2dd279ec2ed0dae3c7a79dc1e51ba93cd647f8947028a21c2790c08f035931ce0478c729e2f11b42d347e18fc2129a787c4fd0bc937ae6f584a087a315442a683b107a11a7e1a1869e9e1b2b242c489109e0708442a64e4f9c9e3a82779c2ed1f2e177a777c2e91f9d21de0f281df10ed3bae02380a29dc30b542d34ecf842a3b36176830088370e1c20d4ebf8c363af62b482530b4d3aee108861a9d73120c2514eb1824a3782756c04701393a2e1768e8a9d4711647ae4e9d85aa0a92697c5711a5d378662a8de09bab0d446ea436d8c6a1a1c0f2833f067206141a1819906da023416a82a89d1b049462a8da29d17084418040d784de035c1564e8983ca380a740c49d032613b273fc08d055939d678b84a49ce313f47874e658bae1592731ce671cb60fb472946f18de21bf2730ca2706a22d7272ec33f1caf0ce40e781969c9f0bb47cb4e3f81320aa271ec1e503be232271dc1e51b19368e6d185de9c7304a40154e37818a0d8a713c08b1c4e12aa5b8c4fd16e138b60ef8e089c4f0dec713802a9c53170c0bc4e27820a12b2712c345179938661d684aa8feb00043fa47c180021f02705c1e51c130d445e64e07839e0d820cec0250339381624b802a9c073ebc2ef4e0185ca0ab26fac5cf06a2179a6f8cef90d6d37be1a58f9f1dda1ada6f6cecb1e423e7a1c4c38906f6152a6ddc20d1b75365e1768d971ded37ae1c6854a9bcb067c1b54de18bbe332e37086590d46332a0eacf970bc1069e0ea81a69bab196c77b4dd383ca06b25a8c4f909fa2d426d1cda30dc1373e0928dce9ba300ac17e88438932) (q (ReplayFast.packedGroup 6 0x40402985c31e2a1b7c75380a709fa3e546bb8e851bae347466b8817057612e42ae80f7037e05840a381fd0491029e0298101001e030405e85150eb2029c39d863b100a1d746f040a78002018c030805f00ba3a146eb8d1d1856335c30086f30aba115c1e980f7037e05843498ec50291014e080800f018202f428a881b003a018c030805f00ba014c27e85cd1aee3a146eb8d1d19ae1c0c01884b902c203dc394817d03b6029c407863b1046146c35f86bd0d663a9c0fe8e9b1f563e541ba85f50c31029e25c85cd09fa146c35f86bd0d463a9c0fe8ed71f2a0dcc2fa80a68203003c02f805d020205f40ed885900021fe440e801d00c6017475286e10dd21a8c346851b0e7618ec2068812820302f4057805f00ba1cb400cc1f31705003e007876f103a045442c85c7199a0bb43cd400f8032003c09d80c1017a14540d3873b02021d6440d87830482045479287430ded090640b87828203069c39d80c1017a145412080c1017a14546bb80af00be04043948d1d02c607cc6c64101818202f428a8e45018202f428a801d02ea04046c6424186ae173408a80bd00c6018402f8019001e3a146eb8d1d097212fc09a819702ba354c30386271e821bcc1208da286af0d5c00e41a7803a030405e85150c2e1c340d3835783ea38ec3a941a7891e3d5c00e81a70fea19a41d385211001069e2e6848f09da061408a80bd00c6018402f8019001e3a146eb8d1d097212fc0d38135032a05741938ccd0de60bc415d81bf014e19dc1ab470d803a1d6408a87c503ca37543c14617803a13f42478f5700021c7433487ca80cf1c343ec80670ece018402e879510b235446a68fce80cf1c3427a80670e1a007425a86168e1b1c643a9870d09ea17042d9878506421f143bb8e4f0422177c37086a305da393c66681150f1618ec3e1478b9dae0e342a2854f0f991e1627a801d00c6017c3e484f709aa1f1238cc70d09ea00742e085b30b6a20b42ef86e10cb21a8c423871909ee20ec766878b04222014348838d0a8a153c40c471990661c3400e882d10821c642e0805f00ba20a43c2440d9dae103428f484789ea0c8238cc71909f21cb2420c5c1003a20b42ef86eb0d0e018402e815d03ce0dbc16a83251ace04547f98da2906720cc0f2801c9077018c02f84d50f0520ce38685c1003a177c375868706de1ba4346851f01ba014c1b582b30386112c2da84f50dc218bc0e384ed030a000423a8431033120b6386876f09ea0074031805f09fa13543ac470d803a17042ef86e90d1a3e0438685c100be01743a9877710530bb40fa8f271999207e6818d6318091c3638685c1003a207c2ef470d803a170438685df0dd21a347c0481f8dd21a34798481780c2017c6eb83171a39205633687ea900f165482a47fd83123eaa3fdcecb033e1faa3f2c1251ded1e2e00087e50cd21fec3c58f5b095d1e2e00087e5074e1e2a3f5c2ef065d1f2e1d387fb0f17161c40c475d824a045431d88048abb15746c544bf8de60c5c25f8ea4881b0e34236840c8e77007441484fd09f2205238ec7e509fa1fe230bc85909fa206a290c587108d08f676d8f2c80db076c7b24033824a129a00ec78b0066205c031806100ba00043f5823d082601b423d82690f9614843ae822f0616185c00e4521842200cc40b832109ea3f3c420423d80c20174136806d85ca1cec00087eb00c60174209847b0b161ff2019c06100ba00cc036875d0f160514290871c80db1e2c11e88330066018c03082ed0ad21634420806d062e201a036c061047a20cc03185690b1a01b441d48078f9637d47fd8ed8847b20ec2e3823d000217743f586e10d46201c416852720b1201e41d85c7047a1e2c403875d05da018402e8f770422085413482e50e75201e019878b028a1c74030805d0a430c8c135822f044e20b42c4873a847b00cc3c581450e3a20ec030805d0ae220b411e875d045e0c8c135423d8f1620ec2ba87eb0ae220b411e84b50b8e0bb42ef86e10dbe1a8c82d85210bf108f62428489100e414440f415f82c2057c5f1406d9d562102019c06300be343c11e8cf706461d743c582ed0f9605745e1883b0b8e017c02e8bcf1de632c40fb8033069a01b468f4cf780be1c740f68ce903be1f2a5e1c05f00c233da035cbc300d5417617983450635416e40b90598a960e341d38ed7100d415e31586e0a0ab018c0308568a0a709dc1408f66a0a30e9c7ab4f8f82be06cc8164c4b8536312c7c7504f85ca089c137504d8532380a825c03f00f13cae2a58f5907553b9e7958ee71d950b6e16d85dc9de304746664cd3890e047c2518ef11e55320e64190288a4b1494669504989f23c222b7c581041215ba806c0850116110a3eac7d5182e403461650478b6a16dc08942e387623f0a06fc2e30b32169a04fc0df013d4116294839f0a950ece1d98fc28ba3170c2e844a5890e1292821c34b10f940ae0eb8360943723dc2c58a1a96a33dbc5a88b8c992f40ac57a495f86a2257a5e4c9b30d2227025e0cc9717b62f245e05041878e2e1a81fc691122540f61f1851309ad37de1cf84910961378e2ca85808d6f16ac2f4428d851a1ada421c5d71085376e10490369b33409c1224c71810e022419f419d833a0a22630cde31bee0a3c63842938526376c63082971b31326e0458c9a9c23075c19d4c919b66324414b8e1091d7) (ReplayFast.packedGroup 6 0x2dc00880210f0e1d1c3eb87b906b60d143d982928faf022405c80b7010e0d8c19e47b399aa08e238ccd3f0ab234c2366c2ef190507e62ab855905e2058c682406b80aa022c042807b0112021c6db8d3118ba37246798dc71b2a07e4066802f01fa0fdc1ba806a8d83156460e469b8342196a016ccd500590d9662486c0852702140448292865709842a6402d817202b40088021005a1e5c195807919fe2144128869b06ca1f7436683451f5a1ee2366c08501121c6413086cc86cb02e405b8365010a004404480210c721ecc15482388f6718e43ac469b99fe214405c802104a202dc00f832b02aa1e5c12f82e504c61f743d9871906b618e434d8da10ab2364a3d9c3450f7218e434d8ced062e364a195c84b06561e4e67f88508d9b0a9c1498746865715cc03b87f6805b33fc60d832b0ab2206c42b87930b9e02e40108251016e022c042807b0112021c2c687cb005a16ec227836306821f5c3d9835105e22edc5eb8bf30362033c15b86cc865702e40108251016e02240438be917aa1f2c2dd836317d60d041958c629037022c04485828c73022404386388a07190c1e7844080130eb400485028587009c24d819589e2065427542a185420b0c19f81cf0191206601581931f5d2056293802705020bf413b8cb7067e11940c9842a90270a04380809d8556038c04e452b8a56088c281480f844e0a92178c34b1fda40a208cc2f102320c0a308c34b020240a2048c6110121203627a8452900b21cc09288808b5b1b1c5d985ad0a8d20062e48f751d9910ee2c388b6829b10ec0a647f98b920b6a3e6c12516c51f2e044808b0b091f262c38afa8f87161c511479b99b20cea15dc8bb1182233a123c2bb062e3f0412347958a5a16023c5cd7f0d011e1608282748f070d1474f83690edf09c474e476b827a13aa3b3c27d067d1d7608a85ec8eb3099c134807706491d4e0e88e10813f13e46cd403d807a027a3a1c04d09551cee76b84851dd11ce61aa82f3065919062968de2886f10dc02286408e3b165407847199c2e15646df470d8576091a368c55905761b42381caf314ce0d544ff400388ae000a37cce9f068a3c42260c5af098106966a78d0c834706940d1819f18a1069662381a51a4d1b063608c328dbb30dc65381a119651b0665781a119451a6e4258747042a1daa349cc0302c6340233bcbf702c633f2313c0fd02910afe29382bf1fa1082e10582888c3313640cb461786fe0ee2309c1b519b9181e15d86888a931014610432f85e60cba0cac1d103290df62a4837c88c311841c08fea8bfb0abc751455d8aba2ba40f088a68abb07940ef88ce863f015c02c831e89a7108c278449f8206055a24cc131062901b6036890e86230b3c5de406d80da24bc49c89331d4a23c436f8ea71efa24ea0bec5fd1dad04862a08e4e80db24e403685d7126e15c449a85b30a9a084447885c106223bcc46e406d80da0c4446e8939123e15dc49a8575126e24ec2e1861b04223bcc478406d92721cdc39c849f126e15c42e289351eb2134c1eb812100ee24cc2ae817d07561264036417d80ee152c7e185b9005601b60a884d102fa13d4036455d8242134c1eb8939093e24dc2b889351eb21cdc39c855d125a0ecc71c455d9272127c49b8571126a0c4446e855d0aa20844746455d9272127c49b8571126a3d6439b87390756149c7fc41219272127c49b85c50ae224d418888dd10ca1574496812102720c94664455d8622237449c848d074e15442578211022a368a269c939093e24dc2b889351eb20c4439b87390c0e21942ae892d091a0e9c1d984d31da212ba303c07708220eac24c86068abb0c4446e81211bc224e224fc52d07ba16542b2437d809e08e2188c93911e20df449b85710aea24d448f822f1d5e15341c683a70b7624b475086e10d46129c08a811f0aba0c421bec8f10a4a24d42bb891f06fa243c49d822d0b2a1cdc39c8351093e219403b89331c5224bc1ee8e65082217c42dc85bb02a23f7a290d0150056049c187449f9faa24ca1bec90f11e20df430b82b90df10df6478837d0b9214b424f892d1d421b7c75386630d5614842b2856707820f7411d892f20ba203448281451d86157619188648a4316346fa893a893f23c42ae88650a4224bc246849e8a43172475286df0d56148424789311bfe24ea290c1451266079c62d890505ea16fa24fc52107ba01bc095861286fb127c2dc85bb0b6618641be892c8c331cdc39c83a91a2a313224fc49f125a0ea439c8737072e405475086df1d4e185c49d8df50b1a16fc2b3824d0925185e2eb892f12763df4499449f8b923a8436f86eb0cc61a1c1be85b705ea24141a2905d06d208ec16a8cf50ad50df675086e10d460e341be804d06220c8c432811f094d0df624f8d13077a0df41c687370e723a8437086a31fbe3b5c497460782a2134a2fac22f0489157603b8939126615742fa86c1057223c22fac51f08da10522aec1e5121d148609884ae8a371a6c2f444bf88c610aa25cc52d0acd103621484ea86e71264269435785e606641a2862d1ef20cba124c04f1935090682b8f14841b017c7d7810b005507f62e786dc83b7173c6408f08834f022416380c882c30a24106857e828f149c2c04101902a1a0207bcdc3062e3872053c5c7017d014e2968276801f003c06080bd0a2a0074031806100be))) (q (q (ReplayFast.packedGroup 6 0x874114802a8e7f3b5439f4679823e19e2690cd21023e04744da4d219172049443c4d1f92ee3e444b04d1386961ade35b903a9a1f1d44765899499fb3bb47504cf9868a0cba675c1e5205132d665a815f19d502a624a80a896633ac45984cf7939207944c840a9815213aa67acf8f01b20ac401b4cef8002352a267c433035902a624a86550152133a167c0db04a20b3c0a34ced833e40a23f9ceb116d51fa63f487f28fd70d2c3f5451d8a3a06b262cc4890a0a12f251cc5c90b8628e22eacfef0baa295a5dacb5117352c66094812f0055107e0f38cd686fb173478742c3883e0b0a103c44f1769069e103837c829b01840d340e581ca0532226c44d1ed52c160098c588f632c1458c84fd1621189e3d8826c8c1b012c78943d58372189a11fc0590c1a0f5411f8f388c1b1a5c306806890b305dc0754823904621647394cdd9b1238ba66cc1310bd9335e8148fa31e29334e24185b91bd5333627e8d5699930d2c36c4cb389fa325a653c3371c7e3e72651cedb1d49327e20a8e0d0825325e0f281a4991304bc1d484ae99070bac36b4c81872e12aa42cc8591d050b3616680db0671318e0928ace98a302047c34c4d850e083a166c2cd04a131261ae8d6a988f06241974c45833e3232621cf01063530ce17986d6986312542294c2b8e1a16e42694c21993e3c5260ec6fd0bd1306e1a58f9497ef059c2c24bbb82c62eea5f9c5710b8a3dda5f5cf2517d31bdc5f1c66d0d663cba25dc015004a04da1e8c02500523f141e883ba87ab115425d83d497af0d141aa8ab097ab116c2154bcf821238125e1c281102a39723b5c76b1f492ef624e849b046d2ede2ae81ef1ae12ece80a85be9717278c4fb4b739ffe295a59dc4f91abd252e2c5858712952a7e59d858b1299299e2c282ab08ca350249bcb51174d24ce014828905962f7a497c5350e19247e6ac85431b01241614082aa920309140278bd891d708a470048dd9e563d641e183ab1f85231e7668efb1be9014e2ca805287d316641f448c1a02a0c4a45dc3af0961223623d84449103172451d487f83be34ca42ecb7309fa2e2a42cc82307f6306a30bc4c70c2e15fa349c6931ae1215e2468e1890ab049479484a6908b0e842594841874e1924257483b8646413a41bc58d028d20ce2448f44906310a42bf482d86aa0bcc0a28ca490533c541a886eb1d561a1c2c68ee106d11ece14085848ec700ac29a82870e191cae0998f4b0ac11c362118584838b10f42fb8442833b07140ce86bb205d1b46115861a8d7704140cb46258e561d8c3d94317862e1aec312870c8ac71074078456185ea0c4a10dc5610ac616fa005c3170ab20fdc25d86d10016086a0adc1d302b506d60da82b30d11208e4118c1707ea39e2411c3ed07e230a2410c3a500e21052407c80f11a520762f385c32005206e2c48fe6901f2dac54d8cd31729202e2c4858710c91fde172880e8fdb1ee43f685890fe51c0e3818a9f068a29523f9ca5115de0d1454d47ed8b121fa63ee89fd06aa29923eec351069627a23ebc70306a20d2c4f547b98f7223b4480835512391ee647588ff068a242a3d9c72b118e229a3d8cbbd04dd1d8e3b1835111191cae395888a8f4b1a4c6b547939ffe325a3b2c9fb06aa298a3b1c3550e551d46566812513291d1e2c389388e83112c42a473f809a04ea016c02d0555053e0a7811282b306440ac44b98b2a12e239ac33f039e0ce2395d04310fd1c9e17282110e011c8e0f386f08e3316241c8903e8e230d2c1a889e68dbb144c03580c881d703ac82546af8b122432292c351203d0d6e5188a83068a2b3a1a0ca8714720d1456c42958b9a3f22149c5890b0e247a11cc6af0d2107ae2c488ee80cb0fe474140238c7e0ed2003ccd5000d007e2468f50800f008c003857100ca02242c486410e81001e03280070ec6008c04580890e7e19040f587ff1fb6007a003c6390f620a4c39f8007064602e405b808501121f443c7835b068a377c14a8c6c83d7008c11c87ef0aea211200fceb11015001e0f5800703f21b72008cea11dda3a7a003c007003e0042149c0850112311200fc08501123114149401199aa0d0401180890ec615c43208764800f07ac042801f0022021c2928135000d149604580850a4a110236ec085010e001a292c1eb004611ec29287e90aee1b74410452588f6149431c81eb010a022404387190e221e940f081891a42310c14a8c450e691c6601181eb011215d42bb86dd0c82211236ec085003e004404382c5026e001e00386dc8a4b008c3f685750aee20dc292883086830d04008801f05fe04d40f58085010e047436e43418046022466a87230c8215c439342c5875a40320f5c0b7015a07aa016c011004200b2149c7ff191201b211cc0230aee15c43f941a5834a33020fcc751003e004409b402d85ca08e2011c02d017602dc04580871fca02ec05c80b70046022404381f90f9616ec2d9852d1fd6134408b8363068107e62dc87ca80d702ec05b808b010e0b12032c2e50f0d00b614986390f721f7467f80b9004209441498639022e00b405b808706b61e4c3cb83450ba61c6403283230e561d1c03581f910b91d1e1498323016e02b4042830b03e630c2032c0b9052633fc0108251005a0194135822f044e1d1a2b2c5b70b7615923a3ccef0e8d0a4e14982e519f10a4e3ee87970172) (ReplayFast.packedGroup 6 0x3c2427a8bb3065d076e0a2850503b52ef60d28d5709ea2ece0c28c68963319b467a46cf856a1b3a53ac58d1909149629289f10a4a2f5c52c452594ea0d142928a14924f342460881631af124362c489269207162443148dd963216244868929124623744814b1995562c8c58d8a7111bb079c71248c18b122482429c28106d921362468728908f124c2564113822622ec01546778cee35a240cc6590a820c0225dc26b04ce03a403c44a989760c4a000c0010951034600080d0902f000461a449d80021272403c0011b911836000860c8feb000469347f180022c623efc0011b411f660008d308f8b000465347a380023bba3bec00117ed1d8e00088c08e6f00045de43d180020f42399c001179d1cb60008c3c8e5300047f1472580022eca1f4c00107d109260008248854300041504721800220621e1c00107851b7600086dc8e2f00046e842bf80020afa38ac0011f69148600085208e27000446e470f8002326a383c00120291bfe0008fdc8d8f00047ce469d80023eba34ac0011c4d0eae00083aa81db0004076435380020d4a0b8c00102e108de000823681930004064402b800200aa249c0010925184e75888da8c1f0bd419186948b63019c13b456f89ee328a29fc5230b6114ee2c58924814b029427745398b8e1214179853b0a7214fc2d8453b8b8e12142ed86e10d4630cc29d8ed68ab7162446d44b1964616244944475882e1c720eac5450a7e0752225c52d0add0ec6619853b0d210b8e00085270846161414383b105c612721d8c0010846149c2c2828703ea0c841d8839d103110361d780bc877331a40eb828506c50c8600084d30322114c2118edf08fa1a741f482850b0507d600084d30326114c211833517ee160c67d847d03e70254220417385023d9c3d941678146341c02284b082830bf40a88df281bb0c8c76140cd83ca0172060c001093a103401540bd80020ee426981930ec502be0f288ac80cf00040b34063824e01860008ff080bf000410f8fdd0a66184a02ecf0b0a3d00761cd84aa80330af4066400f86d6112c06e82b303863d742c584748017077c5e64001803200044038852800300640078001017a02bc031806100be01740f9801d0fea1c3c67787f10ad2360c6c78ce917c236142c686011d561154005401d803a0064031805d082611b440380c1001e1c9442681e70c1e3c5200cc019017a003c05781f3003a030403180610e52079c0a040198b8a3c7c3518019064205ca00cc019071a1714007806300ba019c387872108260e9c236801d0e2a3b5c76e88470e2d019e00780c1017a02bc031801d03e6079c0338d8282e7003c00080bd015e018c0308d4b03e605066b080679b0a15646c7401983ea019c69786e10a4617141908173001e02f4057805f00ba050400c432180c60174208417380021df405e8f57095612cc24185bd18661aec32287a280cf15c42918d2f0dc21b1c1c685470b0e1624108800100c6017403384130dd61a1c370866d000203043be873305ca1e0c38087a280cf019c39981731c01019e033847b0e6d07d6007806300ba1c3c209847b03e907b61088e4e801f07b4191800e80cf0b942ad400f80ce018c02f800f19e213520fac5870e2507b60f681f50182007437f83210e5a13d464b87068dff07b40fa8729003a1c5c75286e90d1a171c06081e50dfe3e020fac1f51f6d1bfe0f680c100c6018402f805d03ea338c6b68d5b17b61bfc70140f781ee34020f6c05f00ba1a4c0ae81ec8f8316f418746d983ca1b62060c0c10fbd1dde5e985b908a5030606087c50fb2170c00e87c108da0c8427a8edc818302f43bb84b50182007428a84fd0fb2205c71447c180ba1f0261dc287067d0f9e24783e6987315fc2c282cb041526e62c38b408d3b11dc23e86dc8c1b3e5c6e844a99ff212a430644e39372378c4e043ef972613e45cf406587de0192231ce7b1d0e0fb4749438789c6118c1c3445783121a721b0c0b70c720d821e9c45707a528e62e38a3881a3124c25840cf819e33840688c38819f03640678c3a8c2716fc24ec49d093600aa0ddc7b308ca09da0d9c53504fe16020d8c1b1037206cc0df8d248363184c0d881bb19c9184e3098cda9bff0a041544df3832637ae24e8112990b3adc2664c35811232120dec07f037900d606a8c350069033606680029bc7273c28289ba9bbf3da45d04dd589f213dc5874dc98a6614d458c4dc79d423aa46fa459d8b3a3ada6dbc18f0a1a19526d1d02f06b9323e6f98c8f051e383a6d0c35d1f3a19126cdc395204913961408146827b139409e84ac9b2b16dc2dd856681ff110407f843c8e8f1d1c5a3858b12ad1d1e2c487469b2716242c3806c9b17119469e4d898b9613e42f44d7f8f86293a6bbc3451481310e621836a8f3f1e7c6464d6b83ca06246ab4d67831233e26b1c98d031225da00fc52d003d357e77b8ef919f1355e1a2866b19f1354e4fe858713e5353652d858714c922464488587112529d62928a749a830d2c2f8410182020daa668c36f01ba33425f5c4f917d533d61a282f30b921994340831b063a0dac67a83688d6f1ae434586730df61ada153c085054d34fe16883608be30dac7d18f9e84f709ec2c1459d88ce17c2078c59d01e134c67a98fca8ce306242438671065d1f0603184130f812fae0c48bea9507260c0928a829a4f)) (q (ReplayFast.packedGroup 6 0xaa5e8ccad07e232ba5ddc0c518d50ffe6208bbb18ad0fe61ff8bd107f20fec6164bd198520ff4749415f82be2f42225c5950895303e2de849115520c4a0edc35505e6076a1f6cc0b07da303a454cbf50b091bb6376808b06f61f02431c86318e622a260bc0310a1e3a523e0c7071b0d12be3e084ae97e3022c210806097db0ed41dd837b17be009c299858505960a2409b902e8d83162c57d45558d822fb42aa8bf0980f16042c1808b00cd0ffe73d8e7907fe305a590c04d07751b062ab86c085bb035416e8fbf00d12c1e1bc868e8f63009c00b8136860f377418a415b822a0c1c0ad4031960e1ec46ea8b20805f00c40178c369803010403c813306290fde1fb8c0697f733745fd8c531801301e6038e4107ea38d26c3caa9061d300e6018e2a917f22fc0f08b7a97f7361c1f68bfa80970c34187804b1d69300e60183f11c6133b671d83148fd71fac6768eca9d1b27d47cd85db024a1b8435189f51e3a27da71ec9f513c2289c518818920750f0e094812f078503f635180fc80130844004452b80120eb4295823501a100b60448085005a0aa206ec22f01b931c66388e3d0fe120ee03b883a9d0b163478b8edc88e711cc7a44e3d85f609f419f87350d7534b6138873898b323cc64688f68c6f16dc25483d70e0d17562c488d8843318dc10c45c79c7a34b4571406385ea018a0a7c2fd029d14a62e385d487a3173462c402180420f421cec5290739299e2488fe0847f115411f476b94ce1602150c08505410f4600a83d08e4312543b541b581b206d2123cfad0e41000e15e8002837f06fc123420d9f5a083215fccd5057d1c567d687149d073aec7274e5d83c227ea71fc11d110938ee0268ddc91d702644754e398e6a3d0a1dec04d077931962ae8d7a909b1fb471043618c720bd4817812b109902e605c83608ddb08b40268314898305142608c6480c30c8c3838060841f0934107415b9d7216fa030c521004a0182081c1810206056a031c32300c640ba107c27d041d159e17983328307171c2e48a348207060c0818180839f073c37641d986ba07bc0ec45498ad2159c2a48ff49c5f124c716813500560e5c0684e2d895a32043f84c858ae21c0a5b8cb711909389e2c38a249a0f1a4c68344f3832213ca70cc1911c2213bc2de87529c23064427847d7856a00d2381c7d70e05054e0a9875309a92de6192862690bb217427c8b7885f316ec17b82f90756152a6b1ca510ae2295268fcd631a3d383e52385711489111623d86a7074211147ed4df385fa37ca254c5bd05f201ba0ebc1d703a6135201ec2f709510016002803c84cf1fdc11382e501b60ab41348267064635123f0c1250fc1038607082a89c1b163404f4e05988a18ea700c39f05ee2aa2237c51f08e611bc7ae4bfd81ca12aa1fbcbfd18020fdc7174de3891a00746efc7f10bd9053e0c6814e9ba323e42c58a1c9b9328942c588fe9b4327f45228a51110a107c4f44d9d936e393c5184d83886a169a6b6c49d031e13c267dccfb05491cb675086eb0d0e371c22c8e091dc606dc7b6472986460bd4761902f043e08b4093872d0e51356e04b84409a9712742754d3f9eb208c40154d3191b6162c4cc4d279566162c48849a5934a162c46f4d25934e162c4704d0785763912465c1df03ca232a680c1cf1a7d03be35a80ee99f73ab41544649875a192470c439d873a152a67ac47d08ee032257cc0b5018a07c2146cf150dd61a1c370866d069630841468fa68a7714ec57c4cf192b2162c5a4493f927e162c59648b5922e162c55d486d916a023c436403d9a0e00f420a4cef95d615d455544618aee3672222c4611f1a1112007c5df0dd61a1c374868d03ce3cc428f800f1c053396172870099c7162c48b4ce1987a03fa279c49d09e5336e23d83cb87420f2a651c1e51945335e2c48918994f13f47c044d7891a135a64dc575175532166ef8b8882c305842c14c45891e065408284f0987b02c47e64c3588f211fc064462b8c561bda619cb3113611a563a18694955304cc5544bf797d212b4255839b0fe12fa624884930fe20ebc259452f8a6214ba5edc51503a213c2297c5b90a5e1fc42564095888213ac04a849c8e871d0c2564bd78b8613e476e40438b4e010c1344bcf8b122472588c10503352aa6095802a94b313f430048dd89fa328a457c1e50add1ca63998f50892f125c394488f820a04da40cc421038914e61aa904909f206245f443d5890e3f4c76543b1801629cc5098b2316522abc58f81e5192e355c2c384fd09f2061457d8b0d162e0c7e24a84d2852313e417690490c0a206437b42739932311431e41b98b1224aa07ec4870761002e292800b179e223c78a88af0dc21b7c375866d17661a1c1978189155233ac588400b8a4a2f3c2e485df0dc21b7c375866d0d46198c343800b02ba223c3798eab08b222bc1798f910e72329418f831b00fe06e407e81fb056e0a441398e0906d233ac0cf81ff1e3a2c02139caa50b1214e41398f0507a922be52c8e0b14dd223e5588da91641002e5e785c90bbe1b84336852506ba002c70e88af111e0c9439c82710fee162446e886285233c5437586870de63aac22c8aab1c120da414881e318a1223e52c8e2d111d22be5558e2d115d002e558800b11652f3e50a89dd13e2335c0f28a0c960f1ec427c8505160d2ece1aa8ea71ef2) (ReplayFast.packedGroup 6 0x18411380d6822f0d6c52e834b06a22782075c22d183d03a60188b1b164a283c64b8aaa80c303ac01f806100ee03a4116821f17e20e2c299852118de045c0c040eb81d200fc0308077045a087c0968533004e0e2c3878381081e1694136859f04121602030c0e9045a08bc10f835d007e01845f8838b0a66148400380bb8fda39b2030c0e9045e08b410f80bb06ba00fc3f68157045e0ed413283b1045a087c1c587cb0c86018421280eb1cc5058653d808f1215055e299812d8a42049e3ff8cce81d712042d280b300e6189a074c30d05ee16ec2db85bd007e0c5409681270a9a0d741c580e90e1e028c3f68da718f6394c14e84330a8a24d2074cbf1187102ee01f81310932087c18785bb0b6e16f407484ae807f0584116822701d600fc81780bb1e6e223c0ab404b9f620d0c02581a10b8e380c45141a186860684405847b03ea0d942c4882910bd055e0f787a081ef16244ae40af9f6215c42ef86eb0d0e0da466b403f807e0d74057404b83f2222445288d5192e233201fc161044e0d7401f822f01d608b40f787ed0096097c12b815701ed0b0623d874680971e940258309118509be0f081df15cd03de07b8b531cba35e20abc04b022e2c1431b815682c303ac01f8315061a00f46768161060d076624f8b110a1e0762135c5411b3d09460f7835f18c9058603885bb0a323b0c1ae81ef04de09ac160825102c2127c34986251b4e394c6bc8e6d079f150c2e3416187ba39942d1840e81d703ac116821f007e0f3c18783e30c7205821f1c03f01d6087c113822d079e0c3c11783e302c3124c0b043e3800e0f8a147cde91bfa0a3c63e43ed8fd232143c943e386ba21321e7c5bd061212b2105c0670b2a40020fcc6f30343229c2ae8bcd111505866408aa881d700fc18685bd0cd203ac06bc2e501ad055646681e5114903ae761830d0b7a16ec2db82f7095603a63768c3881770bd481780b9911e1912057c6251c3901e67298c1107fa39b201fc1ef007e02b431c80b900f202bc0fc8117017602dc0f7851301d21e9440f877b0f5a1e9c3df40e98e121c7c397870b0a721c6a057c117010a021c5e086250ee901be0578898807f00fc113904f00f2351407482ac807f01bc01f822d02aa06841878137021204142698027009608bc10f8bed03de03ac28781610c8a02c40208d0682c304dc01381ef079e0ec2075c22d03420c3c117821f0346108419d83b102c203aa0d0c2f50e0e24cc41a416187c6350c32180c702c1055601f822d014608bc10f806f03de068410581550e0e00ac18781050f410f3e1ae826507ca03ae1f680eb18050996320852d0e3a16546ed415583de009c2998137205e368c1c5815508520992105c03f045e08b403781a1043e2fb40f7820b0e0e00ac18781a3020a108419d83cf076110863ef901303ad0f3e1f680eb079e1f521f6c16504be095c7f48b5301ee118c4fe857313fd082e0138533026e0c3c81785b707160e0425441a180962c142de85b70b760bd43838157126e12a20aac30f0b6e16f48178bc100f2097c12b80b316a603dc1058c6111d901be01f822d045e087c3e08027034201bc03c825f04ae02c468c815503de03dc5a98d5286c3228c46888d31052221215dce210337385c1f98e1a80df00fc116821f0f8206842998027092608bc0cd82f50b7e01bc2ec871d0b2a3d8c1c08ebd0d6a065a037c2f5045a0684299821f06c201bc16684290afe1684136419b807e087c11687c1004e124c0f7844b0336055c15d41a187362062037d02f004e0bd40cb8f370ea601bc0f786b503420de43498bff07d90d9644f84f91141068601381970ea601bc26a419b807e087c11687c10a66009c249822f03de112c1d8819b08ce0e2c37684210702028c0d0821f0a660e2c1c08421045e0ec411684930612068c1b280b305d2189a1b2c35d0d2618941b2438ba03215fa1b2c53307160d94212848088cf14cc0138155018602c4062828910e2161424b84810dda208a225c0270852065215dc35d0d26099631282ba832f065c322406f839a3ecc19d403f83de0c541868ec3020e16f42db85bb05ee0d741328ddd19da00fc2a88c39076201bc24f816d0d2618947298c1107e2396a037cddd007e01bc233826f2066190215dc50f057639aa132c30d062a0994700855084cb0c3418a81071d860bdc55488ad033604cc2dd85b70b7a30e421284211d66112c26b849f0a1e07643d184bb0166166460085810412099225dc2510975135e18685bd0b7616dc7618c391d660c5408383b109ae02c458344d782aa144c26b4b07861a0bdc2de85bb0b6e3b0c61c86ed180212045fd4937870230e2459c58911a110ee21d88d0915b10a462248358b7621c4383419d85ea0ce419d8285106a06740c048a99f522e52438c4210b0921a643884f910d103c629680f1115122ae2c38b4e90bb21745cc84f7170921ae42e8ba482f305e45c8438587b20e14800486396a224dc5da84f7170d218642f886110d621a429c887080f3010403c803f062905960b283f89087370434744679bba005c23383e31776134224bc6410c850fee65c900f09a90fb643188ab116613e44564165960e0eea0b1ccb502ca058c64e436586ca0fb41f883fb1cb10d967288c0907ea39320d1c52d092d06861b28bb107e2068c61b8bd10342328224bc843092e))))) (q (q (q (ReplayFast.packedGroup 6 0x171c5cf8a4f175a2bb45bf84fd034900d631c80290bea190438e859500a60a1c14280351fae03dc2b08057028a04cc149809b111a1d1a0acc1a110dd0516014871d0b2a1904142803501ee015c2b0852d1f8e3f5c14380530bea0c8c17a81cd0c7205147f7815904c609642b483c107b603243a982c103de10541c6804d0e1e3a0443180ed1b1a1cec45f41598582169a07bc2f50c72097412a85a70ad211ec61a83d917aa1d4c74086fe80af165401a80290c820a1c31c856100ae0a4c55483d90ad2096c20840578ac2165401a8029064607bc2968fc71472014c38e85f505ea073402b855d1ab233a479a80f71c060b5414b85a7086e315a07bc58915dd015e2968595006a3f1c51c80290646177c37586870dc21a8c2b087b10c820a14029871d0bea015c07b82d51dc6380c2e3858903be217a07bc2f50c72169c23d8c3517aa1d4c0c8819d09da16d40ad40578a5a165401a8fc7147200a419185df0dbe1aac33186e10d4615843d88641050a0a1c38e855305ea073431c832700ae098c12c856907b61e8c3a980f70de6375c0df8d1c81ef12e42da85950bbe1b8435181150a5a3f1c2d28415071a0134253888f09da22f202bc0290646045417a86390b4e11ec61a8bd50ea6064474080c102b213b4038804d0686120c20884a30782226c4fa84c1158500d602985f5006a03dc01a80290646165438e852d206e0964320828704aa095c2d3856100a610dc236825b0bea0bd40e681ef02f2015c0c088fd06a206ba0c0cdab0392060445841af90de254c0f3805c80af22940e4891a806b00a419185950e3a14b481b82590c820a1c12a82570ac2014c2d3843704b617d401a81ef02f215746ac8d8f1b2235a462b8be11b020a5c3eb403580520c8c2ca871d0a5a40dc12c8641050e095412b856104b608ec14280530bea0bd431c85a7086e05e402b8eab192a39f46da8e971c2a30bc15982970069015e0bc81ef1e2a1bac34386df0cc61b842e185a7086e045402b81af0686178c19d8785204506be13a8d2b035d09d635182750b12171c1b5427598b20c6c2d784a3127a3c1c43340578b86169c21b846d039a015c1a185e306763b7408282751922245212bc5610c7234540998c0f0e1e12aa02bc1ef0b4e05e478a86f30dbe198c02b81af8d6a0d8c12b8e6c80af11645e98cf520420d940d783190cee2f9c1ff80570d9d0bc681482f10d02163433686e5028d0c1e53582f314050bde27a858d0eed0b7e5ca8fa116d5092e2c4894283a70bd411382810e020b7c71c412b80520c8c17a81cd0c7204ac2b086231be60e5c37f412b891e1cac17a863900520c2c09580670b7e17641c98293189a0a1c1258e3881430bd431c812b0266065c03387530e6a0a1c2498aa90b7e02842ec41cd839a19140e9833a8173108c76f8e19009a02e20a2c1ef0aba051467442d79cc22b12133c1ef0aba363c48f82668537045c01f817d0f250a4e1cb8aa884cf2e8402e8aee84af07bc7298d79079e369a117c6431b8215fa105c025032907e61598dbc828b2e1c46a814514ad07261ff8be7052e19da0d0c8fd123625740ef81a4830323441c888b882c712b42f685b505ad057e0b1815f178d05e63d88b2082d3063c276412d883600aa075c0eb06aa0d4452d40eb93be0d2c4f940dda072338206bc58b10dd028e2c388d081430f5c26a4077818e38da031cb63159a2dbc51787231171018654b8ae9068a292a01fc34117160d544f18a5e8077228446788831b8e2332014c03f00c2183c051803b0c72018c014837901d60712039cb27165215c45924029814600ec0308639007e018c014902f1d86037477a860f05ea03ac03981790ea63cdc2798bdf01ae01dc12f82570b1a14cc01382f50c7202842da820a814340bc08a82f50b7e15ac2418e450062218c0b48fb10aea02847098c9305364042050c031117a2d4409680a082f3009c17a8197093613ac28a846b17bd05a642e886a82a7148c2a340a18bb630943708c7f117901ce0308639007e03ac8178063004e0bd401d860f014216cc0bc807302d2054c26a819701561b74142887082f300fc07580610c1e18e4031803b014240bc01487330146009c17a8153032e13ac26481811a72072c220412d88c215d42bb8178820703b425386a11d4e040c07bc0f71759040e2f385e51ee23ff427c8df5149103b65b1810316b613e45b740a3807600fc0758bf081430bd420d86ef0389017e2ba857719de2eac6e38a4c807700fc030863900c60bd401d805f07ae0e0c1c2405f807600fc03b80610c72018c01482f50826104423c837b0dde1c7416685d904da04b43d1403b807e018406e8ef50c1e03ac051863900c600a417a80a1059a0684321803b0bb2132c1ef80ed00be055c1da819d0e8e0e3c7238d930aea2d12076c26d03020ba4076879a8343018401f80dd1dea0ed430781a100be0196032815680bf0184817803f02d201cc050863900c6009c76182f501d61ad41fd81970bb2017a032c06508c50686030803f01ba3bd41da860f0faa055a0cec93f0b0e16244964157852614ea050cec30c72018c394859501420e0438e40a18ad23af412b80ef0d6a0282032c0651cf20fcc739412d87ae054a081cb63159a2dbc64b8a2e81af06740e48102813b0274152406180c200fc06b883b01d62fc438e826681af) (q (ReplayFast.packedGroup 6 0x35542a08a5080df3c5437586871df9018e031830714d6280c67e832c80c71bcc7558f1509ea13e42c686e10eee19b4530873913f1018603087110ec9017e2ca80578a5a3f1a026c58912a5010e1388185185500f60148031064600f43a387ed0085012e78a8af28087010c2c485871b2602e443f88648087171c6d08bcd116900f601880290646010c23d804b007a108c02b80ff0162029427a858902b100f6021804b00621fb401d8029064600f45f2847b006201340f7835d1af21574031858d0aae169c12c8dca809b0d74736404b806200f40148323008611143f6847b06ba3ec4025842301fe02c405a8fd7014a16347f281850bbe3aac12886e10dd615746b1866d0d0e0dac1978a6a80973ec41ae81ef009a177c37585890d0e012c75586f30b1a169c16a80af06d235ec7348517122901362e38da1101e2f345328ae317d62b72021c03d00620d7401483230762010c3c9805f009a015e02b81af092a2032031cbe50b96148c3c9881d0dee16244848861034223f44a682f309b5017e01880290762010c01d8323007a0d743c9804d83de35e4736815b0ae6232a025c55d06d62f3a021c03100520ec419180430aee00c41ae80ba808707bc1ae85c70fd235e201ec03100520c8c320871d0b2a14b467f8265041210742118fc708f63f5c6ca80df17ea03240ec83128063074c018403b973e293c5d68aed172600d627c8c96806317d401882f50b3238e42bd803d008600ec3a380290062166417a8e390af600f4021832303de15f4143803501b607342d0859f009a10f407f830b04c208b41cd8d19048e03dc2c4895b10de24a42b9815e80870bd471c8287006a18e40508561045a124c2df85ed0bb100ee021803b005200d419181ef006216340ab805f1b1e157475585870b1202e41a888f0808700ec014832303de00c42c680350b8e055c02f8d8e807700a401e803500620bd42cc8e390afa0a1c06d858d064607342d0859f009a10f422080ff06160984116839b011a02c468c8645048e06140218fb10bbe1b8431781ef0b1206a4025855d00761802025c15f03be017c2b88aac807721a401d404383de171c1b0815f00be01cc6778e09141d00f6014804b0ac200f4130832305ea0734076804b0ac200f4775802904c20bd419181cd008500f6014803d00961584116803105ea166471c857b0afa0a1c2c68639064611ec0e2844101fe0e341ca808d0162346437f8645048e04440c285bf0b8201bc03180f70206162408f886e80df177c370806f0d4618bc2c480710d2225240cc891280e31624479824b1b8e2442037c62f0b8e06a2032c94b1671012e025874700520c2c01e803105ea166471c857d006a036c23d85a10099012e0148323061600f4018803505ea18e40258fb1022a166471c857d050e036c2c6811305aa09a40388075111e0fa419d875309e60d0c755881b05bd012e014830b007a00c417a85991c7215f401a80db064611ec025804d84d23e2c220404b9f6204542cc8e390afa0b541e2843f071a0134037888f08b900f601a82f50062166471c80db0b1a00a419181cd03de00f42b08261045a09745c1803b0096235444488a503ca1bc2025c1ef170600ec7d885df0dbe1ba4753868d0096240c0b285770bee37646168d8f1c261ab4158802f05ba37d42ae404b8b8e0d641b0403d80520c8c01882f50b3238e42be803501b60c2c0bc803d0e8e1ec46a18179022a044c16a826910b2019201ec03d04d2168c1e2843e807b3e2c42c843e806317d4018803500520c8c17a81cd0c7200f4185821f045a098412e80e90b4e11b423d88470e8e3ec42ef86e90d1a012c076c1ef1b26057c405404b8b8e147c4648ba116be19e45c4404383de171c62b8b8310d900f60148031006a0bd41918561022a028401e804b059a01c41318c870086223c09b846d08f61024322833b02121d4c1a181d709da099c7f787470bbe1bcc3708b710d4603b2050c03500520c8c17a81cd02560282089cfb10bbe1b8431781130bbe1bac343881b0b0e162405c8ee311e1044e2e38e0315763c8448b40ed833a161c2c48c8d126102e62c38589121d01be2ef86e10dd61a8c34384a706d23c32025c561006a0bd40148323007a0b3413483c505aa1ec4018863900960ef4018802906460bd401a803d059a09a42d28414809704540e6847b104210544478137071a345c322833b021202e464f8753068613442e0804b01ee03b425386a500dd03de5cf81af172613e45d6406f8b120da448d404b868607bc02585df07fe2f9c37086eb053a1a8c34384a706d22442018c5f5005200c41308c8710b21582018c03500520c8c17a81cd0c7200c4185821f045a097412a85a70bee03a403780d1092614442bf85830c2e14cc03382850226063467a406f83de07345c1806e81d308b431c8df30dfe019c418406f8b4e07bc07486b5076a065c0138fe900dd03a65ef8503077601be3ea806f030100c601a86390ac200c468a8133180e019c06d82870afe09a45548381084a0ba45ef84810d1e055a018c561005200d417a832302f21ec401e8145059a0f9413487d5078a055c6958c170a1e03a401880f6835f171c5278bad034a2bb20c0cbe11ad236446b08d851b02308c1f8800282b709bc4524145839a1ec42ce857f0c8613543a98bef0c8903de2a08db280af) (ReplayFast.packedGroup 6 0x162c56a891704c2005c0088a6513222b8c75280a70dc2045435987fd0c762b7206dc01104c608640ce858b006e091403280170fd2036c5288da91741036e00b84b5006e091414e8f7301b6325c79d84f9022a048c31d8a8a81b73dcc00b8037048a12d454888c901b62e240c482671abd0a7600b8037048a29144f4841f17d6221406d8a3c80cb254405088fb1e76325c08a84f90c76019210cc037048a098c0ce858b11ca091401b801712fa33dc712896e83ef37bc3b78fa6833b098c01b8245030f067414b82931d622d7c0f28ce51c4a29fa091c12303ca0bb42e48345025a316c621865b030e40b40fb82190c410a5e4b78cf71c12274a149ceb11455099e58c8f9084c700441338261048a00dc5718263002e0a4c06dc017091a18ec7ab87210e8604a406d870e852727f4532827595ba14e45774267848a00dc4c888a3197627f2130c01104c1098e122803719c50986122803713223ac456441d384861a7c380406d824a0c142a28e74806f161c00880370ae215dc0368a25158226c45988b43169a2bf40f2805f166a15bc3e98f4f167901b62bb85710022091405c81d306a2095c176858900da0b9467283b1015a08ec76c86650cb215047664257935226b44cc8e2900be269a0e9c5770ae22ae455e8aa30b12017c0368ab519ca03ac71440b9943a27cc5108a0503ca017c46e8a18806f161c0088251006e074c59840378022161c12882570b92177437086591d9a1bac34386df0cc63a9c20c82ed0b1214f436b80b906a233046fa85f31dc61fe415a84b701b200dc7c740b981722ae47588ce51566296c0758bb317d62ada12bc589143a27cc47881e519ca277c6a08a2484a3261c4b289a903ca1fe41a889b0849725844b6896312e2079402f896911ba25d20e9c23f002e074a11fc9b1144a2b0453d85c905da0d143fc86c9033e3c8a039c0730aee326a116ccd505c507a629881e8816f004c05b4227896a14a210fc53310e10076248801c841f070411f420b899a1522056c0110eb102560568094840f0cd41dc41e985f6083a05bc0b71ad903060e680c083cf173466640e3810e1f12022c0e30541005e140881302b2011400980170c4606ec2dd8e5709c106ee3d981bb0855077e824809f03b30d0c0ebc58d20a5074e2c4893a811f023c4d841cd810e022c277419d8b0e06742c58eb111c907263878d4a838b26ec4bc8ceb131506fe29385851b16051a0dec28505a506be60d87eb136506a663189968343237c76b88e083330a1c123419795121a4453e418da02e24f20c0c12518aa332c2ed417988d6131a0b2c2810ed502460488e9082bf0d7470e8e31007e14941e3870282b3204c02489048193074406441458bae1c5a0a1c8fb0b16287a09bc27f0ed504ce3218d430b0500361ba800d040d04b60f28d5682572e7c0f28aec822741045944111838a4034096410385aa39fa07bc2d100dd03b653281e5152103a62b98ba281b709fc04e40bb8b02160c299842a808b204c0228904815f0fa42c040a1903633c2037ce07205613b2031c02b08521df2025cc070112019c418802a807b082c1c5403199f2010c74f40118bea0042014c58911f900460148031064600f411382e50fee1e1c156827100221e4c3f480af00c21894145804b00c601bc1a28349068e1e743cc80a0815f177c2f08fb1147215dc02f83b08143079c37486eb0d1a1a1c7988cd10a3d01be03081e705161ef43dd89ef0b920d341a78ea11c061ba434681e708de003a031c1e7011a0d441a58f150dc21ba4317868d0c7a3cc40cc8f8513ca13d40c28655007d012e0308625011a012c1838a6b14063a8437086e90c5e19b43468333030a29ac03086250aba3cc40d6818909ea047c5708c69022d012e0468f150dc21ba4317866d0d1a01bc04c81e11e6206a47c281ad009613d40c28329007e045408f83550caa38f4533876280973c54374868d0dc218bc0f08f3103523e1431e84f5030a00fc32a8a60802300f43fb8271051600a4018832300c600445d38a95149220e457388cd107a173c74f82f30df219bc339866d0cce1bf4340905d063a3c246fa836b057a050c22c8f6c8023018c01e87f704e200a401883230096028454b8011149502860148323006200f43fb827100c6012c14586f31d563c5422c86e10dd619b4343836b06d2036415a82d90c9e028400883310f1206f2050c9e70f521eac396404b95c62ba453189fb1142170c41682f30e722b4c33786730dc6199c37e8d2f063a0c6c79285e7009604fc11d84f514e9018e014803100c600f43fb827105ca0d7419180a1015e2a8446a8a5703ce19ac74f40af8516036c0f780af0176079c1b586810cda1ce46bf40db851607bc05780bb03ce0dac340867f0d0a19b4753868d0e720cc460d863d148228dc0c2831e817722243c58cea815f22544f687b70f6a079c2e78c9706d601746b285010cfe113467340a195da280457a8a690b9e1ce433986fd209217a42f38adf09ea16343bb80718b0e2afa031c03d0fee09c4113802900620c8c0318071014202bc7138a50815f2f3400881e7112d028614586f31d563c5427f86e10dd619b4343836b06d2079c0f482b505b2193c448878306621c140de407180e22bbc2c38ac080e33c54370866d00df354c39c8d4c80c709c41ae81ef00c601bc2ae8d33179a))) (q (ReplayFast.packedGroup 6 0x36e7cf86e10b86036c2af880105da045429e82ad0dad036e7cf86e10d6640844fc89db0c0a1ff46f680d58eba00fa05ccf9f0dd61a1c370865900c23fdc302835f0602116405c836906d6036415a81b70db60b646f7864f0f561ea434440b994c627ec56d80a783121b2202dcc770bba1b7c3758ea70d0e016c1408053005a087c05389cf132e07941b6836f0d8e0b5404c8dfe814f0a0410f86870172035405381e506da0d0c1b7833d05aa038a06ac98d03be258205cc0fb131d016e63b85dd0dd61a1c370866d0172016c06a89c71306359c4ba40d599d6257c053405b938201844b68c4712f500e6018800d00ca14dc01c828100a600b410f8fb10bba1b8436f86e90dd63a9c346868701aa016c133855f1002318c108890503a60264363405b9f621774374868d0dbe3a9c370865900b6036c0538eb103ca18f416b40db8bba1bac34386df0cc63a9c37086a30cb2046406d806d145220245b08df50be633047718d0d1ee616442c7850503fd036e06d87e516b1016e02d80fd09f2027c0ec860481fb048c56340d58d661a8c0298fb10502019429b80d5139e271c4cb89b713ae121c1b68523190503563438281043e00b402980d501f60db447586c681f70a2c4e0875b0ebe25b44e58df519823b8c68685910b1e14247b640d5931e2624139898c807300c4006803901f6035413385c90abe17745418c630dd60d1436486871bc903561ae80fd01aa06040af8e6683033ac408b415f9f3e1bac34386050a2e0daa07ecf9f0dc2196402d8eb101f9048e3f289fa81fb045c563829113e903ee0188c770bba1b8433680b901f6273c4e389831ad625d207dc03118ee1774370866d01721b7c75390050dd21a3405589c1136625b407e897a8157029c2f18f80807300c4006806508da11ec01c80ab04ce17842af86eb0302318c34381171dfa2d92055c53700163e7c37086590d4602ac7cf86e90d1a006c06acf9f0dd61a1c37086a30cb23fdc18081d5042207dc0cb40ab80b639dc5eb8ac6807314dc0058c770bba1b84374866d0d461a3405c801b138239dc4d94031801a019414e84231c0a0194211871d1f62177437586870dc21a8c336800d053a01ac04b803908f608fc76f838d053600c406a82510c0a16e44064031853602ac4c18997006225d2055c1c50c0a090427e89b280730194006809708461c747d885dd0dd61a1c36f86631d4e1b9c33d86e10d4619b432c829d058614dc01c4097884601ac24a80ab1f4a114c0e880fb0882025c36e83e904f503ee2cf827b19e900e600583e501f6057c19282e502ba035401c846d1dbe110404c83ba81ab0354133855f00622a0a06acacf03523c7456c403981f60194211803901aa37d417b8cc081ab03546d881af13c10356519803f014d00e61ae8e8d0abe200417680390a8a14f414d840108063cf46588e5f1bf618147de837701aa020c10740fb84ae07146d881171366029c4c440ed807e311c54340b99a3e265a052c2811c71016e56287e513f1003603282610bba1b8437486eb0cb21a34343800d00b616244aa891d11d223fc3a4874b1b9a3bf40f281190abe200417682b3069e045401c853d042621142f686d71256251c7c0851f091613ec239405b80ca003413085370b12016c2ee86eb0d0e0294374868d0dbe02e42af880105da045429e82b0817323e44768f8311ed029605288d680b701ac247864708a602e427a85330c0a1ee4010c40d0641003613082a1001a09842ee86eb0d0e1ba434686e10d661a8c32c80650a6e16240108123014a1f9402d40a591b23d34471402188f6108c6cd8edf01fe0e940588d190042091c143871480431fb45e280a4801b00342c489431d6223a2006c2610bba1bac34386e90d1a1b8435986a30b120034091802100b724447a6893c8043184c01083510e3100861c88719014e0632006c0650a6e108c0068edf088201241dd8533093602e2006c06508461c74130806b09b2162429b847708fa016c006849503ea0c8470880b9034e008467a83e90b76169416681bc801b0f84743800d1d1d016e3f686050b3e13d43bb400d8106016c2ee86e10d461b7c032842d034203b42af880105da00e429e82130bf203ec00641a191b6237c1c881a084c3170c2e48260856317e4156c48309590a862ee86e10cb216244a188e90fca23fa14ec06b0431099e0c08a3084c733d46ad42618b1223fa12bc9b71b6226fa128c70d017209fc24e423f81320e94695421988461ecc0b985b903e9048e47c88f304e623da076c18111e5036e7588a2681732f4c229858d200d029e0f285f080cb004401b82110b0e019405385710aee393c05c8a24814f00dc1088801006e08442c48a1d13e623c40538a210c82014c13889df1bde08fa053cbf31a5e0bac17786eb10a6277a032c58712ca261c03285710aee26c41a8825680cb161c128403780220914032803713560194122803715762cfc50f8b491d622cb479d8c97022a13e431d8b3880cb0044053858b01b600dc122812301da005c03288e481db091401b818301da177c3758687043103b60c180ed0bbd061e51a8e29148903b63ee86df0dd6061c75386870bd234345b88bb301d908663f48efd1741067637086eb0cb219b434387ea830f1bac34386e10cda19644b787eb13d1048e1228037030e029e12280db006e) (q (ReplayFast.packedGroup 6 0x15342a5804f076e1cdc119872505f208dc2768eeb0bb236dc26484c50dba104c6f580e706161e82002c003014e01d42d383890b2a15e42a6854b09d200142ec857d009e1c545f780a880eb000c05385a7071211942ca85790a9a152c27480050bb22fbc2be804f0e2a166404580e3031e042c1f48011019603d422384b50a9a08442a5838d00ea05c407081ef02ba03cc075c7b9022e34a42c580eb136103ce63d8dfb1a12399c6f38e6b00fa0abc0e0874080eb15346a380751dd603ca071cd3f0a99033e484858b14f1029e12280a7053e16840a340a7848a029c5f7838901163a0469f40a78a4e029c2a6408f811e23a2053c5a1014d02f66198b4e814f0e242938bd90b02013c34e829e80072f64001845b1a7a029c2938245009e022c110849d000a13b2053c0a708fe2f64122845b1a7a000c2da80bd044210142b685b508b634f412484ed021613542ec40bd84020b3c124864102d20532053c2450442149c5ec845b1a7a008c24780030d2a31a2002c5bf1d82043c124400388b62f6469e800306f6139c0cc8bd9048a013c2938d470d3a167c5fa85808007029c15f845b17b234f42738245071a149c1c384f508da022c1f584050816111c23f8c3520720fa405782c70506346c1428249000a07c400184c90219000e07a84b506e606c482381150006045c07c80608007249c73780bd000605243148ec50d2e18247dc8c0b182615541e940039796341467980cf0005029e22d8bd91a7a139c2cf80c317b20914027837b0a4e160434e8d4717e901360d08b71170100666df8bf91c2e31b400c8e228053054c47e8029045a0132014c1531492295c2118029149e04bc65b815f014e00940718180805300a40a9ca5714921e5c10c809714022dcc36c8a3681c7123c24a8a2f146e13f41be80e30df60e3434683711dbd041e27085bb0f65029e2c6812e80cf149c27282811b4a087c38a86c705a20292026c589149d011641f801d10ae2e7c05380450fea0132022c857173e0134053883f091a1d0c00885ed026a12ac0338045031a0602053c011139a1234255838d0bda215c5cf87430d4e00940948107119a292465e865d0cea029c1088215034e254a053c83f03462e8c0538152834f17b4094848d0e861a9c4668a490022273465e86571ef2041408388570956182c012883f0346035427084d3152a1dac6968ba683432dc4454419f919e220c1a888a0833302cc6fc40ab8a4e02aa069cc051ae637147258e3301a6000a0cbc1fb056e3142070c0e119f5063610c81648317111c1e188408303108c0ca4035824a0f2401a415f8af615f480d41378c3e131a097c52717a5048e59284f9162504864e9812516d50466140824306da0d0c37e8f9481fb0d2c27c803503121ada07dc12516d903b6092894081d317442f440e38c560df206dc0470bed0356299859c817b2f746278d5d1aea00646be40ab88a62f4c38684d3187a074440b40a781d22c7a044c19f1f55014604c812f075e0142042c089054d01961728dfe80b714d409b405797be1604143802a808b0e4c2f68de3100e087409b403583123262005c011001500365f48e2c8017002c0068065006a1654296871d00a62f4c022847b00be169c16a805700b604842718d51138e273c45789be80b7162447b88f9115e23d202bc0350016014c00680570242175202bc58911d90116296800d0aee40dc11d86af03d617242ad81b905da0d4476c8c430cca079432c8ecf124500d6005800d0ae215dc00380650a6e011402b805b010a04844eb89c3006a272a042c47b05463ec41258791148e3ac40078a2d0796221a02dc47b084608646cd8edf01fe0e940598d190d8e066471c4057801a002c02285710aee001c032899f164e28441a88057162a0a4458e405784322432022c5710aee001c0328aad08f6037c2c48919050200c4052821f0071002e022800b02420032005c00d0aee15c412580650ae215dc29b800b08f6015c211805b010a165402f85a714720b5405380ab03ca0dbc2a086f48157292c0308a3b08ae28ca053ce8913cd02161f68a5513d628fc5f58e0e80b7276c4ff89f900be06244fd818b13ed015e2b8871d1fb63ac4516404580ca00342bb8571049615dc29b800b008a15c423d805b010a165432080570b4e09c427182d50df235444c1408587da275c4e1897f17d6272a02dc99712ee263c29c898c808b15c4211847b0e3a275c4148992807f299c2478623117602f201cc2fd0fe900c61408701120a087c04280990d8e1c5403b8044801b00340328537006200e402d803f00a600b47d885dd0dd61a1c05c834301563bf40068031007214dc032805b007e00b405580b90686014c7d885dd0dc2196406a80a714050356302835f15a240842c68cbd0366378c1b240ab80ca02e41a180531f62177437086590502087c05585fb05aa1c046ff8211008e200418286c7149628ec08a88330bda28ca05cc281043e414c121833d0b42038a055c9fb014f1c9c400403f8a6e0194006803100b600e405580a7007e079405c85c90abe200417687f90bba045429e83450dc21b5c547866d0bda122407640b983ca290c4f7856f0312040406a8ee6807f2b845018a6b0abe062408a818b0d9217b401f40a79496018454b80a7171d02ae14585c31f3e1b7c3748ea70d1a02e406d80ab2009) (ReplayFast.packedGroup 6 0xb9467d415584de05520adc1ef1a4232a46618cbf06ce056a0c7cfef044e2e1a0c6c2050406395c769417b80b2181a08bc117100905c6008815282d30f9c2564089811210ba0b3c0110649058644a816111260914108887d0022393c0674165898e0d740014161801622520afc6a90d4618d435f851c82af1e7c77b411199aa044206ac52d01a9048e162852a821708740f440b7804a02da07cc59b0ac503ae2e782f0818f07340e440c581d61aa2057cb1f165229cc55781e51991018e0238a1500c62774506824504223e4c32c868119d627c2031c2450a4e2f64108822b071a23bc2c58a0500423dfc50580c5140d011e5558a0f008e057c5388b1b00c6048c010815680c72c9402389251aa20a640088fcf1339011e5558a0f02be29c43f78b2506a22c8c0298281163638a400c8161014a138439a80b3018e166417080f9015e06cc38080470b7216cc29985b100c6042c81e416182be29c45928a0f0b760bd413b899d0b1a1c9c463415f864e0ec20acca47174a0d44572415382b2272c0a986d11392002c4e6415982b227340a98571077e27220acc553131e054c145875b139e172c4e68fbb0dc21b7c375866d1d4e198c343896d1bea33042c6858f02b2043c8148fa71d3e41740db80d9032d05660a984e5001627220a9c9cd029b238c0a9814d17b1054e2c489c8829b238c0a6838d139e170c1d681531e662f220a9c423045a36620a6c58b135104e6170827919f503e617080f882230444036410f821e091411589070272162c3268a7682732a540878a6f002225ec4f385c902722a4c2ba85db0dc219640a4ce8b048904e60088e8312f5043e548800b1529040e0f6824481bb040c2dc8d34819f043c43c40a7891e17ba04ac011134101ae818854c8093033c4b9402180420a740358423012a0c8470c849501b9008603580490736123c1d683a10041012614e806b0022108c38e8139012a0a1c0a482851f16317c0248d390d8603fc24e8c3d09a6064c6858337014e40245bc414980d6108c09c8e1908820a1467a409580d6108c09c87771c320a1c2cf809507d1036e06d84428213020c22781088273108c0358c2b125e160c03181910b320fa467a81f2826b2bd40f28ba6826717342428cde805300a45204117823e04744b341118a4e1ecc1118235102a10a4015410f90e621ec43a88771c1104360878b5f021a0efc49e410f80162d8a086cac716ca00444d98b63145216245af8527048a04341088b611ade165438e858b16560b546c1854a821b00444d9854d042220042ba8b010b16192c59540d38b8a034a084c6c5036a193a04dcbdb0a1d004e00982fd09c2026a081c139026a042425540fb890613c479f40f3890e04946cb40eb83ca1a1c31a836f0206374a071cba301d62db40718af1021a2a7400889d501f6294c3f28dcf0cbe0b543198dff011a374a075c10d153a038c0758baf15e221445d18219172e13e464b8a5281d72d2c07980e30456038c08680171539038e00889d512b62bc407180fb01d6312c0d6808f8c6218cc7728685011e0c12075caf103ca2e8a071c95b01d6038a086caf114a60d1400889d517460794096836b0d02062432c8b971d96045431d80fa81f309e415440638326018a075c0eb0c922d2a01ec52708461254116803c81eb08e482440f38b0e2ea2075c58b12b5038e2c48ba881c3210c1fc40d38ba6172c52b40cf824a28ba062c487024a114205ec4fd0da60df2054c0ed11cd029e01586ef0221023e14c836e80c301845dc406d8a4e0a042a881650e1a0562030c6a30cb201b200cc01900c101d608e81e11dcd00665538b0f00ea2c2400c8a6d011e16342728921161a01d45848bd90b162bdc1d68eb115fd023e04788c71411023e1088075048a2c2200cc019052a0d2c04780a70bcd023e03a8b090b1a149c0a382711e0637c203ac01916161f9c3f18b0f052a01d45368aa7011e2c32053c0050df9023e1a585711a8237bc2c4835f0c0a17ec06c81b70bf901d600c8b0b161a15c42c4892119ca08444008a0880c300444cd40198b2a14b438e864102da006475f8d230a2210d431f80030da2081c13240198a5a2c241d882771181001634386610ce61faa001c0030712001475984bf08562f6412280c508ca013c0df85a71b760a7c12f8c1904a61a741068af904ba1aec5e0817b07ee35c400c80d30aba067c28b8e42800b000c05385a70af215342ca800504020b3a002c003014e169c2bc854d0a96013c1c485950116001403a848f18d201841128725046e2aa42ec84c9208d018600180a70b4e15e42a58075074e0e242be8595026600142a6804f0e2a16346a38c6909ea0e9c24782110116059c03080a9004a023c2f586f70dfa196434380bd06be18ec08a87f1060a0c940cd8d30817b196405e8fd9132902f632c836b019e3e4c0f289cc811f02f4070808f18ba31e463a83f30ab22c9a047c08f02c23dec177869a81c331f41478e69086224ea05ecaf315ea3d54558857518f90186292870300c21ee43c98575047a309464781e508e22b02054c08b1a7d01d600180a70b4e16341c4857d0af2152c23285950a9a08440278715011616640028075071a351c110849d09da13d407580a90c0217ac37b8659019e3e4c6878973192e2732054c0bd0152162c4ae8e4f11fd02a62c588e880eb)))) (q (q (ReplayFast.packedGroup 6 0x1cc3fd82da80a7002c02180470aa6256402986e10dd6196434380631d9a0a641b781e51741014e00585c90bba01cc00884450fe6274a023c0430016011c4ac85c91742079400889d3209a393a023c07f0016010c023871d00a6108c54d8ba11ad602ca03fc00b0086011c03f864100a609c43f48a9b1d3e19b46d78ba080ff010c05040638022274a023c00b1755010e2e48351008e010c2ee835f0c0a0b6c36f86eb08b206dc331868706d20ad406c80628087011c04a82d5012e01fc11d80a50b1a16544638211008602b400440a586a2002c2d380a51c5202bc5be8f3b1d6204542f68b66815f14b4266820b1d622d52052cb9d0a5a13345bb820b1b5a043204bce0b02e1025604a8ee280c7018c2c9409585721a0a031c6530ca203bc08380590631011e023806280ff0d447de85ff18cd018e00585c90bba1bac3438f4d0b921774375868706a20d7c2c785911a1a0da40f181dd105617242ee86e10cb205c47c480d4808f15d40048047006e08447048e4f03ca05c2023c47b1051010e122800b07d615d40398a4d15d60d446d48b9c8013010c0a6800880870024008853700c6149c2a680430422393c00481531c16268a021c009002214dc03181031309006627c807e80132c7c0048b17165213e40524009812a0064494800900421b02004c01912521b0450980470086195c77b87e51d9a04540048b02808729cc5098f7916521ce40218f90808f12c400cc3bf008e1f240108097015e00620a6c00b008d052675881e50155051e17d8c3a8147387c6b98d0301460c5a084ccc3197e32a46638109198901ee1ae807a82732efc10640c79d02031a031c06312c504c62938815050232dc3ec863e815702ac5658acd026224447868527002209142a58989027215d455283a30b162aca09cc211100227d2098c139026208ac5644139821a2b3c09c84fd158613e45628acd012e00da09cc2e5159a02ac5658acf0b96043474286008263002c56640ab8022262456680ab00a624442c48ac90c36084472789f481571c742ca8acd00162b2469190350b4e10d43688d26807b2b340088b6f021a08ac4a08211136a162c597803d04e237c4540802101562d6a01ecb6f0c82051c2c680e30b962b3408681e5021a00f459d8b5a8157084400889b509f23f3c517403d8456250401e858b165d00f6408822104621274115803d0155019e033817a801f019c007411180ce07fa083c0671a7503be033861c81af019c34440d580ce3d72064c6990ff902e65cd80b38166032405c894e81930efc0058b94817316245ca8eb10b162d743248b3c816700444e340a39c921564719408388be032203ec07d1149020669185111d7d01f603e88b70146149c03e88b70b16351c437407d91aa01f40b08081118a0044067818902aa184203ec08311720204462807d10de1924459407d80a602e407188d50686233403e8d4f1b11020e00880cf024a020446281571111020646a808102c2008445b80d70102058404180210221020e0408161004210ea040c011019e020469081550d9902060aa8bbd111101fe121828106860db460e407d914a05541b5407b8006409a033c07b00ce1b840418f150f3901ee03386e11d42020a033c01100ce084403f807b010600c401b407b80ce08443368083048a002c08340678102019c03e807f0cb2052403d874d0efe01b4059407b8cb201f40a4806700fe020c766800b0ec2149c08890450375019e040807f0cb2020c03d8067026102060408659027101fe03f862f002205ac2c480d5048a084432c814d1d9a192407740d581aa071c417416b81aa071c39e414d81aa020c0e3814c824716f41758303022a299c45d86c680db01b4108830506020454175812302222f0a03fc16b002201f603f862f01aa01f40e381ab02a505ae31780d5038e04320a4c7571d9a1e0209cc0830263002c3c68ecd0ec1041e3d78760810319b403f8081020e1d342b3874e820f19b410b865902921dca06ac0110eaa020c005877902061f3a02dcbf7096600940c6805a8167161c3c640838fb601fc041883d038e18b435880b3104a0f3442d40b38fb620f40e3862d1ef202cc3db802101aa2124401862d1ef202cc3db81110b161d1206ac7db107a071c3168f7901661edc01080d481df1cc42c5877e8167085c05940d58b0e200a059c0110ed101e61408173020e073c2c140718022262a01dc5ed00e2130c01d809d027213540e58ec703de05d41fb80b2807702742f680711d8e045407781ef026205d47ab803b00162ffc02340718bda045404e819b02ce05dc0b5813103463d5c01d800b00f2011c75987d4807700ec45589b900e213e47fe8a411e762712038c7c300e206840d24079813a002c06a80470f660d743f480788347066c2f6816702ee02747af81391ec20dfc059868f0b3e15fa0cdcd71072602742f68f5f06fe3d8409c819b0346002c2bf87b30b3e0d743f482ba834704ac0d0c587033f2afc0f28b408337011c0058b1f03ca2aba059c0470b0e02ca09cc3791ebd02ce023800b15f502965098aaf1652325c58f409d813a059c008839307520e5c1d386a7005a066c0f785c7033e1b1c05280b30271067e3f48c488337002c04e816703de05546b8409d87260e5c1d3848d19121a9c66c802d1bbe09fc10e809c832f00ac36387668323) (q (ReplayFast.packedGroup 6 0x2c56a40238022262c56b8023113a1f1c0c580468047008c56c8f150dc21964055811f0d46128c2d7830300e1008e00d800b08922b52006c011004a0044011800b19b600343538027007e38fc4b740238022008a012ccdb074212ac06e88448047336c03e86a7001a191c0218fdb082e009401181e1187d009e005803f030627a405f896e804b043c5248b7b03b62e9a006c6470d4e143c1d0900d004a218c01380530019009e0b3815503de35ca012c3a10c8e1a9c0058bd9007e01345228a35194627f2011c9bd00ea2a1200dc01919aa2f64122807300322f6400d8527004e00441178023005e16347d8824504222f641c6807f0bbe010c37086df0d463a9c012402f8a4e091400485a70296012a012c691021a027c6ce402397b210d404a401b8032149c12280270082013c008800900461c74263858d062208ac69b8059004a0cac0a585970e7e0e340b3815d0d1e002400c80271f62177c374868d0dce19ec00882451dd611b424080cb003600bc755857502b2147c0a481e5132500be30084030802015401780690c060d7c0e1845501ae019c0fc401b80320914108801100de020400d815280b30064122822b0032009c02182450082149c011871d1f62131c2c6838d042200442ef86e10dbe1a8c7538691021a027c04089b680832f6400c402780320efc00c8527048a3dfc03d8019012e037c66a824517b201cc7d88527045e3d6416782111efe41141d984930022002436385bf0bb2377c0b381ef1b860fdc2ef805904be01043748027004a02c405a8d191d921a3409c869d08561aec08480a30142054c7278dd0814313e42ae8081201626c204bc5271efe1ad40cc8363000602562cf84c68103393c6e4407789ba1a4420b86a1098e3a9c7064073844208ac11885270e3a165413283890e1e05140b68073010101be560858b123900660058019007e27f200cc03f002200640048a5111f601bc03b8a351d4a1b8436f86b30d56162c50f802100863c6c2828e9908ea293203bc06b0032294447d848d148a3c54374868d0b1607947c08a1f0c7a13d4229804280df25bc14689e880330044035803f12de294400c89e9033a3c5200cc03f14a2170c3c7828100de28d401d848d0062086410f8f47148a010c363801880df00fc5288ea50dbe3a9c5228f9514b20d0c0eb87e880d7004401f829312dd012e12f83f6804f010c03b802580fe149c013857f00062f640128399048a149c0138581040633541d582c919aa149c035849d17b201bc06381930d8e1d4c32240278a4e01ac5ec8cd5004e3d6424e8c8b018e03da013cbd9004a0e6403f852700d609140018599196e080c12383bf051100967ac807f014e0094004852700d62f6466a802b0e1e0304025839f196e13c427a80970b1a167c2d081d107d2026c0ca8c15066e3e6426480e101ce004409d817f02b618045db402580fe029c293802709d62f64276806b004a031c0018d0102c9009e5ec807f1daa029c0508027004a01fc293806b1916000c123809481430efc5ec807f1daa009429385810afe000c1038506812f109c0bc4095827a13c203fc52700d6091466a839d084604bc38682cb0406127401584d308a602dc0c9881704c60e2a03bc04300ee1b44293809500fe4114035824519aa3d6469f826500e733543638072812b0914211802101e101fe293863f0e3901de021852700d62f641228cd507323d646a3871300ee16542b485650f2a093c0398bf480ef101c2ca849d0f2a01dc10d86c7041101de3ca826d1b2a0a7c039ce810326091c3a987de80db0a0419c8e3900ee0b4405d405b85da0d4432d405787220022023ceb1015500565fb8025002a0074638827d032e1cd40b44043808e2b7c0218011131a09141088e4f13f1011e05c8047171a22042ef8011008e054c5c6805700861b840ce8659021e01b44a4858b0c922cda02bceb10219011e0088057138a02e40238b5b024a01fa023c05b0172015c0238a8d00222714039807f9e762902039c0b903ca00444e281151ee20dac340867f0cb23a9c0368f95153e18545ba405b80ae2e4c0238a8d00e616244a680b9104e00444e28a411e7632cc7b9811516ea01f402d803a80e72d6c00889c5024a290479d80b880af010c02b804700e609141088e4f13c901ce05c852700ae01cc12282111e2a393c370865900da3dfc50d407380ae02e478a86eb0d0e3ac47308efc80af00440f2896b1c1202e2023c011008e27140f28043002202e4075896a808f0bbc023821100ae308405c405783ca35dc32d4047808e079405c8cc90d9a2dd408a81250bda2d6a023c245008700fc0058a3c807f002c01f80370422010c0088e4f132100fe008800b0086011c56a87d1132232ac0558ae31d4a1f4c37086df0dd20454359868d108a022456e803f14ca2ecc57740538a6a009414382fb028e1c3472b40478016010c2e4801113220bb40298ae300422b743e88047002a009429a80570b1a2bbc27c860080a7010c005801113220bb42e48a6515c63ac402380ab004a12340c08274808f1f447588ef10156378c45140438086002c02380370422004472789d2808f002c02180470aa6172400889d305da014c37085dd00e63ac47788b6b19b6234a029c0430016274c02980470aa6172432c866d1d9a3bdc1088115024200c442287e91536) (ReplayFast.packedGroup 6 0x39c06c80d5000e002c0ae8589002a0914108803d1f9e231c02d81fd1ade046c27f806a803f047477b86590d02011400f8077020e01ba00fc00100760bfc77b86590d02011432b8ea70b9e162c2c48047002a00fc00f404580fe02047a68088807f3bdc32f867d094a16241c68bd9002900ee04780ab020e0432016c0a30879007e02a80a309ea04da00ec1250171001e01f806880030004081809d005a003c003848d003e048400e87430d8e0992000c1210002040c04e802d001e001c00a80ef17ee042c10e835d01ae09aa000c48d0242007425585ed02060274016800f0bae001c0b38bf70a5e05dc12684cd00021684134402d824e048c0228103007617b466c8393073604a401687f4824701141088103002a00442c48019010200dc03f8089009a016a022c1210022048c2f68115020600540228589025600da091c127020600ec0b785ed0726048c6f1412b8b1200640408f3b00fd049e0b38e46824705bc13f8807055610e42c241218242040e2f6810301df059c0f780ef1ae1040e1c9839f0252215c12283bf024e34fa04ec449001a027406e403980720222031c4f900c62f8c2d4810281830494027408b8116029204cc0110181020e04180990db904760088018807f049401f40b3823a02ca090c03b01b9047e03a858b00fd04662c58080801f038c007801481a3034403784f700e102862cb80a1098d045e051804280130fcc004411387e20022082c3f5001103c61e38008808713bc02140a589e2010a051c423008502862138042813f10a402140998a16010a041c50d008501960c9804280c3021c0414019807e029403280190b12162c00a80b302a601847c0868d0d0a33ac051822d0086054c2938f7f17b2027c1c68eff1f01019603280b300f3161c0894065814a00fc0a98061192e0282031c4df0d721a2c33986fb1a25018627a84f909fa010c61880c080a7049473840478166029c05680f1008d01360f280808057161c056402185de0bb4031401380420a04030821f022e01e403280530116026421c802b009a0414009411785ce213a030c2811a32064201cc471001100860088021068600e466a8130807300542c380b9016600c605680f100c100860088031004219340168281043e00e423d833f05ca073c2d340218042044e1df801480430024010804305020d0c32080e30ae6148c0898117006208442a386cb0cfa39da08bc10d0156027c0f2836b0d021c9c2d6411386860e442a2810d0156027c0f2865b05da0252088c58700e904262c48014820f079402341038dee17a2005c00b0f9900560058014807b002c01e4029801600a207dc00b20390126005804880fb002c03e40f78016063a078c00b033d03be00581548153002c05440ed801604d2071c00b01c503ae00580fa808b002c02240e7801603b2070c00b02250376005874681b3002c69040d780161e4a06ac00b0ea103460058f6e819f002c5ab40cb801628da063c00b150903160058b7a8183002c4de40bf801629a205dc00b15cd02e60058b2e816f002c51140b5801624e2059c00b135d02be0058b32815b002c55f40a780162d02052c00b1329028e00589808143002c4b9409f801626d204bc00b140102560058a2e811f002c4a040898016254a040c00b123501fe005895c80f7002c524407780162bd203ac00b169d01ce0058aa080e3002c5c3406f80162e9a036c00b14ad01a60058b6e80cf002c53c4063801627b2027c00b150100fe00589d8806f002c47e401b8016251200cc00b11cd003e2b98008801700dc007800b003600fc00c401b801e112400d403780c6003c0278037045600ec01f800b0fd201a2031c01b001e013c01b822b007600fc114821d0022002c140878f05ca33ec61e8e2f05fa3a04036404f80ce003a013c48f0085003e03183bf00c6009c12282111c9e003a013c063004e23cc2c5804f142d01ae15a811080c7002c0354027804e049400740279bc2003e005800f00222644008800b052e003e1df801b0022054c02780370442149c4808cd5001e170c5ec871307320e344d282411e2a01dc37086df1a4a010c3518ea719a6129c25080590c1a04542d78193208e0504123813f022e0d0c652400f802226dc00889970016018c293854b071a091410881531a8e1db43b8801b12ea013c1f587130b9201ec007802680d3002c0c38a5080cf003400d4059a04e000c1a18507106e179a02acc310085013e326801a809b4034068404b843e1fd2020c4eb008500be6348042804f0204067802702fa05444df40279d421b8435184a70d2204546f98042803300640068142802b2bb400a8bad173e0fbc64b8a4e802f309c3fe4015975a005c020812b173e0dac340867f0c5e19643518ea71f2a2dfc008812b13a200845a38747007600545b484cf1ce9005e5d68a99002e2dfc5cf812b1991005e54c8bad002e255c5cf8ceb0d0219fc2c5866d1d4e00bc5a34017975a2a64013801502561b3200acb9f024a2da408a80150cae197c358868d0c76010c2f6808916fd00560928b69022a18ec0f28043002a2a640c48611175900560928b69002a00ec00b8b7f04222eb42348118802b04945b4811d11a2212c0918014808f312c0478dd280830d44527402f892a134c229818509ea344a013c01113a1009610880c480472b5c00d8ad70046))) (q (q (ReplayFast.packedGroup 5 0x38c753871d0bd203440514025800e0004040801b00fe329c04440218b12006a007c009002a1624040807f06a200da004c007001a004c012800901ae003c03b80ed00ba01ba007c013000e0034016800f004200a2016c0070002008c06680c48043001c22b80208053001c00080c703ce043a012c02501c6001c01880291c4200b40b340318026035a016c28b001a10b40ae802d0062304c0898105012231f472a80e51cd100c6006817702c500b60ae828b001a10b4126825b04b209546098051010a041404884931cd22ff463e402980260d72012c013000e003400080e101e2031c04c80070002008c1a58553000a1bf407484f501a2007a010c0f90002009c051809b003f028c0138040803b030c78c400b83ca043a003c011003e002c2c5808900fe023c054800700363c7427e804d02bd002e005801f01ba004400c801d0172149c122854b04220e34688401f8016004c00f800b004200a4122802480530084005822b004b00542c380b900ea04741a580308043002c03c80ac803f01e4033400b803e00540108025064e035c0168011003200a4005807b006a0252005c03300ae0f5407a800a806714e40864029805a0094014803f021a02ac64b8033025900fe010801f002a015c012801110aa006201ec18900c500b60128021003e0054034806d00ae0044179802c8067061427a8189022d00b63f08018804b007c00a8589004a023c03f8089000e00f400d40258042007c00a8013017e013c0878057002200640608d29004a00ca010c01f002a1624016808f0042006c03f8089007b00542c4803c805b00840168013018e01cc2e680bf021e03ec0f280d70da900b600980d7004211ec00f8015007e00b408680ab00d232cc04a402d81ee1214021806d05e600b40688670805b028c016871d071a14fc071404388ae028c014802d0e3a0bcc1c680e30a4604cc092811c807f004c06b80f7003e005406780710046031406580fd05e6028c220871d011a038c1ab8523030a03ac02184f50a35008600f801508f6017c071852301a6001c010806900da004406f801901e600fa010c01f002a001c00980d700be038c069852308f6004417280df0032169c010858d181a1bdc36b803f090e04340278539012900fe05180551ab6020a01ec04d00a6047201dc0a30a4e153c06d802c803f149c008854d0a960064108803d071a34a2009c0131f5a0a04829824305fa00ec00f80b10096064200fd0530b2e3eb41f48353003e37fa01dc2810b420a9200fc28106720bf419e81730162024c30c809f0d8d001e000811d05fe001c024807b012e041c01b4007823a0bfc00084b5003e) (ReplayFast.packedGroup 4 0x1c000858b015e029c0238ca7022a02cc35f86bd00fa196475380051eb2001c6fb8027001e000405082451a7e084418085ab00b201940a78515005d004e00384490009003e043808a801b002c0028007075a00ea005c005000e1924003800101a2047c005858b003d002e0038001015e029c65980b6801319240034005801a004400480150032003c00480150222002c004800500290036009800901b9002e00a802b00130054005800d001600740048015002e042403f8089194e35241e84017800e0004010400b8026002c0118017000e00044f18070802f004c011800b000e000400e80d100121224012806f00e603b400b4025869617340878db9194d008e0038001003a0344004802300ee02ec05f84890b9a032425e400b8026007400380010016008c03b8457017d002e00980110032001c000801d01a2009400580c7007a0312012c07301da0624080400b88ae1734087800b0da9007e03f80810112325c01b401d800e009400980270002028c00f80a5187a007403080fe804b001c01380a3003e04f4052400d8b120202004c0110012005401580190012003400a8111000b001c00080050dfa161c0578c1b014d0036006801300120054007c58700cd003606e8009801e002400a8589000e0034000801b00fe009407885cd0d7a)) (q (ReplayFast.packedGroup 1 0x24056400382320006006811f0032003400280070002003c00585270036022405e81e70b1a0d0c001857e801f0034009800b007202d2005c00d0016) (ReplayFast.packedGroup 0 0x41df80048003004400280010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23754 : (runProg 6 (evenMask 217) (s23754,get4 s23754 0) p23754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h84 h91 h96 h108 h116 h117 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have good : Claims4 f s23754 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4546 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5441 u91 91) u96 96) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u44 44),(R Z6843 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3341,Z7712,Z3341,Z3341⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4803 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1058 117),(R Z5549 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2078 u112 112),Z7010,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3615,(R Z7821 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z402 1),(R Z5222 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5665 u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2411,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2411,Z2411⟩,(R Z3947 u112 112)⟩,⟨⟨(R Z597 u108 108),(R Z5338 u124 124),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1698 65),(R Z5806 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7464 u44 44) u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z4331 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4628,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),(R Z5459 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u117 Z1903 117),(R (R Z6870 u44 44) u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3424,(R (R Z7739 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4831 u96 96) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1105,(R (R Z5586 u124 124) u127 127),Z1105,Z1105⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7060,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3707⟩,⟨⟨Z456,Z5249,Z456,Z456⟩,⟨(R Z1366 u28 28),(R (R Z5692 u112 112) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2507,Z7295,Z2507,Z2507⟩,Z4026⟩,⟨⟨(R u14 Z654 14),(R Z5361 u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1749,(R (R Z5842 u112 112) u127 127),Z1749,Z1749⟩,⟨(R u128 (R u120 Z2913 120) 128),(R Z7524 u28 28),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4670 u112 112) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R (R Z5486 u91 91) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z6913 u44 44) u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3503,(R (R Z7761 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z329 71),(R Z4875 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R Z5607 u96 96) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2213 u44 44),Z7122,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3760⟩,⟨⟨Z496,(R Z5275 u124 124),Z496,Z496⟩,⟨(R Z1499 u125 125),(R (R Z5736 u112 112) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u54 Z2573 54),Z7364,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z4236⟩,⟨⟨(R u7 Z723 7),(R Z5390 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z6738 u28 28),Z1765,Z1765⟩,⟨Z3018,(R Z7591 u28 28),Z3018,Z3018⟩,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4770,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5513 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2016 71),Z6973,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3570,Z7784,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z362 71),Z5199,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1212 120),(R (R Z5631 u96 96) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7191,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3859⟩,⟨⟨Z548,(R (R Z5314 u91 91) u96 96),Z548,Z548⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5769 u112 112),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2655,(R (R Z7419 u44 44) u108 108),Z2655,Z2655⟩,Z4291⟩,⟨⟨(R u14 Z771 14),(R Z5421 u91 91),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1813,(R (R Z6789 u44 44) u108 108),Z1813,Z1813⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7646 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4468 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4563 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5445 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1851,Z6848,Z1851,Z1851⟩,⟨Z3355,(R (R Z7719 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4811 u91 91) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R Z5559 u112 112),Z1070,Z1070⟩,⟨(R u57 Z2095 57),(R Z7020 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3620,(R Z7832 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z422 65),(R Z5233 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,Z5674,Z1322,Z1322⟩,⟨Z2417,(R (R Z7261 u44 44) u108 108),Z2417,Z2417⟩,(R Z3992 u91 91)⟩,⟨⟨(R u14 Z609 14),(R Z5342 u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1704 65),(R Z5817 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7475 u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R (R Z4341 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4646 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R (R Z5466 u91 91) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1914 117),(R (R Z6874 u44 44) u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3430,(R Z7743 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z305 7),Z4838,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5590 u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2171,(R Z7072 u28 28),Z2171,Z2171⟩,Z3715⟩,⟨⟨Z470,(R Z5256 u124 124),Z470,Z470⟩,⟨Z1459,(R (R Z5707 u124 124) u127 127),Z1459,Z1459⟩,⟨(R u121 Z2541 121),Z7300,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4042 u124 124)⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z5366 u112 112),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1753,(R Z5855 u124 124),Z1753,Z1753⟩,⟨(R u57 Z2940 57),Z7540,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4393 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4687 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R (R Z5492 u91 91) u112 112) u124 124),Z943,Z943⟩,⟨(R u7 Z1984 7),Z6925,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3521,(R (R Z7766 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z333 71),(R Z4883 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R Z5611 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2234,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2234,Z2234⟩,Z3780⟩,⟨⟨Z515,(R Z5285 u112 112),Z515,Z515⟩,⟨Z1556,(R Z5742 u127 127),Z1556,Z1556⟩,⟨Z2596,Z7383,Z2596,Z2596⟩,(R Z4249 u127 127)⟩,⟨⟨(R u71 Z739 71),(R Z5397 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1776,(R Z6754 u28 28),Z1776,Z1776⟩,⟨(R u57 Z3022 57),Z7599,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4438 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4776,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5519 u96 96) u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2022 71),Z6985,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3579,(R Z7789 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z366 71),(R Z5207 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R (R Z5637 u96 96) u112 112) u127 127),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2339,(R (R Z7198 u44 44) u108 108),Z2339,Z2339⟩,Z3863⟩,⟨⟨Z574,(R Z5318 u91 91),Z574,Z574⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5777 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),(R (R Z7440 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4307 u124 124)⟩,⟨⟨Z778,(R Z5425 u91 91),Z778,Z778⟩,⟨Z1817,Z6806,Z1817,Z1817⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7658 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4584 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5449 u91 91),Z864,Z864⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6852 u44 44) u108 108),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z3375,(R (R Z7727 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z270,Z4815,Z270,Z270⟩,⟨(R u54 Z1080 54),(R Z5566 u112 112),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2117 121),(R (R Z7031 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3645,(R (R Z7839 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z431 65),(R Z5237 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1338 u122 122),(R Z5680 u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7276 u116 116),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z4004⟩,⟨⟨Z641,(R Z5346 u96 96),Z641,Z641⟩,⟨Z1726,Z5823,Z1726,Z1726⟩,⟨Z2843,(R (R Z7485 u44 44) u108 108),Z2843,Z2843⟩,(R Z4349 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4652 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R (R Z5472 u91 91) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u54 Z1940 54),Z6892,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3454,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z320 71),(R Z4847 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R (R Z5597 u96 96) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7076,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3733⟩,⟨⟨Z482,Z5260,Z482,Z482⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5716 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z7323,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4195 u91 91)⟩,⟨⟨(R u7 Z707 7),(R Z5372 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z6713,Z1757,Z1757⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7553 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4400⟩⟩,⟨⟨⟨Z87,(R Z4704 u124 124),Z87,Z87⟩,⟨(R Z969 u91 91),(R (R Z5498 u91 91) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1992 7),Z6938,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3546,Z7771,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z337 7),(R Z4892 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5617 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2238 u108 108),(R (R Z7154 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3825⟩,⟨⟨Z523,(R Z5292 u112 112),Z523,Z523⟩,⟨Z1560,Z5753,Z1560,Z1560⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7387,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z4260⟩,⟨⟨(R u71 Z746 71),(R Z5406 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R Z6762 u116 116),Z1788,Z1788⟩,⟨(R u57 Z3032 57),Z7618,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4783 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1023,Z5526,Z1023,Z1023⟩,⟨Z2041,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2041,Z2041⟩,⟨Z3595,Z7797,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z370 71),(R Z5211 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R (R Z5645 u96 96) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7211 u44 44) u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3875⟩,⟨⟨Z580,(R Z5322 u91 91),Z580,Z580⟩,⟨Z1659,Z5790,Z1659,Z1659⟩,⟨Z2668,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2668,Z2668⟩,(R Z4312 u127 127)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z5431 u91 91) u96 96),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1822,Z6817,Z1822,Z1822⟩,⟨Z3319,(R Z7676 u116 116),Z3319,Z3319⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4598,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),(R Z5455 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,Z6863,Z1893,Z1893⟩,⟨Z3386,(R Z7735 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z292,(R Z4826 u96 96),Z292,Z292⟩,⟨(R u54 Z1089 54),(R Z5575 u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2125 121),Z7047,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3656⟩,⟨⟨(R u14 Z446 14),(R Z5242 u96 96),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R Z1362 u28 28),(R Z5686 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7281 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z4018⟩,⟨⟨(R Z649 u78 78),Z5352,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1741,(R Z5831 u127 127),Z1741,Z1741⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7503,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,(R (R Z4365 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4665 u112 112) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,(R (R Z5480 u91 91) u127 127),Z915,Z915⟩,⟨Z1957,Z6902,Z1957,Z1957⟩,⟨Z3491,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z325 71),(R Z4866 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R (R Z5601 u96 96) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,Z7101,Z2204,Z2204⟩,Z3741⟩,⟨⟨(R Z489 u78 78),(R Z5266 u124 124),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5726,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u54 Z2561 54),(R Z7353 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z4212⟩,⟨⟨(R u7 Z716 7),Z5382,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1761,Z6725,Z1761,Z1761⟩,⟨(R u121 Z2961 121),Z7572,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4730 u124 124) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5509 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1997 7),Z6950,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3564,Z7777,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z342 7),(R Z5195 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5624 u96 96) u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2295,(R (R (R Z7168 u44 44) u108 108) u116 116),Z2295,Z2295⟩,Z3837⟩,⟨⟨(R Z544 u91 91),(R Z5302 u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1579,(R Z5761 u112 112),Z1579,Z1579⟩,⟨Z2623,(R (R Z7407 u44 44) u108 108),Z2623,Z2623⟩,Z4278⟩,⟨⟨Z754,(R (R Z5417 u124 124) u127 127),Z754,Z754⟩,⟨Z1794,Z6773,Z1794,Z1794⟩,⟨(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R (R Z7628 u44 44) u108 108) u116 116),(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R (R Z3069 u91 91) u124 124) u127 127)⟩,(R (R Z4462 u96 96) u124 124)⟩⟩,⟨⟨⟨Z189,(R Z4797 u124 124),Z189,Z189⟩,⟨Z1051,(R Z5540 u124 124),Z1051,Z1051⟩,⟨(R u120 Z2062 120),Z7004,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3610,(R (R Z7808 u44 44) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5215 u91 91) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5657,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2404,Z7232,Z2404,Z2404⟩,Z3883⟩,⟨⟨Z589,Z5331,Z589,Z589⟩,⟨(R u65 Z1689 65),(R Z5797 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2757 117),(R (R Z7457 u44 44) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R (R Z4319 u91 91) u96 96)⟩,⟨⟨(R u1 Z817 1),(R (R Z5435 u91 91) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R Z6839 u28 28),Z1830,Z1830⟩,⟨Z3327,Z7699,Z3327,Z3327⟩,(R Z4510 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4547 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5442 u91 91) u96 96) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1844 u44 44),(R (R (R Z6844 u28 28) u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3351,(R (R Z7714 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4806 u91 91) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1062 117),(R Z5550 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,(R (R Z7012 u44 44) u108 108),Z2083,Z2083⟩,⟨Z3616,(R (R Z7823 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z415 65),Z5223,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5670 u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2412,(R Z7254 u28 28),Z2412,Z2412⟩,(R Z3967 u124 124)⟩,⟨⟨(R Z598 u108 108),(R Z5339 u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1700 65),(R Z5809 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7468,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4642 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R (R Z5462 u91 91) u124 124),Z897,Z897⟩,⟨(R u117 Z1905 117),Z6871,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3425,(R Z7740 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z298 u78 78),(R Z4832 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1114,(R Z5587 u96 96),Z1114,Z1114⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7061,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3708⟩,⟨⟨(R u14 Z457 14),(R Z5251 u112 112),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u84 Z1434 84),(R Z5696 u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2509 57),(R Z7297 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4028⟩,⟨⟨(R u14 Z657 14),(R Z5362 u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1750,(R (R Z5845 u112 112) u124 124),Z1750,Z1750⟩,⟨(R u120 Z2914 120),(R Z7525 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4674,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R (R Z5487 u91 91) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6917,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3505,(R Z7762 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z330 71),(R Z4876 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5608 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2230,(R Z7128 u28 28),Z2230,Z2230⟩,Z3762⟩,⟨⟨Z499,(R Z5276 u127 127),Z499,Z499⟩,⟨Z1553,(R (R Z5737 u112 112) u127 127),Z1553,Z1553⟩,⟨Z2576,(R (R Z7366 u44 44) u108 108),Z2576,Z2576⟩,(R Z4246 u124 124)⟩,⟨⟨(R u7 Z725 7),Z5392,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1768,Z6742,Z1768,Z1768⟩,⟨(R u57 Z3019 57),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4772,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5514 u96 96) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2018 71),Z6976,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3572,(R Z7785 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z363 71),(R Z5201 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5632 u96 96) u112 112),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2332,(R Z7192 u28 28),Z2332,Z2332⟩,Z3860⟩,⟨⟨Z551,(R Z5315 u91 91),Z551,Z551⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z5772 u112 112) u124 124),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2659,Z7428,Z2659,Z2659⟩,Z4292⟩,⟨⟨(R u14 Z772 14),(R Z5422 u91 91),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1814,(R Z6791 u116 116),Z1814,Z1814⟩,⟨Z3231,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3231,Z3231⟩,Z4477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4568,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5446 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,Z6849,Z1857,Z1857⟩,⟨Z3357,Z7720,Z3357,Z3357⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4812 u91 91) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z5560,Z1076,Z1076⟩,⟨(R u57 Z2097 57),Z7021,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3633,(R (R Z7833 u44 44) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z424 65),(R Z5234 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z5675,Z1328,Z1328⟩,⟨Z2438,Z7265,Z2438,Z2438⟩,Z3996⟩,⟨⟨Z625,(R Z5343 u96 96),Z625,Z625⟩,⟨Z1706,(R Z5818 u112 112),Z1706,Z1706⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7477 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4649 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),(R Z5467 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1919,(R (R Z6878 u44 44) u108 108),Z1919,Z1919⟩,⟨Z3446,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z317 7),Z4841,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5592 u96 96),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7073,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3716⟩,⟨⟨Z476,(R Z5257 u127 127),Z476,Z476⟩,⟨Z1461,(R Z5710 u112 112),Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z7301,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4044 u124 124)⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z5367,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1754,(R Z5856 u127 127),Z1754,Z1754⟩,⟨(R u57 Z2941 57),(R (R Z7542 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4395 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4688 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z944 84),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1986 7),Z6926,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3522,(R Z7767 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z334,(R Z4884 u112 112),Z334,Z334⟩,⟨(R u71 Z1171 71),(R Z5612 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2235,Z7139,Z2235,Z2235⟩,Z3782⟩,⟨⟨Z518,Z5286,Z518,Z518⟩,⟨Z1557,(R Z5745 u124 124),Z1557,Z1557⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7384 u44 44) u108 108),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R Z4251 u127 127)⟩,⟨⟨(R u71 Z740 71),(R Z5398 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1777,Z6755,Z1777,Z1777⟩,⟨(R u57 Z3029 57),(R (R Z7601 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4442 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4777 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5520 u96 96) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2023 71),Z6986,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3589,(R (R Z7791 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z367 71),(R Z5208 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5638 u96 96),Z1235,Z1235⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7200 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3864⟩,⟨⟨Z575,(R Z5319 u91 91),Z575,Z575⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5778 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),(R Z7444 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4308 u124 124)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5426 u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1818,Z6809,Z1818,Z1818⟩,⟨(R (R Z3235 u61 61) u64 64),Z7667,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4486 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4586 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R (R Z5452 u91 91) u124 124),Z873,Z873⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6854 u116 116),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z3382,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z285,Z4820,Z285,Z285⟩,⟨Z1082,(R Z5567 u112 112),Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R (R (R Z7032 u44 44) u108 108) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3647,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z436,(R Z5239 u96 96),Z436,Z436⟩,⟨(R (R Z1339 u94 94) u122 122),Z5681,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7278,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z4006⟩,⟨⟨Z644,(R Z5347 u96 96),Z644,Z644⟩,⟨Z1738,(R Z5826 u124 124),Z1738,Z1738⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7491 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4654 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,(R (R Z5474 u91 91) u112 112),Z908,Z908⟩,⟨(R u54 Z1943 54),Z6894,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3456,(R Z7751 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z321 71),(R Z4848 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5598 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z7078 u44 44) u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3735⟩,⟨⟨Z486,(R Z5261 u112 112),Z486,Z486⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5723 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7326,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4206⟩,⟨⟨(R u7 Z710 7),(R Z5375 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,Z6715,Z1758,Z1758⟩,⟨(R u121 Z2955 121),(R (R Z7561 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4404⟩⟩,⟨⟨⟨Z88,(R Z4706 u127 127),Z88,Z88⟩,⟨(R u84 Z997 84),(R (R Z5501 u91 91) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),Z6939,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3547,(R (R Z7772 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z339 7),(R Z4893 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1177,(R (R Z5618 u96 96) u112 112),Z1177,Z1177⟩,⟨(R Z2239 u108 108),(R (R Z7159 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3830⟩,⟨⟨Z526,(R (R Z5296 u112 112) u124 124),Z526,Z526⟩,⟨Z1565,(R Z5754 u112 112),Z1565,Z1565⟩,⟨Z2613,(R (R Z7392 u44 44) u108 108),Z2613,Z2613⟩,(R Z4262 u96 96)⟩,⟨⟨(R u71 Z748 71),(R Z5407 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1790,Z6764,Z1790,Z1790⟩,⟨(R u57 Z3033 57),(R (R Z7619 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4450 u96 96)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4784 u91 91),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1046 u53 53),(R Z5530 u124 124),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2048,(R Z6998 u28 28),Z2048,Z2048⟩,⟨Z3596,(R (R Z7799 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z386,(R Z5212 u91 91),Z386,Z386⟩,⟨(R u57 Z1248 57),(R (R Z5646 u96 96) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2347 u125 125),Z7218,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3880⟩,⟨⟨Z583,(R (R Z5325 u91 91) u124 124),Z583,Z583⟩,⟨(R u1 Z1663 1),Z5791,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R Z7450 u28 28),Z2669,Z2669⟩,(R Z4315 u91 91)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5432 u91 91) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1824,Z6820,Z1824,Z1824⟩,⟨Z3321,(R Z7680 u116 116),Z3321,Z3321⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4614 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z888 u20 20),(R Z5456 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1899,(R (R Z6865 u44 44) u108 108),Z1899,Z1899⟩,⟨Z3388,(R Z7736 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z294 u78 78),(R Z4828 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u54 Z1092 54),(R Z5576 u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u121 Z2126 121),(R (R Z7049 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3663⟩,⟨⟨Z450,(R (R Z5245 u96 96) u124 124),Z450,Z450⟩,⟨(R Z1363 u28 28),(R Z5687 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7282,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z4020⟩,⟨⟨(R Z650 u78 78),Z5354,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1743,(R (R Z5837 u124 124) u127 127),Z1743,Z1743⟩,⟨(R u117 Z2863 117),Z7506,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4666 u112 112) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R (R Z5481 u91 91) u112 112),Z917,Z917⟩,⟨Z1963,Z6906,Z1963,Z1963⟩,⟨Z3498,(R Z7756 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z326 71),Z4868,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5602 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z7112,Z2207,Z2207⟩,Z3756⟩,⟨⟨(R Z491 u78 78),(R Z5267 u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5730 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u54 Z2566 54),(R Z7356 u28 28),(R u54 Z2566 54),(R u54 Z2566 54)⟩,(R Z4226 u112 112)⟩,⟨⟨(R u7 Z719 7),(R Z5383 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1762,(R (R Z6727 u44 44) u108 108),Z1762,Z1762⟩,⟨(R u121 Z2962 121),Z7582,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4417 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4731 u124 124) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5510 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2007 71),Z6953,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3566,(R (R Z7778 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z343 7),Z5196,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1206 u56 56),(R (R Z5625 u96 96) u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2308,Z7173,Z2308,Z2308⟩,Z3840⟩,⟨⟨(R Z545 u91 91),(R Z5305 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5766 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2629,(R Z7413 u28 28),Z2629,Z2629⟩,(R Z4285 u112 112)⟩,⟨⟨Z758,(R (R Z5418 u91 91) u96 96),Z758,Z758⟩,⟨Z1797,(R Z6783 u28 28),Z1797,Z1797⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7634,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R (R Z4463 u96 96) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z4798 u127 127),Z194,Z194⟩,⟨(R u117 Z1053 117),(R Z5541 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u120 Z2068 120),(R (R Z7005 u44 44) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3611,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z396 1),(R Z5216 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R Z5661 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2406,Z7242,Z2406,Z2406⟩,Z3885⟩,⟨⟨Z593,(R Z5333 u112 112),Z593,Z593⟩,⟨(R u65 Z1692 65),(R (R Z5800 u112 112) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2758 117),(R Z7459 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R (R Z4320 u91 91) u96 96)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5436 u91 91) u96 96) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z6840 u28 28),Z1831,Z1831⟩,⟨Z3333,(R (R Z7701 u44 44) u108 108),Z3333,Z3333⟩,Z4518⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4554,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5443 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R Z6845 u28 28),Z1845,Z1845⟩,⟨Z3352,(R Z7716 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4807 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5557 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2086 57),Z7016,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3618,(R (R Z7827 u44 44) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z418 65),Z5224,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5672,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2413,Z7258,Z2413,Z2413⟩,(R Z3989 u91 91)⟩,⟨⟨Z599,(R Z5340 u96 96),Z599,Z599⟩,⟨(R u65 Z1701 65),(R Z5810 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7470 u44 44) u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4643 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R (R Z5463 u91 91) u127 127),Z899,Z899⟩,⟨(R u117 Z1909 117),(R Z6872 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z3427,(R Z7741 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4836 u96 96) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5588 u96 96),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7062,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3710⟩,⟨⟨(R u14 Z459 14),Z5252,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5697 u127 127),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u121 Z2535 121),Z7298,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4030⟩,⟨⟨(R u14 Z663 14),Z5363,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1751,(R (R Z5846 u112 112) u127 127),Z1751,Z1751⟩,⟨(R u128 (R u120 Z2924 120) 128),Z7533,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4676,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R (R Z5488 u91 91) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6923,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3517,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z331 71),(R Z4881 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5609 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2232,(R Z7130 u28 28),Z2232,Z2232⟩,Z3763⟩,⟨⟨Z503,(R Z5283 u124 124),Z503,Z503⟩,⟨Z1554,Z5738,Z1554,Z1554⟩,⟨(R u54 Z2579 54),Z7371,(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z4247 u124 124)⟩,⟨⟨(R u71 Z733 71),(R Z5395 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1771,(R (R Z6744 u44 44) u108 108),Z1771,Z1771⟩,⟨(R u57 Z3020 57),(R Z7594 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4434 u96 96)⟩⟩,⟨⟨⟨Z141,Z4773,Z141,Z141⟩,⟨(R u84 Z1017 84),(R Z5515 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2019 71),(R (R Z6978 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3574,Z7786,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z364 71),Z5202,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5633 u96 96) u112 112),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2334,Z7193,Z2334,Z2334⟩,Z3861⟩,⟨⟨Z557,(R Z5316 u91 91),Z557,Z557⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5773 u112 112) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2660 u116 116),Z7435,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4296⟩,⟨⟨(R u14 Z774 14),(R Z5423 u91 91),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1815,Z6800,Z1815,Z1815⟩,⟨(R (R Z3232 u61 61) u64 64),Z7654,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5447 u91 91) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1866 u108 108),Z6850,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3359,(R Z7721 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z247,(R Z4813 u96 96),Z247,Z247⟩,⟨Z1077,(R Z5564 u124 124),Z1077,Z1077⟩,⟨(R u121 Z2112 121),(R (R Z7023 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3642,(R (R Z7837 u44 44) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z427 65),(R Z5235 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5678 u124 124),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2440,Z7272,Z2440,Z2440⟩,(R Z3998 u96 96)⟩,⟨⟨Z637,(R Z5344 u96 96),Z637,Z637⟩,⟨Z1712,(R (R Z5821 u112 112) u124 124),Z1712,Z1712⟩,⟨Z2825,(R (R Z7483 u44 44) u108 108),Z2825,Z2825⟩,(R Z4347 u91 91)⟩⟩,⟨⟨⟨Z35,(R Z4650 u112 112),Z35,Z35⟩,⟨(R u84 Z904 84),(R Z5468 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,(R (R (R Z6879 u44 44) u108 108) u116 116),Z1924,Z1924⟩,⟨Z3451,(R Z7748 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z318 71),(R Z4842 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5593 u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7074,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3719⟩,⟨⟨Z480,Z5258,Z480,Z480⟩,⟨(R (R Z1469 u30 30) u61 61),Z5711,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7303 u44 44) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z4046 u127 127)⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z5368,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1755,(R (R Z5862 u124 124) u127 127),Z1755,Z1755⟩,⟨(R u57 Z2946 57),Z7546,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4702 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R Z5494 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1987 7),(R (R Z6928 u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3524,Z7769,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4887 u112 112) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R Z5615 u96 96) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2236 u108 108),(R (R Z7141 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3823⟩,⟨⟨Z519,(R Z5290 u124 124),Z519,Z519⟩,⟨Z1558,(R Z5746 u127 127),Z1558,Z1558⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7385,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R Z4255 u91 91)⟩,⟨⟨(R u71 Z742 71),(R (R Z5401 u112 112) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1779,Z6758,Z1779,Z1779⟩,⟨(R u57 Z3030 57),Z7612,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4446 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4778,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5523,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2030,(R Z6992 u28 28),Z2030,Z2030⟩,⟨Z3591,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5209 u91 91) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R (R Z5641 u96 96) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7205 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3866⟩,⟨⟨Z577,(R (R Z5320 u91 91) u112 112),Z577,Z577⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5781 u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2664 u116 116),(R Z7446 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4309 u127 127)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5429 u91 91) u124 124),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1819,Z6811,Z1819,Z1819⟩,⟨Z3317,Z7673,Z3317,Z3317⟩,(R Z4488 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4590,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R (R Z5453 u91 91) u127 127),Z882,Z882⟩,⟨(R (R Z1870 u108 108) u116 116),Z6857,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z3384,(R (R Z7729 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z286,(R Z4824 u124 124),Z286,Z286⟩,⟨(R u54 Z1086 54),(R (R Z5570 u112 112) u124 124),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u121 Z2121 121),(R (R Z7033 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3649,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z440,(R (R Z5240 u96 96) u112 112),Z440,Z440⟩,⟨(R (R Z1340 u94 94) u122 122),Z5682,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R Z7279 u44 44) u108 108),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z4010⟩,⟨⟨(R Z646 u78 78),(R (R Z5350 u96 96) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1739,(R Z5827 u127 127),Z1739,Z1739⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7492,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,(R (R Z4362 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4655 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z909,(R Z5475 u91 91),Z909,Z909⟩,⟨Z1951,Z6895,Z1951,Z1951⟩,⟨Z3458,(R (R Z7752 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z322 71),Z4853,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5599 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,(R Z7080 u116 116),Z2189,Z2189⟩,Z3737⟩,⟨⟨(R Z487 u78 78),Z5262,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1487,(R Z5724 u127 127),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7337,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4208⟩,⟨⟨(R u7 Z713 7),(R Z5380 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1759,Z6716,Z1759,Z1759⟩,⟨(R u121 Z2956 121),(R (R Z7563 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4413 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4707 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5502 u91 91) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1995 7),Z6940,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3550,(R Z7774 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4903 u124 124) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R Z5619 u96 96),Z1182,Z1182⟩,⟨(R Z2240 u108 108),Z7160,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3833⟩,⟨⟨(R Z540 u91 91),(R (R Z5297 u112 112) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1566,Z5755,Z1566,Z1566⟩,⟨Z2619,Z7402,Z2619,Z2619⟩,(R Z4263 u96 96)⟩,⟨⟨(R u71 Z749 71),(R Z5410 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z6766,Z1791,Z1791⟩,⟨(R u57 Z3034 57),Z7620,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4786 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1047 u53 53),(R Z5531 u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z2053 u56 56),Z7002,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3608,Z7802,Z3608,Z3608⟩⟩,⟨⟨Z387,(R Z5213 u91 91),Z387,Z387⟩,⟨(R u121 Z1268 121),(R (R (R Z5652 u96 96) u124 124) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2401,Z7221,Z2401,Z2401⟩,Z3881⟩,⟨⟨Z584,(R (R Z5326 u91 91) u127 127),Z584,Z584⟩,⟨(R u1 Z1672 1),(R Z5794 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,Z7454,Z2674,Z2674⟩,(R Z4316 u91 91)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5433 u91 91) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1825,Z6823,Z1825,Z1825⟩,⟨Z3323,(R Z7691 u28 28),Z3323,Z3323⟩,(R Z4506 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4618 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),(R (R Z5457 u91 91) u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u117 Z1900 117),Z6868,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3390,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z295 u78 78),(R Z4829 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u54 Z1095 54),(R Z5579 u124 124),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u121 Z2128 121),(R Z7051 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3670⟩,⟨⟨(R u14 Z452 14),(R (R Z5246 u96 96) u127 127),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R Z1364 u28 28),(R Z5688 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7287 u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R Z4022 u112 112)⟩,⟨⟨Z651,Z5357,Z651,Z651⟩,⟨Z1744,(R Z5838 u112 112),Z1744,Z1744⟩,⟨(R u117 Z2864 117),Z7513,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R Z4367 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4667 u112 112) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,(R Z5482 u91 91),Z932,Z932⟩,⟨(R (R Z1971 u110 110) u118 118),Z6910,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3500,(R (R Z7757 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z327 71),(R Z4869 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5603 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2210 u44 44),(R (R Z7114 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3758⟩,⟨⟨(R Z492 u78 78),(R Z5270 u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5731 u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u54 Z2567 54),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R Z4227 u112 112)⟩,⟨⟨(R u7 Z720 7),(R Z5388 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,Z6732,Z1763,Z1763⟩,⟨(R u121 Z2963 121),(R Z7586 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4732 u124 124) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5511 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2010 71),Z6962,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3568,Z7782,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z344 7),Z5197,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5626 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7179,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3854⟩,⟨⟨Z546,(R (R Z5312 u124 124) u127 127),Z546,Z546⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5767 u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2632,Z7414,Z2632,Z2632⟩,(R Z4286 u112 112)⟩,⟨⟨(R u14 Z761 14),(R Z5419 u91 91),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1799,Z6784,Z1799,Z1799⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7637,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4464 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4799 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z5544 u112 112),Z1054,Z1054⟩,⟨(R u120 Z2072 120),(R Z7007 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3613,(R (R Z7814 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5220 u91 91) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5662 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2407,(R (R Z7244 u44 44) u108 108),Z2407,Z2407⟩,Z3886⟩,⟨⟨(R Z594 u108 108),Z5334,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1694 65),Z5802,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2761 117),Z7460,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4322 u91 91)⟩,⟨⟨(R u1 Z825 1),(R (R Z5437 u91 91) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1834,(R Z6841 u28 28),Z1834,Z1834⟩,⟨Z3337,(R Z7703 u116 116),Z3337,Z3337⟩,(R Z4526 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4562 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R Z5444 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,(R (R Z6846 u28 28) u116 116),Z1848,Z1848⟩,⟨Z3353,Z7718,Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4808 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5558 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2089 57),(R (R Z7018 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3619,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z421 65),(R Z5228 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R Z5673 u112 112),Z1317,Z1317⟩,⟨Z2415,Z7259,Z2415,Z2415⟩,(R Z3990 u91 91)⟩,⟨⟨(R u14 Z602 14),(R Z5341 u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u65 Z1703 65),(R (R Z5816 u124 124) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7474,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4644 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R Z5465 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u117 Z1911 117),Z6873,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3428,(R Z7742 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4837 u96 96) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),(R Z5589 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7064 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3713⟩,⟨⟨Z469,Z5253,Z469,Z469⟩,⟨Z1447,(R Z5701 u127 127),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7299,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4032⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z5364,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1752,(R (R (R Z5852 u112 112) u124 124) u127 127),Z1752,Z1752⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7535 u44 44) u108 108),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4686 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R (R Z5489 u91 91) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1977,Z6924,Z1977,Z1977⟩,⟨Z3519,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z332 71),(R Z4882 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5610 u96 96) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2233,(R Z7131 u28 28),Z2233,Z2233⟩,Z3776⟩,⟨⟨Z514,(R Z5284 u127 127),Z514,Z514⟩,⟨Z1555,(R Z5741 u124 124),Z1555,Z1555⟩,⟨(R Z2584 u58 58),Z7377,(R Z2584 u58 58),(R Z2584 u58 58)⟩,(R Z4248 u124 124)⟩,⟨⟨(R u71 Z736 71),(R Z5396 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R Z6746 u116 116),Z1773,Z1773⟩,⟨(R u57 Z3021 57),Z7598,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4436 u96 96)⟩⟩,⟨⟨⟨Z156,Z4774,Z156,Z156⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5516 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2021 71),Z6983,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3575,(R (R Z7787 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z365 71),(R Z5206 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2336,Z7196,Z2336,Z2336⟩,Z3862⟩,⟨⟨Z573,(R Z5317 u91 91),Z573,Z573⟩,⟨Z1614,Z5774,Z1614,Z1614⟩,⟨(R Z2661 u116 116),Z7438,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4306 u124 124)⟩,⟨⟨Z777,(R (R Z5424 u91 91) u112 112),Z777,Z777⟩,⟨Z1816,(R (R Z6802 u44 44) u108 108),Z1816,Z1816⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7656 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4582 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z5448 u91 91),Z859,Z859⟩,⟨(R Z1867 u116 116),Z6851,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3373,(R Z7725 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u14 Z267 14),Z4814,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1079,(R Z5565 u127 127),Z1079,Z1079⟩,⟨(R u121 Z2115 121),(R Z7029 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3644,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z430 65),(R Z5236 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5679 u127 127),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2448 u112 112) u127 127),(R (R Z7274 u44 44) u108 108),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z4002⟩,⟨⟨Z638,(R (R Z5345 u96 96) u112 112),Z638,Z638⟩,⟨Z1723,(R (R Z5822 u112 112) u127 127),Z1723,Z1723⟩,⟨Z2842,(R (R (R Z7484 u44 44) u108 108) u116 116),Z2842,Z2842⟩,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4651 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),(R (R Z5471 u91 91) u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1928,(R (R Z6880 u44 44) u108 108),Z1928,Z1928⟩,⟨Z3452,(R Z7749 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z319 71),Z4843,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z5596 u96 96) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7075,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3724⟩,⟨⟨Z481,Z5259,Z481,Z481⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5715 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z7314,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4048 u127 127)⟩,⟨⟨Z705,(R Z5371 u124 124),Z705,Z705⟩,⟨Z1756,(R (R Z5868 u124 124) u127 127),Z1756,Z1756⟩,⟨(R u57 Z2947 57),(R (R Z7548 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4399⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4703 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),(R (R Z5497 u91 91) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1990 7),Z6937,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3545,Z7770,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4888 u112 112) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5616 u96 96) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2237 u108 108),Z7152,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3824⟩,⟨⟨Z520,(R Z5291 u127 127),Z520,Z520⟩,⟨Z1559,(R (R Z5752 u124 124) u127 127),Z1559,Z1559⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7386 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4259⟩,⟨⟨(R u71 Z745 71),(R (R Z5402 u112 112) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1782,(R (R Z6760 u44 44) u108 108),Z1782,Z1782⟩,⟨(R u57 Z3031 57),(R (R Z7614 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4782 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5525 u112 112),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2035,(R Z6995 u28 28),Z2035,Z2035⟩,⟨Z3593,(R (R Z7793 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z369 71),(R Z5210 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),(R (R Z5642 u96 96) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7209,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3868⟩,⟨⟨Z578,(R Z5321 u91 91),Z578,Z578⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5788 u124 124) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z7447 u28 28),Z2665,Z2665⟩,(R Z4310 u127 127)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z5430 u91 91) u127 127),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1821,(R (R Z6814 u44 44) u108 108),Z1821,Z1821⟩,⟨Z3318,(R (R Z7674 u44 44) u108 108),Z3318,Z3318⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4594 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),(R Z5454 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,(R (R Z6859 u44 44) u108 108),Z1871,Z1871⟩,⟨Z3385,(R Z7734 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z289,(R Z4825 u127 127),Z289,Z289⟩,⟨Z1088,(R (R Z5571 u112 112) u127 127),Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R Z7043 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3651,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u14 Z441 14),(R Z5241 u96 96),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1358,(R Z5685 u124 124),Z1358,Z1358⟩,⟨Z2463,Z7280,Z2463,Z2463⟩,Z4014⟩,⟨⟨(R Z647 u78 78),(R (R Z5351 u96 96) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1740,(R Z5830 u124 124),Z1740,Z1740⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7495,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,(R (R Z4364 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4656 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,(R (R Z5479 u91 91) u124 124),Z910,Z910⟩,⟨Z1954,(R (R Z6897 u44 44) u108 108),Z1954,Z1954⟩,⟨Z3489,(R Z7754 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z324 71),(R Z4857 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5600 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2202,Z7089,Z2202,Z2202⟩,Z3739⟩,⟨⟨(R Z488 u78 78),Z5263,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1490,(R Z5725 u112 112),Z1490,Z1490⟩,⟨Z2560,Z7347,Z2560,Z2560⟩,Z4210⟩,⟨⟨(R u7 Z714 7),(R Z5381 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1760,Z6722,Z1760,Z1760⟩,⟨(R u121 Z2957 121),Z7569,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4708 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),(R (R (R Z5508 u91 91) u124 124) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1996 7),(R (R Z6942 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3563,Z7776,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z341 7),(R Z5193 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),(R (R Z5623 u96 96) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2241,(R (R Z7167 u44 44) u108 108),Z2241,Z2241⟩,Z3835⟩,⟨⟨(R Z543 u91 91),(R Z5301 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1574,(R Z5759 u124 124),Z1574,Z1574⟩,⟨Z2620,Z7405,Z2620,Z2620⟩,Z4275⟩,⟨⟨(R u71 Z751 71),(R Z5411 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1793,Z6770,Z1793,Z1793⟩,⟨(R u121 Z3058 121),(R (R Z7627 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4452 u96 96)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4792 u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1049 u53 53),(R Z5535 u112 112),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u120 Z2059 120),Z7003,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3609,(R (R Z7804 u44 44) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z389 1),(R Z5214 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5654,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2402,(R (R Z7223 u44 44) u108 108),Z2402,Z2402⟩,Z3882⟩,⟨⟨Z586,(R Z5327 u96 96),Z586,Z586⟩,⟨(R u1 Z1674 1),(R Z5796 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2680,Z7455,Z2680,Z2680⟩,(R (R Z4318 u91 91) u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R Z5434 u91 91) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1828,(R (R Z6835 u44 44) u108 108),Z1828,Z1828⟩,⟨Z3326,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3326,Z3326⟩,(R Z4508 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4622 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),(R Z5458 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1902,Z6869,Z1902,Z1902⟩,⟨Z3422,(R Z7738 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z296,(R Z4830 u96 96),Z296,Z296⟩,⟨Z1103,(R Z5580 u127 127),Z1103,Z1103⟩,⟨Z2136,Z7059,Z2136,Z2136⟩,Z3689⟩,⟨⟨(R u14 Z453 14),Z5247,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1365 u28 28),(R (R Z5691 u112 112) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z7288 u44 44) u108 108) u116 116),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,(R Z4024 u112 112)⟩,⟨⟨(R u14 Z653 14),Z5358,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1746,(R (R Z5841 u112 112) u124 124),Z1746,Z1746⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z7522 u28 28),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩,(R (R Z4368 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4668 u112 112) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R Z5483 u91 91),Z935,Z935⟩,⟨(R Z1973 u118 118),Z6911,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3501,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z328 71),(R Z4874 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z5606 u96 96) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2212 u44 44),(R Z7118 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3759⟩,⟨⟨Z493,Z5271,Z493,Z493⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5732 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u54 Z2572 54),Z7363,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z4232⟩,⟨⟨(R u7 Z722 7),(R Z5389 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1764,Z6733,Z1764,Z1764⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7588 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4769 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5512 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2012 71),Z6965,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3569,(R (R Z7783 u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z361 71),Z5198,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R (R Z5630 u96 96) u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7182,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3858⟩,⟨⟨Z547,(R Z5313 u91 91),Z547,Z547⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5768 u112 112),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2633,Z7417,Z2633,Z2633⟩,(R Z4287 u112 112)⟩,⟨⟨(R u14 Z770 14),(R Z5420 u91 91),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1802,Z6787,Z1802,Z1802⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7643 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4466 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4800 u91 91) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1056 117),Z5545,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u120 Z2075 120),Z7009,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3614,(R (R Z7819 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z5221 u91 91) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1288,Z5663,Z1288,Z1288⟩,⟨Z2409,(R Z7251 u28 28),Z2409,Z2409⟩,Z3939⟩,⟨⟨(R Z595 u108 108),Z5335,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1695 65),(R Z5805 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7462,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,(R Z4327 u91 91)⟩,⟨⟨(R u1 Z827 1),(R (R Z5438 u91 91) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1837,(R Z6842 u28 28),Z1837,Z1837⟩,⟨Z3339,(R (R Z7708 u44 44) u108 108),Z3339,Z3339⟩,Z4532⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23754 ok23754)
