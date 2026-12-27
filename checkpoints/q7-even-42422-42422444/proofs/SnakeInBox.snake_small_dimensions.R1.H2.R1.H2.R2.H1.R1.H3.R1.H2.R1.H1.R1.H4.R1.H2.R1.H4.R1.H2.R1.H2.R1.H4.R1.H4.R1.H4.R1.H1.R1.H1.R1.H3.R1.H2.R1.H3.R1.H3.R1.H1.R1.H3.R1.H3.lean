import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s27212 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819749699509993516) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 8043591158634331406380) (lf 55528894275589) (lf 55528894275589)) (node (lf 6778691653) (lf 1144030862041235540) (lf 6778691653) (lf 6778691653)) (node (lf 13355938164155175485482) (lf 101164197412872) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1155085) (lf 963872584167505978) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1116987273641803820) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960038027460) (lf 134699301863432) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130775) (lf 7453223280784909303834) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268876947) (lf 1144031961552699403) (lf 10268876947) (lf 10268876947)) (node (lf 12282388627) (lf 8043744286519220420662) (lf 12282388627) (lf 12282388627)) (node (lf 712789) (lf 138001058627616) (lf 712789) (lf 712789)) (node (lf 3195149) (lf 108858631127110) (lf 3195149) (lf 3195149))) (node (node (lf 14698373275) (lf 6863008534118911098904) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 8412679173491640680512) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699579599) (lf 138001460822078) (lf 140202699579599) (lf 140202699579599)) (lf 3391835))) (node (node (node (lf 1204359) (lf 94565113888775) (lf 1204359) (lf 1204359)) (node (lf 125905692565637) (lf 837764095804915756) (lf 125905692565637) (lf 125905692565637)) (node (lf 6912794691) (lf 1008926170412744794) (lf 6912794691) (lf 6912794691)) (node (lf 17114718415) (lf 7453160222693544607756) (lf 17114718415) (lf 17114718415))) (node (node (lf 647179) (lf 963875879145439243) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 9150539922645040398388) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1103489670241091596) (lf 14966972619) (lf 14966972619)) (node (lf 2089211) (lf 7305766421785276301338) (lf 2089211) (lf 2089211))) (node (node (lf 7822230218758660702340) (lf 1035951066443415563) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307581975) (lf 1144014369366818870) (lf 34638307581975) (lf 34638307581975)) (node (lf 794649) (lf 134701181108260) (lf 794649) (lf 794649)) (lf 3195163)) (node (node (lf 14832279693) (lf 9371783742546483036184) (lf 14832279693) (lf 14832279693)) (node (lf 35738356244535) (lf 1035933474525855808) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589668512) (lf 1130534361642156102) (lf 140752589668512) (lf 140752589668512)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 981883684142137396) (lf 9463472261) (lf 9463472261)) (node (lf 12416589991) (lf 918828889097732140) (lf 12416589991) (lf 12416589991)) (node (lf 860231) (lf 9372063005305799114848) (lf 860231) (lf 860231)) (node (lf 2056437) (lf 7453250294686092181516) (lf 2056437) (lf 2056437))) (node (node (lf 3288473613) (lf 981896878281670732) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 9150611980239078457396) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1130512368053829652) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 7305766428382346068006) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963870385950048390) (lf 126453166194790) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 8265105217603160948794) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029609626) (lf 1130507971483648042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260715)) (node (node (lf 6375858207) (lf 8043735262827291246616) (lf 6375858207) (lf 6375858207)) (node (lf 1144019871287656622) (lf 8412724216084984234060) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047258149) (lf 7010393326728413020168) (lf 7047258149) (lf 7047258149)) (lf 3408255))) (node (node (node (lf 1368199) (lf 981884783653765174) (lf 1368199) (lf 1368199)) (node (lf 58827831894059) (lf 9371909854331165917228) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 1103472077786349576) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 909804095912099852) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1026937272601968724) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 8486367065097252634678) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653250196) (lf 1130493676758532122) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2105569) (lf 891813893100847152) (lf 2105569) (lf 2105569))) (node (node (lf 101715094446217) (lf 7822194189957278826520) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622837) (lf 1144016568390074426) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 134702926594110) (lf 69825498701911) (lf 69825498701911)) (lf 3522875)) (node (node (lf 2617548835) (lf 981868288764755992) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595480224) (lf 9371909876321398472788) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526599) (lf 6494001586253917896712) (lf 131407143526599) (lf 131407143526599)) (lf 963853892469833752)))) (node (node (node (node (lf 286731) (lf 918828891312324652) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 6863008545114027376684) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 9371927891819419615318) (lf 125908377182403) (lf 125908377182403)) (node (lf 827469) (lf 7305793433487435923464) (lf 827469) (lf 827469))) (node (node (lf 9887797121270128132100) (lf 1026922976333217803) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318390292621) (lf 7084387492795500675124) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 137997836943368) (lf 1695823) (lf 1695823)) (node (lf 17114783927) (lf 6494019610548032061466) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295408787) (lf 1008926172627337306) (lf 14295408787) (lf 14295408787)) (node (lf 1482805) (lf 9371909859828724056118) (lf 1482805) (lf 1482805)) (node (lf 8120967255) (lf 1130525562998865952) (lf 8120967255) (lf 8120967255)) (lf 3211535)) (node (node (lf 10805797005) (lf 7896026202248525037592) (lf 10805797005) (lf 10805797005)) (node (lf 9224227823600260169882) (lf 8265123235300205346880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144037465621446862) (lf 134703328395332) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3277151))) (node (node (node (lf 1335435) (lf 1116987274916986924) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 7896071249239915102252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023109831) (lf 9371972930014716657754) (lf 127008023109831) (lf 127008023109831)) (node (lf 17248936113) (lf 7010456379322219577356) (lf 17248936113) (lf 17248936113))) (node (node (lf 1187975) (lf 1008911876090232843) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 963869283418030132) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 134699570298892) (lf 16040845519) (lf 16040845519)) (node (lf 2056413) (lf 101165808025632) (lf 2056413) (lf 2056413))) (node (node (lf 84022336846697872777953286) (lf 1117015860944044043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091763) (lf 8412580091001303466042) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 138001058676774) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 990895282853200012) (lf 8265006119719660945432) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 69823216705583) (lf 9372062987713613070400) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181475939) (lf 1130534361910591562) (lf 7181475939) (lf 7181475939)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 98965375500340) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 8043735273822407524396) (lf 11879620745) (lf 11879620745)) (node (lf 7047094341) (lf 1117018059967381604) (lf 7047094341) (lf 7047094341)) (node (lf 2056439) (lf 7010555458514021908492) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 1035940071326973963) (lf 5435957257) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 9372062981116543303732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 1130493676490096662) (lf 14430134419) (lf 14430134419)) (node (lf 9445881521099734106334) (lf 8781559997477323096102) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1677910037) (lf 136347495776267) (lf 1677910037) (lf 1677910037)) (node (lf 12416639157) (lf 8412697184591615311930) (lf 12416639157) (lf 12416639157)) (node (lf 14832853205) (lf 1130514568553513002) (lf 14832853205) (lf 14832853205)) (lf 3244337)) (node (node (lf 10625612834976808763408) (lf 954846691000483864) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926223028272) (lf 1026932872340865100) (lf 175926223028272) (lf 175926223028272)) (node (lf 134155788370116) (lf 7305586267904576503816) (lf 134155788370116) (lf 134155788370116)) (lf 3539327))) (node (node (node (lf 9731907717) (lf 1035927979182309430) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 9150566939844758159404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 1103475376321282056) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523817079) (lf 8781650055176219508748) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570224147) (lf 1117009263874179083) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 7896125297933001785398) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 138001058578458) (lf 5839052823) (lf 5839052823)) (node (lf 3195139) (lf 999903583229689918) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635278484) (lf 8486276976612030644248) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622809) (lf 8265060184905422045248) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 134703463465030) (lf 69825364418591) (lf 69825364418591)) (lf 3440961)) (node (node (lf 11476967587) (lf 9150593950447406153752) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 9371927890719907987540) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 7453232278088559411208) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1008889888743620632)))) (node (node (node (node (lf 548899) (lf 981879282806915079) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 8043600165833586163756) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 9150593984532266614870) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324327) (lf 891787498379329544) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11610988677) (lf 102263910383674) (lf 11610988677) (lf 11610988677)) (node (lf 792728653582860428) (lf 7822338320538517733428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 1130485979237498892) (lf 7449747535) (lf 7449747535)) (node (lf 9372063017957162926262) (lf 765696604417376282) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14295441557) (lf 119856096428122) (lf 14295441557) (lf 14295441557)) (node (lf 101716973625493) (lf 9371927874227233570870) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120885273) (lf 134702523777060) (lf 8120885273) (lf 8120885273)) (lf 3178773)) (node (node (lf 12684845205) (lf 9371765728147973521432) (lf 12684845205) (lf 12684845205)) (node (lf 1548475) (lf 9371927879724791709760) (lf 1548475) (lf 1548475)) (node (lf 6510338081) (lf 1130534361507938372) (lf 6510338081) (lf 6510338081)) (lf 3359079))) (node (node (node (lf 1597603) (lf 819754097556504628) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 864785693569187884) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575865442438) (lf 1144034160576118874) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 17181819056) (lf 6272613637970259607564) (lf 17181819056) (lf 17181819056))) (node (node (lf 1695883) (lf 105560230330375) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 8412697181293080428596) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1130485979774369812) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 7010555471708161441828) (lf 2105533) (lf 2105533))) (node (node (lf 100615582834835) (lf 1035953265466703883) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505339063) (lf 7822338323837052616762) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558295504352788506) (lf 1130512369261789222) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227941)) (node (node (lf 2214846487) (lf 9150449835259330035736) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 9150539935839179931724) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 138004682096720) (lf 15504023779) (lf 15504023779)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 1144013270727770164) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 954857686116761644) (lf 96768164659336) (lf 96768164659336)) (node (lf 7046995977) (lf 1144040757645885542) (lf 7046995977) (lf 7046995977)) (node (lf 2056419) (lf 909828289194442764) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 1117004865827602443) (lf 9731940489) (lf 9731940489)) (node (lf 12953460911) (lf 8043618185729653817398) (lf 12953460911) (lf 12953460911)) (node (lf 5704933397) (lf 138001058545686) (lf 5704933397) (lf 5704933397)) (node (lf 9408965512754617893054) (lf 101166479114282) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18143619751945) (lf 139647305891946) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719513) (lf 8412724206189379584058) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305037) (lf 138000118644778) (lf 15101305037) (lf 15101305037)) (lf 3506485)) (node (node (lf 15100813465) (lf 8265105198911463276568) (lf 15100813465) (lf 15100813465)) (node (lf 106115691389105) (lf 9150621000632472748108) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 7010456377123196321800) (lf 1892455) (lf 1892455)) (lf 810731505138958360))) (node (node (node (lf 106507) (lf 1144014369366392843) (lf 106507) (lf 106507)) (node (lf 783720904639398026) (lf 9150593961442522431532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 138001058430984) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800679) (lf 8191120063133374562326) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 1008923973604081750) (lf 10403111059) (lf 10403111059)) (node (lf 3959840803) (lf 9371864823832450269238) (lf 3959840803) (lf 3959840803)) (node (lf 135804653068439) (lf 1130514567479771162) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293443) (lf 111063023288394) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 7084360455804573614104) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 9371864829330008408128) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195735) (lf 16845832272) (lf 123710025195735) (lf 123710025195735)) (lf 3227975)) (node (node (lf 12013854883) (lf 9150611964845915668504) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 9371954912317672259668) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7010528434717234380808) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 83569997447179)))) (node (node (node (node (lf 1204357) (lf 1026915279751708683) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 9371765739143089799212) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276495052932) (lf 9371972927815693402198) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503584176538449985582) (lf 74773770665992) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7527046280383705464964) (lf 1144016569262653498) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 7896161325630509187124) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 1130496974353940492) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284664) (lf 855785094605422618) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12147925125) (lf 1144034160575987723) (lf 12147925125) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 1026920777712959542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 991317) (lf 1103490771363348516) (lf 991317) (lf 991317)) (lf 3227927)) (node (node (lf 10805747853) (lf 8264979098121896673304) (lf 10805747853) (lf 10805747853)) (node (lf 12685058221) (lf 8486529200181396406336) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 1130525565549002822) (lf 140752589668572) (lf 140752589668572)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 864790093830291508) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 8043699245025388494892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4765294601) (lf 9150612004428334268512) (lf 4765294601) (lf 4765294601)) (node (lf 811059) (lf 8191102043237306908684) (lf 811059) (lf 811059))) (node (node (lf 927837190414745734) (lf 1144019866924613643) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12819226795) (lf 9150593965840568942644) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 1130496974890811412) (lf 5839151171) (lf 5839151171)) (node (lf 1153058959936684220) (lf 8781415882289246978086) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 819738705199775878) (lf 1117018059967332363) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135801968320663) (lf 8043735281518988918842) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 1103512761730449446) (lf 122610245001371) (lf 122610245001371)) (lf 3260711)) (node (node (lf 4228112411) (lf 8265060162915189489688) (lf 4228112411) (lf 4228112411)) (node (lf 140200551833775) (lf 8412697194487219961932) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007331) (lf 6124949611188743929864) (lf 15504007331) (lf 15504007331)) (lf 3219847))) (node (node (node (lf 319495) (lf 864791193341919286) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 8412679162496524402732) (lf 1400875) (lf 1400875)) (node (lf 860169) (lf 1130484879457419272) (lf 860169) (lf 860169)) (node (lf 1859763) (lf 8781505939988143390732) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 963886877818667092) (lf 11879456905) (lf 11879456905)) (node (lf 11879686289) (lf 7527136373262611120182) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364932) (lf 137998776270870) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249067201) (lf 8781505956480817807402) (lf 17249067201) (lf 17249067201))) (node (node (lf 88520954929289) (lf 6715389545532692463640) (lf 88520954929289) (lf 88520954929289)) (node (lf 136901614297241) (lf 9150611983537613340730) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810637) (lf 1130512369932877872) (lf 1810637) (lf 1810637)) (lf 3359035)) (node (node (lf 123705863905425) (lf 9371909843336049639448) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197695649) (lf 8265105231896812109908) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808136231) (lf 6272631650169745866760) (lf 61029808136231) (lf 61029808136231)) (lf 864774695634010123))) (node (node (node (lf 1155211) (lf 918836583665713163) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1103490769484300296) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 7305766419586253045782) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1035945571368353878) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 8412670160794827784246) (lf 12148170915) (lf 12148170915)) (node (lf 1108003719927611542) (lf 1130493677161185312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 891820483728162884) (lf 3178761) (lf 3178761))) (node (node (lf 10404369013426501148682) (lf 8264952076524132401176) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 105015911276715) (lf 954868681233039424) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862871) (lf 1130512370872401982) (lf 140202833862871) (lf 140202833862871)) (lf 3178833)) (node (node (lf 8338730055520019054755) (lf 1143997876692402200) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 9371972926716181774420) (lf 15235375299) (lf 15235375299)) (node (lf 7449960491) (lf 7305703361494888349704) (lf 7449960491) (lf 7449960491)) (lf 1143997876691730443))))) (node (node (node (node (node (lf 155653) (lf 837764092583575563) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 8264952087519248678956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 9372062998708729348180) (lf 55531042086981) (lf 55531042086981)) (node (lf 876645) (lf 7305766411889671651336) (lf 876645) (lf 876645))) (node (node (lf 9887652990688889487364) (lf 981886982408585274) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 1144008871808679980) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960038027404) (lf 137997836746760) (lf 120960038027404) (lf 120960038027404)) (node (lf 16712130743) (lf 6272640667264605274138) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190675) (lf 1144031962425442390) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824099) (lf 8265105215404137693238) (lf 12550824099) (lf 12550824099)) (node (lf 8120885333) (lf 1130507970812559392) (lf 8120885333) (lf 8120885333)) (node (lf 3244301) (lf 8781650087062056714310) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 7084369463003828371480) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029082) (lf 963875880487796800) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708973774) (lf 1130534361105285182) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490139))) (node (node (node (lf 1335431) (lf 94565113888779) (lf 1335431) (lf 1335431)) (node (lf 125906229436549) (lf 9371783753541599313964) (lf 125906229436549) (lf 125906229436549)) (node (lf 6912925767) (lf 9371954915616207143002) (lf 6912925767) (lf 6912925767)) (node (lf 17114718383) (lf 8781325796003048243212) (lf 17114718383) (lf 17114718383))) (node (node (lf 385055) (lf 963875882702389312) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 8043744285419708792884) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 1103490769752735756) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 7453340374375221149722) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 123154362876000) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 9372062982216054931510) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967193) (lf 1130534359360454692) (lf 8120967193) (lf 8120967193)) (lf 3244315)) (node (node (lf 846764701211852940) (lf 7822284261949826400280) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 69823350956091) (lf 9371981922920320254016) (lf 69823350956091) (lf 69823350956091)) (node (lf 140752589652128) (lf 138002265931850) (lf 140752589652128) (lf 140752589652128)) (lf 3359091))) (node (node (node (lf 10000343173) (lf 1026919677798285323) (lf 10000343173) (lf 10000343173)) (node (lf 11879637129) (lf 9150503889449974857772) (lf 11879637129) (lf 11879637129)) (node (lf 581641) (lf 1035953265735155812) (lf 581641) (lf 581641)) (node (lf 2007267) (lf 765688907835981836) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 1008918473160097803) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 9371972909123995729972) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 137998642053140) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 8191210143922015158310) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1253401) (lf 1117019159478976523) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 8412679170193105797178) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 1103489672254357546) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309867)) (node (node (lf 1318945) (lf 8265096191712208519192) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298414) (lf 8486511192379956658252) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731139018789) (lf 7305541231908302716936) (lf 57731139018789) (lf 57731139018789)) (lf 3441023))) (node (node (node (lf 1630343) (lf 1008906381418037302) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 8265123224305089069100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 1130493675550572552) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007253) (lf 8191264172823892541452) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 1035944469373550603) (lf 1812111379) (lf 1812111379)) (node (lf 1581233) (lf 864791191127326774) (lf 1581233) (lf 1581233)) (node (lf 1761367) (lf 1130494776270176282) (lf 1761367) (lf 1761367)) (node (lf 2105537) (lf 882809992917844030) (lf 2105537) (lf 2105537))) (node (node (lf 101715631349897) (lf 7895981166252251250712) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614280857) (lf 9372062984415078187066) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825498701855) (lf 138001461477438) (lf 69825498701855) (lf 69825498701855)) (lf 3350935)) (node (node (lf 2885984291) (lf 9371927857734559154200) (lf 2885984291) (lf 2885984291)) (node (lf 9445602263833815416992) (lf 8265123246295321624660) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805726941383) (lf 828753600028393480) (lf 135805726941383) (lf 135805726941383)) (lf 981868287690473479)))) (node (node (node (node (lf 548875) (lf 954857688331354156) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 7084369473998944649260) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 8412724221582542372950) (lf 125908377247941) (lf 125908377247941)) (node (lf 827437) (lf 882780299124572168) (lf 827437) (lf 827437))) (node (node (lf 11611021453) (lf 1035930178205564986) (lf 11611021453) (lf 11611021453)) (node (lf 95119232770189) (lf 837768493851426868) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 1103512759717183496) (lf 5436465227) (lf 5436465227)) (node (lf 16577781975) (lf 828755800259641370) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283283) (lf 1026940568519524363) (lf 117110136283283) (lf 117110136283283)) (node (lf 169328347856932) (lf 8265123229802647207990) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510272537) (lf 137999447556128) (lf 6510272537) (lf 6510272537)) (lf 3244303)) (node (node (lf 12684894363) (lf 8412535036313332006936) (lf 12684894363) (lf 12684894363)) (node (lf 12953559227) (lf 8412697187890150195264) (lf 12953559227) (lf 12953559227)) (node (lf 1144036915530088654) (lf 138001863278660) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3318163))) (node (node (node (lf 1597579) (lf 1144008871808172043) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 8043645201829859950636) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 963883583311200390) (lf 1035947768177016922) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2097390) (lf 7453178237092054122508) (lf 2097390) (lf 2097390))) (node (node (lf 1433745) (lf 1008911878976176192) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 9150548929844295155764) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 137998105182220) (lf 6510223437) (lf 6510223437)) (node (lf 2056381) (lf 1071957877122252832) (lf 2056381) (lf 2056381))) (node (node (lf 84023517438318590189256710) (lf 1117015862219309152) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107957911) (lf 8486367067296275890234) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 1130507971215212582) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244321)) (node (node (lf 990895282450497676) (lf 8412580072309605793816) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 69823216705567) (lf 8265096220299510841420) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181492323) (lf 138003608223824) (lf 7181492323) (lf 7181492323)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 1116991671687872523) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 8265096202707324796972) (lf 12416491657) (lf 12416491657)) (node (lf 5436383241) (lf 1144039658134257764) (lf 5436383241) (lf 5436383241)) (node (lf 2023651) (lf 7453277316283856453644) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 112157300195335) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842879504) (lf 7084387493895012302902) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569923) (lf 1130494776001740822) (lf 14698569923) (lf 14698569923)) (node (lf 9445881521099734106302) (lf 7010555475006696325162) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18143619768329) (lf 136348770959466) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107974297) (lf 8486484160886587736122) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853197) (lf 138000118448170) (lf 14832853197) (lf 14832853197)) (lf 3375413)) (node (node (lf 10625756950164884619280) (lf 9150539907251877609496) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 175926223028256) (lf 9150611993433217990732) (lf 175926223028256) (lf 175926223028256)) (node (lf 134155788370084) (lf 7453160220494521352200) (lf 134155788370084) (lf 134155788370084)) (lf 126452897726475))) (node (node (node (lf 10268844169) (lf 100064887128118) (lf 10268844169) (lf 10268844169)) (node (lf 102816082665643) (lf 8412724198492798189612) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 1130496974085505032) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147495) (lf 6272586621870053474326) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 1117009265149542484) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 8043699250522946633782) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1130507970409906202) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 104465953521726) (lf 3227907) (lf 3227907))) (node (node (lf 828746454143238280) (lf 774702705905336344) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9150449853405433594008) (lf 8412634137495366893632) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 105784551419033653416149022) (lf 138001998348358) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522881)) (node (node (lf 12013838499) (lf 9371954879332323426328) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 8412724220483030745172) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 8781397851398063046664) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1026904287253135384)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879286095626284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 8412535047308448284716) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276964839618) (lf 8486529212276024311894) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826438324303) (lf 8191246156226359771144) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13758472325) (lf 1116994970222805003) (lf 13758472325) (lf 13758472325)) (node (lf 846773498580123788) (lf 7896125296833490157620) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5302214727) (lf 1130488178260787212) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 8191120065332397817882) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190661) (lf 1117012562409111563) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 8412724203990356328502) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794709) (lf 138001058660388) (lf 794709) (lf 794709)) (lf 3195157)) (node (node (lf 14832328853) (lf 7084387477402337886232) (lf 14832328853) (lf 14832328853)) (node (lf 12953559221) (lf 8412724209487914467392) (lf 12953559221) (lf 12953559221)) (node (lf 53332689952801) (lf 1130514570432561222) (lf 53332689952801) (lf 53332689952801)) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 837768490630152203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 9371810775139363586092) (lf 12282355879) (lf 12282355879)) (node (lf 8486466157489704943750) (lf 9372063002007264231514) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2097328) (lf 7453205258689818394636) (lf 2097328) (lf 2097328))) (node (node (lf 1433735) (lf 105560230330379) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 9371927873127721943092) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1130488178797658132) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 855774096133701668) (lf 2007261) (lf 2007261))) (node (node (lf 118207768879251) (lf 125351439925259) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 8043699252721969889338) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287405265141786) (lf 1130514568285077542) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162407)) (node (node (lf 4228128799) (lf 9371810764144247308312) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117047) (lf 9371900864724097204300) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789635) (lf 138003608305758) (lf 15369789635) (lf 15369789635)) (lf 3473785))) (node (node (node (lf 13221798021) (lf 837769590141796363) (lf 13221798021) (lf 13221798021)) (node (lf 101166211170440) (lf 9150539918246993887276) (lf 101166211170440) (lf 101166211170440)) (node (lf 860241) (lf 1144050653250650218) (lf 860241) (lf 860241)) (node (lf 2056403) (lf 7305766414088694906892) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 1117004867103031372) (lf 10805715085) (lf 10805715085)) (node (lf 1450159) (lf 8412553067204515938358) (lf 1450159) (lf 1450159)) (node (lf 1531270608053633044) (lf 1130507970141470742) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249067257) (lf 7305766430581369323562) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214797333) (lf 1144050653250650123) (lf 2214797333) (lf 2214797333)) (node (lf 136902151184567) (lf 1008908578226700346) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843421) (lf 1130534359763107882) (lf 1843421) (lf 1843421)) (lf 3359031)) (node (node (lf 12953329809) (lf 8412679151501408124952) (lf 12953329809) (lf 12953329809)) (node (lf 106115691389089) (lf 1117004865827848268) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616135) (lf 7305604282303086018568) (lf 61029942616135) (lf 61029942616135)) (lf 819738704393715736))) (node (node (node (lf 221195) (lf 1144014370239397942) (lf 221195) (lf 221195)) (node (lf 837765199746654346) (lf 9371954890327439704108) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981897982156300426) (lf 1130507969201946632) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8523800663) (lf 855785094336987158) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 1026938369496236043) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 7896161326730020814902) (lf 3959840787) (lf 3959840787)) (node (lf 1108007568553951430) (lf 137999044706330) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3318163) (lf 12348883024) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707987) (lf 7527082313574408159256) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814629402) (lf 7896161332227578953792) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195727) (lf 138003608961118) (lf 123710025195727) (lf 123710025195727)) (lf 3293511)) (node (node (lf 15235080355) (lf 9371972893730832941080) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 8486529211176512684116) (lf 14161600707) (lf 14161600707)) (node (lf 7047274597) (lf 7305676339897124077576) (lf 7047274597) (lf 7047274597)) (lf 83572212711448)))) (node (node (node (node (lf 1335429) (lf 1026915282369413164) (lf 1335429) (lf 1335429)) (node (lf 15369281669) (lf 7084387488397454164012) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 1035945569153761366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114718439) (lf 666609716033650700) (lf 17114718439) (lf 17114718439))) (node (node (lf 139275) (lf 918839886428602432) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 8265096207105371308084) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1130500272888872972) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284664) (lf 909828290133966874) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295408773) (lf 1144034161448697946) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424645268) (lf 9150611981338590085174) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 696345) (lf 1130512369127571492) (lf 696345) (lf 696345)) (lf 3277079)) (node (node (lf 12684894357) (lf 8412553050711841521688) (lf 12684894357) (lf 12684894357)) (node (lf 1548469) (lf 1026926275271098432) (lf 1548469) (lf 1548469)) (node (lf 123709958095008) (lf 134703462809670) (lf 123709958095008) (lf 123709958095008)) (lf 3506539))) (node (node (node (lf 1409392645) (lf 918833285130780683) (lf 1409392645) (lf 1409392645)) (node (lf 11879637157) (lf 8265060173910305767468) (lf 11879637157) (lf 11879637157)) (node (lf 663623) (lf 9371972933313251541088) (lf 663623) (lf 663623)) (node (lf 679987) (lf 828755799320117260) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1144019867797536832) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 9371954894725486215220) (lf 16040452267) (lf 16040452267)) (node (lf 102157552558725185994768402) (lf 1130500273425743892) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2089087) (lf 855785095410728998) (lf 2089087) (lf 2089087))) (node (node (lf 963853893275631750) (lf 1117018061242564708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7010591510958326464662) (lf 8265096210403906191418) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1130534359494672422) (lf 120410684874907) (lf 120410684874907)) (lf 3309863)) (node (node (lf 6375596059) (lf 8412634115505134338072) (lf 6375596059) (lf 6375596059)) (node (lf 864796144299327662) (lf 981896876067078220) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1035953273856082082) (lf 6272523563778688778248) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3416479))) (node (node (node (lf 581639) (lf 918834388870463542) (lf 581639) (lf 581639)) (node (lf 32438747504683) (lf 8486466138791496826924) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 1130485978969063432) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 7453376395475658784780) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 1008922874092453972) (lf 11879587985) (lf 11879587985)) (node (lf 1450157) (lf 7896071254737473241142) (lf 1450157) (lf 1450157)) (node (lf 1098999269653364884) (lf 1130525562327777302) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105593) (lf 8781541985277836836906) (lf 2105593) (lf 2105593))) (node (node (lf 101715631349911) (lf 6862963498122637312024) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526453) (lf 9371972912422530613306) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1130514568956166192) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 123708011454617) (lf 8265123213309972791320) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 8412679184486756958292) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798918) (lf 6493992579054663139336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 864774700667502616))) (node (node (node (lf 1269899) (lf 918836587893719098) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 9371972904725949218860) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 1130512367248523272) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 8191210135125922136086) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122323) (lf 117654858416139) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 8486457137089800208438) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553853078) (lf 1130494776672829472) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 107759119499332) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 8412526029114077249560) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 9150539929242110165056) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862863) (lf 1130514569895690302) (lf 140202833862863) (lf 140202833862863)) (lf 3277139)) (node (node (lf 1351717) (lf 9372062965723380514840) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1035944469642133588) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 855785093397463048) (lf 7181262891) (lf 7181262891)) (lf 1143997877564981272))))) (node (node (node (node (node (lf 286725) (lf 837764098019508268) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 8412526040109193527340) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 8265123247394833252438) (lf 117111747289283) (lf 117111747289283)) (node (lf 876621) (lf 7453340364479616499720) (lf 876621) (lf 876621))) (node (node (lf 81000834017446539126980612) (lf 981886982677020730) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703013) (lf 9372062976718496792620) (lf 3288703013) (lf 3288703013)) (node (lf 990904631520952460) (lf 1130525561388253192) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114783975) (lf 7010510430214329516058) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235091) (lf 1008926169741606919) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 8412679167994082541622) (lf 12550824083) (lf 12550824083)) (node (lf 5839167513) (lf 1130514567882424352) (lf 5839167513) (lf 5839167513)) (node (lf 3293453) (lf 111057654382666) (lf 3293453) (lf 3293453))) (node (node (lf 981886983751221386) (lf 7527091320773662916632) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150619963546) (lf 9150548936441364922432) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1144037465621479638) (lf 1103490773510832196) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3539291))) (node (node (node (lf 1597575) (lf 94567328989228) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 7527136367765052981292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 1026940568922259546) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773452463) (lf 6272586616372495335436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 81605370723245044590002182) (lf 981890277923356683) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 8265105214304626065460) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1130512367516958732) (lf 14966972615) (lf 14966972615)) (node (lf 2056379) (lf 7453376403172240179226) (lf 2056379) (lf 2056379))) (node (node (lf 30238247673875) (lf 123152416636939) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 7896071256936496496698) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 991257) (lf 1130496976098770982) (lf 991257) (lf 991257)) (lf 3277083)) (node (node (lf 990879889287708812) (lf 7896071238244798824472) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823350956087) (lf 1116998268758081600) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 1130525565817438282) (lf 1859683) (lf 1859683)) (lf 3391859))) (node (node (node (lf 11074084997) (lf 1035926879670681652) (lf 11074084997) (lf 11074084997)) (node (lf 12416508041) (lf 9371864818334892130348) (lf 12416508041) (lf 12416508041)) (node (lf 7047012361) (lf 9150621013826612281444) (lf 7047012361) (lf 7047012361)) (node (lf 2007251) (lf 8191120057635816423436) (lf 2007251) (lf 2007251))) (node (node (lf 2214731785) (lf 1008918476045942860) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 1116991671688314932) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 1130488178931875862) (lf 14698602707) (lf 14698602707)) (node (lf 140204310257855) (lf 7453376409769309945894) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 18143619768341) (lf 1117019160754192486) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 9371909862027747311674) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1103490771766001706) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178801)) (node (node (lf 53330676293657) (lf 8412670144302153367576) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 1008918473831350348) (lf 1581121) (lf 1581121)) (node (lf 13134550210374361710628) (lf 6124994647185017716744) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3473791))) (node (node (node (lf 1122313) (lf 1026920777309929483) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8412697176895033917484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 1103473177297993736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007221) (lf 909804097522712588) (lf 2007221) (lf 2007221))) (node (node (lf 5570207763) (lf 116555346771979) (lf 5570207763) (lf 5570207763)) (node (lf 1450129) (lf 9150449851752004452406) (lf 1450129) (lf 1450129)) (node (lf 6376054855) (lf 1130496975293464602) (lf 6376054855) (lf 6376054855)) (node (lf 17248821441) (lf 891817192172601406) (lf 17248821441) (lf 17248821441))) (node (node (lf 6789122479188201341064) (lf 8043555118842196099096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526425) (lf 7896125303430559924288) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451415) (lf 134703329247300) (lf 69825364451415) (lf 69825364451415)) (lf 3375425)) (node (node (lf 2886000675) (lf 8412724187497681911832) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 8412697198885266473044) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 7010510420318724866056) (lf 131407143297191) (lf 131407143297191)) (lf 981868290979348504)))) (node (node (node (node (lf 286739) (lf 963864884028997643) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 7527091331768779194412) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 8486511197877514797142) (lf 117111747289221) (lf 117111747289221)) (node (lf 630829) (lf 882780300735184904) (lf 630829) (lf 630829))) (node (node (lf 13758505101) (lf 102263641948218) (lf 13758505101) (lf 13758505101)) (node (lf 97318390243469) (lf 8043645206227906461748) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1130534357481406472) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 7305676349792728727578) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876933) (lf 1026940571136852058) (lf 10268876933) (lf 10268876933)) (node (lf 169328347856916) (lf 8412697182392592056374) (lf 169328347856916) (lf 169328347856916)) (node (lf 991319) (lf 1130496975964553252) (lf 991319) (lf 991319)) (lf 3260687)) (node (node (lf 14832378011) (lf 819738702179123224) (lf 14832378011) (lf 14832378011)) (node (lf 12685107381) (lf 8486484164185122619456) (lf 12685107381) (lf 12685107381)) (node (lf 1843297) (lf 1130525565414785092) (lf 1843297) (lf 1843297)) (lf 3514795))) (node (node (node (lf 1335443) (lf 1144008872681259052) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8412580083304722071596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 9371981937213971415130) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17181819056) (lf 8191048000041778364428) (lf 17181819056) (lf 17181819056))) (node (node (lf 1695889) (lf 1026926274868150283) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 9371909858729212428340) (lf 7449600047) (lf 7449600047)) (node (lf 6510223377) (lf 1130525561656688652) (lf 6510223377) (lf 6510223377)) (node (lf 2105589) (lf 7305766425083811184672) (lf 2105589) (lf 2105589))) (node (node (lf 84023517546408279848181766) (lf 1144037459110920203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091751) (lf 864793390150582330) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 1130511269750145062) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277089)) (node (node (lf 990895282853150860) (lf 8486367048604578218008) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115691405495) (lf 8412670172889455689804) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913024067) (lf 16442523728) (lf 6913024067) (lf 6913024067)) (lf 3408249))) (node (node (node (lf 13221601413) (lf 1116991672963498036) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 8412670155297269645356) (lf 12416589961) (lf 12416589961)) (node (lf 860229) (lf 9372063007504822370404) (lf 860229) (lf 860229)) (node (lf 2023635) (lf 855785093665898508) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 112157300195339) (lf 5436088337) (lf 5436088337)) (node (lf 1369129474381430800) (lf 7527109351664846848054) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569875) (lf 1130496975025029142) (lf 14698569875) (lf 14698569875)) (node (lf 9445881521099733975230) (lf 855785095679164458) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2214797335) (lf 139647037456490) (lf 2214797335) (lf 2214797335)) (node (lf 136901614297269) (lf 981886980462428218) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810651) (lf 1130525563669954602) (lf 1810651) (lf 1810651)) (lf 3391797)) (node (node (lf 10805780625) (lf 9371900836136794882072) (lf 10805780625) (lf 10805780625)) (node (lf 175926222913568) (lf 9371972922318135263308) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099004218327990436) (lf 6125012661583527231496) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 136348770959367))) (node (node (node (lf 684626317392527492) (lf 1116992771199516683) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102815948431523) (lf 8486511174787770613804) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 1130500272620437512) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147479) (lf 7453178242589612261398) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 1144030862041055243) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 8265060179407863906358) (lf 3959857203) (lf 3959857203)) (node (lf 118211661586583) (lf 1130511268944838682) (lf 118211661586583) (lf 118211661586583)) (node (lf 3252619) (lf 1071961177267748926) (lf 3252619) (lf 3252619))) (node (node (lf 828750302635262088) (lf 9150359763266782461976) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1531963) (lf 8486421113790339317824) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 138002266783818) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3547567)) (node (node (lf 15235063971) (lf 8486529178191163850776) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 1008922871877861460) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 6494019600652427411464) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1035911484024225803)))) (node (node (node (node (lf 1106053) (lf 1008900880973791243) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 8486322023603420708908) (lf 15369347237) (lf 15369347237)) (node (lf 954875284410613892) (lf 1026938369899003990) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438291535) (lf 891787499989942280) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 1116994971498381370) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 8043699249423435006004) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989323) (lf 1130493675819008012) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161192) (lf 765696606027989018) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108257235077) (lf 1117012563684425818) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 1008906379203444790) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967253) (lf 1130507971080994852) (lf 8120967253) (lf 8120967253)) (lf 3162391)) (node (node (lf 12684845197) (lf 7527109335172172431384) (lf 12684845197) (lf 12684845197)) (node (lf 12953559213) (lf 1008911876761583680) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212065) (lf 134703462613062) (lf 123710025212065) (lf 123710025212065)) (lf 3391851))) (node (node (node (lf 872488965) (lf 837768496066019380) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 7822338316140471222316) (lf 15503646887) (lf 15503646887)) (node (lf 581701) (lf 8486529217773582450784) (lf 581701) (lf 581701)) (node (lf 974947) (lf 7010501415318493364236) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 105562445267008) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 8412724202890844700724) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 1130491477332590612) (lf 5704933443) (lf 5704933443)) (node (lf 2007229) (lf 7305676356389798494246) (lf 2007229) (lf 2007229))) (node (node (lf 118209782161559) (lf 125353654567012) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 8412634134196832010298) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066955) (lf 137999850012710) (lf 122610245066955) (lf 122610245066955)) (lf 3211559)) (node (node (lf 6375612447) (lf 7822338305145354944536) (lf 6375612447) (lf 6375612447)) (node (lf 140200551866551) (lf 8043744298613848326220) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789603) (lf 1130534363252768862) (lf 15369789603) (lf 15369789603)) (lf 3539321))) (node (node (node (lf 73735) (lf 837769595577647158) (lf 73735) (lf 73735)) (node (lf 101166882275464) (lf 9371900847131911159852) (lf 101166882275464) (lf 101166882275464)) (node (lf 663561) (lf 1103458883646619656) (lf 663561) (lf 663561)) (node (lf 2056371) (lf 7453340366678639755276) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 1144026463994478603) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 837769593363054646) (lf 12953460911) (lf 12953460911)) (node (lf 117112149942421) (lf 1130512368188047382) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105599) (lf 7453340383171314171946) (lf 2105599) (lf 2105599))) (node (node (lf 88520954929301) (lf 1144050654123114616) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639129) (lf 9150593969139103825978) (lf 12416639129) (lf 12416639129)) (node (lf 14832804045) (lf 138001058758704) (lf 14832804045) (lf 14832804045)) (lf 3408183)) (node (node (lf 15100813457) (lf 963853890255241240) (lf 15100813457) (lf 15100813457)) (node (lf 106115691323553) (lf 1144026463994724428) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616103) (lf 7305631303900850290696) (lf 61029942616103) (lf 61029942616103)) (lf 837753097467133963))) (node (node (node (lf 352267) (lf 864793387331960843) (lf 352267) (lf 352267)) (node (lf 837764100167843978) (lf 8486529189186280128556) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981896882577490058) (lf 1103489669972656136) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523800631) (lf 101165136936982) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 1026938372113596502) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 8043735279319965663286) (lf 12282405043) (lf 12282405043)) (node (lf 999917328870719638) (lf 1130525562596212762) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3449251) (lf 8191246185913173721150) (lf 3449251) (lf 3449251))) (node (node (lf 10404224882845061103626) (lf 7822230218754297856024) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1414164371814563866) (lf 8265096213702441074752) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140202833862875) (lf 16443179112) (lf 140202833862875) (lf 140202833862875)) (lf 3342663)) (node (node (lf 12013887651) (lf 9371981900930087698456) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 1026937270387376212) (lf 15235342531) (lf 15235342531)) (node (lf 8121032807) (lf 828759097586614280) (lf 8121032807) (lf 8121032807)) (lf 1116976278524854283)))) (node (node (node (node (lf 1597573) (lf 1035922479140667403) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 8043618180232095678508) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839556) (lf 1117010363385987158) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911055) (lf 666609717644263436) (lf 16040911055) (lf 16040911055))) (node (node (lf 253963) (lf 954868679756480523) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 8412670159695316156468) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 138001058463756) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437688) (lf 999900282681540634) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14295670933) (lf 1026943867054456843) (lf 14295670933) (lf 14295670933)) (node (lf 1499191) (lf 9371972910223507357750) (lf 1499191) (lf 1499191)) (node (lf 8120868889) (lf 1130514568150859812) (lf 8120868889) (lf 8120868889)) (lf 3293463)) (node (node (lf 12684894349) (lf 837753100688637976) (lf 12684894349) (lf 12684894349)) (node (lf 1548461) (lf 9150611986836148224064) (lf 1548461) (lf 1548461)) (node (lf 1153045214564941984) (lf 138001997692998) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 918833289358835764) (lf 2483134469) (lf 2483134469)) (node (lf 12416508069) (lf 8412634126500250615852) (lf 12416508069) (lf 12416508069)) (node (lf 7047094343) (lf 1117015860944126048) (lf 7047094343) (lf 7047094343)) (node (lf 1666396739890462770) (lf 7010528436916257636364) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 954875276826345483) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 8486529193584326639668) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 138001058529300) (lf 14430150867) (lf 14430150867)) (node (lf 69826438225983) (lf 101166210482214) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7896026202252887867526) (lf 1144039658134208523) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 8412670162993851039802) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 1130500274902138922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195179)) (node (node (lf 4228112407) (lf 9150503878454858579992) (lf 4228112407) (lf 4228112407)) (node (lf 1144019871287689398) (lf 9150566957436944203852) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1876069) (lf 6493884492663606050824) (lf 1876069) (lf 1876069)) (lf 3359103))) (node (node (node (lf 1122439) (lf 954863185889493046) (lf 1122439) (lf 1122439)) (node (lf 58827026571307) (lf 963864885371519020) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979623499) (lf 1130488177992351752) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224480056518695862450) (lf 8191246158425383026700) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 792721505079361672) (lf 1026937269984591879) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 106114751766673) (lf 8043645207327418089526) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098995421161226388) (lf 1130534358420930582) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018081) (lf 909820590197129258) (lf 17249018081) (lf 17249018081))) (node (node (lf 88520954912905) (lf 7084324427007554584600) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 9150620990736868098106) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332690034775) (lf 138000521101360) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 1008911880453030032) (lf 8412697165899917639704) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9445602264933595545776) (lf 963886875604074580) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798886) (lf 7305649318299359805448) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 918817891967762443))) (node (node (node (lf 1400971) (lf 954865384912748602) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 1035922479409578028) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996941) (lf 1103492968507588616) (lf 5167996941) (lf 5167996941)) (node (lf 17114800375) (lf 6272613645666841002010) (lf 17114800375) (lf 17114800375))) (node (node (lf 46732801155093) (lf 1117010363385823243) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 954863183674900534) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 1130496975696117792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293449) (lf 909835983359918150) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 810731502924365848) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 8043744292016778559552) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612375) (lf 138001460625470) (lf 140202699612375) (lf 140202699612375)) (lf 3391829)) (node (node (lf 55528894275619) (lf 6715425585324827770924) (lf 55528894275619) (lf 55528894275619)) (node (lf 5704884293) (lf 9371981933915436531796) (lf 5704884293) (lf 5704884293)) (node (lf 61030076604459) (lf 891813890416492552) (lf 61030076604459) (lf 61030076604459)) (lf 810742500255236140))))) (node (node (node (node (node (lf 155659) (lf 864785695783780396) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 810742498040643628) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 8412697199984778100822) (lf 125907840311491) (lf 125907840311491)) (node (lf 876589) (lf 8781505937789120135176) (lf 876589) (lf 876589))) (node (node (lf 9887797121270329483274) (lf 1008908580441292858) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 97318390292645) (lf 819754095341912116) (lf 97318390292645) (lf 97318390292645)) (node (lf 120960037978252) (lf 134699302060040) (lf 120960037978252) (lf 120960037978252)) (node (lf 17114783959) (lf 7453232287984164061210) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147925139) (lf 1008926169741606923) (lf 12147925139) (lf 12147925139)) (node (lf 6863008549520194945170) (lf 963870382929657910) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 794711) (lf 137999447359520) (lf 794711) (lf 794711)) (node (lf 3162383) (lf 1071967769371410506) (lf 3162383) (lf 3162383))) (node (node (lf 10805797013) (lf 7822239225953552613400) (lf 10805797013) (lf 10805797013)) (node (lf 9224218816401005428890) (lf 9371909865326282195008) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144037465621479630) (lf 1130512371275055172) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3211615))) (node (node (node (lf 1204363) (lf 1116987273641295883) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 7822284272944942678060) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 9150612001129799385178) (lf 127008023044291) (lf 127008023044291)) (node (lf 1144045712428351662) (lf 828747003226963980) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1187979) (lf 981890281211904064) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 8412679166894570913844) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1130514566540247052) (lf 16040714439) (lf 16040714439)) (node (lf 2105595) (lf 855785095008075808) (lf 2105595) (lf 2105595))) (node (node (lf 47832447000599) (lf 123154631311456) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 8043645209526441345082) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1130500274633703462) (lf 1794139) (lf 1794139)) (lf 3293467)) (node (node (lf 990895282853200020) (lf 8043645190834743672856) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823216705591) (lf 1144019866924957760) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 138002266128458) (lf 6913040483) (lf 6913040483)) (lf 3424627))) (node (node (node (lf 13221568645) (lf 98965107064884) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 7896161321232462676012) (lf 12416589989) (lf 12416589989)) (node (lf 663621) (lf 9371981942711529554020) (lf 663621) (lf 663621)) (node (lf 2007219) (lf 8781415867995595816972) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 1026932871938015243) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605713) (lf 1144013269855191092) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134467) (lf 1130491477466808342) (lf 14430134467) (lf 14430134467)) (node (lf 140203773386943) (lf 909818391173873702) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 13745439023113) (lf 1144040758518464614) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 8265123232001670463546) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305051) (lf 1130512369530224682) (lf 15101305051) (lf 15101305051)) (lf 3211569)) (node (node (lf 53330676293649) (lf 8486457120597125791768) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738356162593) (lf 9371954907919625748556) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 7010438362724686807048) (lf 125909316706469) (lf 125909316706469)) (lf 3506559))) (node (node (node (lf 9739988966106397196292) (lf 1026920779927552054) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267570048622602) (lf 981879283881033772) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 1130494775062216712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 8781559983183671934988) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 116557561544788) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 7822338321638029361206) (lf 12953460881) (lf 12953460881)) (node (lf 6376054807) (lf 1130500273828397082) (lf 6376054807) (lf 6376054807)) (node (lf 3187075) (lf 909831590682116158) (lf 3187075) (lf 3187075))) (node (node (lf 720660063086346376) (lf 8412490000317058220056) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711688377) (lf 8043699256020504772672) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418639) (lf 138001864130628) (lf 69825364418639) (lf 69825364418639)) (lf 3408193)) (node (node (lf 3422871587) (lf 1008889886529028120) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 981901274113589332) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 7305658325498614562824) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1008889885857349643)))) (node (node (node (node (lf 548883) (lf 963864887586111532) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 7822239236948668891180) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 1008923971389489238) (lf 125907840311429) (lf 125907840311429)) (node (lf 1957999) (lf 7453376393276635529224) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 102261695397899) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580123812) (lf 864790091615698996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6376005711) (lf 1130484879725854732) (lf 6376005711) (lf 6376005711)) (node (lf 16577650871) (lf 7453250302382673575962) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147957909) (lf 119853881704459) (lf 12147957909) (lf 12147957909)) (node (lf 169328347742228) (lf 981884781439172662) (lf 169328347742228) (lf 169328347742228)) (node (lf 712729) (lf 1130500274499485732) (lf 712729) (lf 712729)) (lf 3293455)) (node (node (lf 10403094669) (lf 9150404799263056248856) (lf 10403094669) (lf 10403094669)) (node (lf 12685107373) (lf 981890278997311552) (lf 12685107373) (lf 12685107373)) (node (lf 6510338129) (lf 134703328591940) (lf 6510338129) (lf 6510338129)) (lf 3391845))) (node (node (node (lf 1597587) (lf 819754091852234763) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 8486367059599694495788) (lf 12282290339) (lf 12282290339)) (node (lf 1035945575395639430) (lf 1117012562409242714) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1949872) (lf 8781343810401557757964) (lf 1949872) (lf 1949872))) (node (node (lf 1433739) (lf 1035933476740448320) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 8265123228703135580212) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 134699570495500) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105565) (lf 7010528450110397169700) (lf 2105565) (lf 2105565))) (node (node (lf 84023517546408279781031942) (lf 1144037459983581280) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 9150449853951027707962) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224209946) (lf 1103490771497566246) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195173)) (node (node (lf 2214846491) (lf 864774698452910104) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117051) (lf 954875278302806092) (lf 140200686117051) (lf 140200686117051)) (node (lf 7181459523) (lf 16845176912) (lf 7181459523) (lf 7181459523)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 1144013269854748683) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275492) (lf 8486457131592242069548) (lf 101166882275492) (lf 101166882275492)) (node (lf 565257) (lf 1117019159479009382) (lf 565257) (lf 565257)) (node (lf 2023603) (lf 891813890684928012) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 112159515033676) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 7896044233139708969014) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 1130500273559961622) (lf 1744981) (lf 1744981)) (node (lf 9445881521099197104318) (lf 891813892698193962) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1677910025) (lf 139646433312779) (lf 1677910025) (lf 1677910025)) (node (lf 12953526455) (lf 9371927876426256826426) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 134701583761450) (lf 15101305045) (lf 15101305045)) (lf 3424565)) (node (node (lf 12953329817) (lf 8043744270026546003992) (lf 12953329817) (lf 12953329817)) (node (lf 106115691421873) (lf 1035940071595622476) (lf 106115691421873) (lf 106115691421873)) (node (lf 134155788124324) (lf 6272586614173472079880) (lf 134155788124324) (lf 134155788124324)) (lf 774702708119928856))) (node (node (node (lf 1138699) (lf 1116992772475125814) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 1008900881645305900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 134702523547656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 7453250300183650320406) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1008923970718318603) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 8412634131997808754742) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 1130512368456482842) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 108864000032838) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 9371720692151699734552) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 918839884214009920) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658223678075989245982) (lf 16443179088) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211591)) (node (node (lf 11476983971) (lf 1026904285038542872) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 9150593983432754987092) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 828755799051681800) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1035911486507892760)))) (node (node (node (node (lf 1138821) (lf 1008900883859898412) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 819749697295401004) (lf 12148056197) (lf 12148056197)) (node (lf 1026932878448541828) (lf 9150611998930776129622) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13503516619794991923246) (lf 8781541966586139164680) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13758734477) (lf 1144016568389681163) (lf 13758734477) (lf 13758734477)) (node (lf 846773498580074636) (lf 8265060178308352278580) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731147) (lf 1130494775330652172) (lf 7449731147) (lf 7449731147)) (node (lf 140754200477940) (lf 8781415875692177211418) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117110136316053) (lf 1144034161180262490) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 9150593966940080570422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510256153) (lf 1103489671851704356) (lf 6510256153) (lf 6510256153)) (lf 3211543)) (node (node (lf 14832328845) (lf 8043618169236979400728) (lf 14832328845) (lf 14832328845)) (node (lf 1581245) (lf 9150593972437638709312) (lf 1581245) (lf 1581245)) (node (lf 141302345490593) (lf 138001997496390) (lf 141302345490593) (lf 141302345490593)) (lf 3441003))) (node (node (node (lf 1409359877) (lf 864790088797028363) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 7896125292435443646508) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047012421) (lf 1026943867457142880) (lf 7047012421) (lf 7047012421)) (node (lf 974931) (lf 7010510422517748121612) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 1116998270033264704) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 1008905279691817012) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1130493676355878932) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 7453250308979743342630) (lf 1810621) (lf 1810621))) (node (node (lf 118209782145171) (lf 1117018059967332359) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 918836585679126586) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1130525563401519142) (lf 122610245066907) (lf 122610245066907)) (lf 3227943)) (node (node (lf 2080595991) (lf 8043699234030272217112) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866543) (lf 963882477557563468) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007363) (lf 6051162634893771505672) (lf 15504007363) (lf 15504007363)) (lf 3187075))) (node (node (node (lf 188423) (lf 864791188308672523) (lf 188423) (lf 188423)) (node (lf 101166882259080) (lf 8043744281021662281772) (lf 101166882259080) (lf 101166882259080)) (node (lf 7047094281) (lf 1130480481410842632) (lf 7047094281) (lf 7047094281)) (node (lf 1859795) (lf 855760901994168332) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 1144026464867303500) (lf 10805715081) (lf 10805715081)) (node (lf 12953460909) (lf 9150422830154240180278) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 1130514567211335702) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249067233) (lf 855777394668585002) (lf 17249067233) (lf 17249067233))) (node (node (lf 101715094462613) (lf 6641602569237720039448) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622839) (lf 1026922976736215098) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 1130507971886301232) (lf 1810645) (lf 1810645)) (lf 3424567)) (node (node (lf 15101075617) (lf 9150548914451132366872) (lf 15101075617) (lf 15101075617)) (node (lf 106115288670369) (lf 8043744303011894837332) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 6125057697579801018376) (lf 57731273252903) (lf 57731273252903)) (lf 837753102903230488))) (node (node (node (lf 614411) (lf 864793392365174842) (lf 614411) (lf 614411)) (node (lf 837765199679471754) (lf 1026915280154820652) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981897982089117834) (lf 1130511267736879112) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798679) (lf 1071957876451164182) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 1035945568885194763) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 8265096208204882935862) (lf 12550840499) (lf 12550840499)) (node (lf 1108007568553951382) (lf 1130534358689366042) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3383707) (lf 8781650082664010203198) (lf 3383707) (lf 3383707))) (node (node (lf 10404368998033136959498) (lf 7896017195049270280216) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1414162721943142426) (lf 8412670166292385923136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162959) (lf 16845832296) (lf 123710025162959) (lf 123710025162959)) (lf 3195211)) (node (node (lf 15235113123) (lf 1116976278525526040) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 9150611997831264501844) (lf 14161633475) (lf 14161633475)) (node (lf 8121032805) (lf 7010555456314998652936) (lf 8121032805) (lf 8121032805)) (lf 1116976279800709144)))) (node (node (node (node (lf 1138823) (lf 1035922481624170540) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 8412553061706957799468) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 8412724223781565628506) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 6272568601973985820684) (lf 16040911023) (lf 16040911023))) (node (node (lf 385035) (lf 954868683447631936) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 954862084163272756) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1130507969470382092) (lf 13893198023) (lf 13893198023)) (node (lf 140754200461496) (lf 101165405372442) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 117110136283269) (lf 1026943869671735392) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 1116992771199942710) (lf 30239992635415) (lf 30239992635415)) (node (lf 991329) (lf 1130525563267301412) (lf 991329) (lf 991329)) (lf 3326231)) (node (node (lf 14832377997) (lf 9150422813661565763608) (lf 14832377997) (lf 14832377997)) (node (lf 1564735) (lf 9371972915721065496640) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 1103512763877933126) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309935))) (node (node (node (lf 2483200005) (lf 963869285632622644) (lf 2483200005) (lf 2483200005)) (node (lf 11208532105) (lf 8486421102795223040044) (lf 11208532105) (lf 11208532105)) (node (lf 5436399625) (lf 1144037459111002208) (lf 5436399625) (lf 5436399625)) (node (lf 2023669) (lf 7305676342096147333132) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 981896874993221643) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 1026919678201331764) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1130507970007253012) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640414) (lf 101166210678822) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 963870386017198214) (lf 126450951569419) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 8043744288718243676218) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 138001058709546) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244331)) (node (node (lf 6375596055) (lf 7896161310237346398232) (lf 6375596055) (lf 6375596055)) (node (lf 1144019871287689390) (lf 9371927886321861476428) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6778806309) (lf 828739306377019400) (lf 6778806309) (lf 6778806309)) (lf 3383707))) (node (node (node (lf 1237127) (lf 963870385144250422) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 9150548925446248644652) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174300739) (lf 1130491476527284232) (lf 58829174300739) (lf 58829174300739)) (node (lf 2040053) (lf 8781541968785162420236) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 1026937269984591883) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 8412580088802280210486) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 1130491477735243802) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018049) (lf 855785096081817648) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715631349909) (lf 7527046284777389129752) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416622745) (lf 1116994970223198266) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 1130525564072607792) (lf 69825498701915) (lf 69825498701915)) (lf 3506491)) (node (node (lf 1335331) (lf 8486484142194890063896) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595545760) (lf 9150548947436481200212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108203214755541699262988326) (lf 6272640657369000624136) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 918817896196046872))) (node (node (node (lf 1663115) (lf 963872580610506763) (lf 1663115) (lf 1663115)) (node (lf 3288703019) (lf 9150620983040286703660) (lf 3288703019) (lf 3288703019)) (node (lf 112713566560397) (lf 1130514566271811592) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 7010483408616565243930) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836929063844724740) (lf 1117010364661170262) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 9150539923744552026166) (lf 12282388643) (lf 12282388643)) (node (lf 6510272597) (lf 1130500274231050272) (lf 6510272597) (lf 6510272597)) (node (lf 3178765) (lf 8781560015069509140550) (lf 3178765) (lf 3178765))) (node (node (lf 14698111123) (lf 9150395792063801491480) (lf 14698111123) (lf 14698111123)) (node (lf 102816351084699) (lf 8265105220901695832128) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612367) (lf 1130525565012131902) (lf 140202699612367) (lf 140202699612367)) (lf 3490133)) (node (node (lf 55528894341157) (lf 7527082324569524437036) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778626117) (lf 1117009263874359380) (lf 6778626117) (lf 6778626117)) (node (lf 58830516477995) (lf 101164197216264) (lf 58830516477995) (lf 58830516477995)) (lf 819749693805658123))))))
set_option maxRecDepth 524288 in
private def p27212 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34ac11f8d148e270a0413e8d150492355a37dc6a30d4a41b4675807b1fae334c3898d03030a06240768c9f197e02f40a386fa8e273f5c66980c502961bee837805500ce1be437d87b70f721ccc3898fd91a5603fc64f828104fa345411d8d5681ff063c07f8cbea0df00d401b8c9f031e32fa836c6a10d4a41ac82083bf19d241a61a7835b150d410683586ab0d521a84352905520b641041df9069010206b41ea8d54a0d70b041598ffea0d30b8c35586a71ffe326c160818920820f8a7dbcfb7077d419e17783a706e5323e0a58147196a062464747bd8f7e1ef47d350658e261ee437d506399ca17f46784fc981ae3f22792cf2518b941863538632a0bf17b4313505d8952161a82dc2c31ffe3edc7dd505987ce004a82bc6a10d4a0cbc1e1505581da3f0a65bccb7028a3322825c05f2095410635086a52081414e1618ffea0970cbc09c504585da411281cd039198a06bc663461580b21c3439c80a50c2a08b281ad04b206a3262828c6a31a923d3c6a346ed80fa0ae4352827304ee09e40ef86eca09f1ea439b504d818e030462b504b850609f4686503380b240ca824c6a3092e126c6998f4f1a611b9e02b80a5200e04ba166c6e70e8a0b32823c0cf014941161858f8106e5410e3df8758a0830efc1a783c2a07f1a8c7a78d96a07b032c0638c5ea0773e8c34a500b8076020c8058700a07306c40db8cdea06f1cf4805d00b059540d613d8c9482bb010c0ae5033806e019a7d2cfa50d2940c63dc8700a05f365c8088daaa05b01d402c81e5202e099439a902b8f721cf2814c059202d40462529010a04f1c1c3db86fea04b125c24d8d92a0471c2c05250218f521dc280fc58709e5407602c805b1a61406e250858aa033077c13b501783ca08aa80ac3e709d61092808c6a30d424042809c02d04ed4046277858a9faf01ec7eb500f814a1c1c3738745059540367a78d988007019c0018128a0171ee43a350098f521c62803c7190f521c2a802c1b70376336a801c07300ea3392800cd1304f634fa7e9c057007203140a58067014a3f4c37c47258f3a1c927ffc6a70c593f1e35586a70d4a1a840698fc69ffb1a9435083d1065a0ef2376c29d00b21a9435080a51faa1c2c1e286ed077a1cdc18e82289ff706dc0944ff98f721c827fbc2971feb07a413b4ff38e421ee438443d58d4a1a8415983d5077d3fc639481ca9f931aac35386a50d423f227f7c6a50d420efc05c83c5091207240528fd30e513f3632a864900be01841a08fcc9fdb1b9c37c80669fd71a9435083d3077d3fa607581389fcf08a47f2c71b0f3a1ce27f1c12900ce1c543db86f89fc30b8c1f14fdd80fa3f7279dc07f1e751bce379873a8f2b1eec3ca4fdf8e760294379870e9faf1a943518fd69fbb0ae41394fdb80f63f5a7ecc1e504513f5e07881849fab0b2405287451fa71edc3834fd18d46126424a8fcf9b423d3c6d44fcd8d4a1a8405983c29f971a9435080ab07853f2605580d91f8f0f8c1df4fc58a1a258a7e1c6a50d463f0603d81849e2719a47894fbf8ca61924216842f094a13da7dec6a70c553eee35286a11f730b041df4fb78d4e3ed617186329f671b5430d86ca9f033e043ac4fb18cc61a6a0f8c1f103e619727afc3970ab23d7a7d7c2e31f5b1b8c3194fab826a0d027d4c08d090d3e9e33486c29edb3db43ac4fa5861a3e8e3d6874d8f761d327d0c6651f411bd63d786f50ed20f227d0c2f506293e7e36d8f9d8d063daa1a9c6830cbe1b7c1a9869a8d33197c36d86989f37197c36d86968c7718ec1864f999e8200ca37bc6f70ec93e4632f84bd1f213e5e259852c9f2b19d436143638722043c1b14f93838a0f2a7c8c11d09b53e3e37b876507953e361e583251f171d943a9c7bf0ea53e2632f83690d350d8e32f82f706c60c527c3c111034d3e1633184bd0aae044426d474f8e9e0f2c37a87689f071ef47c0c7bf0e953dfe2ab86b89efb14545264f7b85d60c327bcca6b1eef142452c4f75824e0c927b9c6df0cbe0d9c34d47a78f4e18f27b8c6a10cfa1b2a7b7c7830f1a1d7a7b6c7bf0f553dae32f86969ed3075c2d14f678dea1d5c1924f658f621d3a16ac2e705aa02e27b1c559011a07540d44f6183ee0aec1384f5f83a602340d44f5d872e1ae27adc2b704e13d662aa840b09013d5e33085c89eab19d41d283229ea70064017841483d707ac0f48f489ea30e0c7a4807d03d20ae413844fb87e213ea7a7c07f093e0fc423b4f4d8cca0d6c1c983129e97385470c84411c210e1e352838f070d3d2635283869c2b114c21d8e1482bb017406b815d00d93d1e3ce871a9e8b0e3417b83129e8702c405a80329e8307ac0f6865c9e7f018c24f842a9e7b01fc6428f3b894211da79cc67d0d02161279bc62b0c660ad479ac4a901713cce2a884829e63192c32b84f68d3f1b7c34f469d8cfe1a72257c48b095d3cbe2a884869e5b197c34f4f2b8cbe19f434d4f298d421a945b044fb80fe127c23744f589f6193427a4f278d4e1aa42d14f2598fe14a46424f238cca08642e74f218446083c0194f1f8ca6191478ec559073a1ae278dc5590d713c6615d82729e2f07bc137478f8f761e3a78ac5510d713c4e34a86c10f563c463df87bc9e1f130426180329e1b0bbc1d083709d873bdc77a85d91d853c2e0f782b704713c262ae84b70a552dfe286851f16fd) (q (ReplayFast.packedGroup 6 0x1d0e3c587429feb01f47fa5081856a189a83bc1e920ed1dd60f482928ec71d8c3ba507f80f21a941448272a04f409c052507d8e1202927f9c0a51fe605d283dc2b50c5541e603e8d0ca0ef1a9403e828704e941d60a38cbca0e7039c094507186de098a837c55d187541ae35086a520d30acc1df506580ea098a819cfc301da06b280cc3a307913f4e15782769a1b1a946864fb79fae41540b24f8f8f821d6e3dd875a9e9b015406281b1039204a4647d0090e55054635586a91f8603b40d680811fae323c6588151198d3ca63d787689a1b07bc15b82768de31e2c3784ce1808206b25d3c6690d292b8e3e087818f761e023accf8f0eb11ebe3d887ae958f1c3c0524a8f99d63f5c6694a8b99a22a1e7eb8ce88efb1eec3be498d828a0c324a6c2ed061903fe07f90608e8f125c80747139aae1aac35186a70d4a0f141f08185031200b40768c9f197e01c4060803b01061c043dc874705920a6414d82771a810c7e1e286a50e260c7c79446fb8d421a945108a83074628c212dc0590d4a3f64114901919c903fe17180ff04b6170683586a10d4a0efa12dc2db0b8233ac12d86a115060e8c1718a308b83096c32a86490d423f5c37d8241068a170438982d715060e9c50b47138d421c4c1d083a7174d1c4e3508b2107462b8a2e0c6510c821bec12385cb1fae19543248241068a34546c0894d0e26170458c471384b60b0c177871306e5253617182db14611c4e1e486f78dee1d6237dcfd704b6195432486a1067e1bec16b8a830e26285a37dc6550c920cfc12d86a10df62b8c5d38713874e358a37dc6550c920cfc12d86a11ac60e8c1d08b2084b71a9416d8a2081ff1a84352906101fe41ac37d40ffa0c2096c79486410caa194435280ff19d633a41238ce10b962d5c0ff8a8b1e9a0d24596831f874a2b5207fcf290caa19243528fd701fe0cfc56a82e30e262cb207fcfd705863ca432a86490d4a09041a28ad501fe0b8c59640ff84f21c6c7eb83a50792334c6a08d2b0ece0a8c18f874d01fd1c4e1d28d6284b71a84352825b20d63eda388c6a10df70b8c1df42d18ce61584361425b8e260b4438887590f7e1d9412d8d570df6091c68a83c920ed1bee1688d6284b71c4c1688ceb1fae334c13c871b1a82096c38887590f7e1d2c13d827d193e063c65f80e10df61ce6176830a8e270b4438887590f7e1d2c13c831d05de1c4c2e4871b1a82096c07f8d2b1ac608f41208d1504f6355a07fc31d0b9209e438d8d4100ea358c07f827b0502355c64f824d18e603547eb8cd300f61a8c3528185031200840178d0303623f4c24480b908ee0ad46bd84971b051c6e03d86a50e3503fe6b1807b04f21a9468a830b0496091c6398d5701fe327c13e8d4103d209d207fc0c720de3f5c669818f197e03840a3903320ca03fa2e4c6a10d4a1722389c31d05a21a843528ceb0b9341ac1e142d184f21aac35086a70d4a0e7c2e482d1063a0e9c1d08951129a2e9c3898ce504ea09cc01681ef055e338c1ee832106ca04e466247138d4225441cf82790caa1a944c68f4d158e1c4c38dc2750e2b00b47e147138c82194435090711a190b462e4839f0e221d643df874b04f21aac32a86490d4e1a9438d871507461ce4389807b1fae0cfc57183dd05a209cc69f47158b920e7c38a8fd70e251ce632086510e720d3c1a48a8f061607ec2e590748e7319043288ae320d20c2c0fd87388e3717241cf86550c921c6a388c6550c921c441cf85c906ee0bbc38dc2ed0e263f5c38a83a30e362a1c11e9069068a2b8a543cfd700f61aac32086a30caa1924352833f150e0c5407681848e371954324871b20d23d3419f8a868e371aac3208655151e2b8c1a483128e2709e435386a519ca01f413982af057618c22e4c25b0e36172483983a320f233a4389823d048e31746718ce700aa031c166cfd9059a1cca83ccce119d241de32086510b9641d45718b1903fe41a283ac34f06922a3c0ff8b9aa0e7190432886a1164241d46709077069241ca83bc6ab0c82195432886a1062641ca83acce919671a9c12386328b931c6c1cf82790d56190432886a10d4e0c741d383a112a225345d3907519d208f4123835b06ca338c67383e1158e27e4190827d198a324c09c80d30096066401680991966089407e85c90816300283ac6410caa19443508ce11e9a41ce563907183fe172c625471b873e1a8438d83a707422e9c4c690710d420d944fc86551e9a2b1c7eb807b0c821a8c32886a5030a03b483985cb189607fc65b8cf8a0e709641eb8189206a326c1408d0ea0e31aac35383df031232741408d12931b1aac353906d0d561a84353824706ce0d941f08c5313f2075c2918c3e8e373f5c1cf86ab0caa1924353871507461c6c838823d048e0d14571836706ca0f8458f898d03ae148c58a50719fae1aac32a86490d4e41c238dcfd70d56195432486a70e3641c619f8ae320db0b8c1ee471b8e362b8c1b38365163e4106292898c8e7307fc2e58b188e371904328834f0b96182c5cd47158c82195432886490d422c8419f8345047a172c3058c4a8e230dcc1ba82f305de0bb412d86fb8df61c448208c5d19d21c4e126824b19ce09ec670471199d631cc7eb8cd30e26327c0c78189197e340c0a28fd719a6062468181b1031e32fc02b81290e2a1c6c3db879d0e221ce407f8fd9007e) (ReplayFast.packedGroup 6 0x1a94139827704f2008c0f48297007212942c380b901a6168a01cc7070f6e1d1415682cb1ab100d603e807300aa029405186a5055e41dc166827304ee09e401181df006a00e4173c6a90d461a8435384a50b0e02e406d85a280731c1c3db86ff00e6346c6528039010500d60398055014a1c1c3db86ff006a00e464b805505cd00d638387b70dfe01cc01a8c949b0f0ab403981b90d461a8469290051a8e404425290571999354e0518d871b52354c2458db09aa7354c03e8d0d1a760e7c84381b900e61a8c35084431b4240442528cdd20af162c073832109c61b9a691c70b0f521cdc38387b70df2354c03e8d0d1a760e7c84380550d4a348c15781e1211209dc1148143004600b418e8321027233726c3c4a91b0e41e415f85e50886351a802c4451aa136466c68d930916365a6c6c493091a368a6c5c29f0552349a6c3d0610ddb1a8c35084a90b16138c2c381b900e61aa432886490d4e0ad431385ed00c640442d180db017201f46a48d251a963334154848b0dd3039c19086e685cf17643dd42cd855e41fa14cd09f08ed028e0518fbc82e7368421c8d9082e30f5c6b640a38d4605c4051807f1e9e128c23b8d9907d610e46c640a382e2369403980551b56032424580a305320ad416082bb1abe35fc6a681b904fe403a051c1711b56032402a86a10d4a05cc1738d4d0dd2028c0dc9005035e35fc68483c3077e0f5418e8337078a357c1668d368dd31a8431385d102e2369424580c900e6015421f8d990bca34dc151908c85cf1a9c352807d04e609dc01180b905c218ca0b9c1711b56129c21f8d9882e305cc15f82b5053202dc0578529037605c403986a305ce1ba4225cf4f08ee0fac2258d970872362a225c43f0896361a374c0551b46356c69980c9091e079405287070e121edc3dc87450e7a0b2c303826885cf05cc15d852905cd05ce35486a30dda05cc03f86e882e71a84376817102e614a435486a70d4a35ec6d183bf20c20f547e3859f1a0a3f362c988869f8f0b541e88fcc8ddb05c40b986ed0a5206ec03986a90c921a8435386a50ca6122425384a31b2635ec8558da3078613f4852909b01920c7407384eb0abe1b9c5a0829b0b3e0f546ad46ed8a5206ec03986a30d421a9c3528fc70dda01fc85884771a8200941df82d50c651bb635086a51af6368c6a483bf0192123c03e86ec9f8f01cc35086a5016212242518d7b1b4635241df80c90ddb34341398d330dda0b5c6ad41738d521a8c0b9807f09461ba682c847282e705cc15286e90a5206ec0b8807300aa42946d180e70192123c7f946e980be1aa43518173054a1ba403f84a308e611dc05c83eb20ae121a374c529037601cc02a86a11b46032424780a50e161ea439b86e90c4e174421f8d930bca405c69946e98a52368c253843f1b2505ce29481bb00e605cc85882e7a15241420b9c6a51a9201f46868277214e077c857417182e205cc1738fc721660b043748d7ea167336c35086a50dd235fc1e183bf063a0f147a68d091fd635ca84fc02501713f1e84f8fc7058235f421f90a09f8f3f1c03f86a3094611cc354905988ee0fac24380250172415e06a90609f8f427c29482e702e61a8435290a51af60b041e183bf063a0f147a68d051fd635b2173c17302e20b9c3748d7f0582415c6b946e980e61a941b78d4d00fa343415d90b104ee34dc6d281df03d20aa468f80391b56015435080c909161eec05285d10e12189c3dc84a70dd241646cc42e78d4a017c84f90b321420b0435083bf20ae14a435486a3215601fc251847308ee02e41f582e71f8e121a85ac3370bd942ce84f90b3058210fc6be50b38a5242ac03f86a3094611cc354847707d6121c02f808d017142ae6bd82c120ae35b284fc52902e201cc352836f2156427c03e8d0d057609dc0ef90af21631a9403e82bb04ee00c435184a308ed42be02a86a11b26368c69984a70192123c15490ad8c4e17443dd50ab86de42a629486a30d4a429c03f84a308ee00c421f8d4b057609da853c43f1b45099e2f28d96801f17f40078266a14b336c2948cd69b07337424b8cd6800b001415282a71af217946c14005a0f235046a385e50009428e3d486ea9f9f1a8c7e750a18d4635e46bf8f4f0a5235ea84fd0510a52353284ec1470255426e329855b0c92107c27e86a30d421a945a78b450a5213ac66b506381fe418c67b4005854a0012133c2670c1a119a2f2c6a10bc9003e152836f001e00440bd846304d142667a78da4a12f13ac3735073829641ca812d0251b42124c6d4509584f63502849c707014942467f6829f1a81423e8018ce5211b07943dd5087a10e0aac1568d2aa10f34ec1548d82a01b40346d24fdf84f20b2a5c8c5fd16991eee7ef822a8f4b1eec3d2863c964f1a8c35086a5210e0e841d28b4e95bb1a8c35086a515ba2e441d38b269e9b052c7a6508980aa4222845c27304f200d2844c03900cd00d601a80828007052c062829d0005348e6a990771a45325e0418c9691df1aa435186490d4e194c03a807719fa35248288f4f09d613f42cf8d4b0b2623ba7f6c2a50536355a7f1c59309d62d0237ec0551fd917962f28626800b0ab46a9400380aa000c3c5873b045200340028fe28007015437e871d00053f4624e8fd0a10f1a8c35086a516220e8c5684fed9fda1c1a842cd570642333a841d0090e45))) (q (q (ReplayFast.packedGroup 6 0xcf201cc36f06422b42002d06100720ac40028489025a099c09684890926126401ac6a30d4236ac6d180350b0d04b624486a30d421234248848b091e3f3c2c385e5006a364a002c0390562126c00281b91a5a3562002c49b00720ac483c86a10d4a053c00283d507860c7419b812d04cf099c7de412d80e601546a588c1054e029438587a90e320154683907319b100160a7849b00720ac483c800f00e601543748267000a029438587a90e3235f40968d4b122e36c2374cb2d0e22352c4608d7d0dd2245e35186a10d4a0dbc35e8b4e918336c4388c4a71b2d053e24d814e8dff12a46d546ed887e35e2096c2b120f2018400786a30d421a94374858b0b0e354c01a812d06de2d3444285fd05ce364a096c4e300aa351c277812d19991ba635186a51b3235346da8f4f06de2e446d2449b887e3ef424d8d31007115be23d88c0893700e424d8ffd087e3ef42538d6a8adb1a8c35086a5169e2d1c2b08b3e89373ef401c9079001e1a8c35284a3094e10fc6bc8d47204a364a0ddc1b9037635fa01cc0390d4a0acc38843e58d420acc35283bf07a20f54680417985463f6201cc4551afa115400786a30caa19243508039091205e437683e51b2e3d3c80883451b0636c482483211622184c58743e5893636c20bcc4890d4605e47e88db50936125c84c891682f3122435181731e9e36ac24a8da2807306e422a800f00e601540bc80390dda421c052870b0f521c642218ca502f2115401c800f0dda421c22186a30d42162c271855b0dd2346a01cc00f0d46194432486a10d4a02c405b84a50952128401c8b2d1a6a368c2f885d918562d2c61685fd0746361c5c682df04e505e60dc807300aa115437f83e5210e0294386879d0f1205e46d581b9001e1af42b7856d001e1a8c32486a10d4e3dac2848c3282f306e40398055014a1c243dc8721001e05e21f2c173056a018c6d48d351a960aa40f283e48dff06e422a800f00e6015435186a10d4a02c405b900d210e029438387b70dfe36ac6d886bd169e0dbc6a5908b089540961b785fb1699403622a84a7029e365a6d7c5d71b5d40163dc87769fbf01f415780b888e701fc23946ed8d461a940b982b500c63d3c17386ed1f7f0dbc442448f8d46123c245900c9b43036c05c49178d461a843528d991b421af45a7891706de351c1578da98d4a01f41398d2385c202e20bccd2306de05e22b7c6bd0add36362eb8d80992b327c1668d40814702e403c81a8801f363435180a30d4232542c3800f20c21aa43538d2d0b453636051800f192a418435186a10b0e1aa435385a307aa115c6c04d5982de1a8435281af2072340c19b83c29a5b0f546be4c978d4611de03f8476992b028c18fc4a91f79003e051800f0176031c05e80c91aba112c1b78cab00f20c7c596888d207e2cb41cf855b0caa19243528d971b4640bc68d8d3500c60d1419082ad15aa17f46d84b2d894a365a446c061056202e2225ccab059a352a0b9c6510c921a840b9431f801e03240a7c4451b5d00d603f86a308ee0fac0128473056202e406a8f2e801f003c03f86a301461284225400f806a0dbc0dc80a300e6015435186a1001e12242c584e31b1a0c7c6c9901119ae039c0a7812b0e321ea439181748bcb0afc2f2431f814600d40078d8d09120dbc24b848b08c20c7c6d882bf04cd0c7e3528891111a1a8c35084890b0e0e7c32a8649063e0ab48128c951a764044190834515a90c7e1cf855b0d56195432486a70d4a365c8088345063e2cb41f081db133a053c68d42ad8ca2192435082b50c4e0b9c2f6400f806a0a940dc80a300e6015435186a1014a1c2438587b90f521c8439e87770e32110c156800f1b2640442528c9719ad0ab62218035054a01cc0dc8055014a1c2c3d4871901461a8c35082ad0b16138c6a98d59194a34b43748d932022335a6accd3120c1354e35186a1055a162c2718055192a04b6073812c9a630ac413385e508ae3672696c6a301461a8415685870b1a162c2718035054a01cc0dc8055014a1c2c3d487190e121ee439e87070f6e1de41b7855b194a0794134845d0dd212bc68dd02f19b132566d0901119b91ba60dc80730dd10f9602a86a121590ab625284a91b41003e1b782a5037201cc0074173856a417a01cc4a91b6100d60dc80a300e600d422d803902e642c41568fcf092240fa156c49b091a36c20b9c45b20a212346a540398d461a84250858b09c601fc23b83eb07ca00940188f4f073e015435280391a1a42c413b9087055e029438587a90ee205cc1568c951a610ab602a842508721764696403988b6110c82840359aa600d424884971b4500d66a982ad0372028c03980550d461a84052870b0f521c6401a90790072351c80884a5192e333201cd079200900d66a982ad0372028c6c380350886028c0dc82ad00e60154052870b0f521c6401c8ca580aa1a8c3508d31202212946658c978b16039c271812d829e04aa01cc07d055a0154052870b0f521c6438387b70e8a0e7c35186a10d4a00e405980b70b16138c64a9011025a325c7ef8274992f1c2c3d4873700aa00c40ef822b0ba23efa096c055210a333c0a7812c992b01f438587a90e6e1c1c3db87450df20ab402a86a51ab2325413c8275005a077c0f482291a360c74190908919aa050c09c4c95855a0b2a01cc07d0d561aa435186a10d4e) (ReplayFast.packedGroup 6 0x1a8406481730c4e40442e881471a6e36946848dab00b2079424580cd0f75051e35386a92022167c20f82b500be001435281471e4a428429480d906de368c6828fcd0171051e35386a92022167c15a805f000a1a8c0a3836f18e635f468180d90b26242405c4147856a017c00286a30d4a22145a380b901b2163c64140c9817a02ec25484a700ce03240a881471a12033437f41519b460334682414786de1a9c354859f0c92194c29484f30ad903266be80cd1a05031e0028c5f019a320a05ec00518d6093469f40bb81760a941518d2a8177051c6a04067894e4074254848920060014052806705c602ec05e8c5d049a33a205ec489094e4074052870b0f521cdc25480bd1a5635e46c69016817b0c7400282671e4a09346b685291ae502ee24484a7203a029438587a90e6e02c415a80bb04b6338a05dc489094e4074052870b0f521cdc25486550c9202ec19e8fd91a5634cc69b852904cd0036006826281771224253901d014a1c2c3d487370e121ee439084a9000a02ec1b7800d049a08a4633400d801a07940bd8d330a5234da05dc005049a31ca033c70d0f3a1e242448d4919ca351c6a58d4d19fa14a42c984e50ad50016033905b0896019c05d8fff092201ec15e80610d4a1a841df86a70d560f0c19683e303a602e42548337000a333c0df8d5e81771244033844b0d421a9415e83c3063a0efc1e283d501920c7c35186a500f6061406f8fd7000a02ec7a681bf1a1102ee66381b519b500de2548172800b41840338005006e0af405e80bb019102f6033848f006d02ee2518fbc806f00141e883ab1ffd001605e806708961a8435282bd07860cdc1969079006e418435186a5017601ec0c280df00ce1a841e1831d077e0f1400280ff00ca0f540a88fb7018e098412e82df12b502ee35280670d420efc00280ff0382339414d826104ba339c1ea80bb1f8e0b7c40240bb99e6337c66286a90c921a9c35286530952129c67a84fd0b3e3f8c677403780ce112c35086a5057a0f0c19683bf00c2015435586a30d4e124403d818520aa037c01b83e303a602e42448499014a01d403b80ba8933019c35086a5057a0f0c196831d00aa1c2c3d48719093241d4094449980ce1a8435282bd07860cb40028a8a806f1a8c352807b030a037c03390550d420af41e18337063a0efc1e2907900c201541ea80c902a2031c056848900ea3fbc0528cb5006e1bf2248c0670896123e35086a5057a0f0c196800519d1112e83083d180ce001432a86490d421a9415983bf07860f44543834087571a8c7a780050946325c01783eb1f8633b421c8cee818b031466e42d599ca17ec07f406780ce4182156cfed212234f2064c6ab0d521a8c35280c88383001483140c7999a3d3467e406780ce3ef2062c5fd1999019e00286ab0d521a8c35282b5018e0ad400286ab0d521a8c3528067055a019c06282b5000a0ea41d581c102e60b5403182e7091d0b5635082b500ce189c2e880c5017a001402a86550c9205cc03182e71b520b540078267068a3f5c67182a9211d0eae20f81c102e50ea635486a300f601e403f8c93090615bc67841c185ca2232033c0c5017a001435186490d421a9432980b10912128c25484a7001e019c21f8cf30dfe368c7eb818500ee336427e80df09d6302459f83a90755019e00284a9001e129c24480b1017a0ad402a81c100ea0a9405287070f6e1be403343ab874e1b9a0a3c2a91a49031615a80050d561aa435186a5018a031e6758d7d00f6061401080ed018e129c37640c5817a0ad400286ab0d521a8c3528147018a0ab667980c980f6061401080ed018f112c05c40c5817a051c00286ab0d521a8c352843f018a1794677807b030a2234076844a818b1a8415a80bd028e189c2e880c7054a096400280ff00aa1aa435186a502e63d3c062807b00f2338c67884830916117443d88d70756423a062c6a3017a051c0b98f4f00c610fc15a80c7054a01d40028055055a02e4007848f01b6029438387b70ef2031422b8da6818b02f400280ff08ba12bc22b8db30b26342a05ec005018a02f40648d07195606246794147800a12a400784a7091202c406382a500ea015435186a5014a1c1c38587b70f521be438c8067087e33cc37f8fd7030a336406f80ed09d642746614067800a015435186a519de3f5c0c28cd501da330401b814700cd0f961909096818f0ad400286ab0d521a8c35280c720f2352c672807b030a03b41f2888d0897035406d81ac87cb0014672807b094e10fc0e0403580f600d2063c2b5018e05cc0318da91a96115c6a840c788960ad400280b1094612a425380c7038202ec00782a907c9112e05e80c908950f9603b8489000a0154052870b0f521dc421f8cf30dfe36bc7eb901519b1070600286a30d4a33bc01a8d46818f001435186a519c600d469240bb800a1a8c3528cf11a9200d68098184801f06f40e08cdb1fae33d2002c005018e03246ae800f000a03141f2400f801e001406380bd019202ec01a448d85a602e201ac6a30ca2192435086a51aba35f46d8844b06de245c5a68b4f1b5617f43088da316963d3c25080350be102ee00280c9017a031c05d800f0d461a946ae8d7d1956112c15a836f00f2220c05c848d048235c2246c4a70e221a8c32886490d4a34d46d785ed1695099e5938adc829f0f1c56e412d86aa)) (q (ReplayFast.packedGroup 6 0x333c66481b301960f1c7ea827904f61c6c666408580ee05bc07f8fd700f6001435586550c921a9c6398c6d18b600ec14f8057037a0f8481e8c5f010a0f1c38d8d0d04f20d147ea8461029d00ee03b818703123f5c0028c6d18b6413462b8c59053e015c0de803b018a020c38087b90e12032464140c5800a09e413e871b18d5030e83c805b116233540b980c4810b3f5c0028c6d207a316c62f81bd078e021462c80e1028a00147eb8c5b00ae01dc35186a103921cac39687a90f3a1c64386812b014a138c24484950b163212042c00518d631b4355818f18ae0a4c13e85fb0df5019e03b8085014a35740658d06807303840a28128801f00140078241048631c2007c00d1fae01ec00286a30caa19243528345018e061401680c3017600e403d86a30d4a061401680c301b606240b780ff1fae019c0df82e3001e1aa424180cc80cf0f5c126806681871a947e9400f8d461a9403d818501be00840b780ff1fae1aa415a80b90906122425484a7001e07046a48cd71b46329c6d28d9300ea030a0e0c1c104cd06fe0df8cd083bf0014638406784ce00143548c6718fe316c190845d0906019a063c005018e00e20e9c04303a503360668d6c83a71aac3548ce0819b099c062845d00ce0c8469285fd1a75031e00680c701b2093416d871b0d561a9c1ef800d1fae19543248345017635b4133805d1fae06ec0b780ff0d5201dc230845d1a7e33440de81bf00ce120c0c780411a523f6439d878b019a050c03640cd8e1e1c74052812901c232d40668cc28383117403341bf864234a2033c06715b106ee02b80591995031e0b780ff1fae01ec00286a518ce31fc62f8c5b055206cc19080c7191a17f463582af0e2a09da063c07700b2001435282b51906031c24580a50e161ea439b81bb045a077c0f2827718d506ee15a80050d42174431384a71912175c63d400da0c200341218005048231c20b9c4a70bc905c603e8f1882b30784067848b053a016435080c90f761c1c2e887b70c4e1d1415d90950595019e350806707462bc20a8c0590455051e03e86ab0d4a3fdc139413f8e1a0292006c00d20c103262459046810b122c05280cf019a33fa033c6a30d4a2b54568845d159900de0028038801b3ef4352800d00fa0abc13b82cd000a1aa432a86490ca6120c03384a9094e00dc67a8cef19d633c462e8ce319e6324c09f847b068a331427e832109d62ba201bc00d00ce129c25486a9059a120c352807d055e09dc12c80050d461924329803718e635ec6be8c951afe35e409f847b0a52334c27e84eb1769019e352807d055e09dc0118da8806f01cc033800d00fa0abc352827304f209dc1669077203a00dc6c880c9027e02146998cd71b26368c6538da505520c8407380c389d6030c3734085806e192432a8345203a01cc16686a500fa0abc13b81df04e609e483b814701ce021429482d704cd02166d58d991a3e32b41f3803d08f6030c042801321461c0a0a3c6a909061a8c35086a5214a3364648847b16662efc1d38aea819300140648c7e827f00b401186550c92194c126833d09e60502064c00518ce320c6318c57055200f423d80c3017b409c042400d801a3ef4033c0bd19d606f40078067198902f60dc81b70376334c033d011006d00360068fbc80730324639400d801a0b54678400d856a1954324800d068a1aa435186a10d4e019c05e8063083e129c01c82e70b0e01e424185a3027e35f42298d80827f1a8c35086a506de215444c8885112221ec1d2845d02e221da01cc2b50caa19241a286a90d4600e406c80b900f2120c09f8d7b214235f42b78c9e827f1a8c352836f10aa2214448887b214a11741908d32817b195432483450176400c01b8039017a03261268d62817b194c324803709fa05cc352836f017a0324852813f1a66364c6d2832109d62b3a064c6a30d4a099c5688b3f01920f5c0ed8997024e334209fc6530c9213f435290a50a5234dc6cc832109d22b3a05ec6530c9213f4244901d0d521a9c2cf80c9214a02f40738d331b2636940a883e481931a8c3528ad10ada34dc1908cda817b122429490a51a121bfc07380cd1fe500e632a8649068a001435186a518ce316c6398f250071019e15a86550c920d1400286a90d4631ac6a08d491a4a333402e80d90642019c25380b900f221ac430848308ba216a033cccd0d46192432980371a8e13f46a684eb0a522c02006cfbd017a017c00282b500ce036c00681730172404400b813f0192317209fc0db00be056403640c9800a1a8c3528f251f7e31ca006c067000a192432984a9094e00340648c5c801b129c2548067000a1924329813f001a0324642413f800a19243298c7f019313cc09f400d894e4074244806701b602f405d90030a5200343dc87090f0e02940648159027e138c2b5858d05c6077209fc15900be1954324813f049a0cf2064c5290952001435486a30d4e1a946398c8306de12b42cc8b46801b14a425384a9091202c406d86a90d4e1ddc0648159001a35f46bc83e708ca11e423d8c9f0082026416b859903b90036254873d0e4214a435186a506de00343038b4c81931cf40028c6718e607941b785fb04d1019e15a805f0176001435486a7019203fc6788c5d19e6337c06c80cd00ce05cc05c901100f20ea42cf8cf5090611742c988c481930ad405e80bb2006) (ReplayFast.packedGroup 6 0x1c664648605127d1c4e4988603127d1c46303893e8e1f0b7c318437785da0dda386c1e904e11c2e1c887098a9a1ae2379c11d059114c6259853086371a1c18d415180b21dcc81086f3204600240a8470780f2034c05c40a38ab23d7c1cb80a28e0b152c14f470388e611dc1f58f2e8b43154c0d6459b8b421abc2cd470182ae02ea37fc65d1e8200cc2d982248dfb05b405d419d833a1ae22f1c5e10bc6197237dc5bb0cb91be633286b887eb1a2416a43f387ea0fcc32e46f187360702377c55109011bb62a084148dd704842ab81a88dd312f411546e78af61b5c36746d19e6e1662367c62105a91b3632581be8d970bd40e046c98d0e1b5c2bc82cc8d3b0efc1e083910d391a7e2aa86b88d3b0bf47a4469b873a0a52248c1e304ca1244101469785823cd2320c2ed06e118f6185874d0ece0f2230ac12b1e8e004a2fdc3e90829179601884168397164427381cb191e04aa247c48f1fe1173e095908302ed173623186188b1f163c1dd45cb9e8208922c7c2c105a915be36382c1078105e60bc8fe5085915b616080b88a8b0fa420c454389160f2a2a0c3ef07da197229fc6d31e5514f63a9874a89d30a6c13d81e3206e0992272c6db1e591246248873e86871a3c19e433b8676193c1a144e180b21eea26fc2ab0c29137603a907089b7156c4774495892a405226cc6a51ea1000e0d8800289770a8c81644af88aa3852256c6a31e7905d6039817484cb01d4132417780e605da0bdc07302f5119e03b8466884b016c212422d80b208b2097c057025d04ae02b812a810f01c4043403d8cbe00f224dc7b10f4d12663d88756885f1ea421744918f521cc2247c7b72125122e3b6876a89131db43b0447b8f1a1e0a23ac78d0efd11c63d0879888df1e843c944338f7e10ca232c7bf0f21118e3c5879e88631e74218445f8f3a1e22225c7b90e5d10ce3d1863c88631dec25d40138dde004a217c6eb002505e602c8178885b039c02b8ffa8857155c7c8441f8d023ec21f2c6a11f650f4603e8f60875701f47ad43a98cbe1a721c4c65f0d3d0e1603f846e813301e404c43838cc2172a18bc665062d0c663328318870301fc238433780fe11d211cc061047109de03e827684df01f4137427180fa09c2139c07d04e50c7e03e8f1684eb01f413a431b8d421b4218ac6a10d9d0c4e35086ca85cf1a941c142d58d421b22166c6a10d990b2633184da855b1a8c29f42a98d46150214fc6a30a8509a6351853c84cf018c216414180be0502036c05d00d904f602f813c8277017c09d42638cc2173a12ec6610b99096e33184e0848b198c26e422b8cc61362114c66309bd074e33283148393199418d41c18cca0c4a0dfc65f0d3506f6352838883771a941c241b38d4a0e020d2c6a30a89068e031842e830b018c218417380c610aa0acc67f1f35053e3328f4482730fc479f412980c23c2a07fc00518f5037e0028c76819f001463640cd800a31ca064c0051911031e36b86b8818b017c0ad81388187017c0aa8fe8817b03ac05dc05f02710296370863281131b842cc4085834a1adc0d140838d6218ca033c3d90d7100f634086968077018c21940398b0e16242628542801f158452b400d807235b400680391ac5003601e800d030e062403b816f0caa19247eb8039067e03fc353800f0d560f7401d826708c211740339079055a334402b81bd010608fc81a8d13197a327401f80c10179020e00780391aa9019e006816f0caa19247eb8039067e03fc353800f0d560f7401e81890d5206fc24181c0807b00e46b1800d001e00e40ef807702de19543248fd7067e03fc35386ab07ba099c230803d20f208fc1568067055a355468081bd00ae032c1e390011fa9019e03b8fd7198e333c06283c7018500f600686550c923f5c01c833f0d4e003c35583dd03be3f5c0b780ff1b1606fc0dd826708c2074c02e807b0d561aa435186a5030a037c07681ad01a201b40a18cd1037a04a480380668073003c0068fd7000a00e463f8d7b1ab6335c122824b1b16015c6998d1d06420784114873b0f161c140428189194e01c40608283007a020a042c00d001e00e40028c7f048a34cc1258d1d03c235ec6c58fd719ae015c19082290e661edc3a286550c920d146ad816f01fe1aac35386a507c2341406583c715960b2412f82790e36352201cc16f01fe3f5c03d86ab0c8219543248077010a09141258345037600e40c48163052e061c38d8319017602940449035018e0f140eb871300ee1a8c35081bd01923f54244849508c2161c69b83211421032606780c11955031e32086490d4e1a5c1b5408981761aac14b81bb0caa19241a280770d46349c65d8c9b1a1e34f4842803f050207841148a110e7611743c58705011102966678c91196240d4060900a80733f5c0dd816f00722a3c6958d031aae360468a81b101963f0c0f0829d00ee05bc07f80df01da32fc01f80c70f7608ac22f80a4818f01dc2eb8fbd1af2129c0ac8d7c80731a9c35583e11fae1954324834500ee05bc07f826708c2118c7eb81bb1b16031403d86a30d4a061406f80ed007233ec67c8cb50642078401f8229014b004c378873a80731a8c352807b030a03b40de8d8b1fae06ec01c80cb078e02947ea870704f21edc38d87290392051465b827b197100e60dd8d271976343c84281e11fce00e2062cfd7198e)))) (q (q (ReplayFast.packedGroup 6 0x239e058807f00f6193433e858903490f4e2a88c5c8147316c1e988e70145076e0ed83e2814731ec0518c5911b614743f448e798b60f4c4738c7b8aae0e5c63d48e78a2a181c4734c6d8ab2120a051c0b1015e007c03d81cf0146233e30688ce90171a1c2c143d387a6202a40bc2190705202e4058c590a2a205a1e9c3d30f9e3164291881687a70f4c03c807b072e04440d543d38aaa2022033cc5b06ce0f4c636886306ca019c2ab8c7f0f9d019e1b287cf00ce31fe28e880a80cf0d6c1b28663072e019c3754c7b8cc61d8263bc605104931ce10a829098b30e5c03c807b18b131c6303889098db0d9c1e9836506b60e5c37581d70c0e1fcc291892698d7395c1408eb298cf0a0413d8e4898c71eb43a6873898bf38d413e8eb098bb01fc03c848298b702bc03f86a10786003262cc55303ae06a2467c607119d315e22e852a985b01fc03d8549172130ae33d8f7487b3097c22e8ed51cde0c8475b43d3872e01fc03c8027002e01ec1b2835b0fee1bac1e983d903ae00344958c2b0356048433186b89857155c28b88ea8dd701e4013801700f61bac0424bbf80f201f41494b91897e0a7a5c6c07900fa0a52455c12306491eee1cc87ba90c70e54431489f872a0a4a443c607100d21f61d388ba90c701e403e883c88eb11d4400485d80fe01ec262857d03491ff63fe86071091216e4a08607103d20f616b82928f77084414a47519ece1f0a23ac60710d5031603f807b098a0a7a061c87d004e02ec0a0812300f201ec3a880c50f7611d435786b101851eee0628027017621f409180b1015e007c03c807b073e0eec0e780a3010a03e408787bb10b6181443547bb8f7620f430288488f7719bc177830d08fb14f4192447588ea0e5c0e783de818706a406181aa88eb3e1403c807b08fa0e6c0878b47010a070c42e8475113d11f603f800d1f0a01e403e87bb073a0a4c14a8b47058607ec443889f1c9a3b9c6b086b9079215643b3874d08fa1ce441e47bb9f0a1eec5a3889f171a217642e851510c5227e44f851511552d1e03c807b0aa607440d447bb9f0a1adc5a38b8d113e14543dd88aa971b19bc177807900fa01ec1d084751d9a393419281c30eaa1264042874d0ed203e41e4830d04fa1ff25a3c6b71f0a217428a87bb10c5221e4438515113e0e8442e488791560e8443144758cde0bbc1d08f8c818b009c05d875110fa050405780c50d620e741cb83bb08e91d4603c807b02b6055c042447580fa2d3c43788b710520e84766825f1295031601380bb028221f4057807f00f201ec23a81cf018603141dd81ab0d5e15645a788d310de22dc1d08e4d08fa3b9a23ac027017605047c2807900f602140d480f9021e055c35785590a9a2d3c469891511d62134259894d0ea211d41fe84d290fb009c05d814100f201ec5c68157018621f444a8b4f0d5e1ac40d4487d804e02ec5c680c302823e1443e807900f62d1c0d485530a2a221a5a3c02701762e34087883510aa19bc17580f902823e1443e8123015e0e5c18683bb10ee1d2c3a98325074a14545a34b8d804e02ec0a08f8510fa01e403d8085018a07444438b910d622e325c8c07900f606ac3578b8d8a2a22545a7c681037d2d2e24d87c291df0e544774b47910e1b2444c4b3f809a02620fac1f503ee1972143c07505362b1a0c2c4a7030909be157828703d209ba596c04500d92c9e370862c8f7b1ef43d54779898a1de2379c553097a1bca588c19f017201ec7a44ae395c614b2587c4a705a92bc6027812095d71b7435c4ae98156077256ec6d31ed520264128605101118662fe8618833f01f415c80b8833b067c0ce40f381e63f020bac1b702ea420c0954ad980a600ca56ac1e305024192568c6d705a92b363408acb8dba3daa547c5b715171a3432e4a8781e20502388c49f0e21265e17a839b03a5250e1be82b9077524fe341834d037d24c606a809892433d943b449178ab2025c0d648f78aa61672477c2d707c50e261b3838891c7043c0e948c9842207021aec11706ba074a462c54f0d71220e2a7822a903b1a0c34c47cb898a0ab23cec22b0cae3d5a38cc2b907811c4e32f88c4883b1e744a186db08391c461f88266883b10743e5855711c510764418711103a0e7420e879d1286197c11586530d71107638c841d11c6102c38947ed812e0a5a20ec8c90f3a250c36e87ec8827104c00e841c9193144c49048c58db61ae2460c04d08fe22c61f58414911b3dac32583829107238c3f6c79d1286140447b851b0d023e243f647cb8a26154c49047bf8a9212fc16447bb83a21e623dcc2f71e9114ce2b285328f6f12fc11447b187460dd23d4c35d03911e9e2a58097030206aa3cec79d0a3e24823d1c68f067d1e8637182e30c591e7e25e82448f3b154c3cc85530f9601bc370863301b61b423ccc6e10b451e4e17583a506490fb632b83831eae014c1f684148f23153c3c6c4bd05911e2e205825c8f131d747b2894c8f0f1a3c09a833e8f071b8435c477f8a9a1de23bdc68f026a13da3bcc18105591dde2da80328ee71ac431547718aae08aa297c55f0a5d1db63718fe08ed70ae41df47618dc61ae23abc11b04511d162da85b300651cf625f82688e77198435c4737859e348a399c38f0d711cc631186210e56167a397c62301711cb679483ca8e57075405c4729823a0c62390c1110591) (q (ReplayFast.packedGroup 6 0x11dc1f58ce49a0316ac3358d009e573e043204da98b5619c46d44f258aa2022278fc3a3174e3db43204f1b9ede14c278cc6db1e0218aa387c94d1f462e9a1facf010daa057c15c870f07e93c0625182bb1e013c5e0fb8277016e11dc785c3f907d63d5a0fbc1f703d20e0a780c277006211da6c3cd870f851f1609a84f48f37195c32584f288e319c43088dff0f3611c41cf87c48f3712cc2d586711bfe1e5c3cd849b08f60ba47808530996f32dc23b4f0388ee00940cf4f0182de330a76ac5b11da9364e16b8d929d6f159475b4ee18d0213ca76ac67f0bcd3b3e125824d052d3ade2118f0297af157c2b08bd69d670b6c3184eb18966321274ecab70a2a2b12738c6cf0daa34da72bce57187939be3e387789caf157c6174e499e221de271ac5651dd1356e36a82cd1a6f18fc35c4315894634da16ec315073a0ae416e4315804602cc13b42dd84ee02e40f482dd052d02a6235846d00fe0c540544d558c062cf2054c0a9012e0e742a586a3035606a415680ef0c8a3c7c3b086e11ab635546d7c10d03b9356e1ce815582aa36ba18ac07f08da11ac0548097073a05fc0aa82771b5e0abc6ad426b86ee3e0439c415f8daa0c520aac02303d21cdc14b40a9812e0e742a586a304d6060413684dd095a06a415680ef02aa1914326865b1e3e02a43b08cc30daa1b840cf81dd00c20f040af83409b5336a46ff4e158846176a6ffc5ab0c2218026dac3a316b136ce0f4825c9b632d4c1d18c3e9b5f09dc05980328ec30e543b047c58f8a1b026d5c40f044209726c3c7af174d02a6054808f1b0d36a624d87969b4f0b7c69b4da5881e121a6d1c1fb061d36661d190449b2f08541c14d93842a0a5a6c8cb77056f180c5bc41ef83de0adc13b4d8d8cfa0b326c5c509137d361e6aa80329ab7084c14b4d55890e014c16cc2d9052d352e5f5860317d933de13580b899632a743018a9e98cf154c65841cb836a072a62fcc6718bd33c6262877a99df19646a54c958cc632523d3c2b31b4105d607381748a6712dc29944dd87221e9a152c2a509b9136e09184da892b016c24a4ce98a923552471c39b11c533962ac8ce891cf1a04473435d87260d723bcc3a51f2912b62a68778800b00142564ce380e61a8c03b8cf11e9e33bc03a8ce520f2338c8588cf70ca219246ad4c71873231c26c1c6dd169d31de3068c768697043c1a54c9b8daa326a6c0c6d31ee10c7e15b831e98b71a9462d4d7f809608926becd5f111135ee126862e9af3006c00e8d7384e202dc1c04d71830235ae156865b1e91357e039807506ed357625482bb0171356e2ec85f108393566297890e9aaf193c0d948f783ae23da6aac1811a79354e17e833c9aa319fc7b94d4b85ce06f41c783d09a8f19642f64d4185ee0e341734d3f8a9e0b22681cf4b0886340a29bc68f09de0d0207ac0f50a6d34f625f82ac9a7716e40194d378dc618c269ac3c307820e2c7a44d3383a21cac2bb813a875707bc1d54d3181ea14ec7e043f5877e0fd41dd4d2d894214e42c34d2b8aa60e743c1470181d60cac38043398bd6179c19c868b02810f7e0e783970db20f7a225c44b0e6934a6282850b0a222fba680cd010d291d0e2aa8228850f41943a182869a4f11446c24d258a96120a691c5570f19347e7ab8d1d8cae08a268dc06300c21a2c2f64d158dc2167a687c06300be195c32584fc895f3fac00640cfa0a6033a02ec06300ba12bc68a8d0f1c21345622084431c312b561518ad49a270a8c8144d0f80c6340a3dec7bd174d34366fe843b1bfd342e1dd8e029a130e5414b4d07a0763dea682c18105fa0b9a681c45508b23c02680c4330f5533fe2d8838299fb195c32584f8999719946654c9d8dc632722f7c74d061d17ae2f7864b0bd533ee22c84431ddd33e6767827d1dc133d636a86b899e71b5439d4ced8cd21afa675c6e31eb933a604b848699cf0e8c7d34ce18e9a0c2a66fc1b7201d333e1c88cce99bb0da4272463d85d618f266cc0b500c6017c2c48cd90b0d336e25e84f895bb19f456e4cd9898a13e266bc22d1fca04ba66ac3a51f2a334e1e48cd189161f2248bc39d122d333e2a68181034d332e1cd8f1a99930da429f4cc78b6217b20dcc1b703723e32662c6570cb607e2661c38f05cd330602080d100d932fe7a18266997b129c13346cf8daa1b3a65dc689062514de29b8fc099730e4478d4cb7898e32d61fc865c82ab055409d45cf85620a240f78270828b06dc07381450b9d32c61ce81a90b4203b47e04cad89460fe41c04cab8af2329636b8598993f017c09d802701713276352838b0d71326e30d868505a9325625e868f0cb9324e260841699231a3c27b434b8696265a647c5b11ead22c61c18f5700a622c2646c68f09e532260198f0f02120b22642c55f0a55320e1ce8097052531fe1d283ca98f73d941854c5998b2019a638c07900fa087c14a4c5980f201f416b82110521019e0338c711009019e62c80668147181c41440678146019c484c6df10510f9634283e48dbf181c4a544758c1624ea033c0670dbe2d3c36f8475072e197c62d880f1e36233a23ac0670dbe11d42ad892f1e562422497c07f00f61534154447580ce1b7c23a8f2b072e138c03386df018602c405783c30b120f7c0e7807d00f63a7477483a706de1fec0938e70921324bc4848561123524be2ae8565125d) (ReplayFast.packedGroup 6 0x29c281eceb10abe11ec3e38fb70c0e29fa174c45b0a2a40f4303866914da0ba43d685f5174d0ba62d584b30f021e543d2853105d237fa81ec60714c53fee28c8ffa9f6f184433886be9e8f40bc3b080a91f6e0cda054c38f0ec23d1c0548097041a0a525e4c235179140be81790210a2a180c7f850398c0e29a281bc605152940d60548c82a05f40a47de8515178140b63028bb8a05302a4813c2db19054096540860b18910ba612c82e8a0473c2c7ea8476a043180c7f9501d8c0e29ea80bc5510b31405631f86430bcd0ba60b782e91e91119623287aaa02716ac17586790865404617286329c2b16ac3088e14944f181c513477784c60e0c2078776a01b181c52a4d5b9ab618c2805c2c30c6529365268d790c162fd2526ca4d200f180c5285003a0f618ca800d0810c653ffe011819e9ffb196426c4ffb8c0e2a127f1c2fd0d1a0d027dfc6811f3535ce32c8f569ae316c43468fbe8ec335cc3b08d709eb71a947f14d7188d6152c0c181811ae20ab432d839105ce0ae4138801b00463d6c0cf4fe3872206047f14f5b811a06a47ad81aa9fef1b8c36d8ba49fe7181c53c4ff18c0e29aa503cff1140e182c55f43cd83860f32246c2e509193fc6301860714093fbe33e82d49ae735cc6b84fed85d60c2a6b8c54d072235c265ac3f719693fae357862a9fd318143038a429fcf1b6c3154fe599fe17ac11d862e9fc70ab432286b89af3180c3038a4c9ae71d846b98d791aa73f4c5204bc98d1a354a520cbc90c1618245204bc994ee18345e44fe1950218345e94fd98db63f56251862a9fa71814301860714793f4661b8f8d8c1629ba6b9c02d005e35ca6bccd791e160e040fb8f428ec33e343b04fcf8c0a180c5d64fcd85b60a3a7e3c2c3051d3efe11a85ec9aaf323427983c11aad3e2616d8f88978318143018bc09b5f36bc6244fbd8c0a180c5e54fb787f222c27d9cf0b07013ec62518630830713340c182ac8c770ed434482cc89a718ec2694fa78c122eba7d1cbad0c0a2fd27c8c2db0c6536be3048bd29ad7303c3018c0a8ec30e3c352854d03020ab46b58645099a0fdc13687610e660e0437080ad1e8602440d58daf03513e361c7854b015235c22a1c5430f913e2610a828e9f03355c1664f75896634027b7c60318713d9e2818c0e8e671a943994f199e1e08aa2f8c68b0be105560aa8db11e7e15541368f1780fe3c3c11582c907d604240194eb78c223ada618c55518613c0e16d862e9d3b147c29289e49b6315542068095090d36a631b86c29aab00bc23b4d158ac2301a5a8c3eb045505562aa807f097e11b423582ad16a20e7404b817f02aa1d5e2aa840d0ead33de28f850d181d32c63698d8c96a311ac236807f00ba2d42618c40b04552d460c1826d0aaa33dc019808f08e3103424343f5805a00bc13b8377816e11da19cc16f06ed0b76017801d024102a60548471012e0e7412c83f505ba345419c8b5118623c5c7c08d551f22180c6c88bf917d60e8c334855f0c823e3c3614c319e2e3c647d38bfe96a33c5c658433981520e7404b84711a2a0fd47808f4f186236c474e8f1704b2116c7c48f8d096614543018b511b520ce274ecf1708b60e7404b8d1518620fd416e8e9d0c063d3c78c8c391f4631326d4c2ed1b513a7678b8f191ee936c61ce80971a2a30c46d885150c063c5c55a4db1873a025c68a8c310c063c5c78c8ac09a2b15643818d15016e074413b801b005a3f0409081aa98633a7416e83f51e9e09646188c7b187e19a428a851d16a636c44f3850305da190460784f50eba048c09a8499064a2c5263dc5151729308628a8c2098630b741fa8c7b073a025c16e8c3104b2116c7818f1916be30f41d18eb11ede1902781cf1918a531ee78c8ba4986309645a68b8f18620bb41d183710eba3d9c63d4e9d812e0e742ac8f191d3a2b143818f031edb02dc01a42dd812e0e742ac807f05be1b8c18a829708ee0b7401783e1039e2bc47a6cfc103553cfe0128f4c9e6b070c1e54aeb8cbe2baa6d3c4c70065356e16183cc88e302a41368097073a156412c8f471ab63db479f8da71f6211c4301851f01122faa238cf351e9e116c23885150c060ce62ac8089186a140c605868b09e613d432b84c906713ec67c4860317f13e262ac86030a2a022461d4da7873a156435287131f12369c7d3c60317ed369e6d38f350d4a180c1ce85590e263d3c22d8fa31e8a30e27d1cb9d0abe3ac423d87c70ef22c6c28b84ff13e21f1460b4f898c06313279fcf3504da3d1c7c48f3f1f23180c5f24f3f9e7e3e363018515183d369e79a8da69f130e742ac86a50e263dd63018c269edb02a42ac839d012e356c35287131eda3dd45ff8f818ab2147c0448bec9eeb3cd42ac8f4f011214647ba4c3f8a2a30fa7bac4b3073a1564352871308b630f4629855f190a369c23d8ba51ee31f1c3bc8b1f0a2e13fc4fb87c518393db679a8559073a1a943898be7185e145479f8c209ecf07ec7b0c2db052d3d7e33a83a50d813c0e0d481d10a3a25f26adc6a51ab639c41be84771e0606ac0d4802f003a3d6e0e681209ea303e40b781aa9e8f15641ce86a50cc21ae404b87610dc233942038f471e9b02d423b4f4b87f211da74ece9d153d3d1e2ac807f080e103c23b8033015a05f40d581a9020207727a2c6e10c553cfe3708eb29e7b1cdc3184f358946))) (q (q (ReplayFast.packedGroup 6 0x1dda82ac07b0052409a7e8c5011821248e2838bde841f1a941c885570e263f4420884090aae0e4449182f7023a403418c820f1557017481f492392463f442058aab1f0a415428f852112fd2aae4918fd108162aac82a5059a04e07dc7a44aab8a3e141c555505788e62ace25084a302a92ab6290850712ed2a8e5518ab30aba2ab2551c5610abe2a8a82aca970c0a2ada829c0b304e1414617381bb00fa4082823c0a703ba1baa81fc391204200cc0be9026a04b149428689d092471a941c8855719e6248a811c0ad0b05408618183050065403603d8079035533a60ee81a881a7069c0d580d303b9248e2ab8923097e33a40c0829f094208ac20583eb07013ff633086a5060616d432e4fe9847a06fa491c9230aae0e443528fd10816147c3898fe19fd23f827ecc5571fb13fee34682350b6217a27e8c5570f39334e66986c09eb316d42d88cbe9b473d5c7fe82629ae703e46d149239fa23d644918a698c0e181451d49278bda17a4253817292470c244918a6f124e29a42058d730aae0e4433086a5081612140498f5704c6195c32584d902fa1bfa7e8cfd11fdf12842c34fd186120222784cf5f074a334a770c2fd076a0b9a758c2fd076a06ca534c60d1789291e1f58336948312f477041558da63fba044c0a90112291c0aa8f0920a105567848a47066e05547858a40948f291c758815501523c2453490250a3e3f427ecc11104b53ac678490230daa3c24054840b19ca102c52f8eb09f6f182461b4f3f96de18345184ef5978a18345374eb788163d5a6d8c60b14613456352900c94bf16d47ab41558152055436d8a5f0a9e166252fca5f015205545348ffa96a3157c68a4a698aaa3f6423b83f716a1297e054854902aa12fc5a88a5f1fb20e0252fc0a90a92055425f86db0cc61ccc77a86030c0e056453587111dc2141c52c4377874a0b42044c54f01110556784837702aa0cdc7858fbc86ef3c240aa80a906ee198c36a85550e66408c810437786ee291e0548f091b62155479f8fb686ef02a40aa8f0906ee180c78480a9098211dc25184bd02aa297c5238ff294bf3c240aa8f4f0c0e29a45428a7f1d6e297a1bbd0211d620c0c1bb50358d1a16e432e43778722155420583770452121c0c78f4888e31554238502980da095a238c09308e1409e7a482e7057209c2758c391204e155479f840b1e160ddc814848708ee0bf40498eb0a0530e442aa840b1e160ddc24384771e92024c0be8f42a04f198c2aa8c9c82ab3c240aa80a9066e155c0188f3f003a3c5a0aac60302a93ede78b826d204d05560548fb702a9405e36a8cb89a3f044468f41558152405c0aa9026a02f02a480b851f1fe1405e1c885550816121c11586570cb61e2c26c818f04b535e62aa840b0f390dde78583771af1403617e8c949fef15946054fd38a1a302a7dbc55501113ea602884169e1333a40544ef78b6a08241c14ef588163ace25f8549045536ce345865c97930d545e44aef8c062e72524c60515dd1d862a484bf062b014c174c04f045102a63b082e9015236cc18a904717fd0c563b08db31e1611dc18a82e901521d845248db3148e2fec7858477094602dc5f38f4f16f2408c37086d517da30042af8eb315fa0f041d287bd1dea174c77b4eb38a4614244e487c517b936ce17480a917ea40a43058a5094931d8417480a9175e0cdc1f583f90c123d5c5fa40a98ec202a48238a491b6602a436d865f0ab21cca6d9c0a90ec23fea5d6c65f0d4a0bf4341865c81531d840548bad1e1611dc18ac2e3062935e66d982709aaf193c2f64a4985d235e2054c0a90daa1d8481180a905d21d845248eb31af1292636a90528deb1bd434a40a98ec22eb405486e1204502a63b08bad1f5202a4523cf4f0b623f947ab84a3080e11da054cfd305d21d847a7845b01523c2c81184770d6202dc3038a4b149e29242af8fb70f821e043ca8f09190a37fc52384b104b2355a7e9c2e9015240327d4cf0b066d2eb63018bac9ce3183c1618630975b39c437082e90c0a405c5d64e718c0639c27c0c2fd03793d1e1d2863c9d6301fc05b846900660f0418281b29ce30ba45fb8b118a3e2faa1e6c2c307990ba63b082e90daa408c75885590ec20ba47588eb31e7e2c4435283911ce13ac6758876105d21b547a38a409d633ac43b082e90daa408a7b8c3f709e53ac63b082e91d623acc7e98f3f162311dc01883eb1f52188c13886d5072232e47c086471ee22c427d4c6d51f520b527e9c6d50d9e3ea631f8cb89ee315647d44eb38ec23cfc352807f071e156481a8e710e6d3ac63b082e90daa11cc7d882db1fa50ba63b0903f05d130868268c2485d31d8461086e120460ba46108eb10dc2405c5204eb19d66308261fc5530b3130861748761205241543308f0b066e32e47a7845b187e308428c8c3d1fee3ac42af847b1ee136ce2da8db2984330846174c3f987e314a82ad0250a2a3f42829cfd508e540a63b0902920a311cc2518f02a09b18245dd50498a2a30da174c2e90ec240fa823cf0b1fb211da81fc6db0cbe3fec65cc6a519713fee7ec847285d31d8417486e120460ba47fd86e1202e3f4a7fdc2e91d671b843b08ffb1d66128c04b8702a07b0b6c052502f80a610627fdc6e11e8f11cc16d8fb085d31d848178f471e9e3c2c23b84a31fca3f543588ffb08b60ba481c903d0c0e) (ReplayFast.packedGroup 6 0x2cbe12f8f6896431a34538865c95af2b5c59746fd8742097c59041658dfa0592812c51f2049438605583bea1bf314c12f8b62a1bb0e0c32c81c0a1b70e0c32c85b30b6a0c647ddc107006533b617c82fb006529c617f8fba80c301840598cec94a729c42898a5294c3298454250d9815602b431350d7898a3ffa86ad0c717dd434e347841507d213ca7ddc3010065368e313862e97e318b47dd800c97af155c25f829f031e1efa597cb2f074e2b924e8cbd713a12fbe5f88da30a422fba868c3bf067941ae835800c96bb0e8c3618f8f06e90a665af861116b907560ea8298a19f155c64447838aa61e0a601cc03081f14642074fab8d1e3eaa866c09718d92e5e09a833a96f7043c0e44aff991a1a3c32d833c959f0e8c1d28ace86f30de457f4b7596ea2dec2898b9696eb14645ba4c039806144c6204be387460dc24d0c3a1134127465ec856517c5273e4e789db0aca274283cc51320f127664f1855d13b1432e77385291d312b5e1d283a315ad432624c87c2a18302b40ee41cd839a02e285ec559090941567e080849fff15341344f698e720e8c7954d8783ba0212631cc63174d18de31b852a99db017c1df833a98cf1cac05c808b18cd2dce26682ac9363361c676457381160a4a26cc39109b2070214cc9b116f507565b9850316e614744d24023803e154c01186e51ed1008e00f855307220a6417e90550ae61b842d1859903aa3ffc0c4902700463cda2b9c2fd0ae52dce5b98511134542ee86090bca17342ec28d90b88af715ec79949b1970a14144d84299803e154c1c886e11972168c2cc86470ae60a6438c81891fff120c2bdc70308d23cea14cc01f0dc232e4323857303aa18fc1c883b70af60a647ff81891e652986286852514c23e144b750c78a3214944b050c58a3214944e449bf8a3214944df5073804e41ca861c50d16e53ffe17390271ffe3d22860c51b0a02275285fc68b0bd142f65ee850f139142ee5ef850f139542e628089d6a16f02ec27c50b383020a7a063c5530722031a858c3e9034542be12a8b2d049d031e35280c6a15b0d6c3b646f9803e1b841c885530d4a1be2855d0a3038142a61d283c8a0e7005c090900c9f1b1f0c7af4f7d8ae212b22b9c01f0dc20e440c085730046409a2b9c553072206047ad82e71e923d8c2b9819e9eef33443604543874a150c7af43b7876e188c18947318dae154c39882d495d7007c1c885530d4a2baa2b5c5570591007e2b5801f1f1a15ac839801f1eee312428a85090a462fd460a8f8513dd3dde7bb90a90ad6007c7be8f850c0e148c4b34f7da15215ac00f86071ef93dde854856b003e181c7bb50a9803e15ac8398ff2952b182454a50a78c122912829c68b0cba34ee2db8d3a94a316e4829456b94a215aa84cc18105cd294684c85090a461454301860b14ba25ac7c28a50a14b25f47c28a9ea0db1b8c83650a3840e085c01944d989b2061c0e95099a0e6007c84c909c89370bac33a849aa07f1a3c81f50a1898e16dc6d9509f898e2a3a5cdc6071735427653c86071891426e36a861b0c55425e3059096a133182c83990978c062a02143c29b050d424e1c88ee10302424a84ac2e50c5d424e36a83b50d1218ec18986210b05401e3059006a123147428189d09fe314f41864f8d9fe230da2b5c6031f19117e09f845f0ad52b8e33984b70aca2b8c361508f96160e94611429980fe0a6255fc2eb01fa0c32502ca050c0e2afa80ed01d189542360b781a6a0e7007c8398d52a117155c374400f8abe003a844c7791f063fb24e7c55f0ac2273a828d051053d421e1ac81bea10b3e4c490c92106192e462ab81811721420e1b0853ea10313dc27c84a50b0d41fe0d381a90092048282cc1c512c9343e17b88e386be238a107c4a108e5007e83f820f003e01741c882f720b205f411190551a1e3d5c1c184071e4141fe1c886a520e2083e1078a68a0f7140428d89d0841f083c2898ffca0f3141c29089be844704641118318a0ef01340d550758a9a1c4a38ccf490e320b9a839c3910d4a41c62ac8712a0b712841c050398c4218aa00fc01f20723f82829c2310bd940fe1aa8faaa073007c81c851514d10f7e1b283dea073083c7fecffd0c1a18145284ffd975e181c51a4fd1803600c420a4ef5808e0942545c6610b622a2a534ca691de9369610d82629a1f16d42d9903e803f007c35283910ab233ca66cc40704b92fc628d8da295733d3c279401f8ab2198464e801e955715640498da4881f147c5f843798a262c5a054d039185d007e7e88559072219840548407081e2aac00f8cd90706136432d864f1572103c203837899b319642da902696eb147c5ba4ab9872212b426280c51572193c34787191e912ae6352865d19b2408200fc39105ce06ec00f830320a50de62ac86610d4a19747fe830506f23d0c23b848300f24084059869c95573f44054840f080e01ec0c0817d1572343c1048aaa9a1f1ddc6878382957301ec2c380b520b63d0a550d0631572144c55050638a3e146454d50618a322bda6d1c9e90a26272a054c3911b46156410780a91a5a1202054c17d00f6156433086a5015212140498f5704c6195c32c864b1a1e1bfa82fc46b0901414625085889fa3083c491401f80f6007c82849239fa2144c28f89229fa3417c28c8fd0a0a7414c81f505f97b214345f7505b8412)) (q (ReplayFast.packedGroup 6 0xb4c0b580b500c2005469f864d0cae196c1c1823b048e434205ac2631eae08ec123912680c305ac89790ff05a60b8c00a8409082202d42fd912b00c2042402e8a7107b200ca05ac411081202c405a8a7107b202d420484110162433a19fc24106890cee32c864b067d0186208840921fe0b941718557225615dc1aa806114e20cec1ecc5b5041208bc0fc433b8aae10448958409191105ae00a85570f3a0cec124824703be19840b58783043600542ab912f0dc208ec10481fb05c643fc16184090b8e0fb408484d5033606447a183070b3a3ecc32e855b053e1a4427883bd07b2298402e80330c1a235a1ecc7df07b23354400885510d62cbc41843d9a22e226c45a8859114e0f6443b43ed802a102419d816b05ca086c04c8557225e1b8488d820905a61e4469f84c31e860fb4390805d0e5623fc28787f68e431c843efc05d00651c862928c770fbd05ae19d820904360b4c17180150aae01740b58f570cae16cc114810902223d0c390803282d70cec171805d0412086c1698015081205ac86780b10e43411c2fdc6270ee515de04c81dd035905ae00a84090676017412382490412086c8978111219e030c0b5433b85a60b94171801504c60e0c20886570b6a08e4086812386d601b4129410d8aae1c8200ac10d014a00546d28c8f021a0cec1318f570b66048c7d690e70c661abc3588577124604d467e4577997a2bc40558da28677442404c41239f5a439c0fd80a518060de433a8122821b00547ab864b0cb2098c89782e305a608ec12390d10219056e0cd85a2821b00547ab86510cc2323c13181fb05860b8c89887830aa60434169815b217642e40b6c607218d056e37087730b3215dc313410d802a098c123823b05a60b8c7ab864b0cb244bc86880151b4a098c123824905a60b8c1618f570b6607ec52f8c8f22621b8408681011e86189c315410d83a205b200ac10d0dc2005431940258ab6167200ac015021a44bc171815b0bf61aac19d4015802a009420a433b857e0b4c17282e30dc2154c33083ed077e0cec1c186590c961bb400b86d086773d4c10d823b048e105419d802b07d204ec6998afe8bf71b842a986610d721944458906a82b70b9408686e10aa6056c10d84150056009436843ed8aa6168a15fc6e10aa6095e0e885a283170e8c4c0415b85ca2cfc16982e3021a1b847a9912f0cc233fc1c186510cb2192c2da87830dda08e4023805104a60dac0e8808502b62a1c0b3415b83a2154c0c59054821b056c2fd82bf22120432119c68f026a13e2086c15b0bf60afc31986b1021a3eb41f68b3f04ae086c65e892306aa1054012802b21a618bc34b84a9172e08cc31342578bf618cc35886a70cc23eb41c186590c961bb4023805104ae09440d683550466368a15fc15b0bf6043489782e5167e0afa2fdccff0b6208d489a821b0bf50afe16982e505c60fb415f821b082a0fa449190d30d1e13e487581350d6232f60ee8af0857f0b4c17282e31ea60fb433083830ca2196432586ed002e005402882bf06aa248c09a83bf0f450afe15f86290c4e32b48758fff22450afe05c90c1221618aa0adcf5307da44bc330815b1f5a0ef415f81fb0436171c104841511620c1c1f4800d0cba199c091caa116ea300c1bc90891f62156c09184f4857f198467f83830ca2196432585b50dda011c1288239057e18ba0adc2c305c644cc89782e5167e0b8c16982c31ea60fb43308cff0706194432c864b0b6616d43768239008e0144129836b0c96248c5ba8c0306f243c466a855b1ffe3cc40ad9054821b1abc319810d0d5e0fb41698cbd0436171c11d841507d244d48758feaa26b1a342f64feba1a6248a65ec2d3021a1abc1f68cff070616cc8758feb197a3234491410d8d5e18cc7da82c3021a10542d98383226707ec898caa116ea300c7a38378821b0b9459f82d3225e3ed42a686af0036007410d804719fe08e4875825306d63fac65e810d02b613d27dac6af1f6944be330912da22a007a830c06b01b90de68308378a257155c8068111208d44a62da820d070544960f791250bd107de0fb8276a24f196432590d0a24b187c13b4fe58c523f92578c1ad035203b45784da3a182368a891d0c120a944860288120a23f0c047e050eb8c5612a43134ba9a1d62ea2137c26f04ee0aec317511d852a0a5c1678276a23704440e8859d010a03d4164418b8ae244640c5859ca187146486151198ae21f2a88bca310c0a28927b4cf690019445635283910f05444e13d83c8a22318343038b36a21f18343038b6ea20344042d98382a21b01ec03e8f48a2171ac40d65109a1b218ba62fcc5f1d9638f41418eae99d3029c6744b3b80fe2cea883c6b10c5944161d283a31411440e1d18372a2030e6c1c182630cb2088c20a4b7382fe2dca87fc2af04e543f60298f56821b00640869054a1f707a413a50f985ee074a078c0f1017540ce81981a896770fac019412b8a3e146459d40e181c204aa87bc2b904ed43d664b800ca1e704ec1a050618a3e41823a7c74f061543c6388905b09e543be1608626a1bf12941334a85a1be2a12876c6750f2543ae5b183a1164513d627a8922a1d30e8c1e5501f816e099c80f40b39e8600cc0598da2a1cf32f431750e38a9a13340bf90e321cb416c14f50e38a9a3ffc156838102fe3d0a7d8cfed0a7a1e4a7b4cfb108e5) (ReplayFast.packedGroup 6 0x32f665e8ec50ba63b2265ec5d70baa3bfa522c1c30f3128fe70985291c1d28f61778372947701d40398e2489c300c401783070a81127e61a8bf30a2a3112008c49f07e200ea005c00b0022138225cc3eb20b50c9e02b8059064d0386804842f0972038251bc0eb027928d62a98798944b155c12d46678c36179a00accbd0cce290c2fb8a3d0bea28fc84d801493ff014c11246678cce28dc5668a3b09ca32f44ff836906ae0d9c4af8a0d144a0bac56e8a45074a421407c80fd1a4628d2333c4e50cce28d41b4850512bd199e2728cbd13fe34cc51d86dd1ed62b7432686670d06291469f8a0d01f20bac1b4836712be28940938ff10f2534ce2728cbd13fe2b745228f9f141a0bac1b4836712be289409383a5125d347e30e85e8997b32f452186db197a290c1b08f2c8d9b0d8410c8d1b03821ac436683829a3719641c14cbd997a17d451f4cbb86be32ea679cced0066040c0e944d985ee1362674c38d063132f620a8d528b6f16dc21385ec9977086477b8f2307060c5c1f78051020600ca644c11d132d1afe33586110d7d31de32b82ad053e0fe482d4b4b96961b0a601c6a320e92dee08e87be96e70e4c5b944c9899213e21a3c3471f412dce1a386ca85bf0e5416f86e307c12ae679d8ab895ff014c59d4af18afa435a555c6751f611d4633a87511f2929867de8dae810f124c02d8077036e41f48188086835f038c0d78176924324843b34a5f8a9234f236cc6d913630e5c4c0c6631efd24be339875105a10b9e0c0839105cd24863ad88f785da0dca46bc5550455232637182df0c6510ce17684329183152435c48b18daa32ea44dc2ef07420c8a40bc3951b250ede36a83b68fe7025c85e47e987362dea3cec39321591e6e2a690b284470e6c111476d8d4233ca397c6e511ed1cb636d863285831b4c16047218a8e4462388c54d16e51c161c690f885ab1a0c36e9086837306bc0dc42c18cfa0b541608d8c8087010c03646ff87322322368c3990d711a4639686948bf71b5c35086b88b6b1884397458988d609a22bbc2b51b4113d649090e889e3400431544158b62205a1ecc5190a3e2fb21adc55f1f2907e602680510109008633080210736086486e838306b60d7c32886590f06088c18c811d22021564099805d21b504ce03d807919d1008600a802102470e7404b82151ec1008602e80150ab200841e986e101ef18cc17286e10da1008600a8aab0ab23bdc010840b02b63d5c32b822902121f7c062c07900fe1212010c05d002a3ebc55585591dee008464782631eae07ec32b85b301ee048c062813300662dcc82f8588826701ec03f829e818b192c32b80c509e633f4019855b026e07e2091c0150ab2008464789231eae16cc07b879b1e76120207bc7110901008601080151f5e2aac2ac8ef7080e03dc09986570b62171c09183d916e605fc86f829f08d616241f6c13719f90f66325865701ee0f64491412386d6048c05582d320510f6680f812306f304dc27c90df09ed048e1b5823902460b9412741f995422dd4601908906f104ce1c181fb0042007c7d78aa116ea300c5f790d5218a2cbc09540f78066448403d8079014e361a010c0150ab200842058d1e8043017400a8aab0ab23bdc0108f570cae194432c85b3026603dc0198f4300f601fc01c892e826700847ab85b31dee00545558559090e01e40fc8032804300545558ef7080e008432b865907b203dc59d803300f61c1207bc55902022dcc0bf80f7053e04cc235858887b3008400a840715560f6401380b11eb2161c3cd892287b300842e38015080e1ddc0fcc64b0cae248c0999080826304c41a04021802a156462e8020833704d43bd865b0f4502ce169861f0c5d008600a8aab1dee101c01980b30d62066c266817f0e0a230423590030041066e49181f907b20404099819b099242021ecc559032a120a0fcc47709461dca059c01515563bdc20380330202156405984cd02fe1c1446081aa816702cc491419b8c9a193c07b40b3802a2aac77b840700660e0c05980330336156424181f9026604040b4419b849631b40cd81f982661324080818901ee193c840419b826604040b340b3826600542038f4f1e7613d2010c07f017207341729060802b3bdc3308015073a085416d8f8919fe098c1c1829700fa194432c864b0b66013437680b30042433a0b5c68d046a249a04cc0d10131056e2d984091ead020e1cb81d70ed9018613183830b66105200ac061014a018477b80830cc200542ab80611f5a44ac02e86330d4e02d4787815b04c63d5c11486590c96042437f415b802a01847d6912b00ba02d420490ce816b10446d24061802a155c0308c8f19fe16c420484110412092411d80b50d6205ac0cd89270c9a056c164419b8d62155c0ad879082d7155c0b589270c9a0b240848f4302e6340a0b5cf851a36433c7f0851f0a4a1fa205ac06119fe092412381df0412323c00a841108120b8c2ab86610f0644ac35c8fe500c6433a030d12f21fe05ac03085b5041208bc17f81f880c30b9489782e305a605ac05a8b3f002a155c03086e122361044204866107b2042426a8f43197e3ecc1f6819b0322167414f855b09e200cc02f858b0d1e13e2278c4f112aa14943fd44f19fc213c42bb86110bea26c22bbc5250fdd13c629287f287db1e0c81983d587aa00321ecd12f05c6))))) (q (q (q (ReplayFast.packedGroup 6 0x39c02a817b9b86175c6dc40e79bf2175c6f0405580aa01fc037807d00f6039c2eb8ddf1bd237346e2827d0536124c66f40e780aa01fc03e807b1c1e37cc6e98de71b920a8c0f2827d036e039c4129065050e1d04230872502f50e2e05780790776342447a42a5815e00a40518239010e0e7c07f807900fa100c14183af10b220e445782eb0cf2106c128880703f60c2c3a587530646175c6f98dc304fa37e2141c0a3010e02bc03e807b078234d4060c7fd0c9e3dcc4a240a3810e03fc05780c104c2106c67780a31f5a0f02051c8f5075e22dc403853f047a028a130c0af00fa01ec663893b0d0a34d2060c0ff0b62021c05783c507821a1433340a380f201f415280a31b6e09ec6de40a384fa0a046ed408781fe01fc03c806f00fa01ec1c5828310d61f34437894b116e028c39a80c3112a17441d08dd11be237047028df71b8e098412f80c1092606dc0738087027e117439281768e6b01e403e8735121a20a467f823d1bde36fc13e8df48147252c45b886f015e00a44a28239110e225439a80a2910f17441d085d71bc921ae56e80ff016202bc3ae8627101f1b6c31647fd815e02c4313802904721ff447c475d8db61d723f7c7ef0ffa25022e8c07d00f637cc2e88dd28ffb175c407475d8b6219fc2f68fe919fd0a0e63986db0506125644f853e8507221c685875d0746254413c82830d9a21ac3fe81fb092a3662435c07900fa317a24ac675074601fc0fd824b047e42247d88ee51dce368424a428380f201f4435825f1c7a3b2c1418eaf04963b324a8c8871a161b6c3ae83a308362544473889f037d2546053807f002e01ec3b7881300da0da48658ee8905b049c2b28e7a8ebb21cc3ae841b10591d761d0895100f201f412f8f0d1c7a3b2c3ae82831eca3abc7f6821910a1342e36d88871a1621540578029113e14fc0df88990cfe0e9411c8da11115342e03e807b037a06ec32786590d6206fc1258382910f0e2c45a841b110d227e125888c871701e403e838b113e019a677c23f19fd31ce4a580a3083701e403e8c7281ff106c07f4ad5871e0a4a51fc3af05ae019a47ac0af147d106e47a841a947f019c1dd493b8c9e351a486c5eb00fa01ec0de8cef1aad23d636d8f2d1efe35ea473c07f00f619344738547053d219e03e807b076a3e0242ec0af0162189a407c0af0162189c407483d86de21dc42a83a51131203e0578029047201fc6f4807d107a37ac2e989408fdf030c0578029047202c403e86270fde203c41e85d710d2251c1d3888a907b377c2fe8dea901f37c42fe8e068fdf02bc014823900fe38146e58de9197a0c8443440ff888203fa3b7c0b10b0e2b342c54495836e039c29484950ede3fe40bb46fd8dfa20b23f5c3a51bf51f3e03c807d0716019c1ca883c871701f403d838a8f7308d42f6865906791cd603e807b071e06ea1c5c38b0375100e03e807b071a1ee2152cdbb1bb20a0c6f640ff8fd60a9407f861b080517461b78e0281ff03fc4a5440380fa37cc03f8e0f1c2e17f44a540ff80fe383c49d80ff07a6234c20183ff1c110a9633f86990cfe01f46f980791aa20da41b08357054a090411e87ef1bf20a446ee827b0f9d0a962e8807b1ba601f46f980af002e00a46f385ed03ca344c32c87352056203c6ee822504f20e1c1528d0a901f01f46f981e500f6374c03c8dc3015e0a0456a82a506da342a3f7c02706ae0da405d8dc900fa37cc0538079048208f46fc82911bba09ec4008127101e2b340a681dd1ba91fae3f7841b0be63f1c03d8dd3015e01fc013802906ce0da41ab87eb017608e44338dc91bce0c8409385d51c0623d470b83c110ba15bc51f890c9c271564062441b9296180c49d44038056005c469841b08ba30b448a40ff92aa24ec07f80b100fe00ac00b807b1256384c01c85870a9630b4469841b11d6100c7044e1380f6374c03f8e13147e158448a88ff098a06927e3c53f0d3202c405780290d06189c11c88f99c2e17546f347ef928a009c36d8f9f10d237f41b487ef01763724093803d11f13dfe05880af15ba05643134ed580fa37cc03f8e0f1c2e17f44a58ed512810c1e018802f060d3dde10887e89a3b15542058d1d0f153d6635286a316993d0e1cc8211051d3c8e1d18f7721d13c6664385c58b8a36b206bc0d71659338603d80b88b8b10fc6cd41e799c218e42e241e183c2079c1854f078cde40ec7f64eff8b8a18e41854efd8c1226f2764c6ad0c652c4633786909543160436745138cca197c3318aa10cc2294c0ff8bf70a2630e24f5c5191621151633086630a89017e02f863f0d5a19144f58ec909e6129c3154ec98d5a3cda4f5c05f0d5a400c05c40638c4618b202fc63f0c8a017c03184f881ef1acc35680f693b315dc31549cf939e27644f54ec79d7e39d41908eea9d8b0e8478683c904b23f1a75dc08b052d3a56331839d1efd14d61fb853508ed389613683868bcb006c2f24d09842a34222bbc4a90aed015602a805700b637226d7c4bd0465230633186a3118102662ab8f188083010404c4da5a1ea0fac006477b897a1dea6d1c7910a9e315e028822a86e30e9c17783708e9312dc62b42cb8e920b2a365c3490d95368677285d71d75364e03a80731d2936363458a510b6e00ca15dc2bb04ed361e1a78235049d34f62aa825a98ff334463f4d33997a3b1c77e85d91e0d) (q (ReplayFast.packedGroup 6 0x13a2032c06505290a7e14f85d50bae367a14fcd390ba634ba148c04d0a890a1e78c843d08ae31e2141c2a70c31062e0c5898284fb2d1458483a1170d07968518316807709f40f28161007617d484d885a84fb079401d82618d260082129c4bd1b65079612981e504ab180c3058824837704740dd425383ca206c3038934837f08d412a41bb8736155c8064163802e00a4112806502c506de0db85030a2a23c20dbc8d90a12236a0b0c2db0835052e03f807d00f606ec0de86b70cb60a7a07fc55508160312073c88510f6117444840a380f201f434d4065802e00a4032408798fe1de2032c2db0449015636a862a807700ec4a5806500fe01e4636403b80aa02c401581591f7e00ea033c6af0d6204ca032c60511a501560b080551f3e0d2417a86ff121101560338161080602bc014823901860eec02a889510ee222c1b0853f11320a0c6d0405582c2030c033805500ca021c45b80a3115d030e2018c58810f019c05780290472058420180c300aa019405383c507760a1c051886f074219e4073835f0fee021c07f85d712aa39e4093814b11fe3ab436481dc81cf02bc0b08067005208e402a806504a6086410881b6814702bc20183bb005208e4058807f00fa01ec1b0853f04a60984108827d0db606fc34088e70b16189c69980a31d8614a40738812850f02bc0b08403078a0eec033802904720154032894510d20d841d08253054a084440f825f1281019e0b0806706c20ea2130c26110fa2162130c283074221ca033c1610806015444a826110de0a1c2f582a30522019c41488f5116e0e844a5825f054b01f42228ed2852301e403e82110dfe090414842a38c9e19642f3428782c20984201807900fa1eec437889500ce20a445b860f0c36252c4aa825f06e23e3c7af426186920bd437f8415036d05860b081e585b6058e1ce8bbe82c301540b08163105106de23a882882c7015436f816182c20da40db41619f3e07940b180af00f614fc0b083c104c221dc45d8859074e3a62130c3a902c602bc7cf853f078205840f28065016201f4014807b0472095412982c303f6098416d8627014609f414186fd11310a0e1d183a510a909f675085d71d0909864228261128d07960b181b719920da40f28f9f1176058443b80af077e02c442c8699074e1a04473858b114638d445341e5815e06dc664816306d205841df80b103ca09f441a83a30d321a04473858b107e38d4420427d83ca06dc0328f9f015e33240b1836902c20efc058807f00fa00a434c867f0d02239c11c86270b16095412982c303f609840518cbd107a18f4761852910c109864458869074618f20f2c163036e33241b481e502c302bc03e807b02c20f040de81bb0c9e1ac40df416180fa01ec0b08f8083cb0da46648163015e0efc7cf889910e60e842228ee4836f058c0578079004e005c03d81e50dd60214358839101f204847ce83bb185a2b743b78a4104c206dc43988510ff6240c44c82ef0742253433d812708f906de0db802701761f5c42a8881110a0e9441641b7804e02ec0db87d10fca1f4c3f0894d0aca39243a541b7874609f4418886110be06dc2b2814b1cf509f61d1827d108220b441f427d8cea25340db874b02961d4c3c9426195ba20e43ed885910ee22ec176894d0a7a30b435d8675074e1dbc1928a41024e228a0f2c1630162029c0ee8acd0dba154c56e8f6b11ce162c2cc41b785da13d20b1c0af00fa01ec1a98f730f9e193c33e8d3482c31a0c057853f037e0efc35880c081ff17542eb8f23029639e2043c4451d81015602a8f9f010d039e442825f1221030617e910c814703042ea85d31d69021e07f80a30836021c05880af1296251441480e702c2225412f81630c4e05ee36a863282c3021c051816100a9058e44a88b7015e01f431686d512aa0efc30883a31db10586058807d00f63e0417e886721de441c7a440e7814601541a78087016202bc37187a10c4e0ecc1cb83dc81833b6c2eb8eb8814701547cf82db1211021e02a8d7101fd015607f8055010e028c1248cfe81470b8c0518cff04760982051ccff07ca091c3ae886f116e1fac4aa408780aa03fc057807900fa00a411c8087014603040b088f502c6039c12381b702f6079413e828110022014443880684fb37742eb8dd683cb37cc2eb8dde836f23d403e888b10d222bc4a0881f04be0e846f841638146058447a80ff00aa021c05880af0c4e1ff43f78ed482c303fc33080a32259039e07f8055010e02bc01482390a7e25146f185d71bf9030607f80550146021c03e807b0f9e019c1e78a3f01823d22051c2db00a9021e03c807d00f6021c40b8d97042a093432c864b052a0e1c35881bf0145021e124824d05c60e0c32c864b010e1a64051c0af077600a411c886f116e22544a283a11b41021e057807d00f606f41e0853f1211015607f80af00fa01ec04380a30716039c02a8161075e34d43278f73121105861c580e708060e7c05783c102c21b4c24a4161815e00a411c807900fa21bc4268829128a19e4175816103f6092c7f6874b0ea60c8c2eb8cf91c9d05860538079002e01ec127806d02c2058c04240e780f201f456a405581fe021c051838b054a100c1b680af005208e41cf841b04a207ec0db886f109a20a44a2867905d63fb4073874b058e1d4c4558054836f2b74141405580f2) (ReplayFast.packedGroup 6 0x2aee02e8c66956f01748514aaf80ba4082435c05d10d52aa602e8fde833f01740cf47a780ba1e9a39bc05d0e6d1c1e02e87068e570174395469780ba1a5a551c05d1e6d02e602e80b8954301747874a9f85ee0d7c37f4a4380ba1a243984a41879209641618c82947f1b543508f1d0c7e0b6c3f68c8303d228f613b82bb05720c4a51dc6d50d42332a519c0970529288e02e86d50dce3cf250dc3b5179128662ba8ca4941715d456849e980ba42aa080c17d0201276620288d685c3017408c8fba859f017404b82950fda0b3c17085590356338486684a108d6276488e817301112766016826d1f811ede2a487b693af198488a49cb872234122a1c2eb0cea0e947af87c10f86150c3a68499131a0c9233cc2110cf1270e1d091131e1926fe16d87ed873a1fb24dcc05120ed0d7608b835d0cb63ed416449a18db622324cbc39d051d264e0f7828e928b2a8c4a28aae87c71ab435a83e29323309c2af8c38930701c403b8e2a930330e460b84ff17ed25f620183be8e533c3c11446df8e521b7a4aac6a30cba00ce26684cb0065037603581d901b925462518380928f01f46ae49459576159455248e79fee30ea34fc6630d3d15de4738f308203040404242cd862615dc166494180ea01c471f493b8692265a49ac65b0982130c8518678924312847e1802f192d244632786590bd10a9e1538bcb0c1a29e2153c60b054d243684b909c921330c432b878a91f305bc47c47878f0e0f2a481c25906e91dee1d087591189160625e877a84cf1a1c1f4858104cd1dee1158daf12061dea3d1c13506aa1e8a481c3e921bd125e25e878d1b5e125c1f4822a91eb0e8c47a48f992420f2a296cda90a59066e1df819a91eb0f2c7948ba691e32d643018b5e91cf437c67e48db8c060af246cc205042600ca441c4bd110500960e18024918b0e8451e40039d1239f47418e6b0006373a460c9e50c06279a45dc357169d22de3018bd4828b0e8417781450ef122be0fd8d9889230a6c24848ab995a09a2453c3a311ed151632786470caa196c2a245818b022c3a44fc6590c9e195432d81f5224922661d382d091170e9c7ca4497820a04540194283892e0a0a129c66304a521be016886e910f06ec89547fb8dc61fea40ec359103922161af8f768b6f1a2c2db473d8a921cf2440c687154121f60388a3a90f712f46d148778736436a137c1e904dd0fc61f88f7090e719fc2f4486f8032438a355c6ab206521ae2ab8f16907b20f485c45a38aa2168a434c6d52071218617f9034908b15347ad447f8272120a221c04f1f31072e02683eb08fe105a0a6c14d039510ee4228443087610d47054845908a113c2238e10908b3be422a8e088ccf046c0848d3a857b199c56282bd156e142428a85231089107e05d841e8ccf199c7df8aa88ccf0af455b850b12fa13fc54f86671f35217e0f482ba8d9f15fc367485b8d4233d242cc39d0e2521561778c2a90a319cc1d1901919a21b0a2fdc5510bf5213607c908c9093154439942bd857a211e3708c3e8faf198c3eb459f8dc215442cf4845a14a2aa215ec5530dc2211c42488390b4506ce15e8129036521063018db0907f16e413b483d8a1a26fa41cc9d90c6520d683c907b1386143c5ec470981b60772380c4f901d642da1f7c6a30e110af615e823882af156c52f40bb897a1e341158051082e00bc1f783eb07d213e40ab904b01761c040068c948f0f3e2c19143ad875a0bf43c348318afa33c20a2c7510f821f243a6875b091625348748145220520b61ac8b4e903f1b1c25490ee8e8312843a0481b80a20b7420c4817857a0eea3bbc02d00623f443bb8418902704640838d3a8b1f163c1664807809e012c0d54805845e3eaa077c0ef1b4d07961af854f022e0b2432d84c1098607923fec6090c0a312a3fdc39511811fde3a2821f04b91fbe1a68fa08fd713342658f208fd32b3c56d47e586be1fa23f0c3f9066d1f6e3708f148faf1b8446247d38c12180c5dd473582321cd23e8c2131ec11f3e08c817285a712f4260816a80c71b5416980628f9b3fb47c18f5e8f770e6467683188f5310343a1479387261ea23c4c39d034d1dbe1a486f086df3bac768836f1d3d1d761cc82110d951d061f584768e6b08740b947299a521ca428e852317b11ca66948c111a52145c5ef46df8dbe27a44e584ff13ad1bf617e911e8dbf1b7c84889c28dbf14546c546d1936a26e428a89bc8d0b12f4618467b8cca1b4233cc39b0e51199e326810c8c7b0c942738f948c4f414415646198c1629ca2f3c0331e1e121620282448127155c049840d0909175e1c886a513010d4e10a8cfe8317062c1a983a5074e264a1f0c39707c10d1e1c9834682e70bdc674415187d205ca005c151001610922e8c4770702152c15643ab99860eac0de458b9c3a114c70d454583ea09da29ec0070012335a29ac54115b114a6250853489eb1e2447b4495873a022c0d6447d8daa16d4318447597de118628c85250a3e270a20dc60b214d0f96304895e87bb14742918bea879f0b6c7a143b3972614545bb43a99b6a2e721c5cb7707462cf21c3c3870716182c58e8b9f07422d6a1c5c60b07162b7c1d38b2887170e941d18ad2870f0e1c5058a1b074e28ca1c3d10514320e845114353831626844d9418b8316264218bcad717510a9e3048a42854b156424042a38196))) (q (q (ReplayFast.packedGroup 6 0x264c128458f8afa163a2fac03b0be913c62788f448beb086443b4207988e180c62841d38cc233aa0e4c1c9042e081c0e942e187222abc84c41c987361bc40e481191589074e1cd82e1158a074a127c24f1426180c50b424f8c0e182c58c40b58dc22d3a035c87707061964111406987320f3c10882db02520a5c128824f06be330200ac5f50bee01a403586930aae00541ce876d016a2dac29289ec816b1a4c2ab839d0eda1ee200ac06913de01ac2fa80b51dee00ec5508015186201a24f7c5f50bee01ac4f748ab8a8e22aa034c06900d614641ce85f50bee2fcc16d82150fda0a5c04880609157192c455406980d617d428c80690c0e2fea3b6c76d004128be5d08607145d27be4f78a7497931a9469547e584321f92590c663164129a666082508d171554241461f873a3b12096c51f14d101ae3498bc90c3e2f6c5b580550a1a1494035812d0d1612f43c8883d084e1c025edc61f0f73147c29285f70f723e144f24bd98e2229f25e7c74b0ea63d525e6c6070579187e30f86931793426c0104aa38a1a14645ed47a187321e820b2c35f0cca238c1cd810f0caa059254fc08d15451e863328211153e0d7c1e7889f0381187e2fb85190a3e2fd45f5806b1f9d0f0e1de83c30c3e1e82505c5250a32271230ec61d085217aa1a2c6fd068922ae32b85751156282a5cfc39d0e752e6e1ce8f8880d317d4527405580d2015431086230daa00ec488404f8096013c0d64b978daa22043118911a02202e2458c6d51221188e1dc86231161168620485a08dcb154c3728f5c806700cc13446cb84321b2a53ecef704361f7a2d0c5b108221682278c6e109e212a461f43ab87361e0a00ac015179e183453e40ed81d603b41d540158c0a181c00a42378d1a187c11b85e8972729a428a8ffc80d3098403443798d1e0de25c3d05b011116ce2d9857696e71b8401d83ec96d71b8412b406996e601a253dca7b0c1a2f32034c069207a354a516ca2d0c1a2daa5b9c06b00d12bfe3cc88390b31294630788b0937718144dd49ef8c0e310a488c88107d9239e3048603179d17e6305860314f901a62fa806889d3259c30389ee893f17e427440698bee127c0348c350a4627b42848f851825127e2fb80690d26127a43dc60318350d1e37083468ec3151c35c45e3897a13f22f0c8e7183d172e331865d0d520b222d0c66315422b62276c3b901710f8e136828e823f0bd4197813b01d6074a085c11f02150ec62ab8b86868f18cc06a857a837f315c16441318dc2402c1e4406b8dc200ec2d040698d1a00ec11a81310b6e01ac034834f05c60d1c464824f037e01145388225067a0d0452883b109da10a405c80d71f920f8c2e545a19e4a20e42d04069826208d401d80690dc217842f5842910f5178603486e1007613ce30e83ed891a18ca034c13100d608d401d8461097a01a485f85eb085212344888b7280d304c403584610c3601a482e861d097a198c11a85b700761a8c3b087bf10c229c41b28adf0bc60fb2034c61d097a198c11a85b70d1a00ec27b84f3172617842f1806915b12446357862c80d30cac034487b891a18b241ec87b082e220a276c65709da44d23b0c03b0ec23acc2468ef480d3187c30e803b0172123403481be80d708d409a8355207e2e5c0358fe31222186c30f83be82632e7c34982350076154c15f883d05a634fc1158667173504b62fb89d280d70d3c17181bf1b0e011411a868d007604c4096806b15fe0ec468f80b897772e045d4c60317052e7e5cf8ba91ad6148c4ea860313a52ea65cf85090a2223025adc84116b52e7e349892305a604323dcc51f0bee3f4a096c355046a1a3401d812d0f722444253861f0172123403581be973705ac1f491349727170487a4b878cae2dce33382c88217042c3ef4a198a8e2862098c30102610176084805c96b72e6c516434785ea0d1c5ad80eb06812d6e55b8b72969f3d7c73890a886cb03bc6d941db86ca076a49acf7b05790bee0e885a082cb0bec0b245a18dc2168a0b2c1d10b4234ac3ed804102c91f2e2a687ca925f0e7439ec0970ab206a21f0c127125d06ee0dd811d0aae24d212dc25b012e1cf20ebc6e503ae0f820edc6e503b505a62a981d1034e3f6c0b44b4583ea09d21d5c3ab06892cf674a801e96771a8436a8e94926b24d41644b21897a2b7a39ec5570f7e0b242618f4c8e6b03d439a46d98d421b6212dc5570f7e0b2412d84c309823f0459047358e7a3f022f3c3910aae025c0d5817d201a1cd40b9820b0bcd2ca67f68f7b03f603e41e6467985ee19e2590c9b9082d0f3648b83cd0fd908c61188cc494670e745194b1d81b201b2169c65705a5095e2ab82568e5307ec4df405d80ba1ca24a3c05d128d2c3e02e8ce092ab01744aa403380ba00ca24bc05d092d110e02e8442926b017449a42cd80ba0b3246cc05d11b1199e02e86669073017441c448d80ba12320f2c05d03c91eee02e87ba8fd701743f547f780ba1fda584c05d19751dde02e877681df01740774aff80ba34ea56fc05d20a5204e02e88128a6b017429a4adb80ba2bfa2b6c05d0ad9179e02e85e688fb017423e4ad980ba2c823a2c05d0e89026602e809895af01746c640f780ba03da56ac05d19e516d602e85b4839b01740e6487780ba21da569c05d16752b4602e90ce8e6301743984ac580ba33b2538c05d14e1) (ReplayFast.packedGroup 6 0x59c349839d0fee076605a806102ce3e1417d86030765040604b8559073a1a1c51f8881076e0b6c08b81cd1906013c08081e90eed019603e807900ca0a4a0b3c16703770afc05a4167825a02d444280b500c23e1433780150d2a1eb43d5874d02ce147c0dd8605152e0d4c7bd8bc309a2404a0ddc6051755059e5e085151f9d045e05187371d7602e2030c0b500c21f9405a81bb00c2059c08b801503ca07642ba85030b8115d60dd8015016a01840b3811703ca29340ecc6650cde1a543da848b0f563c441cc85fb0c06076428186e1169e30620f2c1e5022f1a4c2bd8923022e102c69e416782ce05b4030410b87e2042c47142d7822e0e6c279825a82cf354c05a888500c302d42ba806102ce0bec6bc82d682cf0184302850d1525018600a8f0703f615d405a869300c2242417d892280c3005478381fb0aea02d434986d10e16059c0e880608e17005478381fb19fe2e4c1758015021a12c4680851f0a1a3032368c693073a1e7432985530ed9194e349892280c3008433091150706098c03088ab1ea63f040fc459f842a166e3dc80608aeb15d42cd42d785ae2a642848a9a8b37180c55141d98aa223843708799169e070c0ec8bf90b6a356a2bdc6030af3143428f8c0a8aeb02d45b585750c06181c7bc457596d60e7444387b9073a0444086825b09860b8455045119612086468d43e3843e33fc03442e180620b6c46c838f07c50b2637080210b3e15d454f857a82cf059c12bc6b104ad07961cd8b4703c906ee05a8b7f16d6430a048c1d10aa60e740d68091122e04346498a2482cf2d1c2a981d1021a04440d681a7144a2a1c208840b02ce2a84894804082db1f9405a413d897e439452f40b582da41040b680150cde04f44d786950f561ed4788848b059206ec4e4851513ce0b8405a89f885c300542bc86c9073e2c440e1859a837706ec164c16d018504f609e85230a3a05b400a82c916f22fb4382855318020e945228b10859304f40ddc16d0cde005425e855703760b2415e80f91a0d04f6291851d0a2205b433780150d26303c5ee813d0d2a1eb43a681bb06d60af47bd81491ce905b60b6852505c214644c342e182da149417086530d0a18144c2465382da1494286898885c305b429282e08b53180c524418b8c062c4a0b6c5a9031605b22d4c18b0a4a16a432986850c0e18144af46538c0e3f122d4c18b0a4a181c3018966831716a4385818a8b53062c0dd8460831714942d4818b0a3225d20c5c0150316149433786950f6a122c3d6875b0e9a0e747f68b2903f63b1443b8015031614942d4866f0d2a1eb43a687b509162ca430189bb0cc22f2432989750a2a25e2329c66f0d2a1ed424587ad0e9a1a4c59486050da116a633780150d2a1eb43a686930aae16a432986030f3a25ea329c6631ef603e469f86531a5521de30289948b5316a428f897890df180c4bd45a98cde1a543d6874d1ef603e43c6902483171a4c1b585250b5221bc4d181d50a2a26a438283bd031635846b18d2a90df1a4c1b5886f0cc62cec69583bd0316358a2d4c52512e20bac33780150d2621dc4d181d50a2a26a47be8705134e26cc2598ba71a021eb44d687a50b520d4c4d548778a4a198c2ab821710df147c4d4473385d61cca409cfa717e91fde2ac876c84a716c412947cf9e7602223d0c11b02121d123cec39d0aae1db23bbcce515a64332385c6e10aa619941088d2b042e0b6c38586a30fda0ef47b4470b873a1c2a399c2ef15111c2e10882db079e19ec14b81a100c605cc2a283188cf71a8436a867a8e0b154c65546ab8c0e287a33cc6d50e6501ae638806a8c7b181c4ab45eb844621da1d5c6650755179e4d5860b12b908c61188a768b83180c3038a588b67444451042e18c06262a085c65b0215052e0a582e08a7b16c42d941658696059229bc6a5167913ce08e85e6890b1a9438542cf873a0b3a133c2672161112e323889e803700a400d4393813e0e4a20fc02f10dd105635486aa880701cc4c143f189821212074c6730c79038607480e087871a0420f401b80361dda1c9c09d0a790e1e0838a5286cb1a041f842d998e21fda118c9c316ad080e2258202842f1b8439941078a32147c52540c38a4a14344ea40b381661e84061408f811e0b62061c0b30422030c0b982f70806199434983870f9e041c40982170d4a0d941188ade870f030c33c80b2842f40f436f411f88020ffc4da40c381660e6410882db0de2330414b40b3882a3ebc061834b05ea1a341a48235067a0d042e0821712fa047c05983be842f1a3411a83410c36326c31185eb0a6e129484a8c9e818713cc1af83870726030c10b879d0f2600c41e182f70e0a061c81343c385c60d7c1c9906d11820f0a1c3c4f31a1e13cc1af909b077a00541c38eea9183186c31744f391821b846a98f4507a613ca460c5250a3e23024bec0af12f9047e1c6814f023e0bd43468349046a0d043328137213e2ada17cc00d1e9e1d0427e410b85f2042c3d48ac490ab0e9c42a479386be2b143c94931830e166a3c9cad5005a27a2146c28d126104f609e8a37098634fa10bc21702261e4a1cac39513262bda1cac5150a122bca16bc5150a062a920edc39505ae076a581c9f313160e944d5423184da08c250bc603180117865a885e0942714544f7c50917b9264e2818b028f730e7404887d08de3)) (q (ReplayFast.packedGroup 6 0x2ce0b282f5016608643b740b3816605940928c89023106e6870833c823305946a980550d2604641a5847482330d2c49d8a3b075604640dc806d019106e617282d68317106c53d41659f5e0182092cfaf06920182066c12507c60332092cfaf00d20d841c680cd0432018418b83830cb23bdc1de8275043217ac11185f500f2059441440cd9f5e03341c6806906c2018418b40cd824a3ebc1c683bd00d21b841d580cd049a18ca092cfaf00d20d841c68061062e0d7c0e081251882113c12c83cf150904967d7806906c2018414d81c11f5e01a41b0838d00c20c5c1af8465039208441cc82db052e025c193818b038a0f2c3b28f1105a21da424c87670eb619d4177877b010e0dc444d835b1ebe0c940b781b90ab604940bb8723209e344c3088e570f963072232cfaf00d20d841c6806111e107067d7806906c20702227cb6313f62c8c0e287591e19112e8478b88871b3ebc37c838d04220b6c14b817305ee063c38c42d7a1b22c9a12fcfbd189107267d7806100d20d8448641c180c22bbc5d2418b83162c7a0c2c1850c5501a61cd806882cb31ac76b410796b2097c53c40698cca01a42a98107042e13643cc41079f5e01a433286e1077a05940e087db07a60ddc00681c907d6041a0e0c2d7038105967d780690cca01846c18317077a0594370844b0fb60f4c1bb800d019a07242348cc10e05112e7d780691b06070410c8061062e1bcc1de8413079a3b8a0e0c0690cca070432a878280d301a417b86ff003d0f0605b83c080d3113c37f83cf089601a2227cfaf09ca00841ca429985322d8a203c603185d0f6636686990c9e1bfc6a9427d87b209f2200c01d006201fc4aa847287b31fa41d38acf16490f361e683d917ed0ffe10c82a687fb233c40443d987fa10045e543cd87fe10045d843b79052097c44a439580c224320d2c1a51faa17421bbc6a30ec10d4e30389f681b3036414b43279dfa27c216cd06f185106de0db88eb125613fc47f42d7842208646a942c987e613e214dcf6f187909fe86f80bd09ed09967a790b7005e2ae2118c23108b211342298e0a846308c422784471c3108c670684551df5087601784188417014420c41e5982e309c2b28c4c837733ec686418b8c062c6a0b6c6731c29059e3018a6a822b1a8c2a6873a82271d145388c94821f119434a410b89861cd2083cf2520361bba082c5250a1a274a080c7910e4215c449840918222024205ac2db046a29a414b4061837601840808b15016a04147c2851515f904160808061160e142458a410183760402081c0ff1a3a1e2c08281150e89040603080b50202042c08381030c0e200428841038732040a085c10f0216041c089810100c200543498607141e27f400f87f714121ac401082ed21360d4c50a8f751421044e1ce810702021a4c3fb410f821601841ca410b820235e4083c0610a3e062a080c06102021814083410180c2040434986070c0a1e74506410795ce145457641018b52018605a810b020e018408783d30a21018605a810b020e0184467851080c3042c05a80610202041c4128510820f018415e810f021616f405a80150d2607440898167020e275c44882c882cf22d40e886930591044e0308101057a042c2de80150226041c2d9810b13ae043a089c10100c23cfa087c10f02da042a087c10f00c2040415e866f002a1a543d6874d1fda07ec1758fa501f2042c2de8167020e044c2d941078cde1a543d6874d1fda1ed4245875b1386041a0b3cfed03f628c488781139a3a0f62087c101003d042e0b380b502ca19bc08980150d2a1ed424587ad0eb60404030801f02162d5c53b83a11e1a09fc1e4410b816a018408081670216182c803851514dd042e1cd810f1aa61564806810a82cf044c0808061016a0af40a181670047008c6a94167802a3c1c33786950f6a122c3d6875b046219bc00a86950f5a1d6c3d5875305d63e94783803f064e182c0fe882314420e844628f0d11361bd419281b90536099425d873f0b4e0384219411382022d6a083c66f0d2a1ed424587ad0eb63c1c1758fa5007e0e84786849107910406030866f016a00541ce81070d2a1eb43da874d0eb6122c0b381130ab2025c5948917201a06ac15e81c303a205bc1db82d7118a0f34588820b043a0e940f2837702022d820f2c1e505b20dde1ce8559012e06ac0be877685b314545a94113816a0afc16c80b502263e142cf42d9816a044c7c2806105b22f1428a8bae85b301847db80b502263e1403085151025059e07c810f1269044e08980610a2a3d9a089c0610226059c0f2c9ef17d9059e349879c82270184409866f020e005434a87ab1e22018459d8113178a2f541bb8bb6822718243fe8c1506ee30da083c0b5057e018405a81071f0a31ec5bc410780c202d45c182bf00c214245ca406183ca02d4030816702261a1417d8607020d07960b381130d2607661ce87f6822702d4030816705f63e1408986030c0e293428a8a6a8227059c089801500c202d433786950f6a122c3d6874d1f0a0bec5948603110a2a7428a8ab4822707640b681e4820731c41db811302060b642038792876f087c18c83b70cb233621dbc21f18e20c643dd86591b550ece25e88d683cb01840b381d90d0a19840f286930fee44b401086b121360d4c3998a27002a181c5178f7514550d4e343858e83cb) (ReplayFast.packedGroup 6 0x60e0c18aac82d73efc0b541ab91b625ec0d580208307060c7df897e8307236c28f897b012a25e20b5c975067625da09dd0fd0705025604a8a3481b70af43088ac8812b02543708847107218cc01d824704923bcc22a8e00812b1b8444681d1012a02941eb806907060dac67f86e10c56211c41c881f004e21740b586c902750256370862b19fe1b8404a80db103e166206dc0a500420e0c16d83d10c96196415a80db0dc218841668b73161e0f4c76881bd039a0b5204ac595108d023e04780950dc2007a04ac095011e060489686b50c8e3d2204ac09508d601f40c1848d0149060e047801e812b1214322879a811f023c04b8d24811f0254236846b0a7201fc1c7854b09ba1cdc3f681eb100e1f7c084808e812b0b9c2a5818304ce09a42658d25012a087a173c069011108960c0854d0cf23b8436a864705b62114173856f0c610886091822083b31b5431841ab857a1a84301897b03b218f2087c6570b8e08a2066c559073a025c0d58a32806319ac08785dc803b00c400e82248167033405944d18586183c66944cd87460ba225dc4bb14962fb46a5860502462eaa25dc60717d912e6231861689230df487b446585d62f3c7bd44539d7a114c75f444f87f61fca20dc61b1ff50ce64188474835706ac12c833888230e745d388f507461eb43da81c30eb6122c39e83c9058605bc4818c82844308540e6421980aa1ef2106c20d04420862047c123073a3394866801907d611ac46c8a330fda023c55444098fda217c641434394e20d0a0ecc559073a1c4c0ec43ff85fa1e8a1f6c9171ae61fb21f1c3e301f225343a5874d20861d9c520864087c7156404b839d122e06ac0e188f887b30e8c04b83d90ece1d343ad894d1ea223da1ecd0e92032070c161873d0fda05bc457425d8dc609721eac34f11dd0f3e62786050c0e180c5e88a7f03b231121d8c06905790cfe4bd860912e50cee28284ff12f1020e1a7808286473fec03042d39e562532093c12718561d4424c855b0ed23cd42ce427f8cea0c8c8648f94834b0bac1d2908482c712f4340908b0ad6102413f870082bf122c30f4147828e320a053c017014d045678583371e1604544a8862e822b069408a816302be34b4785807f17b10846110820d0fbd06961c18cad1fce057c010416b8c96196419f833a822b06941c18f0b00fe045435886b702d60b4a0d2cf0b0cae416c10881a4822b0ec4314811487633c2c03f862b07021abc25082d3855a133453e416b8c5632b425c8f5682c701fc37086330c56128c246415f9e160e0482d84a302bd028e00a805382ca1a34051404d80a60132051c557014608ac1698164814705ac2de8165014608d489a83cf07d2105a051c0690b7a0ec40b180a31aa50f3e3dc8d5282d705940b583d507620f4c443839d04a905ae1ea82350aae198c11b83cf226a17a42068405094e186c0b582d31a2a317456c83bf1b490f561a786e31aee26c21e7c2d311ad0b6616c85e118310ede09c90b109010eae1de800c875302ac1dd437b86f603ca16cc5e105b1087638481ac8033006410e4385996a0e12174c0551e250b561db894a8337197c35086d31e39037631180dc8207153c24b40c182060732058c22513fe0ba2057cad3090500e616a80b1015e01fc03d882d0a7e1a9c35786b1007203040cd439b873a300a1ccccb5066d0e362ab811b137209121bcc54906f1087e10f87de86f312fc313415782ae1b0a1bbc2ff10090dc62aa858086c300b417f822f21e50d7e102821300ba2362066ca1301990d261828ad0868b12fc2bf8588867b35547e043278c9234da192c94d109a23da18cc5bd1aa50c463018a2081d33c443a980e885c31eac3da8f1109161b0473883c8843f00a4170413d8a9204f2035c21f00d50c1626089d885ef1a8c7a783d50d421294793858681c3015c070425b873a096a076c30501d90bbe371853685530c1c65a426780f601fc154425d872e0fba119c6610d4630b425f8eb310c216820e6ccff039900ce5698032839b098435086d5039a3a542cd41f9a046251a0e6c1cd03f209741fe82ee83f3073477b840908220ff456841cd8d260bdc23a826306220bdc00f826102ca1b54330869304ce3d4c31186890d42248c11988811f82196c3768017039a07e2188c26102ca1a2417b86930d9e3ecc578892285ef13c40b285530d421b5c5cf868907fa1b9c36b83ec85df195c3d0824485af3f6c1a2429b897a10241bc811388221024089428d8dc20dda13ac5cd0e39088e60b8c2718921d245e5414f8a82053a0b3c16714dd08663a2895484231abc63b41c9805200ac2dd41c19e661c1c2d141738d8a1b1c511414f9e821bea025c04b051903367b38bec8167307461e84ff17fd0136026911c80d301a47cf806921060332034c0b3073601a4066875d0d962432034ca3b02e60f640598173029e0e6c0b981c100d21d7410841b9847e06e403641c182e6072484181c0814f029c03642118d96354a0e4c2190dfd053e17b86ff07fe053a0d0c3a91899037634486e7091a037405c4107820e31220b9c17306220e6c1a480cd03920b6c0d0417387360d2406681c9042205cc18c8219879e018c2a241c986c207060598fe0834319ec0d08296824b2fdc28b8c38823317942a085ba81df05c47ee831281d71f7c07780eb09ed02ce059875d02c9)))) (q (q (q (ReplayFast.packedGroup 6 0x3aa41b38ec700b32b944c781c5162d014602c8e731c9a3b9c76f8ea71dda06c403880bf053a1d1a026c06104b20c1c15d83172142036c77640499f863a52022c5570cc61fec64e8fc080730e7434f873b078500be3ba8296804f1f7c5578e24800b3e140028027005e00c63718e94805f1a9c1a783d501ae077a013c027000a01e4018868f097a198c0178049048e00e40a786a7082a072c5f84039805e001401c8079004e091c02686a50d4e00ac02a83cf0c5a1024022404d8aae1a3c01880051f0a00bc024839d00d21bac1af824b0cc60fcc21d4049805e009c002807900621a3c25e8663009232cc0a74049805e155c7c2800500621a3c1ce84bd0cc6220c122888715d243040cc835f048e013425783f30091013665a83f9028e1002024c24b087500be0028079097a155c18a86630d1e00c47c2802f1e82009c0a78c9503920262022c5f304bd00be35086a5008a077a015cd7704960322013c005042600ac331868f000a12f47a0802f0092009c1a44049805600bc2aa803118ba2c82017c4bd0062198c0158a8f0d1e00147c28079073a20f420b8557045204242218863026500ae0028f85097a1aa418a8049009a00ac017805103be08f40028f85009216dc0264051847e2b5a026c4bd0ca21a3c026805121ea42d466d40518d46194434780ad165a077c2f6832d06660be2026c6a90ca21a3c25e888304520134056804303be08f42f6404d8d461944350868f21ea161c85a85e280931aa425e8427085208ac7c280490076029c0644049897a0014354831500f2105c87a86a31e9e1a840248587097a001435483150ca200c434785cb040a03aa024c6a703820acc15c8c82800b3e14002839d01690016024839d097a198c347804d000a0fc403c8031192a16ec0fa8fcc809b001425e80490f520e740554049800a12f4122807900620e742f280490d4a013405d40498d1e198c08c8c94800b012403f8031000a32541ce807901a601440188005192a01fc2dc857681a702d42dd407f80620014028868f0cc6099a002c051073a036400284bd0d5208aa002c39d171a01e4018868f097a13e464883e90ab6129486f841700fe1a9c35086a305ee43d4002828f057207042c3407f8cce3252028c39d171a01e4018868f097a198c09b908b00a2036403f8541082e1f7c0fa8a3280ff1a8c03f83eb157102ae35280ba80ff077c825800c80f301e410a839d171a01fc09b811304c501fe01880790a7a325203cc6511b2d00e61c480310d1e12f4331855700f204d4416803906b20d0435381f1092d01e634780790d4e3daa03cc55706ae00c4347866300fe150464a878d097a06fc1ce806902120e246c1853f01fe04cc0f681f503e60d0c147869b0566063c34e40319f0a02ac03c803105fe0bd41ce86eb0236026205dc2db01b21bc2055c79f00f302ac17f830101a601e43ef83e91b5e3304202865502261a3c07384d7017606ea073c30101a602ac17f8ad317ae039a06dc3cf053209ac06d40e780620e7437e8557034d034e17f82fd073a447416d816081570bfc17e839d009900c601884bd0aae06fa018c6551d2a0c0417f82fd097a00c444181010b2e323464883e9066a0cac538877701cd00c61ce803114e22efc1ed888680631b8c35782ff0056125c17e839d0156066401840ab8d5e0bfc015849705fa0e7406981890063077438480ab006105861378292809301241ce87d081b3330406c806c81ff411c3ef407f8dd21abc45d40318a8a0a4a00bc8b102c2084407f847910ce00ec03f802b004e005c03e802900f61b5427186bb063a3e7420d8cbf08ea050c09a83551cea3a7c7688ef11dde10b416a817907ce124c38b871d0e3e4014231876308ce0a0c21285ff006108460b083fc81cf00ec03f807d00f60dbc0738ef0825b340c8588230821b1e9c16640c3821a0afc061410d8ca6030c088810d0a3e33dc3018fd2821b030c0868a250aae102c096839d201a130c26082110535030e81283770c06030a0fcc689071e0ed4758863b03f20c4a1bbc09502090dae2da80b906260acc31841d18d4a2164044854d041d047e08f81d11336267415a860712b50d9e034836a823f074408f899a86a3134c07c82cf03f63bfa193c8810c4602e2173c0550d29047e08f812312b6181c4ce411f933e26540e6860d042a256a06fc0df023e1b74566896302b225a40c285f30846367477787131f3e0d9c1738add12dd0b9e4ae895912c619dc1d282e6823f15441f240df8dba037c2a7839d064e2b2a06fc6dd0cbe16f4184839d1a5644541f7855301be025c672801910363d3206fc39d0b7a047c2098d6701be3304767429b921207320b1d08b0536058a0dec1bd170d00e61ac8038868b152c1a242c986aa0dda0dcc3510759011602281b884cf131c164403384ce00ca08bc39d022d04961ee8124867f01545d3433b8db63e42173c77309a218ca15ac215134109a613482bd0c06181455a8123152d09a65e68a0282570ad4134812b16a90ad613484bb19ba146c4cc426984d22d5415a89990a1e3efc5a042b584d233745aa42698a4a14344cc8f851681087e36d865f1e3907ae6438d9b0872363a0e8c603133906f604787ce8357182c301896a830713847d4416b837a060c0d588db12f602540b541bd83060af46bc886e8307060c4bc8095067d) (ReplayFast.packedGroup 6 0x6540cb86b8805b1b4c33e807700e201d40778e40800f01dc038807500d60e6c03f802d007239042018007058200d2003c0a700d600e4038807700ea390403f80071caa43840cf400780ee00e4038806b0132399c05d839b00fe100c7ed8e21005a398c00380a1013a027c05a86bd09c622e444b88d5074204bc302827481333efc035807100ee00e403f84031f7239541cd8fdb1c4200b473184e7013102ee03b803900e201ac653821e814f0e6c03f806b0072100c03b807100ea3db4720403980fe0e6c05380b71566128c1df80390179029e016807f073601ac32f807100ea02ec64c887d017a029c33e819b19620dec1c240a7873a01c403a8c991f7238f4838807500e221f47ed8e1f1c8a13ec053894109d6026205ec06b005a01fc1ce8155017a41a414940bd80e201ac03a8e47005a0554722887d193201fc1cd839d1c7a02d483880a6817700b403f839b1e0205543b5803980a200b40aa807f073601ac039807700e238b47178e29016a1af401c88b9112e246447683a10a6221c43c284891c4e357c1a6884e816b1af404c892d0aba2462016c39b00fe01ac05a820f1e72197c03b807100ea329c72084031f8203cc07a802d0cba02ec2c386d3147902ee038807700ea390405b84a9094a20fc7338e5b083a174c73240b58336161c2508c6c80ff0e74352907100fe0e6c05a8cc91f7e161205ac6a510b202d403b807100d6398c201818d01a638ca05ac07f06c6074203fc39b017e415c05f80bd073601ac0388075041e01fc05a8e4508e601ac038858b073a01d486083c11c8606b471887ef0b26155c25d87e701fa09a205ac37d0176021203fc06b073602fc10784fb00e202f42c586a50cbe1f84523833708e601fc1fb84a3218202d45d68365010a03241bf83990cfe1074094807b139e274407e80691289032603880751c8e391435e8e3c817f01ac03880bd0b161a9403b80c9019e430405f40d380ee01c473085931186181449240cf80d601c403b840300ea39041be8e550d4a0e6c1ce806f0b0e398c3898737016a06347258e33078e22942af88a88193100c1ce865f00ee01c436986b9031a02fe71981530fba18143f840bd8d4a01ac05f80bd080502fe352839b00d60e7405d847315661f8419b83f7175a0f0405e81a91a82155c16e40bd8326216205dd0c108e502ae49e8603129d02664508901074621fa035c39d0cbe01ac36983ef015601ac36980690132338c04b80bb1d2a02fc05e8609117d02f60398077017a14c205fc609117902f605e8609107502f63c284891abe182443c40bb815601ac36980690132338c03980770176222448588431abe1d7c74a847b0a62237a05dc0ab00d6026404b91290da619f4039807700ea415c51e8e8e81570264035808b012e0e74037807300ee01d411290571d1e0a2423e406b8132025c055806b0176231c30188cc81771814304893280d71b6c04b807300ee01d403581d11d1e0a2c44640b591aa18144a740ab873a300c04c8ce30db63a5404b807300ee02ac44b891911aa23b429887850c12122449e8d5f00d6213a055c39d1806026467186db1d2a025c05580b5117e181448740b58db601cc03b852f0abe1e1423d84890f8e02d443a8d5f111620dc49f8856816b01cc03b852f08f61f1c3c284890abe01d43d887791f3e214a055c07300ee01d44548907025612ec78d87b081331b6c04c40a79fb613ec3408d3109f902660cb839d0cbe003435c407f848a1edc260833680f738e473485d91cb901461fa8fc0801b01dc03880750d4a1a8c671800d19320144653400d99c61c5435186a5012e062403d849104ee003405b847280f7338c7eb807700ea33346a484db1242353203cc55300de1b7457f40678ffe016633a8b5c80930e24024405187ea3f0a024c9490092180c49c4049812a0122026c607129101261c480790fea01344498049075e0f7a024c07700e60144024838912260164474853108f61f1c4a980790fea0134449806711fa06e4436835b073e073c16f801e80cf01241c4805909fe23a2026c07700e601441c4891300b223a429887850912357c0264059871201640288049071201e43fa835d1096244c039807700cd01e602480510712244c039807700d2212c28b88e90db2254c033c52f0f0a12246af82ef1125016636c895280a30e24351854d1292180c0e98938809b01a44254049871224a2022c16b129a047a021c6a5075500c61f48fa8804f348c25e8771073a155c7c28045071a0124021811d021200e459d80050eda00c4032836700c2013401383e9216e193c38c404d877a0c5c6fd84591dd501260ae806d01a206a2021cf85000a12f462d86a30c921c04132800d1f9602f402184f705ee1a5c067403980721a9c01e4039a1163e142ab878d000a12f4340870107d204241c4842b073a01141c6866300721b7403380ff004e110c0fa8a33030633fc0b1404585b6348c0848045023a063c08d816f00f63e1459d8005073a198c0178293052e1f7c4a181fb00921a9c37086db06ce0144696808900990146691818f073a0a5c084802f052601140028049167609e47c286db06ce1b8435381fb1286046c084807b0fbe04740c3818f01e205bc331804d06fe42840d9845300a24364857405180c20d9c02880791cee3aac190805880f301841e783670baa)) (q (ReplayFast.packedGroup 6 0x36006802d103a30ca016c91b0a32147c2868be9184630241648102801b33740b28c328017313450c8c38801302545304003801227dc3018605000627c2004c35312d9000e09189bc8003000400180090c122332004c6030001000e00086030002002430589251046000c01683c500c2030c28a800511c90026001802d078a018400487ad067e01644a7400980d21e043ad8551000201cc03b80390c16023c411890f042e14c433188e48003002c004807300ea00044a7802d00060f14030833f0f5a1d6c3d8888f0f0224cc03b8095011e3564492400b800600b41e28061001201cc03a8001129e0cfc3d6875b0f62223c17e87811266198400a806f00ee073404a89250a5e243c0c089cb083e44b474f8331041900260008003005a0f1403080090f2e1ebc19f82e7127a19ac061841d001a000c342851911d900260008009083a002c026800d800600b41e280610d1a005403b807100ea19842d88cff046e00d435282fd001a0e6476e8e6505161c3201ac003002a00b41e2807700ea3fd476e83bf0229003635185b10276323c67f8661000600b41e280610d1a0054037807700ea0bf4545854112aa1fac5c381e91db9002e001802d078a018400086930016169431a863905ce1eb43ad8781004200b4039807700ea24f45f18889011e242c298853311be3454479400b800600b41e280610002002420e807700ea1804303860f001624f440c800d0f5a0cfa006c00d005a01cc03b80750eb61e043d88889071e023c48585310a5e237c3eb891c8017000c01683c50645002603b80751bfe24f430386051056048c46a4001800600b41e2806100d200043d687b50eb61e54245909b083a00241cf83b50072002c30783c905860762004d09b083a00043d687950eb601a4001802d078a0184004803914a2002a004c009000600b41e28061012a005c849400b80ee01d40214009a136107400087ad0f2a1d6c0348003005a0f14030807700ea24cc02485ab076a29443004001800600b41e2806105ce19ac061841d00b2002400082fd14361a84001846104a63a72004c69310620ce41198e9c8003019c001802d078a018434481ef000200d41dc82d6800307bc03c8003005a0f1403082e70cd61074061831d001609cc41f80011e9e3c042f8400184f20024000809f00e601dc7408e87040608b2005c003005a0f1403082e70cd61074061866d063a026c050809d013e01cc03b80b70772189418d806b1d0e0e4c736800b09de3a9203cc003005a0f1403082e70cd61074061868900ce07a40f790fb1fea0aec87b828b016e0b5c201806b9e9e3d2c2f84067800600546c98003005a0f14030801501861a2403b80751fb63f042648f4f1db9016600180518e0a030a016cfaf0059013630288c6809335f442140438b56180201cc2bd1abe223a016c02d012a00e4456402d9152000c01687d90a2a030c7c2889c8073180c459402d8a46000a008c6f72031001e04782a68007000c4a480030022001c413401180060132003c6031272048c30288d08007012403c8007003e000c008835700e601dc0388d6d1ca2014474d40038022000c003807300ee01c402183bd005a00e444b8853074a3a8c72a8195032e1b6c39d90711aa500e60018011005a0ef4021807300ee01c401c887107423a8c72a8195032e1b6c39d80aa8073000c008802d077a010c039807700e20e8c75180511ca900b6039807710ea22e44548857074e419c3af848908f61f242978f95113222942ad90d71141004603980110ab600b47cf803910ea215c8338f8f111500e60348f9f005a00442ad807300ea00e44198059105d00e600380110ab600b47cf803900060ef4696807300ce04ac42983a5010e3a640e283690fa9019e039807516ba09ac338867503f607fc20e8cff10c900e6039807500ce200a016c003002234b44968f9f112e22e4671865f00e601c41de8871074238a436d819d1cfe07143fc807306d23a62008c075002200b401c80711c8a065c6a6806a805b000c003807b005a20542b08fbf101900b60168007000601ec2b086db0c0e00f447d407b9056181c4a74051832e01aa008c0390006001c32f80710e360c7c0b8876b00a205fc29d8b450d021a0c33f81410022107403f807b0132029c71b85d91ca5029e35e88b9112e0e8443840999cb2397c71184eb04f901fe00380510a9a1c6c035c1950e2500e6003803902e2001c01c90ff101d00e603980751d261b6c003865f10fa338c03980751d2200e42c9819d1cf900e640a802d8c0e2492001c00700de19f4369802d156600e40358cb102aa0b040778003075215b2001c06f01720c74039807510fa3a2c38380d101aa0cbc196800280d700e401680070cfa197c039807500d601fc6c080990d4201a4154887d00de416c04685b481330d5c745407f8072001c016806b10fa2acc33e80690d42197c037807f0afa415c65b8f3b011a13b4183407f8072001c016806b10fa1b1c55986d30cfa1a8403785830a9a01fc63b808d06d501fe294865f00e601d432e807f06523a2a03fc07500e63a5c40b8e8310e6107400885d91d1901ae369867d01dd00e6369867d000e03bc0168039156601ac29c833c80d701c403a8cb105820eec1ab8e3a805b001c369867d00e601dc03a802d01de3a3a016c007005a00e636986a10cbe) (ReplayFast.packedGroup 6 0xd4205ac0990256145459c4063815e308201ac0af006a01a405a405b87462f8c1ba863905e60bc40bb87270e4a118c031806f0c2e016c2ef4035873a026400287ad0e9a1ce44a681fb01f20b3c7d78099016e00d45c540b7800a1eb43ad874d00aa19a41d1808b0d5e0b8205ac0af013201547d78ab1151a104454a40af84420262056ca670c062992054c099002a30945d3870f18c61eb407c81fb0eb6033481640138862004a04cc099177a18146174099880e309c09180a8810300646728097222a1a942ac8419155e13cc0428482804b0e943a5874d1e221d9c3bc80250795017e04d89dc808f1ed424587ad0eb643a480c82a317c5010604d8b0c8077006442440298136301a00dc60514722ccc04c8bb880333b2401480ad003600ec00c84a702a2010405f8c74808309346b780290036006412684a702a2017c01d4019807602b416d804718f2365412480410031011e01d80ad087a0204640403b815a02ba00dc0ad0036090c1208c6e803702d401486ad030a02d402386610cbe006c14f82db079e17dc53a401b803600ec0568015190d00ee05a80ad00521acc32f83cf016e0edc01d40b58c8618fc2f480b5202902de05686610cbe198c05b40b5805202b435986610cbe198c121823b1916321c6308015016a11fc05bc413079a31d205ac015015a00a409c8c7d0cc2197c14885cf18ea31a42e185fd189102b605686b3005202dc05a847e816f198416d8d52815b11642e2404780521984321863f0cc6199413c8047003a0924817823b124e068c0f580ad1a4e31e2056c437088a31d2023c0b7008e02061268d6e808f02dc0408047015a32046ca84451b5902de040804704f2010414380ad852208c2020c0290d66010405680b582720a4424040ad849a35a4126843d1ae9011e01486b30cc2198c65480ad1942104c23f848319460fac21f8419008e3152056c449195d020605a808104f200a435986610cc602dc05d801908fe104c05e80bf015a31d205fc4510892320205ec6610cc61acc014808104f202d405b80bb003211fc209824d089a359200cc6b30cc2198c6ca844908ae361400c8c78817702dc04080290d6619843318dad1b3611fc20984471b1d02de05d8445087202dc6c740bb888202be643801b849a35d200cc4130032006c05740b7855e198c00d8270816b020401486b30cc2198c05a8413003211fc05b80bb088a006c05e80af808e02ba05ecc690502318205ac08100521acc05a80bd08fe10d405b40bd8cc2197c33183cd002a02ee69082811a9d02de68c82811a8902d668b82811a85017e2248d6480530b8c330865f00520b6c1ca402980521acc32386b50cc6199411a861d207e41cc246402980520b9435986b50cc61994839805e80530b8c01482db0cbe19841ca40ad88ae362201dcc6518f2176464540298052191c81f402984760ac416d8241005208e46ba80ad007603da014c2e50052017a056cd111aea015428940ab8c060ec2045c8f503860e8c192405d8ab21e2c205821b0412017453e404f802e2b745fb401782ca013c1108016809f005c034839d00ca188c0278117015a0b6c23e404f9f5e005c034839d00ca013c04580ab0c463fd416d839d0ae611f2055c6d5073a08941da83ff03f1005e0278017149a02ac28a81668157013c30586072091022e0458017149a14740d584e88117013c7d7869300d20e748238b970dbd013e0b280ab0c46027c37380950aa62864034839d022e0194398872b01722aec0b9804f092a022c07680dd024102ae05583d307f902ae311809f0dce025439880b91aa6029e50c8346813f027c31f80a701560e742fd40ab8cfa1a240b280ab1219029e04f868902ca029a055c095013d029e33e800881430e74486409f8d0e19f4491409d94163a743c8810481371cb436d888d048e3cb2021c043004102667c8838f0d5e1b6c3b64089871e365c32c910d10d21cdc0bd4085811e06f40448cb508d2202c7f7407f8a9a0e743b6407b967600c203bc87b1826048c52d86071835014e110801700c10146029805116e9014e15b8b7716f20ad45134051812a3642025c8690daa0daa00bc6d51f3a21a43118095002e00c436a81b7122100c66bc803111023ecc57886d9012a00c400b80611af23efc4408fb3009600ec48a894b1256234c22e84ab1e09012e458803182f61b54315861b0062044408d8b1d025900c60188d7900960144042404b8096035459f826280a335e4434815b07021b542eb810b0ad500c636a8d79006221a41fe810c806319f436c868900c2192c75b8fe0800b030c002805100aa2e9c03b80310a32285a018c05500a500160288005012a01545d385190a4a2fe44f98791110636bc17d803080ef0144002809505ce19ac02a8ba7040d01460288005818601545d3807700f6001403f86850a3e29cc3068bc680ff01ec0028055174e147c30c8c3a80f701545d3840e80ef01dc03cc51f0a3212ea03bc51f000a005c173866b00ee426c61a40778c16028c53640018002185203ac001091d01ce000845e80e3000407040138002004a037c001027d01ae0008ac680cf000421740638002137a02cc001201d0136515905914c5012656e800c80872e6c03181f680732ee43028c24806b18245b3402d94ca181c612400d801a278c29285210a1e30cc6118acd1811))) (q (q (ReplayFast.packedGroup 6 0x24dc3b387c107960f2436080cb054201d403781430e4a030427a80fd00162fda060c1c30ab61c440348ac100362e741d1836d0a9a149c0b781af14be0b4c83f839d020d02a660b801b173a01a45608c39003202a4168856116361f0417580870e9a1d6c0e18f7b01f2333c5ac80bb06e5002e2c6800a800f151c0498006817f2984013801116b2030400c83e315820d2c09289f08023006461c80bf003e00441e587670eca29843c08f11011e4334361800108b618da008c0c1187207144f8834b038600641e28a61002224ba060cc391636031c5ac80bf0182021c0e289f0818f01a400c8c391582031c2af835b19aa42243e087c903f60a143ad815f14f1031e56084e300320f1400081450a9a13142ad82ad00222982060cb1b1f0a2fdc0a184e3003230e41b680bf1f2a021c3e087c303861d343c0849900d22b048768f7b02ea03e47cb8ccf000102a600c8c39182e0b443e4848b01523e4c4f840a99872006460b82d10f92122c3e0875b0e9a0d2c56083c90796070c0548b59114e190439c80bb04f6000453c839d018102a661c8019182e0b443e4848b0796070c1c880a90002030660b8ae302de26042ab8f8681531aec0c0837913010066034890d078a1aec0d083a516360bf43528a6100324332008cc39173a2b042ac816f00222d641c8818102fa02fc00080c107920b0c0548a79012e1fb4243802f15b6120a060c7670eca1e04788852c815309e44864011973a00441f19045050a29e2005cc390aae002c25f87bf1d662dec0df80f9158202a43a5894d16b20e440c0877f1722128443583eb060604f40a58f491ec6067a054cb7b1582410c0548c171efa1c842b88b5902de1cbc4538b9c81533c443df8a190ce602a41c88397032206840ab40bf8b1a156c2b08991095a305a05ec3e30011004600888a681772d643a6894d0a9a03e40b78789121902de0348ac0815f1034568408589aa082a019c711006501765dd809b00ba2ea40108b8080bb02bc5c28085134a228c5dd801702220fc42ac80c1021e0172057cb65170a182430680af170102165dd8085016b1a4c03d8020815f088451440858d26050c0ea401980320212056c019018d02a600c828c813300641f740938032085a048c0191a55020600c87da80e7006429a406580323c7202fc0192229016e00c8cb6809b006480b404980322182020c019197100e600c81f4806b006432e40298032216a012c027020a02442bc401b80320972007c0190dc900360478b428003003466e8001001e269c01c850f16f9003e1c4800c8003003c000800d00d2026c558400f801e0cec006400f8002182c0348a008003000466e800c8003003c3058049004a163402d800d00360bac1d28001034a0f842ab80f90f1a00a200dc01b0099009601a801b009a01042ab803500b6012400682eb074a017c36e8025024e3dec07c87910051017e040800c808300d400d800d00ca026c020805f17c9019600d805b00022c2a02fc00d0dba154c024805b004a2afa026c041001900d6305800f8072003a016c2eb074a1d3a007c00d1f3e00d40078c0500b61aec02483c51616112c1758c2b0eaa12643a687691ef6054c1e5400f80b600d41e2800f073a00b402481c5003601342ab850b1602301c17583a5034a1d3c07c81fb0c122ed404b821d0fd9013602d800115ea13fc580400f806a016c1e2800d14c6013401c800f010e3e7c50840399f7e003201ac00d006a00e45668a568073016c01a801b14220e94175800d0dba154c0938048806b00b400c800d0dba154c02d8309006a00e465c860300c900e63e9803580b600d401c4049801a01240398965001a278402f81ff165e2bac08f405f80be0032039c0a9136e048c4ee860313c100061d280730126270400087670f820f2c2c8877880030e943a68fed1ef6000407c80fb038602641e4828512ca245c4db80a98c0a278204cc1c70ed21d9424c8f1121da05343bc40019ef603ec7f6803f03f61f8c1d2867505d6021c3c384ff0796158c0f08769093243b400084b5093616fc2d689dd19fe277a049c3a5034a3e4c3b48499029243b2039c3a5120a12ec4ed8505157e03f43a5874d08ca3c443b38f5f0ef20f241e582ab036a127406580728103026c60f405b8092003201ac39d001a1b742a983d900762d22016c09b0019006e7cf800d8132006c006801700f600d459d802c806b006c04c800d002e2cec03d860b0159006e7d7809900c200d4303803500b6024c04080a91692048c00d40a98102016c04c80050f5a1d340578739129a07ec07c82cf039a02a2057c08100d2016c01a8ab1024640da049c01900b600d41b686a505fa4454301801b219a01a404240818c0600d202dc01900b644b450e405b9f5e28ac04c805511ea00143da848b2032032c40887ab1e22339c0da84cd054200d43098058806b020401a8099000a1ed424587ab1e221ecc23787ad0eb61d3402a831d0cd23ebc5c78b4d14ce23d480c84cd19ce06d416282c7093a01a402d82bd04f61ce2040c019006a44b2023c73905da011a01ac0af184a00d42ab80af1f5e41340348063171e01961ce8b4d07b20af2031c019073a01a403286a5222a0bf404287f3012610140404035803200d47ac8d2b015e026400287ad0efa1d343c7805500c6309403480b505fa0af40428be7089e) (ReplayFast.packedGroup 6 0x542938009005e007401284b3002600a4007800d0066145c0598003219a339422d8f4f0e8232143e2847b1cde008a004c009012a0032004c035002e0e3c3528081001100d60058015002600a41d18009000f0f8c1d84005800a001a004c0050011000e002800280670014530402f800a395a015c00517a500a60028ba4804b00145ff4023800a2c7a00ec0051879006e002894a802f00145af4015800a314a009c8c900230014486800f80160082006c0051219002e00286d51296002c03d809f2022012a005c0050016001c3058a81147e2982005c0ad000a007c044803e800b006c0078557000a009c1ce809708fe002c64182950492091c0dd400b803600140058015137d002e002801d0036003c00b8405081a0094005826d0072021412d400b80fa2b42002c01102ca009400287ad0e9a01a4005800d01f22534502400d80160094006801106da0274007816506aa04443df825702d10046008801b0d4a00341c88080802300940058012801b004430380250016147c48f8a6b0036025c1ce800f004e059400b840d080a29c4006801d16760b6c2c287ed005e1a8c1bc817f00e50046012800b0a3e30da006c0250016003c00d8165002200341b88e9c801b004428680250016003c60a8607001a2cec52c4011801e006c00b840d02ca155c00886a3097e01240194011801e030c013801103f6007c7c28165046a006c00b8405081a326c30e8477004601b412882c3004a059400287b509163ebc0058013203a40645ad400d804a006c0b280050f563c447d7800b170201dc60c8c150d7e184416c84cd001900760b2868f0185005e007801b0766005c00d800f02ca00743b889bf1c260a94238845b154208bc662802b00360a9400780350d62155c014403588b6003c3b8864d0bae03bc015c00f0ee212fc00084b1004a002c0b280050f5a1e0416c852a803b003c7ec801b1e5e1bbc66081390875005e012801b001e05942ab80690056220c7ec8035002e19342438d7f06c2091c052401780d200940158035003a003c441800b0036155c06281fb02ca00143d9846f0f5a1d3402a875701621d0c53881ed01f2005c18786890d1a2a9c5618abd02da0af201ac00f0036155c062830506bd00ae00d800f0aae0314015835f09821dc2015c1fb002300940058165000a1eb43a68069003e0042012c0b5001d006e7d786930036014c010401b801e002c0128d52802f00d400ac16500aa00aa008c0130e72281a007c0150016282c28c800f0442003c00b800b17f223740b2801b16ee01e4370803b00aa19a4007827905d2086434886f5093a06d4008403b871600ec7d1401b801e076c03c400f801e005600b8260801f293400a8061002a011c17181d70b92003a00ac0470106011c022801505f6006a00ac045008e01340058015143e183417d8b34802b011400a8047002e016417d818a80b300143d6874d0e721ed424580552032133478f88f50196127a022c00b002e013400a804501fa00143da848b0f5a1d344b389f31336179c39c82852031013602f8046808b147400287ad0e9a011c034804d00be0112026c2bf008f002c4f5401b801628b200ac015207a005404a8069140d0056034906280271aac5ab400b8c120134023801b0026002c1ce80270146232400a8b7116ca2db45d387ab1e2201643eb8b690ac21afc5b740598d462dbc00085650d7d01360058b3b0035011e00d800b1676004c45b83c500c2011c00a8ba70f6a122c3d58f110026006c005802704f2180c4658bb7166e339c8749019099a15a42b3801181960042023c01b00161a941c787d70036002c01380130c062edc2848bc48037059403c801b000a1eb428c8051002e01a40058013073a1d6c3a680550aa6017c3048a911766022c598401b9192002a00cca3304da339420280ae802702ac0b280050f5a1e3c02a800b00260b3c0fd8ce507f6079a009c00b0156059400287ad01f21ca42f7400b9f5e002c2de80190e9a059400280130c1601a44208603140e2a0c0238a2080270954005860b062216f40b283190036182c00b80a3099e01a400287b308de1eac02a80190e9a059c30185f9140e208433585a70e72253410081fd086603e425880e507e21d5c538804d0a4e0d1424681d90c1e14342ed84210025013634486a10a0e2974193888100b6008e046868a80331eb4002816480230a8402c400b8b7a008a003c0071f5e2e72003c0b7009a002c626800700be0042003c90d009a1a940058c4d000e024400c40078016313460b8673000e079436187c10f921d343c0848b07960f240e182c307da088a026c00b000e0f146268b5903420bb40268c1703ca19cc42886c305861f043a6875b0e722f8c0fd825904f6265c53c404d8016013462680bf213901365ac800b078a068405e890c807f0134530401b8d12290c31186e7014e02e2005ca61009a312451f8ff2800f2434003801b173a1a8c1ce80990daa313404880be800f001c62686d501420262003cc170152002c0038b58801719cc00d8b9d00d22b041b683a305da002c36187c10f921d6c24583730796070c05d400b80d22b04176801b173a0e8c339854d0a4e24dc2ad856900161d343ad830d06162f8c1b980e3007e078c0b78177055a1c8c25880670f4a16bc624400b8ad2159c00d8b9d0746163433980691582)) (q (ReplayFast.packedGroup 5 0x150c3078f030c160052007c0030022005c000800f0a3627b2007c00f003a002c0028001003642247a387cd005a180c55581b5093a0a840658057097201aa00dc01b0002239a00dc00b03fe07ec002801d074a005c00d802f0042013401b87ec8043000428d8968803b005c000851b13e9006e00e8040801b00344e34019801a2bea00ac00d149d004e0068bf2801300345fe4005803a0014020801f001a007401980010016008400180170022008c0148025157e1d2c3a98855007a00d2002c0050012180c01840098c120016000801f004d0006005803f00120004280800d0006005c015860b139a295481e850b097500060068009007e000c00b800b002600cc3058015139a00144b080191e12000425d855f0091005600680330006006c5f0803b0029004e28d80090016182c00b8005001a004c41a402b801a00cc2d3801900361f3401581ff096e00044b0402b8032126c7c64009807e00740038011002e002c01e800d05d6000c00489c513e600ac02589d309fe03a44f28765026100260068039003600242828c18807f003c0068011000e2be400b898b003a00f42828b04803700642a1400b8036004c005401b802e05ac022801a8017003400b816b04d2002c28b8a988017005c0b5850b04d1000600580008073003401985050069006e006851b0a1e2a6200ac00d008e006a006c01d001a00fc01c812d002a18ca00cc60f008500561268018801f006400a800f0b7a093a026c01d00c901262d383a505d619d4844877904fe1d445a5808703fa07fc10087c1044e06c4065874d1ef6263403882ca80030004024400581be0012025cfaf1605012642c8004807b00f4002404795960012022cacd0009010e7f38004807f3dac002403b8d02001201cc67f000900d67d7805c80673ebc02840319f5e2dba017cfaf077900ae7d789aa80533ebc4d640279f5e2e62012cfaf15c1008e7d78ba280433ebc595401f82b2001200ec6db0009006e28d8521097500662728004802f3374002401586ae0012009cfbf000900467cf8004801f0cec0024007813600160028006801b3efc00780270019003e7df800480031534000400b8d460002004c04f17f10016010800380060014004801e800b022456e800680072b7400180050012181c0068031070d0016021800480132b7404a80078006001630180048007003c0058015001200ac003808f0022000c2aa8093005e004c014801b09e6006403182bd03f6422401140078022002c0098029002a005c1d180068013182400240038016000c010800c8007000c00080130052002c00a854d073a01fc019808f002e0f641d840038016) (ReplayFast.packedGroup 1 0x69000e007c000800f0006005c0064003801e000c00080090026001400580110032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27212 : (runProg 6 (evenMask 217) (s27212,get4 s27212 0) p27212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h64 h78 h79 h84 h104 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s27212 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4196,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,Z5200,Z884,Z884⟩,⟨(R u36 Z1726 36),(R Z5785 u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2745 u61 61),(R (R Z6846 u28 28) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z247,Z4388,Z247,Z247⟩,⟨Z1082,(R Z5308 u117 117),Z1082,Z1082⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6010 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z3047 121),Z7314,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4619,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1277 121),Z5473,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6312 u28 28),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3373,(R (R Z7825 u104 104) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z635 78),Z4799,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1495,Z5619,Z1495,Z1495⟩,⟨Z2444,(R Z6596 u116 116),Z2444,Z2444⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4237 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z909,(R Z5231 u117 117),Z909,Z909⟩,⟨(R u36 Z1768 36),(R Z5819 u117 117),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u120 Z2859 120),Z6911,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4435,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),Z5380,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6070,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7363,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z490,Z4655,Z490,Z490⟩,⟨Z1358,(R Z5505 u117 117),Z1358,Z1358⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6394 u116 116),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3443⟩,⟨⟨(R u78 Z696 78),Z4825,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1554,(R Z5643 u117 117),Z1554,Z1554⟩,⟨(R (R Z2505 u104 104) u108 108),Z6652,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4284,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R Z5264 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5852,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u121 Z2950 121),Z6976,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4524,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5406,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6144,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7598,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4696 u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1391,Z5552,Z1391,Z1391⟩,⟨Z2345,Z6460,Z2345,Z2345⟩,Z3522⟩,⟨⟨(R u7 Z725 7),Z4860,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1604 u79 79),Z5732,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u54 Z2573 54),Z6722,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4340,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,Z5284,Z1038,Z1038⟩,⟨Z1885,Z5974,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7022 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4568,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),Z5438,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2188 u108 108),Z6240,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7690 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z586,Z4774,Z586,Z586⟩,⟨(R u84 Z1435 84),(R Z5583 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2407,(R Z6534 u28 28),Z2407,Z2407⟩,Z3596⟩,⟨⟨(R u1 Z814 1),(R Z4879 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1656,Z5760,Z1656,Z1656⟩,⟨Z2651,Z6807,Z2651,Z2651⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4212,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z5208,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,Z5795,Z1746,Z1746⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6856,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R Z272 u14 14),Z4399,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1105,Z5327,Z1105,Z1105⟩,⟨Z1977,(R Z6024 u116 116),Z1977,Z1977⟩,⟨(R u121 Z3057 121),Z7332,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4624,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1288,Z5480,Z1288,Z1288⟩,⟨(R u44 Z2248 44),Z6340,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3384⟩,⟨⟨(R u78 Z680 78),Z4804,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1499,Z5625,Z1499,Z1499⟩,⟨(R Z2452 u79 79),(R Z6610 u104 104),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4248,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),Z5238,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1808,Z5827,Z1808,Z1808⟩,⟨(R u120 Z2913 120),Z6923,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4443,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5386 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z6082 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3198 126),(R (R Z7451 u28 28) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z514,Z4667,Z514,Z514⟩,⟨Z1368,Z5515,Z1368,Z1368⟩,⟨Z2310,(R Z6412 u28 28),Z2310,Z2310⟩,Z3469⟩,⟨⟨(R u78 Z702 78),Z4831,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1568,Z5652,Z1568,Z1568⟩,⟨(R u57 Z2512 57),Z6672,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4300 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),Z5269,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z1830 36),(R Z5858 u117 117),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u121 Z2954 121),Z6983,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4535,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1203 u20 20),Z5417,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2125 121),Z6180,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3258,Z7622,Z3258,Z3258⟩⟩,⟨⟨(R u44 Z550 44),(R Z4715 u117 117),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u84 Z1422 84),Z5560,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2380 126),Z6472,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3547⟩,⟨⟨(R Z779 u14 14),(R Z4864 u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5739 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6757,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3886⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4352,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1049,Z5290,Z1049,Z1049⟩,⟨Z1898,Z5982,Z1898,Z1898⟩,⟨(R u57 Z3019 57),Z7035,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4583,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,Z5455,Z1235,Z1235⟩,⟨(R u44 Z2198 44),(R Z6256 u28 28),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3319,(R Z7738 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z595 u108 108),Z4779,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1440 84),Z5601,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2420,(R Z6542 u28 28),Z2420,Z2420⟩,Z3616⟩,⟨⟨(R u65 Z843 65),Z4887,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5767,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),Z6812,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4221,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),Z5214,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1758,Z5800,Z1758,Z1758⟩,⟨Z2836,(R Z6864 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u78 Z290 78),(R Z4408 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1125 u118 118),Z5363,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1987 7),Z6036,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3069,(R Z7338 u104 104),Z3069,Z3069⟩⟩,⟨⟨(R u78 Z479 78),(R Z4636 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1328,Z5487,Z1328,Z1328⟩,⟨(R u44 Z2252 44),(R Z6362 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3412⟩,⟨⟨(R u78 Z684 78),Z4812,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5631,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u44 Z2461 44),Z6628,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4256,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),(R Z5243 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1816 u100 100),(R Z5834 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6934,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4453 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5391,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6104,Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z7513,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z522,Z4675,Z522,Z522⟩,⟨Z1374,Z5532,Z1374,Z1374⟩,⟨(R (R Z2320 u46 46) u61 61),Z6424,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3491⟩,⟨⟨(R u7 Z710 7),Z4836,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,Z5715,Z1584,Z1584⟩,⟨(R u121 Z2535 121),(R Z6688 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4312,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5273 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u36 Z1834 36),(R Z5865 u117 117),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u121 Z2958 121),(R Z6995 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4547,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1213 84),Z5423,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u44 Z2140 44),(R Z6196 u28 28),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3263,(R (R Z7650 u28 28) u116 116),Z3263,Z3263⟩⟩,⟨⟨Z557,(R Z4720 u117 117),Z557,Z557⟩,⟨Z1426,Z5566,Z1426,Z1426⟩,⟨(R u126 Z2388 126),(R Z6488 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3569⟩,⟨⟨(R u78 Z797 78),Z4869,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1637,Z5745,Z1637,Z1637⟩,⟨Z2613,Z6770,Z2613,Z2613⟩,Z3988⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4367,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),Z5296,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1920 u117 117),(R Z5992 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3029 57),Z7235,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4596,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),Z5463,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2234,Z6272,Z2234,Z2234⟩,⟨Z3325,(R (R Z7757 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z615,Z4786,Z615,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),Z5607,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2428,(R (R Z6552 u28 28) u104 104),Z2428,Z2428⟩,Z3645⟩,⟨⟨(R u65 Z851 65),Z4892,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z5773,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6820,Z2665,Z2665⟩,(R Z4035 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z905 84),Z5221,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1762 u100 100),Z5806,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2849 u56 56),(R (R Z6876 u104 104) u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z296,Z4420,Z296,Z296⟩,⟨Z1129,Z5373,Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6056,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3119 u116 116),(R Z7353 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z483 78),Z4647,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1339,(R Z5495 u117 117),Z1339,Z1339⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6374,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3425⟩,⟨⟨(R u78 Z689 78),Z4819,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 Z1544 126),Z5638,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6644,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4264,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z5260,Z969,Z969⟩,⟨(R u36 Z1822 36),Z5841,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z2946 57),Z6968,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4467,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1169 71),Z5401,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),Z6124,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7577,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4687,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1387,Z5543,Z1387,Z1387⟩,⟨Z2336,Z6446,Z2336,Z2336⟩,Z3503⟩,⟨⟨(R u7 Z719 7),Z4852,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1597,Z5726,Z1597,Z1597⟩,⟨(R u121 Z2548 121),Z6718,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5279,Z1023,Z1023⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5960,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u121 Z2962 121),Z7008,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4556,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),Z5432,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2183 u108 108),(R Z6216 u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3294 126),Z7659,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z577,Z4769,Z577,Z577⟩,⟨Z1430,Z5575,Z1430,Z1430⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6508,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3589⟩,⟨⟨Z802,Z4875,Z802,Z802⟩,⟨Z1651,Z5754,Z1651,Z1651⟩,⟨Z2632,Z6794,Z2632,Z2632⟩,Z3999⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4379,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨Z1924,Z6002,Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z7258,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z4604,Z440,Z440⟩,⟨(R u121 Z1270 121),Z5467,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2239 u108 108),Z6296,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3351,(R Z7798 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z623 u14 14),Z4792,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1484,(R Z5613 u117 117),Z1484,Z1484⟩,⟨Z2433,Z6576,Z2433,Z2433⟩,Z3689⟩,⟨⟨Z859,(R Z4900 u117 117),Z859,Z859⟩,⟨(R u65 Z1704 65),Z5778,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2723 54),Z6832,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4199,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),Z5201,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,Z5788,Z1729,Z1729⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6849,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R Z268 u14 14),Z4390,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1088,(R Z5309 u117 117),Z1088,Z1088⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6012 u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z3048 121),Z7320,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z469,Z4620,Z469,Z469⟩,⟨(R u121 Z1279 121),Z5474,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2245 44),Z6316,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3375,Z7831,Z3375,Z3375⟩⟩,⟨⟨Z644,Z4800,Z644,Z644⟩,⟨Z1496,(R Z5621 u117 117),Z1496,Z1496⟩,⟨(R Z2449 u79 79),Z6600,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4239 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z910,Z5234,Z910,Z910⟩,⟨(R u36 Z1773 36),Z5822,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u120 Z2860 120),Z6916,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4436,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5382,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z6074,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7364,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R Z4658 u117 117),Z493,Z493⟩,⟨(R Z1363 u28 28),Z5508,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2261 44),Z6400,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3445⟩,⟨⟨(R u78 Z699 78),Z4828,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1557,Z5646,Z1557,Z1557⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z6656 u104 104),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4291,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),Z5266,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5853 u117 117),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u121 Z2951 121),(R Z6977 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4527,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z5407,Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R Z6152 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7602,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z546,Z4703,Z546,Z546⟩,⟨Z1392,Z5553,Z1392,Z1392⟩,⟨Z2346,Z6462,Z2346,Z2346⟩,Z3524⟩,⟨⟨Z758,Z4861,Z758,Z758⟩,⟨(R Z1605 u79 79),Z5733,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2576,Z6724,Z2576,Z2576⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4344,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z5285,Z1044,Z1044⟩,⟨Z1888,Z5976,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7024,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4571,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5439 u117 117),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2189,Z6244,Z2189,Z2189⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7733 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z589,Z4775,Z589,Z589⟩,⟨Z1436,Z5586,Z1436,Z1436⟩,⟨Z2411,(R Z6536 u28 28),Z2411,Z2411⟩,Z3613⟩,⟨⟨(R u1 Z817 1),Z4882,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1658,Z5761,Z1658,Z1658⟩,⟨Z2656,(R Z6808 u28 28),Z2656,Z2656⟩,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4216,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,Z5209,Z895,Z895⟩,⟨Z1755,Z5796,Z1755,Z1755⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6858 u104 104),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u78 Z287 78),Z4404,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1108,(R Z5336 u117 117),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z6026,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3058 121),(R Z7333 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z476,Z4627,Z476,Z476⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5481,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2249 44),(R Z6344 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3385⟩,⟨⟨(R u78 Z681 78),Z4807,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 Z1530 126),Z5626,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2453 u79 79),(R Z6612 u104 104),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4251,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z5239,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1813 u100 100),(R Z5828 u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6926,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4444,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5388,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2041 36),(R Z6084 u104 104),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 Z3199 126),(R Z7452 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z515,Z4668,Z515,Z515⟩,⟨Z1370,Z5516,Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),Z6416,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3471⟩,⟨⟨(R u78 Z703 78),Z4832,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1569,Z5710,Z1569,Z1569⟩,⟨(R u57 Z2518 57),(R Z6680 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4307,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),Z5270,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z1831 36),(R Z5859 u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2955 121),Z6986,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4537 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5418,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),Z6184,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3259,Z7634,Z3259,Z3259⟩⟩,⟨⟨Z551,(R Z4716 u117 117),Z551,Z551⟩,⟨Z1423,Z5561,Z1423,Z1423⟩,⟨(R u126 Z2382 126),(R Z6476 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3563⟩,⟨⟨(R Z780 u14 14),Z4866,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5741,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6758,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3955⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4356 u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1051,Z5292,Z1051,Z1051⟩,⟨Z1899,Z5984,Z1899,Z1899⟩,⟨(R u57 Z3020 57),Z7176,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4584,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5456,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6260,Z2207,Z2207⟩,⟨Z3321,(R (R Z7739 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z596 u108 108),(R Z4780 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1443,Z5602,Z1443,Z1443⟩,⟨Z2423,(R Z6544 u28 28),Z2423,Z2423⟩,Z3619⟩,⟨⟨(R u65 Z845 65),Z4888,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),Z6817,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4224,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),Z5216,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1759 u100 100),Z5802,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2839,Z6866,Z2839,Z2839⟩⟩,⟨⟨(R u78 Z291 78),Z4415,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1126 u118 118),Z5364,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1990 7),Z6040,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z7340,Z3071,Z3071⟩⟩,⟨⟨Z480,Z4643,Z480,Z480⟩,⟨Z1336,Z5488,Z1336,Z1336⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6364 u28 28),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3413⟩,⟨⟨(R u78 Z685 78),Z4813,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u126 Z1539 126),Z5632,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2463,Z6632,Z2463,Z2463⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4259,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),Z5246,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1817,Z5837,Z1817,Z1817⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6940,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4455 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),Z5396,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z6108,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),(R Z7537 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z523,(R Z4679 u117 117),Z523,Z523⟩,⟨Z1375,Z5534,Z1375,Z1375⟩,⟨(R Z2321 u61 61),Z6428,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3498⟩,⟨⟨(R u7 Z713 7),Z4837,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1586,Z5716,Z1586,Z1586⟩,⟨(R u121 Z2541 121),(R Z6704 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4315,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5275,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5871 u117 117),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u121 Z2959 121),Z7002,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4548,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5425,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6200,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3291 126),Z7653,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u44 Z559 44),Z4731,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1427,(R Z5568 u117 117),Z1427,Z1427⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6492,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3572⟩,⟨⟨(R u78 Z798 78),Z4870,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1638,(R Z5748 u117 117),Z1638,Z1638⟩,⟨Z2619,Z6772,Z2619,Z2619⟩,Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4368,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1073 u117 117),Z5297,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1921 u117 117),Z5996,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3030 57),(R Z7248 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4599,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),Z5464,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2236 u108 108),(R Z6276 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3326,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z618,Z4788,Z618,Z618⟩,⟨(R (R Z1470 u30 30) u61 61),Z5608,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2429,(R Z6560 u28 28),Z2429,Z2429⟩,Z3649⟩,⟨⟨(R u65 Z853 65),Z4893,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),Z5774,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u36 Z2669 36),Z6822,(R u36 Z2669 36),(R u36 Z2669 36)⟩,(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4232,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z906 84),Z5222,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1763,(R Z5807 u117 117),Z1763,Z1763⟩,⟨(R u120 Z2856 120),(R Z6896 u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z302 7),Z4428,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),Z5375,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z6060,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3120 u108 108),(R Z7356 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z484 78),Z4648,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1340,Z5497,Z1340,Z1340⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6376,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3427⟩,⟨⟨(R u78 Z690 78),Z4820,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5639 u117 117),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6646 u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4271,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z997 84),Z5261,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5842,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u57 Z2947 57),(R Z6972 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4468,Z334,Z334⟩,⟨(R u71 Z1171 71),Z5402,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2105,Z6128,Z2105,Z2105⟩,⟨Z3211,(R Z7588 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z541 u79 79),Z4688,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1388,Z5544,Z1388,Z1388⟩,⟨Z2339,Z6448,Z2339,Z2339⟩,Z3505⟩,⟨⟨(R u7 Z720 7),Z4853,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1600 u79 79),(R Z5728 u117 117),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R Z2556 u117 117),Z6719,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4328,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,Z5280,Z1025,Z1025⟩,⟨Z1871,Z5964,Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z7016,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4564,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5434,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2185 u108 108),Z6224,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7672,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z578,Z4770,Z578,Z578⟩,⟨(R u84 Z1431 84),Z5576,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,Z6512,Z2401,Z2401⟩,Z3591⟩,⟨⟨Z803,Z4876,Z803,Z803⟩,⟨Z1652,Z5755,Z1652,Z1652⟩,⟨Z2634,Z6795,Z2634,Z2634⟩,Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4380,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5302,Z1077,Z1077⟩,⟨Z1928,Z6004,Z1928,Z1928⟩,⟨(R u57 Z3034 57),Z7262,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z450,(R Z4607 u117 117),Z450,Z450⟩,⟨(R u121 Z1271 121),Z5468,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u108 108),Z6300,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,(R (R Z7810 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z625,Z4793,Z625,Z625⟩,⟨Z1485,Z5615,Z1485,Z1485⟩,⟨Z2435,Z6580,Z2435,Z2435⟩,Z3703⟩,⟨⟨Z864,Z4903,Z864,Z864⟩,⟨Z1712,(R Z5779 u117 117),Z1712,Z1712⟩,⟨(R u54 Z2729 54),(R Z6839 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4200,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),Z5202,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,Z5789,Z1743,Z1743⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6850,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z270,Z4392,Z270,Z270⟩,⟨(R u54 Z1089 54),Z5312,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1975 u118 118),Z6020,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3055 121),Z7323,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z470,Z4621,Z470,Z470⟩,⟨(R u121 Z1280 121),Z5475,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2246 44),Z6328,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3378,(R (R Z7835 u104 104) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R Z651 u79 79),Z4802,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1497,Z5623,Z1497,Z1497⟩,⟨(R Z2450 u79 79),Z6602,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4240 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,Z5236,Z915,Z915⟩,⟨Z1791,(R Z5824 u117 117),Z1791,Z1791⟩,⟨Z2869,Z6920,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z317 7),Z4439,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),Z5383,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z6076,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7377,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z496,(R Z4659 u117 117),Z496,Z496⟩,⟨(R Z1364 u28 28),Z5512,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6404,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3446⟩,⟨⟨(R u78 Z700 78),Z4829,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1560,(R Z5648 u117 117),Z1560,Z1560⟩,⟨Z2507,Z6664,Z2507,Z2507⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4296,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),Z5267,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z1828 36),Z5855,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u121 Z2952 121),Z6979,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4528,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,(R Z5413 u117 117),Z1184,Z1184⟩,⟨(R u121 Z2121 121),Z6172,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3256,Z7612,Z3256,Z3256⟩⟩,⟨⟨Z547,Z4704,Z547,Z547⟩,⟨Z1393,Z5558,Z1393,Z1393⟩,⟨Z2347,Z6466,Z2347,Z2347⟩,Z3545⟩,⟨⟨Z777,Z4862,Z777,Z777⟩,⟨Z1606,(R Z5734 u117 117),Z1606,Z1606⟩,⟨(R Z2584 u58 58),Z6751,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3884⟩⟩,⟨⟨⟨Z141,Z4347,Z141,Z141⟩,⟨Z1046,Z5286,Z1046,Z1046⟩,⟨Z1893,Z5978,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7025 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4575 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5441,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u44 Z2194 44),Z6248,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3306 126),(R Z7734 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z593,Z4776,Z593,Z593⟩,⟨(R u84 Z1437 84),Z5599,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2413,(R Z6538 u28 28),Z2413,Z2413⟩,Z3614⟩,⟨⟨(R u1 Z823 1),Z4883,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z5762,Z1659,Z1659⟩,⟨Z2658,Z6809,Z2658,Z2658⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4219,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5211,Z897,Z897⟩,⟨Z1756,Z5797,Z1756,Z1756⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6861 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4406 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1114,Z5344,Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z6028,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),Z7336,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z477 78),Z4628,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5482,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6356,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3386⟩,⟨⟨(R u78 Z682 78),(R Z4809 u117 117),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u126 Z1533 126),Z5627,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2454,Z6620,Z2454,Z2454⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4252,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5241,Z943,Z943⟩,⟨(R Z1814 u100 100),Z5831,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6929,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4447,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5389,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2048 36),Z6092,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 Z3200 126),Z7454,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z518,Z4671,Z518,Z518⟩,⟨Z1372,(R Z5517 u117 117),Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),Z6420,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3472⟩,⟨⟨(R u78 Z704 78),Z4833,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1580,Z5711,Z1580,Z1580⟩,⟨(R u57 Z2521 57),(R (R Z6682 u104 104) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),Z5271,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5862,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u121 Z2956 121),(R Z6992 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4539 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5420,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2128 121),Z6188,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3260,(R Z7643 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R u44 Z553 44),(R Z4718 u117 117),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1424,(R Z5562 u117 117),Z1424,Z1424⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6484,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3564⟩,⟨⟨(R u78 Z795 78),Z4867,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5742,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),Z6766,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3966⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4363,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1054,Z5293,Z1054,Z1054⟩,⟨Z1902,Z5988,Z1902,Z1902⟩,⟨(R u57 Z3021 57),Z7182,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4587,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5457,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2230,Z6264,Z2230,Z2230⟩,⟨Z3322,(R Z7740 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z598 u108 108),Z4782,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1447,Z5603,Z1447,Z1447⟩,⟨Z2425,(R Z6548 u28 28),Z2425,Z2425⟩,Z3620⟩,⟨⟨(R u65 Z847 65),Z4889,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R Z5770 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),Z6818,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4227,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z903 84),Z5217,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1760 u100 100),(R Z5803 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2842,(R Z6867 u116 116),Z2842,Z2842⟩⟩,⟨⟨Z292,Z4416,Z292,Z292⟩,⟨(R Z1127 u118 118),Z5365,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1992 7),Z6048,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7341 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z481,Z4644,Z481,Z481⟩,⟨Z1337,(R Z5490 u117 117),Z1337,Z1337⟩,⟨(R u44 Z2254 44),Z6368,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3422⟩,⟨⟨(R u78 Z686 78),Z4815,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u126 Z1541 126),(R Z5634 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2484,(R Z6634 u104 104),Z2484,Z2484⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4260,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z5258,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5838,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u57 Z2939 57),Z6950,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4456 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),Z5397,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),Z6112,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3206 126),Z7571,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z529,(R Z4680 u117 117),Z529,Z529⟩,⟨Z1379,Z5536,Z1379,Z1379⟩,⟨Z2332,(R Z6432 u104 104),Z2332,Z2332⟩,Z3500⟩,⟨⟨(R u7 Z714 7),Z4849,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1592,Z5717,Z1592,Z1592⟩,⟨(R u121 Z2542 121),Z6708,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4316,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5276,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5954,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u121 Z2960 121),Z7003,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4551,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1217 120),(R Z5427 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2171,Z6208,Z2171,Z2171⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7654,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z573,Z4732,Z573,Z573⟩,⟨(R u84 Z1428 84),Z5570,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2391 126),(R Z6496 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3574⟩,⟨⟨(R u78 Z799 78),(R Z4872 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1640,(R Z5749 u117 117),Z1640,Z1640⟩,⟨Z2620,Z6786,Z2620,Z2620⟩,Z3995⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4371,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),Z5298,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1922 u117 117),Z5998,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3031 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4600,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z5465,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2237 u108 108),Z6284,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3333,Z7779,Z3333,Z3333⟩⟩,⟨⟨(R Z620 u14 14),Z4789,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5610,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2430,(R (R Z6562 u28 28) u116 116),Z2430,Z2430⟩,Z3651⟩,⟨⟨(R u65 Z854 65),Z4897,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),(R Z5775 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u36 Z2674 36),(R Z6829 u28 28),(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4235,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z5227,Z907,Z907⟩,⟨(R Z1764 u100 100),(R Z5812 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u120 Z2857 120),(R Z6899 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4431,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),Z5376,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z6064 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7359 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z485 78),Z4651,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1341,Z5498,Z1341,Z1341⟩,⟨(R u44 Z2258 44),Z6380,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3428⟩,⟨⟨(R u78 Z692 78),(R Z4822 u117 117),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5641,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2503 u108 108),(R Z6648 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4272,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z998 84),Z5262,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1824 36),(R Z5848 u117 117),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6973,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4515,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z5403,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),(R Z6132 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3231,(R (R Z7592 u28 28) u104 104),Z3231,Z3231⟩⟩,⟨⟨Z543,Z4691,Z543,Z543⟩,⟨Z1389,Z5545,Z1389,Z1389⟩,⟨Z2342,Z6452,Z2342,Z2342⟩,Z3519⟩,⟨⟨(R u7 Z722 7),Z4857,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1602 u79 79),Z5730,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2560,Z6720,Z2560,Z2560⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4332,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1027,(R Z5281 u117 117),Z1027,Z1027⟩,⟨Z1879,Z5968,Z1879,Z1879⟩,⟨(R u121 Z2964 121),Z7019,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4565,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1222,Z5435,Z1222,Z1222⟩,⟨(R Z2186 u108 108),Z6232,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3302 126),(R Z7676 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z583,Z4771,Z583,Z583⟩,⟨Z1432,Z5579,Z1432,Z1432⟩,⟨Z2402,(R Z6516 u104 104),Z2402,Z2402⟩,Z3593⟩,⟨⟨(R Z809 u79 79),Z4877,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1654,(R Z5757 u117 117),Z1654,Z1654⟩,⟨Z2635,Z6799,Z2635,Z2635⟩,Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4384,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5303 u117 117),Z1079,Z1079⟩,⟨(R u54 Z1934 54),Z6006,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z3045 121),Z7295,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z456,Z4615,Z456,Z456⟩,⟨(R u121 Z1274 121),(R Z5469 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2241,Z6304,Z2241,Z2241⟩,⟨Z3357,(R Z7821 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z631 78),(R Z4795 u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1487,Z5617,Z1487,Z1487⟩,⟨Z2439,(R Z6584 u104 104),Z2439,Z2439⟩,Z3708⟩,⟨⟨Z873,Z5193,Z873,Z873⟩,⟨(R u36 Z1723 36),Z5782,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2735,(R Z6841 u28 28),Z2735,Z2735⟩,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4204,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),(R Z5204 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,Z5790,Z1744,Z1744⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6855,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R Z271 u14 14),Z4396,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1103,(R Z5323 u117 117),Z1103,Z1103⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6022 u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3056 121),Z7326,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4623,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1282,(R Z5477 u117 117),Z1282,Z1282⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6332 u104 104),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3382,(R Z7842 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z679 78),Z4803,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1498,Z5624,Z1498,Z1498⟩,⟨(R Z2451 u79 79),Z6604,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4247,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,Z5237,Z935,Z935⟩,⟨Z1805,Z5826,Z1805,Z1805⟩,⟨(R Z2877 u117 117),(R Z6922 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4440,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z5384,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z6080,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3195 126),(R Z7444 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z503,(R Z4660 u117 117),Z503,Z503⟩,⟨(R Z1365 u28 28),Z5513,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,Z6408,Z2295,Z2295⟩,Z3447⟩,⟨⟨(R u78 Z701 78),Z4830,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1566,(R Z5649 u117 117),Z1566,Z1566⟩,⟨(R u57 Z2509 57),(R Z6668 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4298 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),Z5268,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5856,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u121 Z2953 121),Z6981,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4531,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1196,(R Z5414 u117 117),Z1196,Z1196⟩,⟨(R u121 Z2123 121),Z6176,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3257,(R Z7621 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z548,Z4708,Z548,Z548⟩,⟨Z1421,Z5559,Z1421,Z1421⟩,⟨(R u126 Z2377 126),Z6468,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3546⟩,⟨⟨Z778,Z4863,Z778,Z778⟩,⟨Z1614,Z5737,Z1614,Z1614⟩,⟨Z2596,Z6755,Z2596,Z2596⟩,Z3885⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4348,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1047,(R Z5288 u117 117),Z1047,Z1047⟩,⟨Z1894,Z5980,Z1894,Z1894⟩,⟨Z3018,Z7026,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R Z4576 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1228 120),Z5454,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u44 Z2196 44),Z6252,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3318,(R Z7735 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z594 u108 108),Z4778,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1438 84),Z5600,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2418,(R Z6540 u28 28),Z2418,Z2418⟩,Z3615⟩,⟨⟨(R u1 Z825 1),(R Z4885 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),(R Z5764 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),Z6811,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4220,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,Z5212,Z899,Z899⟩,⟨Z1757,(R Z5798 u117 117),Z1757,Z1757⟩,⟨Z2825,Z6863,Z2825,Z2825⟩⟩,⟨⟨Z289,(R Z4407 u117 117),Z289,Z289⟩,⟨(R Z1124 u118 118),(R Z5348 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1986 7),Z6032,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3060 121),Z7337,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4635 u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5484 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6360,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3388⟩,⟨⟨(R u78 Z683 78),Z4811,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 Z1535 126),(R Z5628 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2459 44),(R Z6622 u116 116),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4255,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),Z5242,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1815 u100 100),(R Z5833 u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6931,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4452,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z5390,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2054 u56 56),(R Z6094 u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3202 126),Z7503,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z519,Z4672,Z519,Z519⟩,⟨Z1373,Z5519,Z1373,Z1373⟩,⟨(R (R Z2319 u46 46) u61 61),Z6422,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3489⟩,⟨⟨(R u7 Z707 7),(R Z4834 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1583,(R Z5713 u117 117),Z1583,Z1583⟩,⟨(R u57 Z2524 57),(R (R Z6684 u104 104) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4311,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5272,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5864 u117 117),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u121 Z2957 121),(R Z6994 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4540 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1212 120),Z5422,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,Z6192,Z2136,Z2136⟩,⟨Z3261,(R Z7645 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R u44 Z555 44),(R Z4719 u117 117),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u84 Z1425 84),Z5565,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2386 126),(R Z6486 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3566⟩,⟨⟨(R u78 Z796 78),Z4868,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1634,(R Z5743 u117 117),Z1634,Z1634⟩,⟨(R (R Z2612 u116 116) u118 118),Z6767,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3984⟩⟩,⟨⟨⟨Z194,Z4364,Z194,Z194⟩,⟨Z1070,(R Z5294 u117 117),Z1070,Z1070⟩,⟨Z1919,(R Z5990 u28 28),Z1919,Z1919⟩,⟨(R u57 Z3022 57),Z7232,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4595,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5458,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2233,Z6268,Z2233,Z2233⟩,⟨Z3323,(R (R Z7752 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z599,Z4783,Z599,Z599⟩,⟨Z1461,(R Z5604 u117 117),Z1461,Z1461⟩,⟨Z2427,(R (R Z6550 u28 28) u104 104),Z2427,Z2427⟩,Z3644⟩,⟨⟨(R u65 Z849 65),(R Z4890 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),Z5772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),(R Z6819 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4228,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z904 84),(R Z5218 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1761 u100 100),Z5805,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2848 u56 56),Z6868,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u78 Z293 78),Z4419,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1128 u118 118),Z5366,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1993 7),Z6052,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7342,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z482,Z4646,Z482,Z482⟩,⟨Z1338,Z5492,Z1338,Z1338⟩,⟨(R u44 Z2255 44),Z6370,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3424⟩,⟨⟨(R u78 Z687 78),Z4818,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5636,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2490,(R Z6636 u104 104),Z2490,Z2490⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4263,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,Z5259,Z961,Z961⟩,⟨(R u36 Z1821 36),(R Z5839 u117 117),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u57 Z2940 57),Z6962,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4464,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5399 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z6116,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),Z7572,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z535,Z4685,Z535,Z535⟩,⟨Z1384,(R Z5538 u117 117),Z1384,Z1384⟩,⟨Z2334,Z6440,Z2334,Z2334⟩,Z3501⟩,⟨⟨(R u7 Z716 7),Z4851,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1594,(R Z5721 u117 117),Z1594,Z1594⟩,⟨(R u121 Z2547 121),Z6717,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5277,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u36 Z1837 36),Z5956,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u121 Z2961 121),(R Z7007 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4552,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1219 84),Z5429,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2180,Z6212,Z2180,Z2180⟩,⟨(R u126 Z3293 126),(R Z7658 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z575,Z4768,Z575,Z575⟩,⟨(R u84 Z1429 84),(R Z5573 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6500,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3575⟩,⟨⟨(R u78 Z800 78),Z4874,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1649,Z5753,Z1649,Z1649⟩,⟨Z2623,Z6793,Z2623,Z2623⟩,Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4372,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5299 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1923 u117 117),Z6000,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3032 57),(R Z7256 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,Z4603,Z436,Z436⟩,⟨(R u121 Z1268 121),Z5466,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u108 108),Z6292,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3341,Z7795,Z3341,Z3341⟩⟩,⟨⟨(R Z621 u14 14),Z4790,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5611,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2432,(R (R Z6564 u28 28) u116 116),Z2432,Z2432⟩,Z3663⟩,⟨⟨(R u65 Z856 65),(R Z4899 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),Z5777,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u36 Z2680 36),Z6830,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4236,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,Z5229,Z908,Z908⟩,⟨Z1765,Z5817,Z1765,Z1765⟩,⟨(R u120 Z2858 120),Z6905,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4432,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R Z5378 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6068,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7360 u28 28) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z486,Z4652,Z486,Z486⟩,⟨Z1355,(R Z5504 u117 117),Z1355,Z1355⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6392,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3430⟩,⟨⟨(R u78 Z693 78),Z4824,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1553,Z5642,Z1553,Z1553⟩,⟨(R Z2504 u104 104),Z6650,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4280,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z999 84),Z5263,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1825 36),(R Z5849 u117 117),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2949 121),Z6975,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4523,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5404 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z6136,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7595 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4695 u117 117),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1390,Z5551,Z1390,Z1390⟩,⟨Z2344,(R Z6456 u28 28),Z2344,Z2344⟩,Z3521⟩,⟨⟨(R u7 Z723 7),Z4859,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1603 u79 79),Z5731,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u54 Z2567 54),(R Z6721 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4336,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z5283,Z1032,Z1032⟩,⟨Z1883,Z5972,Z1883,Z1883⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7021,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,Z4567,Z387,Z387⟩,⟨(R u120 Z1223 120),Z5437,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2187,Z6236,Z2187,Z2187⟩,⟨(R u126 Z3303 126),(R Z7688 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z584,Z4773,Z584,Z584⟩,⟨(R u84 Z1434 84),(R Z5582 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2404,Z6524,Z2404,Z2404⟩,Z3595⟩,⟨⟨Z811,Z4878,Z811,Z811⟩,⟨Z1655,Z5759,Z1655,Z1655⟩,⟨Z2637,Z6806,Z2637,Z2637⟩,Z4008⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4387,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1080 54),Z5305,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1957,Z6008,Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z7298,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4616,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1276 121),Z5471,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2243 44),Z6308,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3372,Z7822,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z632 78),Z4797,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1490,Z5618,Z1490,Z1490⟩,⟨Z2441,Z6592,Z2441,Z2441⟩,Z3713⟩,⟨⟨Z882,Z5197,Z882,Z882⟩,⟨(R u36 Z1724 36),(R Z5784 u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2738,(R (R Z6843 u28 28) u104 104),Z2738,Z2738⟩,Z4195⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27212 ok27212)
