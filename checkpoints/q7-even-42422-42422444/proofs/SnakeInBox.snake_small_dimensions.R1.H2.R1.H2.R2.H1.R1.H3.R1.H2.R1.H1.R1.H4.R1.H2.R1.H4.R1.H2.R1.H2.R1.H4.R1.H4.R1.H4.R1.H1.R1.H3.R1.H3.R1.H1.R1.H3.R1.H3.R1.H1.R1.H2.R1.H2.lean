import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35606 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102258876825611) (lf 90117) (lf 90117)) (node (lf 99517413499043) (lf 8855446056262632734764) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 1053954471447314508) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 1130534361507938372) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 9150395794262824747036) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 7896044233139708969014) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 1080992561886003306) (lf 14295916691) (lf 14295916691)) (node (lf 1040481) (lf 7231952413996934955016) (lf 1040481) (lf 1040481))) (node (node (lf 14295474325) (lf 1116987273641295912) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 7527172404258653405242) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1130494775867523092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 7010483405318030360596) (lf 3260711) (lf 3260711))) (node (node (lf 1279038238836817932) (lf 1026938369496236072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 1117012562409111616) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 1130534359092019232) (lf 15369543845) (lf 15369543845)) (node (lf 3539285) (lf 8781478931584518651940) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138823) (lf 1053952273296474184) (lf 1138823) (lf 1138823)) (node (lf 10846928735012546469922) (lf 8486322028001467220020) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12175328519691862294538) (lf 8634058128869695373398) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2056419) (lf 8190984947447971807240) (lf 2056419) (lf 2056419))) (node (node (lf 6346382602072256233604) (lf 837755301054070812) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446959) (lf 1053942375476887606) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295802005) (lf 1130494775062216712) (lf 14295802005) (lf 14295802005)) (node (lf 3326211) (lf 7231790286609372577804) (lf 3326211) (lf 3326211))) (node (node (lf 7896026205551422750854) (lf 918834384642424872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 8486484160886587736122) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 1130491477466808342) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 7231844335302459260950) (lf 3244337) (lf 3244337))) (node (node (lf 8117414157133615939732) (lf 1117019159478976552) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819284126) (lf 126452293746752) (lf 12819284126) (lf 12819284126)) (node (lf 16175128805) (lf 1130534359360454692) (lf 16175128805) (lf 16175128805)) (node (lf 3424613) (lf 882802288551657514) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 119856096591962) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 8633977045384704884788) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996941) (lf 9150593986731289870426) (lf 5167996941) (lf 5167996941)) (node (lf 8523800679) (lf 6124994647185017716744) (lf 8523800679) (lf 8523800679))) (node (node (lf 927828394321723526) (lf 8633995046589074866204) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3691421747) (lf 8265105215404137693238) (lf 3691421747) (lf 3691421747)) (node (lf 16711950551) (lf 1130534357481406472) (lf 16711950551) (lf 16711950551)) (node (lf 3162383) (lf 7010483400919983849484) (lf 3162383) (lf 3162383))) (node (node (lf 12416458889) (lf 109955995140136) (lf 12416458889) (lf 12416458889)) (node (lf 35737953542185) (lf 1116994970625966138) (lf 35737953542185) (lf 35737953542185)) (node (lf 794719) (lf 1103503964563554326) (lf 794719) (lf 794719)) (node (lf 3211583) (lf 8781532967083465801750) (lf 3211583) (lf 3211583))) (node (node (lf 53330676293661) (lf 819749694476828716) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 8634058121173113978952) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545429098570) (lf 134701985955882) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359091))) (node (node (node (lf 1237127) (lf 1026906483658653724) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 8634085131775761973300) (lf 26941055131685) (lf 26941055131685)) (node (lf 130856783569098) (lf 1026943868799320160) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056427) (lf 8781370829800298774536) (lf 2056427) (lf 2056427))) (node (node (lf 10403111059) (lf 9150611967044938924060) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112869924) (lf 1053942376819408950) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232909905947) (lf 1103483073171226636) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 7010555458514021908492) (lf 3195163) (lf 3195163))) (node (node (lf 120407060603027) (lf 1053952271081603112) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 112158642372672) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789635) (lf 1130511268944838682) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 8781442900588476366880) (lf 3260747) (lf 3260747))) (node (node (lf 2885984291) (lf 1053936877918748716) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 9150548943038434689100) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503521126143666995246) (lf 1130534360165761072) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 102263910547514) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 9150611975841031946284) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899512329) (lf 963886876946251860) (lf 4899512329) (lf 4899512329)) (node (lf 811059) (lf 1103512765488545886) (lf 811059) (lf 811059))) (node (node (lf 9887797112474035109892) (lf 7527091322972686172188) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3154468903) (lf 8486340043499488362550) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1130480481410842632) (lf 14698569923) (lf 14698569923)) (node (lf 991297) (lf 7231979435594699227144) (lf 991297) (lf 991297))) (node (node (lf 117110136283269) (lf 900818886352863272) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 900822188511789114) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 1130500273425743892) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 7231862348601457147924) (lf 3522857) (lf 3522857))) (node (node (lf 86322065875085) (lf 117656200593448) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956087) (lf 1053965465221333056) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024039) (lf 137999715483684) (lf 6913024039) (lf 6913024039)) (node (lf 3440987) (lf 828753594659717158) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 963886877550231636) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109418018) (lf 900818886352961588) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 129206375243971) (lf 8634085150467459645526) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859763) (lf 5903624711100845686792) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980775231620) (lf 963856087936139292) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446953) (lf 8265042165009354391606) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839151127) (lf 1130500272620437512) (lf 5839151127) (lf 5839151127)) (node (lf 3178761) (lf 6493929530858903093260) (lf 3178761) (lf 3178761))) (node (node (lf 1237141) (lf 1008906378532012072) (lf 1237141) (lf 1237141)) (node (lf 9076653869361651925158) (lf 981886981804605498) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1576329145188302934) (lf 1130494776001740822) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3391797) (lf 6789149499130388987926) (lf 3391797) (lf 3391797))) (node (node (lf 10805829787) (lf 128651317035048) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 1117024657037197376) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175128777) (lf 1130500274633703462) (lf 16175128777) (lf 16175128777)) (node (lf 3359079) (lf 7231952435987167510576) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630814725) (lf 123154631475296) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061833) (lf 918833288486420532) (lf 31339370061833) (lf 31339370061833)) (node (lf 121509793849541) (lf 9150621008329054142554) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986798647) (lf 5903651732698609958920) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 954848891365916700) (lf 10805715081) (lf 10805715081)) (node (lf 3691405347) (lf 8634058111277509328950) (lf 3691405347) (lf 3691405347)) (node (lf 2040023) (lf 1130485979237498892) (lf 2040023) (lf 2040023)) (node (lf 3293455) (lf 7010501415318493364236) (lf 3293455) (lf 3293455))) (node (node (lf 828750302433935496) (lf 123151745286184) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12416639157) (lf 1008916274136809536) (lf 12416639157) (lf 12416639157)) (node (lf 15101321377) (lf 1103469879971020826) (lf 15101321377) (lf 15101321377)) (node (lf 3350935) (lf 7010483408616565243930) (lf 3350935) (lf 3350935))) (node (node (lf 158336117375009) (lf 837764092986343468) (lf 158336117375009) (lf 158336117375009)) (node (lf 46734412161093) (lf 8634103157169387765832) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411962059) (lf 138001460477994) (lf 131407411962059) (lf 131407411962059)) (lf 3506547))) (node (node (node (lf 145140366778372) (lf 774704902110019612) (lf 145140366778372) (lf 145140366778372)) (node (lf 1351106279510458404) (lf 9150611980239078457396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7584096329) (lf 8855491120846208843872) (lf 7584096329) (lf 7584096329)) (node (lf 2056381) (lf 6494001586253917896712) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 9150620974244193681436) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112755220) (lf 900822184887844922) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1558295504352788506) (lf 1130514566540247052) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 7231952416195958210572) (lf 3440925) (lf 3440925))) (node (node (lf 120409073868947) (lf 1008918473160097832) (lf 120409073868947) (lf 120409073868947)) (node (lf 1126004373065261234) (lf 1035944469373550656) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504007331) (lf 1103472079396962336) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 7231979448788838760480) (lf 3490125) (lf 3490125))) (node (node (lf 12013838499) (lf 8265060173910305767468) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 981896877409255500) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507192090831) (lf 1130514569493037112) (lf 132507192090831) (lf 132507192090831)) (lf 117656804573195)))) (node (node (node (node (lf 548883) (lf 128652189450304) (lf 548883) (lf 548883)) (node (lf 1026919682161262724) (lf 1035922480751755308) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1646729) (lf 8855464092651374805076) (lf 1646729) (lf 1646729)) (node (lf 2056437) (lf 5682227753418909384712) (lf 2056437) (lf 2056437))) (node (node (lf 95117487743109) (lf 8855256896282189807644) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468967) (lf 900819985864589366) (lf 7449468967) (lf 7449468967)) (node (lf 186922681647172) (lf 1130485978969063432) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162371) (lf 5682263784414951669772) (lf 3162371) (lf 3162371))) (node (node (lf 152837887811602) (lf 1008905279020367912) (lf 152837887811602) (lf 152837887811602)) (node (lf 105015777091751) (lf 918836587021303866) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804045) (lf 1103489670777962516) (lf 14832804045) (lf 14832804045)) (node (lf 3260715) (lf 1071938082556952596) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 1035951066443415592) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732417495893935570990) (lf 1035953265466703936) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 13208400242012121219110) (lf 1130507971080994852) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162463) (lf 7010591501604692099110) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597603) (lf 1008923970718318603) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 981883680853590068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314768067) (lf 9150611998930776129622) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007269) (lf 6789068426640514777096) (lf 2007269) (lf 2007269))) (node (node (lf 1187975) (lf 1035913683047809052) (lf 1187975) (lf 1187975)) (node (lf 11216124835161333678120) (lf 8043699250522946633782) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12618104422856248672278) (lf 1130507969201946632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293449) (lf 6051225687487578062860) (lf 3293449) (lf 3293449))) (node (node (lf 1237129) (lf 100064014286888) (lf 1237129) (lf 1237129)) (node (lf 9076653868811560468630) (lf 8855473085556978401338) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245099679) (lf 1103483073842315286) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359031) (lf 7231916392896497319958) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 810742495222071340) (lf 10671579287) (lf 10671579287)) (node (lf 4362543153) (lf 8265060189303468556360) (lf 4362543153) (lf 4362543153)) (node (lf 16712081609) (lf 1103489671985922086) (lf 16712081609) (lf 16712081609)) (node (lf 3391851) (lf 8781532981377116962864) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221568645) (lf 136348502573176) (lf 13221568645) (lf 13221568645)) (node (lf 58827026571307) (lf 8265105214304626065460) (lf 58827026571307) (lf 58827026571307)) (node (lf 120960038027460) (lf 1053962168028708954) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577781975) (lf 7231817306008113594376) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 9150566931048665137180) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 8486511180285328752694) (lf 12148170899) (lf 12148170899)) (node (lf 1745097) (lf 1130491476795719692) (lf 1745097) (lf 1745097)) (node (lf 3227925) (lf 6789149493632830849036) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 131948912050216) (lf 50031738724379) (lf 50031738724379)) (node (lf 136351858475188) (lf 109959619084352) (lf 136351858475188) (lf 136351858475188)) (node (lf 6913040483) (lf 1103473178505953306) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 7010591495007622332442) (lf 3162439) (lf 3162439))) (node (node (lf 15100813471) (lf 837764097147093036) (lf 15100813471) (lf 15100813471)) (node (lf 55531042021381) (lf 1035937873914544200) (lf 55531042021381) (lf 55531042021381)) (node (lf 137454725906634) (lf 138003608223786) (lf 137454725906634) (lf 137454725906634)) (lf 3449251))) (node (node (node (lf 13490069641) (lf 8412490002516081475612) (lf 13490069641) (lf 13490069641)) (node (lf 97318390243469) (lf 9150639001836842729524) (lf 97318390243469) (lf 97318390243469)) (node (lf 184725470445640) (lf 1080987064327864416) (lf 184725470445640) (lf 184725470445640)) (node (lf 137455329837244) (lf 7453232278088559411208) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 46732801187861) (lf 1053928083168247836) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 981886979388473402) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245066955) (lf 1130534357749841932) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 7231799298206673846292) (lf 3211553) (lf 3211553))) (node (node (lf 8043618171440365453450) (lf 112158642372648) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 981902372551442496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876069) (lf 1130500274231050272) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 828752495148089380) (lf 3244369) (lf 3244369))) (node (node (lf 1017911383462019235) (lf 954857687458938924) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8412670172896167501956) (lf 9150593979034708475980) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131957436235982) (lf 1130534360702631992) (lf 131957436235982) (lf 131957436235982)) (lf 9060220968)))) (node (node (node (node (lf 1138821) (lf 136348770959424) (lf 1138821) (lf 1138821)) (node (lf 30239321546787) (lf 1080958477025542188) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979607107) (lf 1035944470984310868) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 630578717441228808) (lf 2056439) (lf 2056439))) (node (node (lf 112711552868493) (lf 7527109337371195686940) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622125) (lf 981884780365217846) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681532436) (lf 1130491476527284232) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227907) (lf 666609713483513868) (lf 3227907) (lf 3227907))) (node (node (lf 12282159251) (lf 1116991671687872552) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 8265105217603160948794) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 1103512760522489876) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 7231979442191768993812) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 123153758814248) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911309471) (lf 125352782102592) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911015) (lf 1130514568150859812) (lf 16040911015) (lf 16040911015)) (node (lf 3342687) (lf 8781478932684030279718) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 1008926172358901850) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 1053941275965259828) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058123378647646346) (lf 9150639020528540401750) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8523817079) (lf 8191020976244990836744) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695883) (lf 85770363207708) (lf 1695883) (lf 1695883)) (node (lf 131953275011216) (lf 918834387998048310) (lf 131953275011216) (lf 131953275011216)) (node (lf 14967038103) (lf 1130514566271811592) (lf 14967038103) (lf 14967038103)) (node (lf 3244301) (lf 7010456379322219577356) (lf 3244301) (lf 3244301))) (node (node (lf 1319061) (lf 1035930175722176552) (lf 1319061) (lf 1319061)) (node (lf 66524279136309) (lf 9150639005135377612858) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008928926708908190) (lf 1103489670912180246) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440955) (lf 8191183113528157863958) (lf 3440955) (lf 3440955))) (node (node (lf 14966579351) (lf 8855247897879028072492) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 8265096218100487585864) (lf 5033730115) (lf 5033730115)) (node (lf 136355549839560) (lf 1103503965637296166) (lf 136355549839560) (lf 136355549839560)) (node (lf 3285391) (lf 7453367412465659838520) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 810733698323644444) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 963869284760207412) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120960037978252) (lf 8486529217773582450784) (lf 120960037978252) (lf 120960037978252)) (node (lf 2039929) (lf 6493974564656153624584) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 8634085118581622439964) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 8634112154473037873206) (lf 12550824099) (lf 12550824099)) (node (lf 2040033) (lf 1130494775330652172) (lf 2040033) (lf 2040033)) (node (lf 3277079) (lf 828739301008556044) (lf 3277079) (lf 3277079))) (node (node (lf 10404369013426366930954) (lf 954873077803057192) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 34638576050203) (lf 1008918473160097856) (lf 34638576050203) (lf 34638576050203)) (node (lf 6913024035) (lf 1103483074110750746) (lf 6913024035) (lf 6913024035)) (node (lf 3293511) (lf 792721498568998944) (lf 3293511) (lf 3293511))) (node (node (lf 15100813457) (lf 981879282807078956) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311491) (lf 1117002667207360584) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574823) (lf 1130507971886301232) (lf 69826572574823) (lf 69826572574823)) (lf 3187075))) (node (node (node (lf 352267) (lf 774704906270769180) (lf 352267) (lf 352267)) (node (lf 96768634421388) (lf 837769590544482358) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107619411) (lf 9150639029324633423974) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 6789194527430081380360) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10537312403) (lf 900814488306286632) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759956) (lf 1053944574500143162) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029675210) (lf 1130491477332590612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178789) (lf 7010456383720266088468) (lf 3178789) (lf 3178789))) (node (node (lf 18143888236557) (lf 1117009263874179112) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 117656200593472) (lf 12685058221) (lf 12685058221)) (node (lf 1603336999258325028) (lf 1103489671583268896) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 7010555471708161441828) (lf 3391829) (lf 3391829))) (node (node (lf 55528894308389) (lf 963864886713696300) (lf 55528894308389) (lf 55528894308389)) (node (lf 179226167279682) (lf 1026932873683042380) (lf 179226167279682) (lf 179226167279682)) (node (lf 7584210993) (lf 1130534361105285182) (lf 7584210993) (lf 7584210993)) (lf 9060728872))))) (node (node (node (node (node (lf 155653) (lf 981886982677020730) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 1008900882987483180) (lf 125906229436579) (lf 125906229436579)) (node (lf 598085) (lf 1080976069211586636) (lf 598085) (lf 598085)) (node (lf 974931) (lf 1130525565817438282) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 810733703289798684) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 8043618185729653817398) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 1117021358905032810) (lf 14698602707) (lf 14698602707)) (node (lf 1040449) (lf 7453313342881852227592) (lf 1040449) (lf 1040449))) (node (node (lf 12147925125) (lf 94566456066088) (lf 12147925125) (lf 12147925125)) (node (lf 34638441930791) (lf 8043681238323460374586) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101305051) (lf 134700106858516) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 7231844334202947633172) (lf 3309863) (lf 3309863))) (node (node (lf 1279039888305586188) (lf 1053959967663112232) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244535) (lf 119855223881792) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099004218327990436) (lf 1103473179177041956) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359063) (lf 7231979450987862016036) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204359) (lf 1117002667811340360) (lf 1204359) (lf 1204359)) (node (lf 10847144907794660253730) (lf 8855256909476329340980) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 113813212455107) (lf 9150566962934502342742) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056403) (lf 8781280757807751200776) (lf 2056403) (lf 2056403))) (node (node (lf 7526974222789667537028) (lf 900805692213428252) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416605737) (lf 1080963973643763766) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 134699301552136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 7453151215494289850380) (lf 3350935) (lf 3350935))) (node (node (lf 10805764245) (lf 954863182198259752) (lf 10805764245) (lf 10805764245)) (node (lf 135802505322647) (lf 8634058113476532584506) (lf 135802505322647) (lf 135802505322647)) (node (lf 1576312652513886294) (lf 1103472078725873686) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3309873) (lf 6125057705276382412822) (lf 3309873) (lf 3309873))) (node (node (lf 8117414157133615939724) (lf 126452293746728) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015844192414) (lf 1080992560946430016) (lf 105015844192414) (lf 105015844192414)) (node (lf 16711999717) (lf 134701314818086) (lf 16711999717) (lf 16711999717)) (node (lf 3457381) (lf 882806686598234154) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 1117015861950873696) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061861) (lf 9150485879449511854132) (lf 31339370061861) (lf 31339370061861)) (node (lf 42336231399437) (lf 1008926171754922074) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 6493929528659879837704) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731940489) (lf 9150503880653881835548) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 8634040096878999814198) (lf 3959857203) (lf 3959857203)) (node (lf 1843415) (lf 1103463281961631756) (lf 1843415) (lf 1843415)) (node (lf 3211535) (lf 7231844329804901122060) (lf 3211535) (lf 3211535))) (node (node (lf 1319049) (lf 112155286831144) (lf 1319049) (lf 1319049)) (node (lf 66524816023605) (lf 918844280247222336) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510338081) (lf 1130525562327777302) (lf 6510338081) (lf 6510338081)) (node (lf 3244351) (lf 6051252716781923729434) (lf 3244351) (lf 3244351))) (node (node (lf 158333969637404) (lf 8264961094718503436332) (lf 158333969637404) (lf 158333969637404)) (node (lf 14161633475) (lf 9150566955237920948296) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 138000520839210) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3391859))) (node (node (node (lf 1368199) (lf 1116978477548240924) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8855446060660679245876) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510190665) (lf 8634112177562782056544) (lf 6510190665) (lf 6510190665)) (node (lf 2056411) (lf 6125057697579801018376) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 1026906485403975708) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869908) (lf 9150666024534118629430) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232909840411) (lf 1130507969470382092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 7231916387398939181068) (lf 3244315) (lf 3244315))) (node (node (lf 120409073885339) (lf 1117002666804314152) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559963) (lf 963886874261880896) (lf 105016045559963) (lf 105016045559963)) (node (lf 15369789603) (lf 1130514567479771162) (lf 15369789603) (lf 15369789603)) (node (lf 3342667) (lf 7010591498306157215776) (lf 3342667) (lf 3342667))) (node (node (lf 6644080675) (lf 1116987273641459756) (lf 6644080675) (lf 6644080675)) (node (lf 125907840311429) (lf 963882478899740748) (lf 125907840311429) (lf 125907840311429)) (node (lf 13503584177088541573166) (lf 1103486374658949176) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 9060024331)))) (node (node (node (node (lf 286731) (lf 109955995140107) (lf 286731) (lf 286731)) (node (lf 810742502000967812) (lf 1026915281496997932) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646789) (lf 9150566961834990714964) (lf 1646789) (lf 1646789)) (node (lf 679987) (lf 1130534363252768862) (lf 679987) (lf 679987))) (node (node (lf 9887797121270128132100) (lf 7896026204447548293148) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228243499) (lf 8633913996089433210934) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1103463281693196296) (lf 14698569875) (lf 14698569875)) (node (lf 925793) (lf 8191237149027105013768) (lf 925793) (lf 925793))) (node (node (lf 7822230220957683957892) (lf 918833285130780712) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 8043699252721969889338) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305045) (lf 1103483073708097556) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 8191093040436098662420) (lf 3162411) (lf 3162411))) (node (node (lf 103914386186389) (lf 1080983764853276712) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638576148527) (lf 1080987063388209216) (lf 34638576148527) (lf 34638576148527)) (node (lf 7986864231) (lf 1103478676735262756) (lf 7986864231) (lf 7986864231)) (node (lf 3473755) (lf 855775192826593318) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335435) (lf 1035944471588290644) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 918833285130879028) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314784459) (lf 8855446079352376918102) (lf 129207314784459) (lf 129207314784459)) (node (lf 1728691) (lf 6051198663690790535176) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 981870486714056732) (lf 385035) (lf 385035)) (node (lf 11215908654132681343016) (lf 9150485880549023481910) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7986733143) (lf 1103483072902791176) (lf 7986733143) (lf 7986733143)) (node (lf 3211529) (lf 7231799293808627335180) (lf 3211529) (lf 3211529))) (node (node (lf 10805764233) (lf 1026920777309929512) (lf 10805764233) (lf 10805764233)) (node (lf 9076653869361651925142) (lf 1008908579568877626) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195735) (lf 134700241076246) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473717) (lf 8191102048734865047574) (lf 3473717) (lf 3473717))) (node (node (lf 10805829783) (lf 1117024657037197352) (lf 10805829783) (lf 10805829783)) (node (lf 4362592305) (lf 131949851967552) (lf 4362592305) (lf 4362592305)) (node (lf 16711999689) (lf 1103483074916057126) (lf 16711999689) (lf 16711999689)) (node (lf 3408231) (lf 8191183127821809025072) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9463472261) (lf 1117019160485757030) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606218145828) (lf 8265096207105371308084) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 112713566560397) (lf 1035947769519194202) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 6125012661583527231496) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 8855401011470265925660) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 9150566945342316298294) (lf 12282405043) (lf 12282405043)) (node (lf 15101239497) (lf 1103466580496564236) (lf 15101239497) (lf 15101239497)) (node (lf 3326223) (lf 7231862344203410636812) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 125351036977192) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 1026930672914726976) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304993) (lf 1130491477735243802) (lf 15101304993) (lf 15101304993)) (node (lf 3547567) (lf 6789140494130157486106) (lf 3547567) (lf 3547567))) (node (node (lf 1297089473536073756) (lf 7527109346167288709164) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 55530505183301) (lf 9150611991234194735176) (lf 55530505183301) (lf 55530505183301)) (node (lf 1126030764498763978) (lf 138001863180330) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3252619))) (node (node (node (lf 1188989886728839172) (lf 7527046286976412385308) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1351104630041640972) (lf 1026919679543509044) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 184724396539976) (lf 9150639026026098540640) (lf 184724396539976) (lf 184724396539976)) (node (lf 2007261) (lf 6789149491433807593480) (lf 2007261) (lf 2007261))) (node (node (lf 7748434236364146507923) (lf 1035913684658733084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 918836583665762362) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610379350219) (lf 1103503963892465676) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490077) (lf 7231979437793722482700) (lf 3490077) (lf 3490077))) (node (node (lf 6862900449933387776138) (lf 1026932871938015272) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224227824150620029082) (lf 1053958868151468096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772442819) (lf 1130493677161185312) (lf 15772442819) (lf 15772442819)) (node (lf 3539277) (lf 6494001601647080685604) (lf 3539277) (lf 3539277))) (node (node (lf 15235063971) (lf 8855355984270085161004) (lf 15235063971) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 8412724216084984234060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080995317913796814) (lf 1103503966845255736) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 123154362793995)))) (node (node (node (node (lf 548899) (lf 131948912050187) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 9150638997438796218412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 9150611997831264501844) (lf 1663051) (lf 1663051)) (node (lf 2007267) (lf 5903588682303826657288) (lf 2007267) (lf 2007267))) (node (node (lf 112709673787525) (lf 9150404801462079504412) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449600047) (lf 918834384642506806) (lf 7449600047) (lf 7449600047)) (node (lf 186922681647124) (lf 1103466580228128776) (lf 186922681647124) (lf 186922681647124)) (node (lf 3187075) (lf 5903624713299868942348) (lf 3187075) (lf 3187075))) (node (node (lf 152837888065559) (lf 1026919677798285352) (lf 152837888065559) (lf 152837888065559)) (node (lf 105015777091735) (lf 9150539925943575281722) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 1103492969312894996) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 7231916391796985692180) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 1053965465221333032) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719620923932718) (lf 1053967664244621376) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 16040911075) (lf 1103489671851704356) (lf 16040911075) (lf 16040911075)) (node (lf 3244383) (lf 7231952430489609371686) (lf 3244383) (lf 3244383)))) (node (node (node (lf 7158066364012550996100) (lf 1035945571099918422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126456052375686) (lf 1008905279020466228) (lf 126456052375686) (lf 126456052375686)) (node (lf 8043708269824413548682) (lf 1026938371241181270) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007253) (lf 7010429355525432049672) (lf 2007253) (lf 2007253))) (node (node (lf 1302673) (lf 1053928081825726492) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 8265060179407863906358) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967038163) (lf 1103489669972656136) (lf 14967038163) (lf 14967038163)) (node (lf 3326217) (lf 6125012663782550487052) (lf 3326217) (lf 3326217))) (node (node (lf 1515671) (lf 102258876825640) (lf 1515671) (lf 1515671)) (node (lf 1515577) (lf 9150620990736868098106) (lf 1515577) (lf 1515577)) (node (lf 1008928926708973774) (lf 1130504671606538262) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3408183) (lf 8781442895090918227990) (lf 3408183) (lf 3408183))) (node (node (lf 12819095707) (lf 7896017206044386557996) (lf 12819095707) (lf 12819095707)) (node (lf 4362477601) (lf 8633995070778330677320) (lf 4362477601) (lf 4362477601)) (node (lf 131956832239816) (lf 1130511269750145062) (lf 131956832239816) (lf 131956832239816)) (node (lf 3441003) (lf 7231979461982978293816) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000375941) (lf 136347898544139) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 8412679166894570913844) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713499443340) (lf 9150666044325327929434) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577781943) (lf 7453178234893030866952) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 981870489130188828) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 8855446061760190873654) (lf 12550856883) (lf 12550856883)) (node (lf 2040021) (lf 1103472078054785036) (lf 2040021) (lf 2040021)) (node (lf 3162391) (lf 7010510422517748121612) (lf 3162391) (lf 3162391))) (node (node (lf 50031738707987) (lf 136347495432232) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 954875276826345536) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 1130494776270176282) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 7231952423892539605018) (lf 3211591) (lf 3211591))) (node (node (lf 10805813393) (lf 900814488306450476) (lf 10805813393) (lf 10805813393)) (node (lf 97926090784102505085681668) (lf 1053952272424058952) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 134706147213354) (lf 1957999) (lf 1957999)) (lf 3473785))) (node (node (node (lf 900799099506311300) (lf 8633850931400998748188) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511117) (lf 1053941277307781172) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1117015861346893920) (lf 1728595) (lf 1728595)) (node (lf 8523735135) (lf 828737101985300488) (lf 8523735135) (lf 8523735135))) (node (node (lf 10182836931262867980292) (lf 9150666010240467468316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973625493) (lf 1008908577555349562) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066907) (lf 1130485979774369812) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 6051225691885624573972) (lf 3244321) (lf 3244321))) (node (node (lf 8043618172539877081226) (lf 963886874261880872) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107381) (lf 1008923970718318656) (lf 12685107381) (lf 12685107381)) (node (lf 195719848542276) (lf 1103483074513403936) (lf 195719848542276) (lf 195719848542276)) (node (lf 3260753) (lf 855774093314965540) (lf 3260753) (lf 3260753))) (node (node (lf 1351717) (lf 8043744281021662281772) (lf 1351717) (lf 1351717)) (node (lf 5839069251) (lf 1008918475173527628) (lf 5839069251) (lf 5839069251)) (node (lf 131407344877774) (lf 1130511271360757822) (lf 131407344877774) (lf 131407344877774)) (lf 4295294987)))) (node (node (node (node (lf 1204357) (lf 9060728896) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 1116987274044571692) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175256454401242972170) (lf 1053958869493825620) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 2023651) (lf 6493884492663606050824) (lf 2023651) (lf 2023651))) (node (node (lf 112710479093893) (lf 8043618171436002656284) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695688749) (lf 1008906378532094006) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916741) (lf 1103472077786349576) (lf 14295916741) (lf 14295916741)) (node (lf 3252619) (lf 6493920523659648335884) (lf 3252619) (lf 3252619))) (node (node (lf 12282224791) (lf 98964502642728) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 9150548933142830039098) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 1130534358286712852) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 8191237155624174780436) (lf 3522861) (lf 3522861))) (node (node (lf 121506572181645) (lf 1117018059967332392) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015844192414) (lf 1053968763756265536) (lf 105015844192414) (lf 105015844192414)) (node (lf 16577781927) (lf 1103503965503078436) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 8191210143922015158310) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 1035947770123173978) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1116991671687970868) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 1053959969005453398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147495) (lf 8781316786604770230280) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 8633977032190565351452) (lf 1302663) (lf 1302663)) (node (lf 131953275011216) (lf 9150539923744552026166) (lf 131953275011216) (lf 131953275011216)) (node (lf 1108007568553951382) (lf 1103503963624030216) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260685) (lf 6051252709085342334988) (lf 3260685) (lf 3260685))) (node (node (lf 12416360585) (lf 1080966172666970152) (lf 12416360585) (lf 12416360585)) (node (lf 35737953558569) (lf 1053944575842664506) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008928926440472734) (lf 1130511268676403222) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473723) (lf 7231979443291280621590) (lf 3473723) (lf 3473723))) (node (node (lf 14966841503) (lf 9150395803058917769260) (lf 14966841503) (lf 14966841503)) (node (lf 614467) (lf 8855392028460266979400) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 1130525563401519142) (lf 1925227) (lf 1925227)) (node (lf 3309935) (lf 8191237175415384080440) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221666949) (lf 819740897712603164) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 8634058110177997701172) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 8634103170363527299168) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161144) (lf 6789122469836043321352) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 10403094675) (lf 8855446047466539712540) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 9150620988537844842550) (lf 12550824083) (lf 12550824083)) (node (lf 2040009) (lf 134699569987596) (lf 2040009) (lf 2040009)) (node (lf 3293463) (lf 882782497342308364) (lf 3293463) (lf 3293463))) (node (node (lf 10404369013426299748362) (lf 981894675969933352) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 32439015923739) (lf 1026932871938015296) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181459491) (lf 1130504671874973722) (lf 7181459491) (lf 7181459491)) (node (lf 3342663) (lf 828750296124833824) (lf 3342663) (lf 3342663))) (node (node (lf 1008894837821505680) (lf 1008900880973955116) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377182403) (lf 9150539935839179931724) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856897071) (lf 1130514568956166192) (lf 62129856897071) (lf 62129856897071)) (lf 3219847))) (node (node (node (lf 614411) (lf 810733699129049116) (lf 614411) (lf 614411)) (node (lf 103365905588364) (lf 7379535399074901999670) (lf 103365905588364) (lf 103365905588364)) (node (lf 14430150867) (lf 9150666050922397696102) (lf 14430150867) (lf 14430150867)) (node (lf 14093884494345342271550) (lf 7231916385199915925512) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12147925139) (lf 1008900880973791272) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 1080966172667019322) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029675162) (lf 1103472078591655956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195173) (lf 6051252713483388846100) (lf 3195173) (lf 3195173))) (node (node (lf 15944730714125) (lf 116556688949288) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 1008926169741606976) (lf 12685058205) (lf 12685058205)) (node (lf 195719848296484) (lf 1130511269347491872) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424597) (lf 7010591500505180471332) (lf 3424597) (lf 3424597))) (node (node (lf 55528894341157) (lf 8634058105779951190060) (lf 55528894341157) (lf 55528894341157)) (node (lf 179227241021506) (lf 8855473095452583051340) (lf 179227241021506) (lf 179227241021506)) (node (lf 925745) (lf 1103492972534120516) (lf 925745) (lf 925745)) (lf 963869285364187188))))) (node (node (node (node (node (lf 286725) (lf 1053944576715079738) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 8634103141776224976940) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899512329) (lf 1117004866230616140) (lf 4899512329) (lf 4899512329)) (node (lf 974899) (lf 1103512764146368586) (lf 974899) (lf 974899))) (node (node (lf 42334217805837) (lf 6863008536317934354460) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 8264979114614571089974) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1117024657439916144) (lf 14430134467) (lf 14430134467)) (node (lf 991345) (lf 8191183105831576469512) (lf 991345) (lf 991345))) (node (node (lf 14295670933) (lf 819754091852234792) (lf 14295670933) (lf 14295670933)) (node (lf 34638441930775) (lf 8265042167208377647162) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832853205) (lf 137998641741844) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 6789140490831622602772) (lf 3408169) (lf 3408169))) (node (node (lf 88521223397525) (lf 1080981565829988392) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244527) (lf 1026943867054456896) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 7453367401470543560740) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 109960223506504) (lf 1335431) (lf 1335431)) (node (lf 10847144912192706764834) (lf 9150404814656219037748) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 120410416455883) (lf 981902374967394390) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056371) (lf 5534689829625983565832) (lf 2056371) (lf 2056371))) (node (node (lf 7527046280383705464964) (lf 918820090991345692) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672361) (lf 1116992771199598646) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 137997836435464) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 8191020978444014092300) (lf 3514795) (lf 3514795))) (node (node (lf 10134659209) (lf 963870381587218472) (lf 10134659209) (lf 10134659209)) (node (lf 135801968320663) (lf 8855419042361449857082) (lf 135801968320663) (lf 135801968320663)) (node (lf 1576329145255452762) (lf 1130493676490096662) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3326257) (lf 6789140491931134230550) (lf 3326257) (lf 3326257))) (node (node (lf 8117414155484147122316) (lf 1080992560946429992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356228145) (lf 1117021358502264896) (lf 35738356228145) (lf 35738356228145)) (node (lf 15504023753) (lf 137999849701414) (lf 15504023753) (lf 15504023753)) (node (lf 3506533) (lf 882809985133166634) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483200005) (lf 123154363039840) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 900818889976905780) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167947789) (lf 8634112174264247173210) (lf 5167947789) (lf 5167947789)) (node (lf 8523800631) (lf 6789077433839769534472) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 918820094346887196) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 9150548930943806783542) (lf 3557187619) (lf 3557187619)) (node (lf 16711868617) (lf 1130484879725854732) (lf 16711868617) (lf 16711868617)) (node (lf 3244303) (lf 6125057699778824273932) (lf 3244303) (lf 3244303))) (node (node (lf 1515681) (lf 116553870213160) (lf 1515681) (lf 1515681)) (node (lf 66524279119913) (lf 954873077803057216) (lf 66524279119913) (lf 66524279119913)) (node (lf 794657) (lf 1103512760656707606) (lf 794657) (lf 794657)) (node (lf 3277119) (lf 6125039693076896153626) (lf 3277119) (lf 3277119))) (node (node (lf 158336117121052) (lf 9150404810258172526636) (lf 158336117121052) (lf 158336117121052)) (node (lf 15235375299) (lf 981894678385999944) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 134702522892330) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424627))) (node (node (node (lf 1122313) (lf 85770363011100) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 9150593965840568942644) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583932489) (lf 8855473106447699329120) (lf 7583932489) (lf 7583932489)) (node (lf 2056379) (lf 6493992579054663139336) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 8634112140179386712092) (lf 14161207443) (lf 14161207443)) (node (lf 11363446580124630417428) (lf 1080963974583681078) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1558297154224275530) (lf 1103489670241091596) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277083) (lf 8781442889593360089100) (lf 3277083) (lf 3277083))) (node (node (lf 120407194820755) (lf 109959619084328) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399648923) (lf 1008922871206674496) (lf 103916399648923) (lf 103916399648923)) (node (lf 15772475619) (lf 1130525562596212762) (lf 15772475619) (lf 15772475619)) (node (lf 3440973) (lf 7231952427191074488352) (lf 3440973) (lf 3440973))) (node (node (lf 2886000675) (lf 94566456229932) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 8634058123372137234508) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503584177088541540398) (lf 1130507972423172152) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 100064618266635)))) (node (node (node (node (lf 548875) (lf 123154362794048) (lf 548875) (lf 548875)) (node (lf 1026919682631049378) (lf 8855473077860397006892) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490495625) (lf 9150593983432754987092) (lf 13490495625) (lf 13490495625)) (node (lf 1666396739890462770) (lf 5460866824533992112136) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9887797121271134789642) (lf 8264961085922410414108) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7449468971) (lf 9150422830154240180278) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 1130484879457419272) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 925761) (lf 8781532959386884407304) (lf 925761) (lf 925761))) (node (node (lf 1237015) (lf 954862082686615592) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 8855355991966666555450) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305037) (lf 1103486372243030036) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 6789149498030877360148) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230805) (lf 1117012562409111592) (lf 121506572230805) (lf 121506572230805)) (node (lf 69823216705591) (lf 1117015860944044096) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449927719) (lf 1130500274499485732) (lf 7449927719) (lf 7449927719)) (node (lf 3490139) (lf 6789194543922755797030) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335443) (lf 981902375571374166) (lf 1335443) (lf 1335443)) (node (lf 100066766635142) (lf 954862082686713908) (lf 100066766635142) (lf 100066766635142)) (node (lf 120410416439491) (lf 9150593984532266614870) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224480056518695862450) (lf 6124985639985762959368) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18119770122) (lf 1008892084880932892) (lf 18119770122) (lf 18119770122)) (node (lf 11216124826914795126824) (lf 900819989488533558) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6376054807) (lf 1130504670667014152) (lf 6376054807) (lf 6376054807)) (node (lf 3227913) (lf 7453160222693544607756) (lf 3227913) (lf 3227913))) (node (node (lf 1319063) (lf 1035927976698888232) (lf 1319063) (lf 1319063)) (node (lf 9076626847213796245654) (lf 1026922978078392378) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195727) (lf 137998775959574) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506485) (lf 792716001010860054) (lf 3506485) (lf 3506485))) (node (node (lf 12819112095) (lf 131949851967528) (lf 12819112095) (lf 12819112095)) (node (lf 4362592289) (lf 136347898544192) (lf 4362592289) (lf 4362592289)) (node (lf 16712081637) (lf 1130504672680280102) (lf 16712081637) (lf 16712081637)) (node (lf 3457383) (lf 7231979457584931782704) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000343173) (lf 126452293746699) (lf 10000343173) (lf 10000343173)) (node (lf 10920724719606218145800) (lf 9150539922645040398388) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 121509793849485) (lf 8855491117547673960538) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130791) (lf 6493947543058389352456) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 9150548916650155622428) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 981884782781349942) (lf 12550840499) (lf 12550840499)) (node (lf 1843413) (lf 1130488178260787212) (lf 1843413) (lf 1843413)) (node (lf 3178773) (lf 8191093036038052151308) (lf 3178773) (lf 3178773))) (node (node (lf 32437539397651) (lf 126450682822696) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622839) (lf 1080973869248479296) (lf 16711622839) (lf 16711622839)) (node (lf 123709958095008) (lf 1103472078994309146) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178821) (lf 6789149501329412243482) (lf 3178821) (lf 3178821))) (node (node (lf 10805829789) (lf 8043618180232095678508) (lf 10805829789) (lf 10805829789)) (node (lf 55531042054213) (lf 1026930674659786824) (lf 55531042054213) (lf 55531042054213)) (node (lf 137454927306978) (lf 134703730999338) (lf 137454927306978) (lf 137454927306978)) (lf 3375481))) (node (node (node (lf 1188989886728839172) (lf 7822194192156302082076) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1351106279510409228) (lf 8855473082258443518004) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 184725470281800) (lf 1053965466563592288) (lf 184725470281800) (lf 184725470281800)) (node (lf 2007229) (lf 7010510420318724866056) (lf 2007229) (lf 2007229))) (node (node (lf 1220629) (lf 8855491083462813499420) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 954865381221597242) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610379350171) (lf 1130525561656688652) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522845) (lf 8781532961585907662860) (lf 3522845) (lf 3522845))) (node (node (lf 8043492070650799079562) (lf 1080976068271767592) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004373065261210) (lf 1117009263874179136) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 15772442787) (lf 1130494776672829472) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 6789149506826970382372) (lf 3178833) (lf 3178833))) (node (node (lf 12013854883) (lf 9150503889449974857772) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 8486511192379956658252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131957436268774) (lf 1130525564609478712) (lf 131957436268774) (lf 131957436268774)) (lf 963856091224653852)))) (node (node (node (node (lf 9518817198302440800260) (lf 136348502523968) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1026919682631049348) (lf 1053936879261270060) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 58829040083011) (lf 1026937271729553492) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007251) (lf 6051162634893771505672) (lf 2007251) (lf 2007251))) (node (node (lf 95118293082253) (lf 819740902544556060) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 954863182198341686) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 1130488177992351752) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 6051198665889813790732) (lf 3195139) (lf 3195139))) (node (node (lf 1252047979033059346) (lf 1035926877187244072) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 135802505339063) (lf 954865384040333370) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832738461) (lf 1130514567077117972) (lf 14832738461) (lf 14832738461)) (node (lf 3326251) (lf 8781442893991406600212) (lf 3326251) (lf 3326251))) (node (node (lf 103914654638221) (lf 1080987063388209192) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732696719620923899950) (lf 1080989262411497536) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15504007335) (lf 1130511269615927332) (lf 15504007335) (lf 15504007335)) (node (lf 3277151) (lf 7453313359374526644262) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 1117010364392734806) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 1026919677798383668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 9150621006130030886998) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007221) (lf 7231790284410349322248) (lf 2007221) (lf 2007221))) (node (node (lf 1695889) (lf 1080949679992602652) (lf 1695889) (lf 1695889)) (node (lf 11879678096) (lf 8855355989767643299894) (lf 11879678096) (lf 11879678096)) (node (lf 14430134423) (lf 1130511267736879112) (lf 14430134423) (lf 14430134423)) (node (lf 3178765) (lf 693631311247785996) (lf 3178765) (lf 3178765))) (node (node (lf 10805747849) (lf 981886979388424232) (lf 10805747849) (lf 10805747849)) (node (lf 35737953558581) (lf 1035930177333149754) (lf 35737953558581) (lf 35737953558581)) (node (lf 8265145767599913156766) (lf 1103486372377247766) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359035) (lf 7010591492808599076886) (lf 3359035) (lf 3359035))) (node (node (lf 14966579355) (lf 8264952087519248678956) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 9150503904843137646664) (lf 1597507) (lf 1597507)) (node (lf 136354878750920) (lf 1103492970520854566) (lf 136354878750920) (lf 136354878750920)) (node (lf 3457387) (lf 8191210153817619808312) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074117765) (lf 136348771008632) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 8634040095779488186420) (lf 58827831894059) (lf 58827831894059)) (node (lf 120960038027404) (lf 1080983765792981082) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577650871) (lf 6051252706886319079432) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 8412724189696705167388) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 1008906380545622070) (lf 12282388643) (lf 12282388643)) (node (lf 16711950537) (lf 1130493675819008012) (lf 16711950537) (lf 16711950537)) (node (lf 3211543) (lf 7453232280287582666764) (lf 3211543) (lf 3211543))) (node (node (lf 10404224881745549475850) (lf 8456241192) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 34638576115755) (lf 963882476215304256) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778806339) (lf 137999044395034) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 6789140497428692369440) (lf 3227975) (lf 3227975))) (node (node (lf 15100813469) (lf 918828887084367916) (lf 15100813469) (lf 15100813469)) (node (lf 97926681079912863791333380) (lf 9150666034429723279432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856929895) (lf 138004682096682) (lf 62129856929895) (lf 62129856929895)) (lf 3506553))) (node (node (node (lf 106507) (lf 8855211860285916020764) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 1080962875072053300) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 1053967665586847844) (lf 5839167571) (lf 5839167571)) (node (lf 8523735103) (lf 882780298319052808) (lf 8523735103) (lf 8523735103))) (node (node (lf 10182981046450943836164) (lf 1116978477951549468) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103915996881045) (lf 1026922976333267002) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245001371) (lf 1130488178797658132) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 6125012668180596998164) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 1008922871206674472) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 1026938369496236096) (lf 12685107373) (lf 12685107373)) (node (lf 195719848542244) (lf 1130504672277626912) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342673) (lf 882795691481841700) (lf 3342673) (lf 3342673))) (node (node (lf 29140078370853) (lf 8265105209906579554348) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912925769) (lf 8634103159368411021388) (lf 6912925769) (lf 6912925769)) (node (lf 1974385) (lf 1130514569895690302) (lf 1974385) (lf 1974385)) (lf 116557292929064)))) (node (node (node (node (lf 1335429) (lf 8456241163) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 819754092523339828) (lf 56628540153895) (lf 56628540153895)) (node (lf 12175328511995280900106) (lf 1117009264277127252) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 2023635) (lf 6789032397843495747592) (lf 2023635) (lf 2023635))) (node (node (lf 112711552835717) (lf 8633913981795782049820) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622121) (lf 1026920777310011446) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 1130493675550572552) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 6789068428839538032652) (lf 3293443) (lf 3293443))) (node (node (lf 14429905047) (lf 837769590141796392) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 963872583295090746) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 1130488178931875862) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 6493974572352735019030) (lf 3178801) (lf 3178801))) (node (node (lf 6936696433977169445004) (lf 125352782102568) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819316918) (lf 1080990361923141696) (lf 12819316918) (lf 12819316918)) (node (lf 135805726941351) (lf 1130525563267301412) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375461) (lf 828759092217905194) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 1035947770391609434) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061863) (lf 98964502741044) (lf 31339370061863) (lf 31339370061863)) (node (lf 1679437) (lf 1117010363788755030) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 5903633718300100444168) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695879) (lf 9150485866255372320796) (lf 1695879) (lf 1695879)) (node (lf 16107577488) (lf 954863185017077814) (lf 16107577488) (lf 16107577488)) (node (lf 1761493) (lf 1130525561388253192) (lf 1761493) (lf 1761493)) (node (lf 3293453) (lf 6125039685380314759180) (lf 3293453) (lf 3293453))) (node (node (lf 1220745) (lf 1116994970222805032) (lf 1220745) (lf 1220745)) (node (lf 66524816023607) (lf 9150666026733141884986) (lf 66524816023607) (lf 66524816023607)) (node (lf 1004422578034032798) (lf 1103492969447112726) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3506491) (lf 8191210135125922136086) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140627843104918) (lf 810742499382820908) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 9150539933640156676168) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 1103512761730449446) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342703) (lf 8781532985775163473976) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221798021) (lf 85766202261532) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 8412724202890844700724) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 8855464099248444571744) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 7231844327605877866504) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 1008892086894460956) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 1035927978309894198) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227720) (lf 137998104870924) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3326231) (lf 1071933684510441484) (lf 3326231) (lf 3326231))) (node (node (lf 102815008792731) (lf 1008916274136809512) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629418) (lf 1035940071326974016) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 1130507970409906202) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 1071944679626719264) (lf 3162443) (lf 3162443))) (node (node (lf 1335331) (lf 1026915279751872556) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 954875279644983372) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826438324327) (lf 1103503966308384816) (lf 69826438324327) (lf 69826438324327)) (lf 3416479))) (node (node (node (lf 1155211) (lf 8412526031313100505116) (lf 1155211) (lf 1155211)) (node (lf 103365704188044) (lf 7527109351664846848054) (lf 103365704188044) (lf 103365704188044)) (node (lf 14698586323) (lf 1117019159881777254) (lf 14698586323) (lf 14698586323)) (node (lf 1040505) (lf 7453277314084833198088) (lf 1040505) (lf 1040505))) (node (node (lf 117110136283283) (lf 1035922479140667432) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 1116994970222854202) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029609626) (lf 1130493676355878932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162407) (lf 6125039689778361270292) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 981902372551442472) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 1053962166686400576) (lf 12684992669) (lf 12684992669)) (node (lf 15369789637) (lf 1130514567882424352) (lf 15369789637) (lf 15369789637)) (node (lf 3473749) (lf 7231952429390097743908) (lf 3473749) (lf 3473749))) (node (node (lf 88253503491431971867082756) (lf 9150566939844758159404) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 179227241136200) (lf 9150621000632472748108) (lf 179227241136200) (lf 179227241136200)) (node (lf 16175194289) (lf 1130525565414785092) (lf 16175194289) (lf 16175194289)) (lf 1035926879402246196))))) (node (node (node (node (node (lf 548869) (lf 102263642112058) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 8855464070661142249516) (lf 125906229502117) (lf 125906229502117)) (node (lf 598025) (lf 9150548947436481200212) (lf 598025) (lf 598025)) (node (lf 811091) (lf 1130534361910591562) (lf 811091) (lf 811091))) (node (node (lf 9887652997285959254020) (lf 819740898383806492) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7449485359) (lf 8412553067204515938358) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 1103458883646619656) (lf 14430134419) (lf 14430134419)) (node (lf 991329) (lf 8781478916191355863048) (lf 991329) (lf 991329))) (node (node (lf 117110136348821) (lf 98960341893160) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 8855337977568157040698) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853197) (lf 1103478675661520916) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 7010501419716539875348) (lf 3457321) (lf 3457321))) (node (node (lf 88521223397517) (lf 1117010363385823272) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956091) (lf 1035951066443415616) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449927779) (lf 134701180600356) (lf 7449927779) (lf 7449927779)) (node (lf 3391835) (lf 8191237164420267802660) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 1080976068271767563) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109426215) (lf 819754096684089396) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 120410282221763) (lf 8412724221582542372950) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 5682263782215928414216) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980976582794) (lf 954848888547180572) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 100064014368822) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376054867) (lf 1103478674856214536) (lf 6376054867) (lf 6376054867)) (node (lf 3383707) (lf 8781316788803793485836) (lf 3383707) (lf 3383707))) (node (node (lf 12416376981) (lf 981884780365135912) (lf 12416376981) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 9150566947541339553850) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1576329145255452758) (lf 1103473178237517846) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3375413) (lf 7010501420816051503126) (lf 3375413) (lf 3375413))) (node (node (lf 8117414157133615890572) (lf 1117021358502264872) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356228129) (lf 128651317035072) (lf 35738356228129) (lf 35738356228129)) (node (lf 16712081639) (lf 1103478676869480486) (lf 16712081639) (lf 16712081639)) (node (lf 3539301) (lf 7010591507102250238000) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630683653) (lf 123153758814219) (lf 4630683653) (lf 4630683653)) (node (lf 31338833158153) (lf 8633995059783214399540) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495237412451287052) (lf 8855473103149164445786) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986798679) (lf 7231799291609604079624) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 8855392004271011168284) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 963870384271835190) (lf 3959873587) (lf 3959873587)) (node (lf 1761481) (lf 1103464381473275916) (lf 1761481) (lf 1761481)) (node (lf 3260687) (lf 6789140486433576091660) (lf 3260687) (lf 3260687))) (node (node (lf 1515657) (lf 117653516058664) (lf 1515657) (lf 1515657)) (node (lf 66524816023593) (lf 963880277192015936) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101321437) (lf 1130534358420930582) (lf 15101321437) (lf 15101321437)) (node (lf 3309887) (lf 6789122479731647971354) (lf 3309887) (lf 3309887))) (node (node (lf 1297089473536073756) (lf 819749698637578284) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 1613893) (lf 1008916276150272072) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 138001057775658) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473779))) (node (node (node (lf 145138219294724) (lf 6641602571436743295004) (lf 145138219294724) (lf 145138219294724)) (node (lf 26941055082509) (lf 1008905281033994292) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096333) (lf 1035951068054077536) (lf 7584096333) (lf 7584096333)) (node (lf 2056413) (lf 6789140484234552836104) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 8855473069064303984668) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 1116992771602710582) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275482) (lf 1103492968776024076) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293467) (lf 7010591487311040937996) (lf 3293467) (lf 3293467))) (node (node (lf 120409073901723) (lf 954875276826345512) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 1026937269984591936) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 1130534358689366042) (lf 15504007363) (lf 15504007363)) (node (lf 3457357) (lf 8191183119025716002848) (lf 3457357) (lf 3457357))) (node (node (lf 11208532131) (lf 900814491930394668) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 9150566957436944203852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507192090855) (lf 1103489673193881656) (lf 132507192090855) (lf 132507192090855)) (lf 112159246352395)))) (node (node (node (node (lf 286739) (lf 123151745286155) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 9150620983040286703660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 1008922873220038740) (lf 13490495625) (lf 13490495625)) (node (lf 2023669) (lf 5534653800828964536328) (lf 2023669) (lf 2023669))) (node (node (lf 9887797121271134789636) (lf 8486322014807327686684) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4228243495) (lf 837769594705231926) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1103464381204840456) (lf 1744981) (lf 1744981)) (node (lf 794689) (lf 5534689831825006821388) (lf 794689) (lf 794689))) (node (node (lf 152835740327954) (lf 963869282075574312) (lf 152835740327954) (lf 152835740327954)) (node (lf 101717107957927) (lf 9150503897146556252218) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 1130507970007253012) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 792714901499232276) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186381) (lf 1026943867054456872) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823216705583) (lf 123153758814272) (lf 69823216705583) (lf 69823216705583)) (node (lf 7986798631) (lf 1103483074781839396) (lf 7986798631) (lf 7986798631)) (node (lf 3539291) (lf 7453277330577507614758) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597587) (lf 1008923973335646294) (lf 1597587) (lf 1597587)) (node (lf 126455045701766) (lf 963869282075672628) (lf 126455045701766) (lf 126455045701766)) (node (lf 129207314800843) (lf 1008923972731666518) (lf 129207314800843) (lf 129207314800843)) (node (lf 2040053) (lf 6493920521460625080328) (lf 2040053) (lf 2040053))) (node (node (lf 1187979) (lf 1026906483658850332) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678124) (lf 7896125297933001785398) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7986667543) (lf 1103486371437723656) (lf 7986667543) (lf 7986667543)) (node (lf 3260681) (lf 8781325796003048243212) (lf 3260681) (lf 3260681))) (node (node (lf 12416376969) (lf 1116992771199516712) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 8634112156672061128762) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195679) (lf 1130500273559961622) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522869) (lf 1071939182068580374) (lf 3522869) (lf 3522869))) (node (node (lf 14966595743) (lf 136347898544168) (lf 14966595743) (lf 14966595743)) (node (lf 35737953509409) (lf 7822338331533634011208) (lf 35737953509409) (lf 35737953509409)) (node (lf 16175112393) (lf 1130507971215212582) (lf 16175112393) (lf 16175112393)) (node (lf 3359083) (lf 8781505959779352690736) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074084997) (lf 1117021359777448042) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 954862085505450036) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 9150639022727563657306) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130743) (lf 6789095448238279049224) (lf 16712130743) (lf 16712130743))) (node (node (lf 792721505079361672) (lf 963856090620674076) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12148170915) (lf 8412724203990356328502) (lf 12148170915) (lf 12148170915)) (node (lf 16711852233) (lf 1103469879031496716) (lf 16711852233) (lf 16711852233)) (node (lf 3195157) (lf 8781388846397831544844) (lf 3195157) (lf 3195157))) (node (node (lf 50029725442067) (lf 128649974513704) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622837) (lf 1117002666804314176) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 1130493676758532122) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 792718200034115610) (lf 3195205) (lf 3195205))) (node (node (lf 123705863954589) (lf 9150422824656682041388) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 8634112164368642523208) (lf 55531042086981) (lf 55531042086981)) (node (lf 137454927306954) (lf 138002265882666) (lf 137454927306954) (lf 137454927306954)) (lf 3408249))) (node (node (node (lf 145140367032329) (lf 8043555121041219354652) (lf 145140367032329) (lf 145140367032329)) (node (lf 103915728511141) (lf 1035926878798266420) (lf 103915728511141) (lf 103915728511141)) (node (lf 184725470445644) (lf 9150666047623862812768) (lf 184725470445644) (lf 184725470445644)) (node (lf 1810621) (lf 7231871349203642138632) (lf 1810621) (lf 1810621))) (node (node (lf 46731190509573) (lf 9150638988642703196188) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916265447589) (lf 963872580610555962) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510733373595) (lf 1103512759985618956) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178785) (lf 6493929535256949604372) (lf 3178785) (lf 3178785))) (node (node (lf 8043618172539944263818) (lf 1117004865827602472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 116556688949312) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8634112179769926238370) (lf 137999447048224) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211601) (lf 7010510435711887654948) (lf 3211601) (lf 3211601))) (node (node (lf 15235080355) (lf 918828890439909420) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 8634085144969901506636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436268750) (lf 1103512762938409016) (lf 131957436268750) (lf 131957436268750)) (lf 1035913685262712860)))) (node (node (node (node (lf 1106053) (lf 136347495432203) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 9150666019036560490540) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 9150621005030519259220) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 6124949611188743929864) (lf 2007219) (lf 2007219))) (node (node (lf 112710479126669) (lf 837755296893321244) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189365801) (lf 963870381587300406) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531270608053633044) (lf 1103469878763061256) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3219847) (lf 6124985642184786214924) (lf 3219847) (lf 3219847))) (node (node (lf 10671546515) (lf 1080962874132037672) (lf 10671546515) (lf 10671546515)) (node (lf 101717107859607) (lf 8043744288718243676218) (lf 101717107859607) (lf 101717107859607)) (node (lf 8265136760400524181660) (lf 1130525562193559572) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3440941) (lf 7231952420594004721684) (lf 3440941) (lf 3440941))) (node (node (lf 121506840682637) (lf 1117015860944044072) (lf 121506840682637) (lf 121506840682637)) (node (lf 11732696719070832541742) (lf 1117018059967332416) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 16577847527) (lf 1103492970386636836) (lf 16577847527) (lf 16577847527)) (node (lf 3318163) (lf 8191183122324250886182) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 117656804900950) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 1035926877187342388) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456714) (lf 1035945570495938646) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023543) (lf 7453151213295266594824) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 1116978477548437532) (lf 1302667) (lf 1302667)) (node (lf 16107577516) (lf 9150503894947532996662) (lf 16107577516) (lf 16107577516)) (node (lf 16577716439) (lf 1103492968507588616) (lf 16577716439) (lf 16577716439)) (node (lf 3195149) (lf 6789095450437302304780) (lf 3195149) (lf 3195149))) (node (node (lf 12416458901) (lf 1008908577555300392) (lf 12416458901) (lf 12416458901)) (node (lf 31339772813353) (lf 8855491099955487916090) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008928926708973726) (lf 1130507970141470742) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3391803) (lf 7231952421693516349462) (lf 3391803) (lf 3391803))) (node (node (lf 12819095703) (lf 8633886968994110799916) (lf 12819095703) (lf 12819095703)) (node (lf 565315) (lf 918844283602698312) (lf 565315) (lf 565315)) (node (lf 136355549855944) (lf 1130514568285077542) (lf 136355549855944) (lf 136355549855944)) (node (lf 3244399) (lf 8781505964177399201848) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221601413) (lf 774704900767809564) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 9150548929844295155764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990904631520952460) (lf 1117012562812010586) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117028512710705334) (lf 6125039683181291503624) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1812127763) (lf 8486511165991677591580) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 1026920779055136822) (lf 12282388627) (lf 12282388627)) (node (lf 1843401) (lf 1103473177566429196) (lf 1843401) (lf 1843401)) (node (lf 3227927) (lf 792710503452721164) (lf 3227927) (lf 3227927))) (node (node (lf 10404368996933625331722) (lf 918844280247222312) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 34638576115739) (lf 981896874993221696) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181492323) (lf 1130500273828397082) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 6789149504627947126816) (lf 3260743) (lf 3260743))) (node (node (lf 123705863938193) (lf 954857684640202796) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713432342723) (lf 1080973870188331080) (lf 112713432342723) (lf 112713432342723)) (node (lf 69826572574827) (lf 1130504673351368752) (lf 69826572574827) (lf 69826572574827)) (lf 3539321))) (node (node (node (lf 221195) (lf 9150359765465805717532) (lf 221195) (lf 221195)) (node (lf 103365905588388) (lf 1116991672091082804) (lf 103365905588388) (lf 103365905588388)) (node (lf 6107603027) (lf 1117018060370149476) (lf 6107603027) (lf 6107603027)) (node (lf 8523604031) (lf 1071931485487185928) (lf 8523604031) (lf 8523604031))) (node (node (lf 10182981059645083369476) (lf 94562295316520) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002857885867424759972) (lf 1035930175722225722) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 120410684874907) (lf 1103469879568367636) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326241) (lf 6789095454835348815892) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236565) (lf 1026937269984591912) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107357) (lf 1117010363385823296) (lf 12685107357) (lf 12685107357)) (node (lf 1603336999258325028) (lf 1130507970812559392) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375445) (lf 6789194542823244169252) (lf 3375445) (lf 3375445))) (node (node (lf 55528357437477) (lf 8412679162496524402732) (lf 55528357437477) (lf 55528357437477)) (node (lf 6912925763) (lf 9150611993433217990732) (lf 6912925763) (lf 6912925763)) (node (lf 925807) (lf 1130525565012131902) (lf 925807) (lf 925807)) (lf 117656804573224)))) (node (node (node (node (lf 1597573) (lf 9329164352) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 8264961099116549947444) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175328519691929477130) (lf 8486484176279750525014) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 2023603) (lf 7231754255613330292744) (lf 2023603) (lf 2023603))) (node (node (lf 112711552966797) (lf 9150422815860589019164) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695688745) (lf 1035927976698970166) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804037) (lf 1103473177297993736) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 7010429357724455305228) (lf 3318163) (lf 3318163))) (node (node (lf 100615985488019) (lf 100059853537320) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 8265123232001670463546) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 1103469879702585366) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211569) (lf 6789122477532624715798) (lf 3211569) (lf 3211569))) (node (node (lf 8117288054694580748428) (lf 1053968763756265512) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819316894) (lf 1117019159478976576) (lf 12819316894) (lf 12819316894)) (node (lf 1108016365720846502) (lf 1103512761596231716) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391845) (lf 855780690384781354) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 1080983766665396314) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 8265042163909842763828) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167996997) (lf 8634085152666482901082) (lf 5167996997) (lf 5167996997)) (node (lf 8121147447) (lf 6051207670890045292552) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695903) (lf 900805695837372444) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 8043744286519220420662) (lf 1466419) (lf 1466419)) (node (lf 15101255881) (lf 1103512759717183496) (lf 15101255881) (lf 15101255881)) (node (lf 3326221) (lf 6789122472035066576908) (lf 3326221) (lf 3326221))) (node (node (lf 1515669) (lf 102263037575208) (lf 1515669) (lf 1515669)) (node (lf 66524279136297) (lf 1080966173606936634) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 1130514567211335702) (lf 1843297) (lf 1843297)) (node (lf 3162431) (lf 7453367393773962166294) (lf 3162431) (lf 3162431))) (node (node (lf 1318945) (lf 6863008545114027376684) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 954873080621727816) (lf 14161584323) (lf 14161584323)) (node (lf 58830516477995) (lf 1130534359494672422) (lf 58830516477995) (lf 58830516477995)) (lf 3482023))) (node (node (node (lf 1122439) (lf 1008892084880736284) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 8486511179185817124916) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 9150612004428334268512) (lf 16040845519) (lf 16040845519)) (node (lf 2039993) (lf 7453205256490795139080) (lf 2039993) (lf 2039993))) (node (node (lf 14161191059) (lf 8855464061865049227292) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 9150639002936354357302) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 1130500272888872972) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 6789194529629104635916) (lf 3162395) (lf 3162395))) (node (node (lf 120407194837147) (lf 1026930672914726952) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 1117004865827602496) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772459235) (lf 1103489671180615706) (lf 15772459235) (lf 15772459235)) (node (lf 3195211) (lf 6789194540624220913696) (lf 3195211) (lf 3195211))) (node (node (lf 2617548835) (lf 1035922479140831276) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 8265105227498765598796) (lf 112713432342661) (lf 112713432342661)) (node (lf 69826438324271) (lf 1130525564072607792) (lf 69826438324271) (lf 69826438324271)) (lf 3359103))) (node (node (node (lf 1269899) (lf 8633886960198017777692) (lf 1269899) (lf 1269899)) (node (lf 846773498580074636) (lf 7822257256844736544822) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916739) (lf 9150666053121420951658) (lf 14295916739) (lf 14295916739)) (node (lf 1040497) (lf 7010591485112017682440) (lf 1040497) (lf 1040497))) (node (node (lf 12147990677) (lf 1053936877918584872) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424645268) (lf 102263037624378) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224362949183415074970) (lf 1103473178103300116) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 6789122476433113088020) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635348) (lf 1008923970718318632) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 851282596235411612) (lf 1080983764853276736) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15369789605) (lf 1130525562998865952) (lf 15369789605) (lf 15369789605)) (node (lf 3490133) (lf 8191183121224739258404) (lf 3490133) (lf 3490133))) (node (node (lf 88255274378863047984037892) (lf 8412724198492798189612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 179227241136194) (lf 9150639015030982262860) (lf 179227241136194) (lf 179227241136194)) (node (lf 16175186096) (lf 1103512763743715396) (lf 16175186096) (lf 16175186096)) (lf 100059853537291))))))
set_option maxRecDepth 524288 in
private def p35606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6dc0dd80b30cd209dc6ca8d711aae34bc6ef90ad1952012c050817520d142b601d90ab80ce42a60569043a0861aa26cac697133e09846ca50a7815a1b1434d86d7095a04526cac28d00f240fc14685f90559267e0d981b70cca370c6aa8d2d050e01dc06b88fd815a1b1434d86d721320e723b0c063083f0c4411642518cd201f413b86970cce198c330801d005a00c483288fd209602cc05f81bb035a0294050843b034210f40ba8251036e1d82128c02d20ca077403c828d133e36548538d571bbe376c06b84e30b7a107c12881568dcb1ee437250a7848a090c13090831bd204ec65c5083851a01e42de900f84b2375e840870c9b2b353c6ce90831b3127ee4fd8ca9048e375a4fdc245048632b24cfc66904ee199449c83a306220c7c6998d2f0486349249cc02d20ca00c43318661017e06ec0db843b1a5e349468e8d3f1a8609842de84e313f51d863b08d2c91fb19a413b86970cca407418f822b11fa267c49c8d2d2116403c03e80310cc6198421d802d20ca007403180a1018205d40dd8760933f19844cf89a90bb217fc4d249939b2a101464e49398cca094c49f85dd127123f633088ff1206177447e47619b8635546e88dcf050e01dc84146978cca0e741809067063e351c8368d810ec2043c36b869b0d8a1a5c6ea80790cce1994330839f0376382c2a68543015a264c12a8936a14b16141ff50a383660e7a3b0c0d101ae41946b346978ec2419c8508df100c6368434b908b048e427466050a18cca0c441ce50678ec2368434b908b1b7e419c11d8cc1213f017c84ec04b2137104403950679b7e375414480790cca02b4362869b0dfe42723b0c6970ec219941388dd51bc201e4140904b037606dc0d981ad1c16351c6b38d81015a1b1434d86ff213636fc833909da092425e180839ca0cf08fc11e8cc11be2425c833509ba0961a5c3b08dd500f209c46f08281036e351c05686c50d361b5c0d98d6701ae02ec0f3822d21330c04087505da0ba1bf2092c1251a35425e0a0813b1b0205dc68d5095830e41d2849c03900cd42463ec86fc8d2f1a5c05b904a8d2f33c48368d8100ea19a43338dd52122412c05d81bb036e06cc7058d471ace068c0bc80d70cc2419c05682891b7e08b4180810f0da61b5434986970dde1b840e2815702aa147412a88f0a123412c678876120da360401690651ace05e46ea866904fa079c6df8289006201d43318661017e06ec0db843b1c16351c703908381ae138c841508f8fb61b82846c66904f5422e332902aa1131f643a85087815a1b0436286930d361db43aa846b0a360fe2842c6e10fb61b0a841c1570dc2420634b89f38d8602b23b0d06d13e637546c0904b016606ec0db81b31c16351c6b3903b049d094637287b90ec1093e06b80790cca198c3309067015a093c1288b3b02aa2c8c36f851d0d2641fe37781c4a0cf035c833507d80f20a041d7907aa0ab4154364507b838641e605690430ddd41de09281a0a0eb1994331907380fe05ba81dd03b02f201f46785071873e41be05982b4a0db1994835c1ad073d41a606b80ad20cf1b0436186c50d261a5c34d86ef0dc21b5c0e281570a360442832c1b32041418e36c87b90e014186087806720bf1b4c82ec7d90d51416637889f58fb61b3a4f9d04b13e627d482c49f38cc6188c30c81bb036e382c6a384bb095a27ca82dc7e10f8141663118619037606dc7058d47097612b44fc4fed81023fb20fec2df008a07f282bc6db03ca415611090538d3e1c0a4fac6670c4618640dd81b7035a382c290851d097615344fa47b18fba1ec2828c703208f02b434f86c8842b19943319046841b083400e8214a09f1994826c3130739412e332839ea0930794110504781c205ca822c71d20871f643605041855640fe38e903d8d261b04056503b82ea05dc0bc8d1b19e240e602980a0a06f240433e8902a06b40bc6d0503381660e8a818c063205f079c116502d80c6079c117502b81660e7a814c67d204f1a244f25025803e408e018820aa0431994331901f80fe05ca80ec6650739406e33286610be6403e05f839e8fab403c39a41ef83da07bc31646a58d4a1f5280cc11d06591ca63ee8728a02f18d416582f8a02b06ec1cf501383d600ca808c37701fe4042398c7e10e61404631782cd069e0be2807c7e10e4d403623b84928f8b141c338478d8f8a18323c2c6e90ef71f443bd46a78d4e1e14272473d8f1a1e6c39e500b8eee40263f08784a00f033415a500589ce400e30687890fa21f123c1c7770fc21e0a1b6c66506d94006283842b08a13ffe23a84909ffb006c01783e89ff707a47fb4ff98dfa1f6438e436f8cca0dd41b74ff78cca0dba7fac0b3016a14e239fc7d90e7d3fce3ab8ff18f721b627f7c373059a0bda0f5c1e903d618b27f6c45b08753fae22f80c09fd3143422a4fe7835e14d23c8c7d90f213f9628684589fc702c405d81da9fc327941ba8afe9fbf19843328b3a9fbb017c06580729fb7017c7ecc40f00e53f5e06682bc9fab11ac7e9c7510a6f1f643b6420181f6080401945339972138c65e42098a6e02fc29942038412080c0194fd18a2a3f3e1be86709f9b14543384fcb8f9e1e7e3ee879e9f9314343384fc7882e13a23efc7e10fbd1206074816c88ff11fc24080329f8b0b1c1c1835c9f87146c7e0c47909c93efe10e833b0495) (ReplayFast.packedGroup 6 0x85433080bf036a17bc897cd430cf2351a87ac7bf0e0d410e30c8623025a12ea7efc407159302b482180689587006c02581a702e11cd639a913522811a96352877e954309146a748118cd2199c05981a9229e0ad239ac6610cca1cd47ef868315f11cd6330873515421cd43308665058e2b0c89b81f3073a20441998ac921ea28e2564c8110cc20d3c89748119aba198440886690c22198c31286651bca2b248a482f8a29f09c40d351378e6a19a43088625226e0bf433186610cca0e744088d5d229303ec07f8170a26f2b0c39a89a90cc21994564839d147237946c8835103f22e4c2d6867f17452b264d48661067e0cdc53884d90d0229823c3c7dd0f0d2b0e39a8661174d1cd64d486610cca0e745618de515920b1c1af87350fc21c9c3449149069e1a0c53982e103f231d42d69136a29319843418c82a2731a3c6364ac98cc244e2561c665073a198c330834706762b7c5708ac90992136456182090a4237da4d4c661229226a28a6c6c90159452e6ae82151a6d4526341894e8ef31f743bc514785860b8a8a2c2c306bd44ee21d8df4a26b1984332913b226a3f7a8a0c6610cca45028a1c5f9166d450689d8af8a27f41246aa513d9aa6357431286190cc2199468e833106122a2c89dc66122760e0c1c68ba6a27719845708387154144e63418ae0a26f1a34640513587122a2a899c2c305c144c68848d1ca25f19f45d2512d974e44ae3448c82842b06c410a512780fe198c3329126a25301fc3318665006e00e46718d0f224f036c0c48170a24b0b1c1c6835ea24703144cf46cf8d9e1f6c35551219aaa16f46b1511f9aa608f46ad45338a66325288ec2810506369288dc0c32199446606d9064a22f04fc0d05039816602dc81c51158142029c00f805708761142889d113222a33140bb8ccca22b05f40bc8cf4a22733e46a5817b19a14446332834d0739443e33085ed0bea281a886c2f30415442e16190f4a213043c06b80d319e9441e36380ac8e171f643855027a04e286a874d0fd21d23372882c1e52207163411451018f961bfa87fc10f1a5943f613382631b1143ee37990ef8f961ab2849c23f212523f6332904d049e23f403c8da491fb093c69490ef0d2e0a1c33288fca1f316f46db50f7815a42e408a50ef81a2035c87750f585c21f541af50f38fc21cd2878c3bd08b143be8328d52a1db2e9433e8ba6a1d7050465250e984c23352873c58d1b6d43963ed86b6a07f40fc15650e38b1a354a82dc60d20b61e72870c67318a1437e2ec85d518a1437602a80a0a1b7432486650d98fb61c325b8cb710dfd435e2eb8c4aa1ab02b404490d38d821f6435a50d180ae0292867c2670559433603e804b0141432e3328661166a175c59750c98cd2199c0959076941b19a4333804b009a06924fdc5d714191a8e3ad869f815a1a8c36546938dfa1c0c349869f0d521d644fd50c7850e26dc652869b815a1b0436286930d361aa43aa89fb93f601aa862c0ad07f61b14861c7cb0ea9430622d853ca17f079411150b78cca189430c832d073942d61dd908d895a0ffa49cc58d07f5107e3329096876316f41dd84e30841085603f8214849f093c34b8665076233748358dc300ea0a1c3328d6f073a0e7c18f81bb036634b46e889391aa90ec634b824f0762423433486670cca01e4146841f20da0e741cf8301063e06ec0d981a3216a42dc13190bf1a4234741d7817910d142fe1468079015a1b1434d86d7021e42f406b8d64a17b12b408950b5999242cc666493b934a094c49d508380ce000c0874a07940e02b238fc6b70fb61c7a20fc697049e199466f906b083d281634d886f8dae043a20fc28d00f219946b8839d073e0c7c0dd81b31a5e377c49c8d568763423403186690cce19943318661062241b41d1822d016e02fc0dd81b3006207740f381a308760ec420f8d711aae337c6c68dc31bbe376c0bc84e304ca21ba20fc9b7083e2814841826104c63352502c2871afa33a46b18e03127305e4834441f8cd2199c0d1866319ba36246aa8d6f1b9e3744133817909c621ba1d8c1b7016e24e4696424f80c6093c0f3841f049e1a5c332908b209606ec0db81b3035a0e7418083b0930b1f2c36b49838cc22eac5d185dd17390ec650289b703ce0154031822f216a260c2d0820f04be42dc14389b7076241024c1c6230c3212ec85d8983130a12b469083af1a6526166bf83af1bd9260e33089831312175c4c250bb8cc2253c4aa85d712a142de14390b71a6542e636b8b718f961b12502c05500c642d484d86230c3212ec4db86650cc6281485c8c99192a32b46528cbd075e12b45778b7102a241f285cc287049242de8598d5aa16b26dc6ab8dc31a5e0a34859c0d72163043c857c6d70d36365636280ac940f1b2415787238d3e1c8a502cd33049232424fdc00707f526e61439040936f01dc03c8d54849f1994127839e933f01f40c9903884a31f64369424f84a219a403e827700c61a5c33386250c42184405981bb036e06cc0d6899f00f20a348578d95045a08bc18882f713f6012c03980a5014205d40d080f900660f5c2c185a92162093c3308a0503f226f44db85d71371093e1308d711a5e093c6ef4a058cc2281450585d7140d42c66ad82431aad42be6928d4f1ad63674834807d02ea05dc050805319f9365634b807d133e0a3403c81ad0366)) (q (ReplayFast.packedGroup 6 0x2b34147800b21061e5c38190491ba1420e35886db2105002e8818acd051e08648ba87b90d8e1c04110800b015945d68818acd043208540d986250c32085c1989175230e45ec4984b7196e2089a8bdc1a9017e19848be5175a206086410a81b30c4a186410b83310cc6249a566c219042a06cc3128619042e0cc40d481b5016e198c33291291aee37dc03386a90d5a1abc3ec87cb0f721b4c3799187021e044c56680d10a3e4612881c14b069606cc11d917b22ea02cc15e81a9043208540d986250c32085c19881b522fe459c3dc9189220606a40da918b230e17f4705518b8bfa36028c4c6630cca2b341c38a82a20706a40da8219042a06cc3128619042e0cc405982bd22fe079403c828f043202b436287cb0dfe440a8c3c6f50db202dc3318665021e044c068851b230b05c48c1c175038945fe3338d6f230a37428bac0b3057a06a411d8219042a06cc3128619042e0cc40da866514f22a9c8ba838f22fe35bc8c18d9d0cf217f46d05183835206d43338dd1230646162fe8dd50a9a19e42a18ad4a30702fc0598661057217bc1388dd519ba19e403a80ad072a1b1c8c0c7b90e8945fe1478219035206d405f866122ce1ee436c86f50e8a0e548b88d7f22fb19e48ab8d80a2e302dc331866522e145d610c81a9036602dc33186651aee37248b387b90db21bd48b8c10f038603448b8421982960d2c0d98219061245d411f823b1bb245ee6c890f19b9202fc05980b70cce198c33082bd14aa17f46fc85bd1bea200621b90f1087508660a5834b035206cc10a86651a4234dc147821922d208fc1d4913710020e3440e5137842a06a469081b31a6e0ea433280ad20821b043ec871d1a5a0ac412985f5226e2bfa10cc2151022332401b81b31a6e0a3c8bb80ad0d861f6c34a86c10fb21aa435a814b069602cc05b86630cca019c10c841502e205d4043917984be0ad220ac2150352348405f80b70cc6198401780d101b610ec00a8cf31a7e10540be8088902308540d98d37051e45dc05686c10fb21aa48938cf30072019c11d8d25102243728bbc0791a5945d60d983092252019c35487d90d821b4c8b59173851237228b8c17502e145ae0d981b51bee45ac687916f81a645b62568110a2d706cc8938ce300ea02b28b4cdd9061234ba408c215102234928b3c28900f2441a8b2c0d700f20d64184916382aa36344c286e2a26b44d457c47138f2e1c4a8b0c5fd0bd9411e330874707220e541ac867922ae359a3a3d0470e8d45768ae8d66a2bf10ec6cc515d86b237523adc7490eb5456e0638da5051a36fc8acc5fd0579455e2fe85eea1a7434c056508586b202b484281548a6f02b423885370d811b3e01c817700d21b3c07951559b860d646ec5153818e0ad28a8d0fb03851d860f38760a29f079c1054cfd806e00e467e8cc521ba3422896c087221301a4874d0ef0d71363606b810e94e70d6412b4a5b8cca428a4d4c07904ad0d2e1a5867d135105be03f86690cce198c33282b50166031c0b78a15a042036c0d349a990fe085439a86250c32442452d834b22a21cd2383c2a3054a2e8a1a5c87f00fe1cd433486110cc618943308665229e06a40b781850e0e29cc17c834b22591c1e43f914f0352425433086651676454c10a89a90e6a189430c82dd1b1a285452d82c30cd2189430c833322160b841c0872b06621efc10b870704f60a541254d8d8352408400d802d212a097c10590e9200e36328a9c87f00fe26a433486110cc61894330866503e6454c8a781a902de42540c282fd22aa29cc0fa8a14a2a719f44d481f310fe01fc33486110cc618943308665221206a40b79095030a0bf48a981f522aa278650a868313c14556334827ca2a7198451cca730d0628e2884d14f0e6a21fc032910922a30d3433086831749453e39a887f00ca44241a686612259442610a86250c32052488c832a8e6f1f7439b4cf58386043c4c286f290ff21fc67a9109027a3252884c9a910fe33d48848d57049204fc6ad510990fe33d409e9109192944f63aa83faa213442489e51498eea1d2435f5109880e1cd41808665073e44240db81bb1a3a359403486a90fb21b4c85e513d90fe33d439a86250c3204fc094832a8d7b1c4c3cb86bca21300dc01d8ccd16d7353c52ac0c704e20ad243fca55028a21fc6ab86690cce03b40d08a550e6a0d345b5911321ba353c0638301229e357489e83171a3a0ad48848d55136e097c36c828b03c21ee48a4513d94aa26a46a9913d047604bc64a514f90fe355c334866701da068452a8735069a2dac88990dd1a9e031c18083110626354c68e82b503be442412f86d91aaa26dc3dc828922931c4412c4b6b8cc222cc34488ee90ff19a433380ed0342352c39a8a5506920ccc4d486610cca2dac43f88b3113a0ea48858d5d046e0c446a94b6b81da444c6a5873514aa0d2418089a90cc204cc0a38d1d192a4424122823f0da6353c6a987d900aa0c440f3871d1aba082c14283a904be0abc33f8ba694ab03b439a89a90cd2199c3308d5b14aa0d041a2914903422e9445984d301e22daa86ec07d21b9213e33486670342198442788ef22264376063827121b945263128619025a296e836832a94ab03b431286690c220be43308a5514e219f45394a558cc6198452d8a730992136452a82090a42359234fc69f0ee91a763cb869ca26f) (q (ReplayFast.packedGroup 6 0x1aa436380ad1326361401d8067048a36a415a915b04be42dc66c49939326019c01b8cd921ba44746d449938016354c03b80b3053a36a486e82b519b2097c01b90b69003002c05f80b3016e199c3318661159a33e44c98d5706960af42fe8d67100244824c9ccf900ee363436c87b90d8e2dac4c94cf9847e0a0c8304b6b9b1a1b643dc8b6b19f142f62c285f299f302cc15e8cf9052217f46ea50b782f2021a67cc6c700ee02b25b5cd8d0db21ee4363807719f12b3656680771b1a1b4c36c87d90f721aa4363870116d608fc11d899314aa33e46c4499399f2370a1c2c1bf001619a433381a3070a2b3403b86690cce06fc00581a3159a363436987d90d521b643dc870116d608ec11f86d70f961b8c06b81751326055c0aa84e31b66377c0dd91549b6729546ce8d89037645946c84b6b817e1984830806705120a4400282250b0a17cc6ea4acd80162b3483082891aa92b36005823f04762daa4c9c1750016198c4c987b90db21bd46c68113038a129429f8209095a35924c9c6690cce06fc00581a302ea04343578acd00ce08fc11d8b6b1326035c8b14b6b96d6355a566c7010d8e19a433381bf0016068c05f80b70cc6198401e8acd086e112c6e58cf9851202b2566c03b000a366467c823f159933e605f866120c2089414782910b0a37d42f99066932719a4333800b03460684032806700d208fc11d89931b322b3652a8dda9327014c05f80b70cc6198421b843b0896264c04f803114aa443485b9154870b19a433381bf0016068c0ba80bf016e198c3308d5300ee035c6c686d30db21b5c3ec87b90f961aa436386e302aa055c1c28db7086e112c6d9886f880e00f4034438580ee138c6dd81bb1b5e0e14056400b836a002c437917b1b7521be56681a9036a08548be886f1063199c30c862300f235bc25684bb0a9a150c418486fa2fa45ac56681a9036a06cc10a90bd1b9245c405686c519f21f2c001886ea2e335bc33386190cca188c2a684bb0a8612b4617838f163133e656681a91ade06cc6e4916b016602dc33186650d821b143ec87cb0d6a1bbc36b810f22e203441d481711b8605d415a8cf904be021a85ed16b159a06cc85e8003225244de087828b215d42f68be916b159a06cc05f80bb016e198c3308665217a05c4016802f01a210ec08786d90f721b1c3ab80ad051608bc89b8df4a17b06cc8c2919502ea45f48b58acd02960d2c0d480ad0d821b143638cf90fb21f2c3dc90bd0dde1b5c3a2826304a6044c6b88dd9038a147c1cb519585160a046ec518582ea45f4566814b069606a40da81b3042a199c30c86650c46461467c80ad051609546bb854d0976150c2568b1899f345ac56681a90d821b143ec87cb0dde1b5c08780d319f245c434781c499f333448938cf8a30b05d40d490bd04be05ba85ed17d22d62b3404386b90f961b5c85e517da2d62b340d481b5036602cc05b86630cca37dc6bf8dd100f20a2c05686c10d8a1f643e586b50dde1b5c8b8810f0752034400180d31bbe05c468b82b502ea449c12f808719d945ae8b581b50602002c6dd8dd102960d2c05f80bb016e198c330822d0062204421d8e0b0b7a380a8b5c00b22d645ee6d2800b159a06cc6d7814b069602fc3308079051602b436287cb0eaa45ec6db85bd22fa36fa8bdc00b159a02fc05b86630cc210ec1da83bd095a0fe42028db2a2d72b340d9917b0eaa1d5c3e587b90d8a1b648c28dc922d60a344088df8a30b45ec3aa87cb0d8a46548c2807b102202b48cbc2931ba946568bd87550f96464e3628079051602b28c8c3a90561463e6fa83051bd1463605f80b700ca198c3308d9908760ed41de84ad13260fe28c3d17f1b1145ee8bd9184a14b02fc05d80b70cc619846fa843b00620ed425690a5046946161808acd035206d40d98215017e02ec05b86630c3219843328623045a00b40188171087605d46be8df51b9e01e414580ad0d821f6437781c309760e241c184ad163945fe05d902ea2f70c048bd8acca06b0c0405d9034a2fb44dc2f9517b817608cc89bc58521692b36005814b069606cc10a8d291a6e34b403c828b015a1b143e58755159a0c048bd8d3f0b7a44da8bdc0bf017602dc3318661087600c41da83bd046a34ec2c29177880a0fea8bac585045d2b3610a81b51a8606cc69b800b1a5234b414581a91a4201e405686c70f721d145668d2f07520e5433c91379022351a566c215036a350c0d98d37001634a4696828b00f202b436487970f7602ec5668d2503ce08bc2c291370b32351a8b3c54308e144de05986790bca440e2fa82bc959b08540058d291a5a052c1a580bf016602dc33486630cc219940f988111a8e16f469f843708760ad4017827d013e05c2408c0bf082b198410cc5990be5002e0a5834b036a06cc10a80bf016e198c31286190cc2199410b83310432002c69b8d43051e2b348bb8811015a332436086c30d8a00dc3ec87db0f961ad434a86ff1a5a079420a822902e216140ba85f3010e351c1298679151d2b3610a81b3001634dc14781a91a4208643128619042e0cc40a5834b1a5e08fc1d487ff226d002e0058219042a06cc3128619042e0cc40d481b5159a08fc6ec8ddf1ae2370c8b387b90db21bd48c3918922e12b3610c8acd051e4182841d0491add418684187970e060884007800520c1002e10c81b52206) (ReplayFast.packedGroup 6 0x40ec0aa81590022138c7038437087610f41de8e01080a421a3a3c711036e1bf400587471b7637dc6b28dd106b237440f2800b1aca01dc05f80b70cc6198405686c30d8a1f6c3e5870d0eaa09742de8e0308760ed41de858d127345dc6fe4747801602fc05b86630cc21d1c1a589b7224202b421d86c521c60ed41de87cb1ac21d548bb47478e2206ac3a38d6f00ee02b436287cb0eaa1d1c49c86c70f721e5438881b71b9219e482b84e31b9d415e2a18524a03b198c6e48dcf0cf2138c6254939817e02dc331866108760ed41de8dcb1b4a16348bb4747816e02fc33186610e2206dc0d58077015a1b1c3dc87450e8e10ec1da86c50f961d5480e8d6d080e24e280ec7110356198405b8663017e06dc03b80ad0d8e1ee43a28747086e10f436087d90eda4072823c543165540762a1840708d51d1e33186610e8e1ffc3ee8df48fff19e41ac83ad07251d1e33186610cca35dc6be83590b7a138c5914711870a34b41c28d290e22002c68e8077017e198414487471a8e17cc2c287ff201f414411147ff847e46646974747870a34a414486fd1a86002c68e86630cc21d1c69f87dd89c616f487047478016347403b80bf016e198c330843b076a0ef42c68d3b080a431237ec3850016189430c86610cca06ec0dc83311a6e347469486fd047e34bc69683592332351c3a3821d151e17745454747870a06e469486fd047e34bc8cc800b1a3a06ec69b8d2d06b21d1c31086190cc219942cf8b2e8e8f06e41c28d290dfa08fc69791991a8e002c68e81bb1a6e34b403b828f017e02dc33186610b7a34fc056843b0d8a0ed43e5840722791bf61c281b91a521c440dd8d37051e02fc33086fd044616142f9858d1a8d1c460f28d2c8dfb06e41c2800b1a3a01dc69481bb1a6e0a3c828441f86b234b21c2c6250c3204341c2841f21061f741c0830906621d1c37e871106120a3c1c0810d001606f43ff8d8d20ae37423ffc0d706120a3c05f8661201e0d643ff82270b0a17cc6ea8679154d1ffe38186ff0f2e1f2c36d8743022a0e5429086ac8e230c243a387110dfb0a3c00580bf0cc2459489f86fd0dfe1f643e5871d0e860e5433c8d670bde17d48cc82b11aad1d1e184828f001602fc11f874722ca355c3ff90471aa91d1e184828f00ee40746b783590e8e0e4280ec309035e45c480786ad154e054428e8887039e2a6a807c6630cca456c54147dd883e002c80e8d5d00ee1f7411f823b201d1f76005901d1aba0e1420f8db3021a43c48bd9083230a1f746fc9199211a45a28ccc0bf231319848ab47dd801635746d986630cc20a442c682230e061e5c3ac87dd1bea138c5be91638b7a3722846c283017e19842f985ef0b0a17d41118ff9056140761c2841f20da002c6a580771ade423480e5083870a002c8b190831aba41b46a550f1835e06ec6bb508380ee458c20f83850cca420c11f823b201e41b41ce8d6f211b0c0414490b2a01f02cc6d98dd91b220ad4878825f1b920a248075083a2c6107c84191731b6601dc05f8661015a1b143e586ff044616142f9858d1bf11f7605f80b70cc6198421d83b521191f0e3ee87c30c1946166d9917322fa0882841c41f070a1994836839d0602420c1448d6ea107420c8bec7030f2e1b6c6c6517b9bee41b46bf5163883e0e14086800b0c4a18641c083090662458c8b2871122e21994498891d870e24728b8c077051e02cc11f8ddf056a097c6e881e506b2375c12b471180ee0c2414780b3035e363436c87b90e021c44841823f1ae235bc15a81e506b2097c12b516b8f961b5c6c651659aca06bc6a551638612462408686190cca188c28c9163070e148425d8a80a2c712b428c810d0c32188c25d8ac6a2b71994547851d03a22a1220fc385021a002c31286190cca188c6a98d6d20da06bc1988daf1b76107c25d84ad1b4a0d64540838916391b4e331866523120e0c1c48b28883f107c6d246ad8cc6199454c8b83071a2bc220fc3851ada06bc6dd810d20da36bc0058d530cc61864332862306b22bfc578852109762bba1c2c6650d5a425c1c286ad083e06ec6dd800b1aa6363436987d90dde44762a181c89003097c81c441f883e2002886c23b216f00ec03346ada16e1ab440050b78d5a002c1c28d531b5e363436b87cb0e863694566c28b13270d641c846ad837e043400581bd070a1ab46a98daf060a36b44c98acca0c343bc3904acd8016354c37183591b491b8e06b80770dc60552356c6ad00160c246ae80771b66043405980b7080e418401a80370076338c6c880a121ba097c8b4823f050641021c2c10d001619941c28301073a2b341848d5d00ee1ab42038db320c200dc01d8ce31b2243748b490a9847e0a0c854806ea0c3002c6ae80d700ee02fc05b86630cc201a435487d90d2200541da843b077637d26d9c1e51b911ab60ba9061038a1bcc3e586ad1b6541860df800b0cca0c041ce83091aba035c08681bd0cc614fc10484a502221b4c3ec86a91b67101c3348667037e002c0d181750cca0c041ce83091aba04340de851900d201bc01d823f1b6645a2371c6630dc61b843e587db0dae1bc46c2c111038a2dae252853f04112b36332838506020e740df800b0cd2199c6d7830507060e246d691170016354c33288a1132705dc09f8d00870b002c05983851002354c03b8d8d0da61b643ec87b90d6a)))) (q (q (ReplayFast.packedGroup 6 0x41141c2800b017e02ec05b86630cc245c421d90bb077a3582179c00b136e411486280ad0d8e1ee43ca86c50f961b5c36087d90dde0bcc8c38dd51ade46748ad8dd10cf2415a8c3c2f3001626dc82290c5015a1b0c3ed870d0dc20d648c38154a33b0bcc00589b7208a431405686c50f961b5c36087d90eda1bbc05f80b70cc619846b7840722b6374427185431b9e11ac8c5c43d086d33566b781771a090bce179800b136e411486280ad0d861f6c38686e119aa0d640ad9187801e095c12f918699ab05d400589b7208a431405686c10fb21aa43888d6f080e05e466e90dd1b12200601d806885e705d400589b7208a431405686c30fb61c34388829502a20bcc8c5919d000a00ec67e8d8919aa200412b519d801626dc82290c51fbd466e2038068a32f10f4235518b82f235bc6b581e104ca095a179c175070a0e0400580b30176189430c81e721ba08bc116911300b20af42d0821105e6046c1955187a0de1c428c2d17904ad45fe00e822ea2f7350c68b8ced01ae05ec0aa51778c46146430c84bb0cc619945948b1d09c612b469f5171801645ae1a59165a242359a8afc5bd0841456e0058d55037234b46c686e322830e0c0e1513b835606bc6968dd1095a19e42718528a18b0a2c8cb50bb8d8a1f2c3aa83b5006210148ba83faa14b21bc6b050358cc619843b887750f961d243aa86cb07f602b41da83bb051635ee21d8dce8a6f150c29b49b9a1e237dc0d68d7e902343bc3b84711870a1c444dc8dd91022093a67ac4ad02223fcc1fe4c518b7a19d459d4b7f85160d64008801302b6106412e49b9801626dc3888dc3051602b436387b90e8a1b143e586d700161c446ab83851b860d6405f80bb016e19a44088de1137235c45bf8ddf037234bc06b810f0dc60c040ba817702f2342466f917f04ee40e25bfcdc305160d6433186610cca19e4594839709c60c046ed843b006208b24dcc6190cca188c0d581af1a5e12ec6ef8939895a19e458e4711870a204438847dd8d460ff2388c71100160e144db86630cc2093c37e893921e235dc6ae8df91b9237dc0d58d3701ae1f7447f493996fe0e1412786fd0e22002c4db86610cca33d405689b90d8a352c6b787cb06b22bfc57c87550b7a24e24dcc1af0e220e1412786fd16fe33d400589b7015a1b0436387d90f721c743a289b90cf245946e8835907220c048bf8c511b3926e60058385136e093c37e80ad0d8e1ee43a28b7f072a0c041c986c10fb21aa467a89b9230e2a8601d824500cd26e60058385136e0d641a5825322fe2a844dc4cf580160e144db8dd522ba02b436086c70fb21ee438e8745072240d4628c24504c20aaa5bfc00b070a1c4412786fd07562dfa49cc0bf016e198c33086790bba24e40d78d7d08760ed41de83fb080a35ea49cc0bf016e198c3308e0308760ed41de893896ff26dc331866121e235dc6ae8df91b9237dc0d58d3701ae23fc2de84e312771a0c62848ff815a1b143e58755214a0c0485347439b92002c4db80bf016e198c330803b03c2005412c83b50b7a44ea388c385017e02dc33486630cc243142f7824f0dfa24ec5bf871107520ebc1548df91b9237943a1803103ce10ec13b8df50b7a23fa3a1c385001635744db80bb045a0c0418b90b31a6d1c468628385017e19842f7824f0cd224ec5bf86fd001626dc332871119ea359c6ea874704ee079c8208385001645746b380bb049208b46f88301062e0e446a3916b0e8533d60058385136e02fc05d80b70cc61984820824519ea08b48c391410062079c2de915e99eb002c4db80ad0d8e1ee43a286c10fb21bbc331866106020e541c885d710fe2df40a881c28e23002c1c289b71aba02b482086c5048a09243884b7f817e19842f782a7054a2dfc85d8df896ff0a94153866512660a9415380bf0cc217bc00590bb22b924ee1c280bf0cc243142f7824f0016198c332915b12762eac5bf8afb1746094c6ea8d551b9219e40a98151071a37440dc8cf51a5924ee330866507520a8c49d8dc8a2b70e1405f8661218a17bc12786fd0016456c4db8a06a2b70ebc1d4800b1aba0e144db903f015a091436287119b221c443e5917f1a6e1b5c1808d8ca18b41142ff508d9bee06e469b504590220e123a3c3a906b22722388cd911bca0c5c8bf46fda32a0a146e443858016199c33286fd0e2206dc0d583851aa635b46d78dbb0e8e36a41d48da50a9a0d642a18af28e8f46643a343858e8e1c440d586fd070a41146bf90c52332377c1d4908d03ca3742862d0450e8e1bf411f91991bbd411686280bf0cc21d1c2f985850016456c8229169936e355489ec1e5201d41168ad90c5017e19843a385f30b0a1c440d58077208a403c0f28d6ea08b01dc8ad8385218a02fc33087470bde17d489e80ad07524114158515b847e44f6005874722d201dc38881ab0ba602fc33085ef22b6431434f913ca2d346646ab515ba31635c289ec0bf0cc21d1c2f785f50a86438620384709b670d6458f4385a18a02fc33087470be6161438881b7070a452c6d98077201e08fc8cc8dd8a18b1c440db90c5051e45ca862c711036e36bc1458da48e8f1c440db87472107420c14882931b5d420e6df828f1bf11d1e38881ab036e1bf43a38dbf1b0237e47058dd50016359c03b80ad0d861f6c38686e1017e02cc05b86630cc20d640f2825704be) (ReplayFast.packedGroup 6 0x199401088baa0af0c0403b87550eae1f2c3dc86c50db202b41448dbb063e36340a640218e22101c1dd80b50172008403b86611ba20a2c05686c10d861b143ec87db0f961db4386875507f616142f685f508da10f420b843f0882096c6fe8ced1a77097c86846e38dc602b2582c76d08d926e62fa83ab05611c46010800b0cce198c3308d3b0bde17cc3888081086e10ec01383bd01821164062854d0b52101c3328b090a3a2c12388c711137134ee01087111b0a138c03b86670c321994311845d1bea34ec25d814d22ee12b428e8b1920da15326c2c00b0cca33d61cf8dc88e23198c33087110516421c388828b1b0a138c01080770cc2053406b80ad0d821b0c36287d90fb61f2c3b686e10e1a1d540aa9057017202f405a84071a4a33d412b471189c6198c3308dcf0e22020422e8027087533a6674827b0e8f098c3a34d8580c2008433186610e220a2c6c290878102117447fc437087610f41da88fe9b0b01dc33080ad0d821b143ec87cb0eda1d546c290578bde17cc2fa858520ab101c238851b07f9361603b84e3015a1b143e587550d861f6c38686e10d821f643b686a900c202e405a84071a4a095c67a81551af7000c0344d2583ba004c0f283fb22ea36da67ac1750cce097c67a80a1014e015c2284cf58cce199422a8ce9010a2c4428e846a804300846c248bb873e37da0a9c0270181008633080210102198c22e84370cce10ec1de8459076a009c21e8d2502a6002c2f785f30182161404b85a9117633ce696840719e9008601089b989c633ca010c4e30cc619841ac89b90042009c05e8d7a9a4b34946c2cd85208b37dc81cc00b209536161ac8dd09a4b138c03089b91a4a198403b84e31a760204331845d086e199c21d83bd08b20ed421e8061001617bc06085f3012e16a445dc151080e23fc12a88ba9a77002c3328df5209e0e8c6f48301063e36dc14481e5048241540564d2580c2002c679808108ba372484580c099e7002c3328c51873e37d24dcc3590e2124e606280c08e23138c00586670cc619846e7808108ba10dc21d843d076a0ef422c871111ff01dc20390868e230a1406080c71b851b8e36290ef00d51b2e70584ad1a8d177e31186190976198c6e48d2d1ba23754256867918490ec63328938870b0d640ad42f3800e01a20dec6cb0159053e1ac86610cca31420a6cd4309c634fa09bd0c51a75002e00589b7208a04dc6b38d5520ae0a340564137826e411433186610cca177c0a6814f164606f40dd8dc91bf223fc2de8df4837b198c2ef814d0cc219940a78b2316520ec4822800b037a1a5c2ee85d716422c942d484071605053e2ef814d076204dc0a782f3037643c43718d3685e7177c1d89045001626dc0de869705e602b41468d2501ae34b2179c14f0bbe33cc06b8384829f177c1d89045029e0bcc0dd8d250e21177e1d88137208a198c30c86610c4606fc0d681af137237246fc88ff1a6e12ec2568df50b7a138c610414d829a0ec409b9045001626dc81c9097015a361433186190cc2188c25d81bd0bbe1a5a84bc3b1026e002c4db86c10d861f643ed86ef0dc2055c06b8d371a4206ec6a18543038940e60a683b1026e411400589b702a633cc0568d251b0b06ec69dcdc9051a37e2692c00b017e02dc3318661037a1a5c1468d2d1ba212b427181111b9e1b6421d87b9076a0ef43ab83f9080a372a679c1370cc61b0436287d90f961bbc36b8cf30a3206ec8788d85211933ce36287cb0dae0ec40058665037a0e1484b8d8c870b0ec41c280bf017602dc33186611a86138c69f843b21760ef469d43b1826e411400589b7021a06dc8468dc91bf20a3405686c30fb61d7c47f83b11be923fe0058385136e04dc8228df91b920a3405680bf017602dc33186610e8710ec85d83bd1be5053609b904500160e144db86630c3219843118151029a1d0c0df81ab035a06bc4dc8d37097637246fc84ad051a30842de88fe8e870bcc0dd904505e61a5c0db86630c32198431184bb0e22177e1468d2d1ba212b461085df18491c4617981b70e220e148508175026e002c4db80ad0d821b143ec87cb0d521b5c3a1817919e604442568ded19da43746ce8247215933ce6998cc921ba349401d824700cd1d0e4dc916d1a410bce0ba8137208a1c4400589b71b9237e46bb828d02ee05e40568d0f19c61b0c86e90390fb6364412f86950e1a1d0a09bd04500160e144db80bb0702431405686c30d8a1b1c3ed87cb0f721b8438687550f2a415c17981ab035e44bc88a913b02aa456c00780d501ae095c679825f026e448c6928265199144ee0d781ab001602fc05b86630cc245741ac913b1a5a37446e78407095a10ec1da83f8a25f26dc331866522e22ca40ad80d7225d45c68ae83591a5a374433c84ad0a5144560ba800b070a26dc82290c5015a415c17981af03561b1c3dc87450d8a1f2c3aa86c30fb61c343708711017605448ad9171231a46748bd911504be095c8c381e11a49445605f80b3016e199c3318661222945ee3118619097619948bd8cf1127233228ced0c521ba40bc8bd8cf1060219e41cb518d8c46186425d8665010605ec8bd8d1b127233ca8c3c00b136e095c12d81e11b4236742de918ca2e3411400589b7218a02b482b813905e5456e3118619097619946ea8d2d1272374209bc6250c3240bc09b832aa0af)) (q (ReplayFast.packedGroup 6 0xfe425282090a7e17dc2384b318cca432c59850c7850e0a446d450bf80ca370c6d2823f0b1a431a6c2c2191b092dae22d8dce8d6f00dc1dd844101121ae435b87cb0fb61d543b78b6aa1770c247eac5bd15151a6e03180c08433198c010821908b60204330843b076a10dc21e869b051601dc05686c10d8a1f643e5876d0eaa2daa692c40908d52cfe04086630cc210ec1de8027086e03040638fe48bd70ea457c43ab80ee0eaa10cc69b051601dc05686c50f961d5436187db0e1a1b043ec876d06b200840058663043217ac29e8539094a14fc20383f907fa004c12e85d508e117ae34d828b00ee02b436187db0e1a08640a785eb00c6174c36287cb0eaa0d6433284071a4a095c12f89b91bb617fc2fc8675167d26e605a82b4900b14fc23845eb8432174c34d828b00ee02b436287cb0dfe0d6431086190cca167c0a78db70e22439c0f2822907122bda10cc0210cc217ac4028e0708be08622f5d0bb0d360a2c03b80ad0d8a1f2c37f86c10fb21c7401086611faa381c6db8ddb08be08fc85f8585137217aa85dc69b051601dc05686c10fb21db4010800b0cc6198485d88051c0e117c2f785390bea14fc870480580c61a6c1458077015a1b143e587550d861f6c38686e10d821f643b683590042002c33186610cca2dfc203909716d60fe42c2843d082e1104252917f100a096c29e825f016a117c0528cf0a17700843308fd51c0e117c8ab4fd58d360a2c03b80ad0d8a1f2c3aa86c30fb61c3437086c10fb21db41ac802116fe002c331840716d60fe420b84a504ba14f40f2845f1b7d2dae331840707f22dac235469b80423f5434d50458752228a7eac6630016116c29c853f0102198421d83bd076a10dc21e8dcb208a10147ea469b8d360a4c0108077015a1b0436287d90f961db43aa90439b9e198c1dd90452086370c2fc8407208f11c45b583f8a08b002c331853d094a101c1fc50438776198c05a840707f21294104853f220611c26fec29300ee02b436287cb0eaa373c6d2858d212d1a6e0108dd50cc2117c10c869a9bf31db4238469b8b0e1a6c640c285051e36a234dc077015a1b143e587550cc6002c22f853d094a19846e783bb217a0ffa2c3c45f23110eae06b8381861243da010c02107020eac6409045072f01dc1ac8e0b051a101c05686c10d8a1f643e586a90eaa37e41cb8ddf0b0e198433285f90bfe2cfc2ee8b368b0f02b436287cb0eaa1b0c3ed870d0d360fec1228013076e367412b8dfd03ce160402e825f041d0e5e2038e0b051a02b436087d90d521b143e587551bf2018c36387b90e8a1b0c3ed870d0eda161c45d8585045e08cc0ee830104ba17741cb4587851a02043318661076a004c21d843904ba02d421e85870bae11b26fcce0b1b76163467ac2f307f532061c08dd08d2f36ec70586210c32198433285e38b3e162e2c68b2e87570e04701904500420e04705814f1ba10e4e2c585f91012178a1c0c02107020eac34b839319021382404c0810cc6198420388ff0baa202247fc4070102198c33088fe990301dc14680ad0d821f643b686c50f961d5404086630cc2101c2fb880988e211b428d843d07f20ed421c439380ee0d6414580ad0d821b143ec87cb0eda1d5440483930cf219843328b3b0cc602042ff8b3f0baa101c47fc8bb07fa0ed428d919708710e4e14580ad0d8e1ee43a286c50f961d5436087d90eda19946f0858b0bfe0e4c59f82a9127d202605686c70f721d1436287cb0eaa1b043ec876d00c6162c1cb8301101216141194809815a1b143e587550d821f643b680810cc6198445d9055076a17d421d87c7816a0af234bc02100ee0e0434b84e1051a02b436287cb0eaa1b043ec876d0756162c03b828d015a1f1c0058665073e36ba3e3c6c90f2e1eec14690468d2f00841d5838100ee0d641458697015a1b043ec876d0f8d201e1de80c708b11f1e33c86650c3218842cf8b350cc2199459d85d50b1a101c23891670a3635b48218b1c8d2f36fc14586190c42167c05686c10d8a1b1c3ec87cb0f721db43aa87450b161a5a0a9c1530875162e203858a8d2f199459a8397043a24fa2c5c0810cc61984290851d07f211ac1da843d08710e060058665070233d2270c6971bf10e061d580210702431404084e109c6198c3308357016a23fa1abc40700ee431405686c10fb21db46ea86790cca0d5c2c385ff100e370a2c3c66516120af42d490ba86af101c03b90c5015a1b243cb87bb0d821f643b68dd50cf219841ab88090b0a161c2c5860d0f8e1efc3da90bb0bfe370c2fc85c7190142ee03180810cc619841178031087210f415e90a18bea11b21c0c02107023752843c03701150e0633c802100ee0e0484180ad0d921e5c3dd8da5208f1634404c5f70bc91c4670386210c3219942cf90e716690eae27180211c0e01dc3888dcf051a02b436387b90e8a0eaa403c5f9167d1ffe33386650a9a411c6be43ab80161994628828d0cca0d6433c87ff1012201c1c98d7d018203341d58dda8e231184010c6630cc21c44010808108ba10dc21d843d076a0ef46fe840520af19842f785f30bea16142368fd31175008638880211ba219842f985850e22380c0058665210e37dc1d19057212f0eec45d50878cc217cc2c28077051602b436186c50fb61f2c370870d0eaa2dfc45dc40707f500863888e030016) (q (ReplayFast.packedGroup 6 0x23f42fc8dad0492262a2fbc123070a0fdc1cb8077015a1864310859f0bfe101c0108803133e21046dd8daf1b7e116c1ac85f721ce2cc24cfc6190c42167c33186651b5245546f0858d1641200e09183f70042200c4208daf06ae36fa420c077015a1b0c3ed86e10d821f643548021029608fc6d9806b0b1a000c270915d02b5200e6ec83571bc10fde84190c720cd0e5e091814b080e0e1485f8dd4870b1994005839f08be048c01086630cca0e146dd8ddf1bee08fc6e8835912690e16203838508ba02d405c8407024601dc3309195015a1b045b887d90b0a1db42f685f508e211b466a843d1b5e37d46ec8441087e08fc81f8ce31a7637ca1c2c45d016a048c0108077001619846e18dc91b4a0a1411f80ad1b661b04361917b0b0a1f643ed84a5095a17b4354871d0dc234b42fa806b055a455c01b803904be33744cf8d0486af198c33283590cf22ca2091d03906ae008403b800b0cc6101c0919189026e02b436187db0ebe0e146e484e11bee364429c8b3f1be90e1636287cb0eaa1b0c3ed875f0dc2008403b800b0cc60e5c29e8539094a2cfc1fc83f700220e121cbc02100ee382c6e883971b22380a3a1c4070016198c29e8539094a14fc6c2412386ae048c031802100ee198c3308dfd026e02b436187db0ebe200c6e484e11b2237d4040874290070d5c09180630042052c00586630cca33f406680c11006210433c915c99fb1b1c3dc87950a320084331866519fa19e4594852506b2150c6b74357801619941cf83569b230eec8af4d7b8cc619945948b1f0a3e2c5a581c03900d10d5e6fe8137004201dc05683570d861f6c3af8d7b1bee138422d8df507762c0a6bdcdfd026e01dc05686c30fb61c343708357016a00846bd835902b6003c8c24d7b9ba2116c1fbc6c50f961d5436087d90eda410c6ea4357880e37f40918063004201dc00580ad0d821b143ec87cb0d521d541ab84e107ee41246f28c210b0a08bc0f38d910076091c0354c21815a1b143e587550d821f64354840719e90fde28c86630c32198431184bb1a6e12b461083fd0bba30921abc077015a1b0c3ed86e10d821f64354851908c2101c05a80211af61b1c3dc87950826048c0108dd507ee129c1ab504980c60c5c1168233005a161409084a507f937f60918df98cc216648b042558cce06fc2a1854d04a9335601086630cca45ec1ac851f16510e3e05a915884ab198c3308665163e310c61f8255071e37225b8c6c50f961d5436187db0dc2425c45d913b1be9048e0058665073e048a41ecb71015920ee14490488ea313846d786630c4218642c6859f107620f406041239bfa36bc09180210016198c8b8853d0a724624252853f09c2198c31086190cc2101c66a858d0b3e1d446258c450fb2175c6fc5171804201dc22f845b09c237d42c683bb212e2c0c897c75321bf1f6c3af4dfd824637f48c490830cc6002c29e84a5231201dc05686c50f961d5466a4e01810210da66ac40719a937f6091845f2106101c22f845b00ee02b436187db0dc21b043ec86a9004235ec6fe8dd49af70d646bd815a9b6702b436087d90d5201ac002900e9a030acc0604b03a2be3722294c5410a490fde33c85288247008403b86630c421864330840702464624841859f07ee37dc6d784e10b1a02b46258c450d821b142eb87d90f961db43aa84710a3e33521fbc1232312420c20380770016198c33080ad0d8a1f2c3aa8cd51a0203341fb81538102054a1fbc6c50f961d5436187db0ebe1864310859f004201dc1fb88bb1606439c2c6915f1b492c0e01086190c42167c1fb86c30fb61d7c20380770cc619947038dd508360d6421f8b03081638021fbc66307760fdc7018e070cf2312a680c40723121b143e587550d861f6c3af86c10fb21db435480210cc6198467e8d01010210dc21d843d076a11b486f88ba9a03101c010807705e622ec873858d084236ec6b685d522cd33f6333854d0042198c3328e0b1b0237542a18db299ab0fe41fe83b5077643448738e068247101c01080770cc6188430c8661024637dc6d78cd509c2420c2cf858d015a312c62286c10d8a175c3ec87cb0eda1d54238851f07f9335603b866108ba37d4093915b212d049e3aa87cb0d8a45cc0564123880e0a5403b9171210602b436086c30d8a1f643ed87cb0d521b843aa9187094a44bc093812300d2001c01c88bb1a3616346804127817a00840a5800b0cd2199c312861919aa0484194812700d2068401d8cfca25f01dc05686c70f721e5436187db0dc200840a5912ea30f1b143e587550d821f643548219880e08628bdc6c30d8a1f6c3e586e10eaa44ec1fc517180ee45c40569177851645d61478da4a2e3117433086c30d8a1f6c3e586e10eaa44ec45d915b8b0a45828abc0bd0c4a186466a812102660ca266ac07701a203640ad815706b2335289dc02100ee00441dd815b06b2373a88ac0ad21720442878c0ad0d821b143ec87cb0d521d5410cc069000e0fe2010c6630042002c10c90e18a72130c29e4d858cc217bc2f985f50b0a3612868c6630cc2432e040843a9b0b0ff47e9847098a31a0423845f78d8a1f2c3aa86c10fb21db420386630776425c1fc858d094a36a410485f910090866010845b0432002c3328c5100ee0864010845f09c2361414680ad0d8a1f2c3aa86c10fb21db420386630776) (ReplayFast.packedGroup 6 0x1a8c06d80bd086e08bc2c285de8d47465437e8dc28a53341401c919a886f0e0464086650172198c005841902e60854068852900f2189430c833116520fda20cc02108be02d405c8d571ac63594142807b10061eac20383bb015a10f421f84410b0a1b146b08ccd0f96015c052875504be0fe488784ad074a34740998d5a8703008420c83811aba1384894843700f20a347ef44379b920e0620c800b0cce198c33083810d46210441f8081086e10ec403869a8d470e04331800b21c2186420c86210b3e420c1c080210016198c33088ff010210ec01783b5077a40846b08d671aca438c202867907f6213435148ff8832420c1c0800b108200846b38d531ac616343d548418cd2199c3318665108120fe010916a901308b43628301140914a66e78da51a5a01ec18480ad217243fa1c0c0bd0172106400586630cca14a40b9802d01b64314046822f0b0a0e0422d85df880e1eac6e78d1500f200e45644381883214a410a808d017a198c33280b9001605cc016822f045a0c042c290c5080e0e042ef8079015a1b0436287d90f961aa43aa8cf48703118433280b90cc6002c2948173218a034410a838100f202b436086c50fb21f2c3b687550dae23fc0878d428703199405c8663001614a40b9821501a233cc6e8408d8cca02e4331800b02e6034410a808d08b60e021cbc5bd1a590e06862802106960e043a18079015a1b143e586d7072e16346a38309021d0e063d58db71b9e202469f408d842a189430c83310c42167c33286610172198c0058173218a0344017907502ea101c010834b0c46118425d8439087a20fc1c085df00f202b436087d90d6a1db4236846b0a7e150c6bd8253011a267c2ea8b179b024254678499f8cc6312c28f8c1e907f43146e88dbb1a86202603c86d9861242c21c0d0c5080e00841a586d90e8601e405686c10d8a1f643e5876d0eaa11ac404851b1a8e0e046df47439baa16346d246d98c3218842cf90c50e8601e436c47439baa3694696867906122b72294c0210696359c14989b72242116c6b280ad0cf21b0436286c70fb21f2c3dc876d0eaa1e5440485288db302b436086c50fb21f2c3b6875511fd1066010800b0cd2199c33186650832357403f907502e6008c06d883f0042452c6ae912908ba117c6fa8df70776267a20cd1890042117c22e80b90832002c33186190cca188c36c8dcf1ac6380c03c828b042a05cc69f84bb01a212b46128b17071a43da36ccb2308be02f405c800b0cc619943a1821502e600b4068822f0b0a425c3d5875705161ee46e88d2d0db245b23a1c0210cc2355414587429647008422f845d0172002c3318665164636dc6e78d631c060a3c03c8b24964745dc3308743a2b61eaa20cc021001619a433386630cca1d0c6ae807f20ea05cc01180db107e00848a58d5d22520d2c22e845f1bea10646fb484180fe41d40b9802301b620fe59180c08e87198459885ef0bea17cc2c28841051601e40108663080e1d0c056883f0d821b143ec87cb0eda1d5482a846d1aca380c21e807f086d2cc622f845d017221041458079015a1b143e586d70042002c3318665107e358c701821502e634fc068916c9653008422f845d0172002c3318665107e358c7018db7164b08540b98d3f01a22c8618490a69083008400586690cce198c33288411aaa01fc83a817301b62c8434d8b23818e03340d34b218042355410a8d2d0cc6199403f800b02e6036c68280390696117422f8dcf1ba2106620c899f880e12b44c5c06907f223f684486a89083462422e8da51b9e0a3c41fc0210696105c401c07b080e19843d580ad0b0a1b042f687d90bea2c123d5c07b0d46425a369cdaf09c2198c31086190cc2167c2c68c448d5b0ea457843f78da61ab21cbd0f91b7d0e161ac83091505093e33185f90cf23152091c7c30f55008609180210cc6188430c866107ee17fc1c2824f20ce167c40183971b52163486b8c44870b0fdc09b8021024617fc4208385080e01dc3318661015a1b0436187d90fb61db43af88fd09c237242fc8d91107e11b48c58df491fb0fdc09b8077015a1b0c3ed870d0dc21b043ec876d0d52008409185ff10820e14203800b13160d6447e498b8cc637542fc8c5508e219e429f85391ba1200e2fc839687ef0e1420380210cc619842f785f30b52169c5e2867d17850e160108123070a0fdc12785ff108204dc20380770cc602b436086c30d8a1f643ed87cb0d521db4370870d0eaa200c47e835909c217e46288c5491fb008403b86630cca056c5928003001e01ac15282569083198c330866522aa37845918b290bae2c92401c5ff0cc619846e48dc31baa17e462a8c4d0cf217746e8909716d50fde0058665073e0fda2fbcddf095a34ba1fbc45d08be0e1405a80bd0172101c091802100ee19842fb9195015a1b043618b710fb21f6c2c2876d0dc217b48bf85f508e211b421e83f71c0637dc220835919da05640ba80a287ef1b143e58755080e00843318cd51bea0eec21f83f907ee37ca2fbc45d08be101c091802100ee198c3308dc91ba2370c6e78285077602b436086c316e245ec3ec87db0b0a1db43af85ed083617d421f84711b960fde28f840b17890e5e331866118aa31342ee8c46870b048c1c283f70bfe008403b800b0cc6199405683970d8a1f2c37f85f70746419c18091051b52))))) (q (q (q (ReplayFast.packedGroup 6 0xeac252820909ae01ca2f1c6690cce199422a81a30da60d641c086db061235b42f18cd88db7199469085e319911b4e6b78da519ba34b42208179061222222fbc66519da35fc2f1c179088222622c5c6670a9a002c33186650a6632f464c841f8a862c7a1c0c6630cc219945458a83082e29f2127c125017e46241278df509c2458c1c08d370c4a18641988daf017e4624270858d001632c4310859f0cd2199c33086650da62cbc56c84e302a20c1c6fb88e51bca06bc20cc13b03410e0605f918909c2043484684e322c61b4a127c619024a02fc8c486210b3e1894332824f1b6e381c8738381066234fc1848a8915ba0e1c54f43818cce06ac0dc8d7d0a9a380c2a1867918cd093e09280bf2312420c30c86210b3e18941c083310832093c20f814f1b49107e184841f0b15093e3308665049e0d647ea44198c3218842cf80770016199c33186610cca33046df8d4722ba0c2406b8a8b15062a2487b841707ea29f453d838f881e11421c0c125017e46240d581b90bc60e046e84127a1a6022a08ac7970db60452092c38f024e189430c81250662002c31086610b3e10646588df51b5e138469b858d0b7a2b6418381471bc9106630c81270c42167c1c785290c4a0494198866506b210646db8d3f1c0e439c1848a8888330e3c09385290c4a18640928331083217dc36cc66321c11a5e4428389112d17de1ac85f70cc6199436c869715051b6630c86210b3e1984332858b1b7e1b262de91348b17198433283091a8e0e5c2c546b7829e36fa34bc0b5017a199c33086651516105c53e845508a2012c7ec45f7801619843328ca1192242ec660441986b2189430c833107ee138c20c8e0a871f049c3128619024a0cc46e48da51a5a0c24127cdd50c4218642cf87430cea2b72093c6250c32049419881271aba354c68e83090c32188c2c384bb1aca12b433b8ac6824f049412786250c320cc404689b70cc6188c2c384bb070a0e3c6fa8daf1bee34dc1dd84ad09c62afc4be821d024e0ffa1c7c58706b2050c1c743b19a520c0c699438f8c46186425d86670a9a0ec40a6838f01ae36dc5908e028763198c3328a831af636ec1848d42871f138c0a68dbb01ae1b621c2c6250c320cc400586630cca32846488cb10a660e12127c6250c320cc46e48dcf1b4a34b41848d2d0cc6186431185870976374425684e3157d0496127838f0a5204941d8443b8cce10ea1d8c3b102561864310859f0762032c33486670cc219942fb8df51b5e13843a8858d0b7a2cbc0a8907711c917de30c86210b3e198c33283590bee36dc70387110b1a19e4701853d15ee0e2408e8a888bef198c2f184b90a79178e1ac86610cca178c2de8b3b0cf21a5a2f1c6671c16138c21dc54d087514a68b2887e824b0e3c12783b10256093c1c781251bea381c1ac86750e21049630c838f0c4226dc12783b10b3e02343308665024a36bc270858d0b7a1b4c597815121922392092c359029e02d46df8d8103ca02b436187db0dc21c3412b825f2076055406a81248877198c332835906ae2c7c2a18d80883316f434b43b18016188430c86610cca32846588cb919820d642de85e2871f0e3c8c443819baa188430c859f0e864072127c00b02623292046c08d05160a246d7408da2ea3722010cdb7060637a2005d0390042002c33186610cca0e040468d5d1bb201fc0b9802f049e37d421d843908ba10f46e4813709c201e42fb80ac849f0084046914b1aba198c332807f001605cc0688023005a0e0403d824f1b5e1a8c1a5439388be10521a5c8090159093e1c0808d1bb200846ae86630cca01fc005817301b6343c84986a90fb21b04141807b015902361c08419011a1a8c29486610cc6020400586190cca188c1c9824f20ea05cc01780db087610e422d843d09760d2c1d885f7015a01e403a8d2d1ba2337484a88308bef1b043ec876d080e177e2fc846c8763375435b8d1a869705d4010834b1bbe34bc2fb8d091b86378433c83b1007201e42038253225a27e404f8cde849f008400586631a3a26dc05686c10d8a1b243ec87cb0f2e1db43aa87bb049e43441da83bd1ac210141fc84a5095a14f46b24393804208544db80ad0d821b1436487d90f961e5c354876d0eaa1eec12790d1077a4292127c0211ace355c22d85ff1aca0e4c127452988ba1052046c3810832320429486610cc6020400586650bbe05cc017808d0875177e64085290042359c6ab8d5321c608fc8b445298042002c22e90d1005e0ef48108d611aae354c4db803d080a08fc371441988320e04010834b086e20fc331866500fe002c0b980db218a177c2948dcf1a2a1ade03c80391fbd14a6862807b015a1b043ec86ef0d5200841a586630cca01fc005817301b641d40ba85290d6e16f458b86cb8752070a2efc83f0cc6199403f800b02e6034410a80210696177c03d80ad0d8a1f2c36b8397100616f43658110900745b46e84397872e351a2efcdcf1a7e380c03c84ad222910de6ed8dc30b7a378220cc419082a106421b82150702189430c83310bbd1bf62a485388bbf198c00582150cc217cc2c290e11902186431184bb0f56376c6db8d3f1c0608fc2568309124910de20c80211ac610541c080211aae00846a9823f077600841a586630cc217cc2f785a9080e415c20b895a88330e0433280b90cc6002c20c8173005a) (ReplayFast.packedGroup 6 0x2c660814f194909562c3808e824b01cc20083fa811f26dc0478df51bee138c6fb800b196235dc12a8543015a1b1c3dc87950a4612b40988d36811f023c6e78359001632e47018d7d0cce198c30c86650c4615343ff8543163e148458c81310975023e01089b7011e0d5c06582bd00c6049402781e702b208ba092c6670a9a431409282571c1637441ac85bd03c209766eb825c84af199c2a6866309c610ec6ea86d31add023e04780cb22b1049633186651b1236746b5835909c6107a047c00b194a0d642c54021824a00846b1808f1aae01ec6ae8c81015a002c64a86c50f961bfc0a08d531aba356c88f8303227d045600581411929023e0108d63024a35746408d571a960ea404781151ace17ac6ab41159aba354c03d8257015a1b1c3dc87450d821f6438e83a92322281c6aa800b192a017c43f866504a6098c1c88afb199a0874061883f15ed023e09280211aba32046ab8d4b1ac601ec05686c10fb21bbc1d48d65223a352a010c125001601dc0108cb11b5e3764141808f015a04543628de50f961b5c0958d3701ae0c1c087411580160504658408f804204946fa8077011e37646d784e10bfe17e414180ad0d861f6c38686611b9207942de82590e0e2692047c08f02290e0602f804f00e5023e22f8dd91aee36bc141800b1962017c03b8661015a1b043ec86b50db202cc2f985ef107e05646718035009e05e422090fd011d095e22f86610bea17ba08acd771bb237dc27186670cc615342a183b316f5008603b8125001632042f18115197202b436287cb0dae04ac0a08d3f004236320a6c381070e2ae208ac125022a178c12b86250c3205343a383290d9217dc6d246c98cc219941ac86c88bef17dc6e347478bfe1d1c12bcc8100ee37846df80ad0d861f6c370870d0016330406480771baa45740f2825704be098c67890cd224605d44038d1a8e8f050437ec00b0cc2199465283590b7a450a2fbc3a5060617da21bc6610cca10dc8aa91348d6f198c330866515e22be427185bd1c15178e09281150bc6376c6be83a91c0e19843328dcf06b22be457f85d70bfe2bea2fbc675154d17ae31086190bfe167c2f545e3824a045464080770c4218640a683850bc617fc2cf85f706b202b436187db0e1a1bf40f286b68dfb030c025807d0cce095c12f80a51fb611422fbcdd51ade0ea42f5c5f91305178e09281150cd20534333866504f6068c2f18747024a0454334814d0cce068c2f181e5190201dc840835900ee1c340a7825704c633c22f1cc811ade33741d481790dfa0eae34088b8870b002c33086651982329464c85bd06b217aa0a6cdc3029e378208ac1250c4a1864330814d017e17cc2c283851b6e373c1d581ab035e0cc469f81151c050eae0058cb90cc202fc2f785f3016602ec6be883f10050e16330814d017e17bc2f980b301760eac0d581af0bc617dc41f83848bef02cc05d800b107e32922f1c1250ea217dc1c243ab8cc2053405f85ef0be602cc05d81250c4a186442081b90662178c1d58359107e002c3328ca11952326464883a9061229e21d5c1b919020eaa2f1c6250c32053405d80b3017e19842f985ef108206e42f147479ada1d1c66c4841824a093c356883f809605662d48072829b049400586250c3219940a68cb91bb6373c1ac815902820ca46f4802110630e9453c41599b9e0d646ed86631afa0ea40ac88098cc619945788aff1c06148428e8aef09862bca401cdcf1bb619a43328ce88ea337442718751001643aa3a1c27701491bf603b8dc319ba35bc0bc83a920f2071a356c6690cce199413d81a30d5a0d6437e874309c635fc3a38cec8e87198c3328af1139a0ea41318cd08dfb198c3328d7119be377c0bc84e311351ab63318dc319ba35bc6e881790752138c455424f8016198c3328ca51952326429983590d5905360928663049e05343a186fd100636ea3a1c14d1b4a0d640928da90cc619946b683a915e2138c0ac8dba829b04941278663029a1d0c37ec45f0df91d0e64085f70e860d640f28803019201dc05686c30fb61b84386825704be433489181751a2e201e06a81548e87200c6e845f78cd2199c13d84550bee0d643a18ced1007138c0a087518c4a186419483f68e87198c332844113962c2c13184e31bbd17de33186250c32199466e8dd109c611045858be9071a05041948ab0829b04941278c810cc617dc0a6815988be43820a6c0c300ee1c441ac81e5015a1b0c3ed86e10e1a095c12f90cd0e8605d40ac815501ae05323a1c0c321b51c46333854d0cc6370c6b78dd10752138c2a18b7a8bef19a409286670cc6189430c8455034617dc22f853d0972178e19885e28bef19a413d86670cc619942a6871106b217dc271889b16162c7c57889cd010a070466847118cce15346e18cdd1ade374422083a90a862d62127cc8100ee002c6508ca519520d640f280ad0d861b1c3ed87b90dc21c343a2825704be098c1308c89193a01f402a824f2246031464680a101aa05d40aa424f86b2002c3318c990b160ea422f853d13260c2425c8c90824b049412791990a511b6e6fa86690cce19846718455034611040bc88c086af002c6608533197a0d5c652443b89c610ea369c6790a86310a08ac30901ae0a3c331866506b207945418a8f0452148408a8702875702cc05d800b0cc632946d28d2d0096)) (q (ReplayFast.packedGroup 6 0x6a484a8667029a11541c940ad8042023409b814f015a189430c82150656052c03f86630cca452c6bb8de51bb20ebc0b78daf076237240b8817520f905be183823d123d053e010808d026e02b40b7841900be052c3128619042a0cac39a866900fe199c3318665029e0ec48108171016608b40f38277014a14a21d8c05f071f00b4116416f8042106402f8667071e02cc0b743978cce11521c7c0210832017c03f86690cce198c332907502e6036c0d380c302df0e3c03940ad801632c465482850159056600a869d0e0504de0468021001604dc0a08cb9196201ec0d49075030a05d484a800b195232246468285007e0564869808682b3002c1318ca4826f002c21b800b026e02343518021028e02b603d8215001632a46488c990752056464680d302de06d465e80ad0d821b143ec87cb0dde1b5c0e4810f02220c0428d83f682df01ec83a817520f505660058ca5195219a489380db191209ec8108263036a279433b8cbc826f051c65c411581a6043a046c08d00c6008403f800b0cc6199408a81a9212a033483a8173030a00b400d822f056a0af42cc825f02b204dc65c8c89191a01ec01f8441024d045604680630042085400586250c32045465880cb083210ec19582bd02b208ca08ac08d00c6008410a814b00fe19a433186250c32199408a832b02de1cd4817822d046609f41cb801d005a16140638073204205c415e8401017e06d404f84c70bea0ec46be8de91a7e463c70183a7095a2a5a1d8c14b0e6a01fc03d839307660c146ba83b11bd90ece10a807f1a42350c1d8d03522cd0e5e046800b197232946fc85bd198104560a38114824b00bc1f74115811a00840058cb91bf233040058ca50b7a0a2c03d80ad0d861f6c386875f02de097c12c801303c2107464e844114aa3222046c021022a03340a582150c4a18641988735011a04946fa8dc90b7a456427041258cc6199403f81a902e60344066909502961cd410a8125029a0ec43338455072e373c69f807921610ec6331866500fe05cc068802302961cd410a86670182115422f83931b9e34fc7018079214d0e4e1d983f6829b0e4c1d8412582820fdc0058667194232e46488309082e11540a64115804204540928df48a5304f40d3412580f6052c8a58daf042a189430c83310e6a02346e485bd09c202b436287cb0dae1bfc21d8de5060e049221dc00b086f051c658441f8d1a07220a7c14f07ed045601082150c4a1864198811500be032c84d8419809a01fc33486670cc61994561439787ee0e5c20b814d061236942de8dbe829f105c0a7839302990ece20b814c87270c141848dac829b0534549414f9a52348469983a706062a4a095c0ad0d821f645824125821e1984068800f204208a405f90bc822b052c39a82150016328465c8c91051e0c240478cc10b7a3292047c07b001602b436287cb0dfe023c11481e51949023e330915a804300840478529024a053c6ab800b192a357403186250c3204546ad812b074a34741958305045a247c0f382431a9d053e4db8d5d1a9635541458d57015a1b143e586d70752002c64a80630c4a18641c981e7029e08b4098832a8727355c6aa89b71a9e09842cc910e829f002c64a806303ce08b409d812f060244c2092c08f004237e4294408f824a023c0058143196104960928359029e023c01086250c3219941c9814102560cac20c8437083e1b241d98d3e883f19946f88d47074a0c1453c441980c6189430c832b0b3208ca1d9cde9231e20c21c9c12506b2053c010800b0cd2198c3328ca907660e4c49a8af10546273413b841583ce0e121c9c00b072614ca1d9c00b195232e466085ff0df90e160318599045d053e0478021136e018c3128619070a04dc092814f200e097c0958141065608b40ee8a730e1e1f2c36b83b30d9234fc8c78d8c876737c46a383051b19053e0058cb9029e33021c2cdf90041096e01883ee84af117c34d4125811e002c0a18ca4811f04946fa80211b92023c12b84e10b7a35dc6ec800b196219a433386630cc219942ff85f917462cdc62683af02a2379420c88ec84af35dc3338663082a117c2a68df709c6150c12acc430d062dea092c08f0042018c00586610cca049465c8ddb1afa373c40183a906b2012c0618aff15f220241c98e070bae177457d815915ed093e0f3820e824b0084047824f024a096c1ac825504ae0e1433180b3016a43821c2c25700c601cc33184d7098e082212dc5ff1b8637546b783a90bf219d45d542578e2210ec1ac8ddf1afe0ea435b42558cce198c3308665009a012c50680512226115c44d889d082e2262092c021011e19a412786a3136e018c3338415017202d422f86ad0e22012c05686c30d8a1f6c3e586e10e1a1d545bf812500e608bc20781e708a21d0a092c0630b0a0492127c00b1952093c1c98384811f023c6fa80211b92095427085bd001632c40658d7700c6427436d408f811e002c65c80cb004209546e78137136e0d5c056825701961b0c3ed870d22f229ca12bcdcf001632e403181dd03c208bc6cc804f02b1023e01089b7011e095412b813707660d5c05683590196018c36187db0e1a0ad412f825b14e607740f0822f02b2013c2de8da0876704dc0658663077602b436086c50fb21f2c3b6875506ae17d482380630802100c03980511b950d5e06582bc84af) (q (ReplayFast.packedGroup 6 0x2cde2fc82b0966306c40708120965f42bc0894b2985960dec17c4b258a2a027c0d34b238aa215d2590c47509252c7e3cf8574963303fc17c4b178a1619c2585c48309f52c1606d816a95f31bfc3d943f18cc619c21f3c3e7003e0fc2578c05708960ef41f44ad98df60b82561c2cd1fed2afe3bc879f0ae6181c2484ab188fa128a547c20705f92a2e08e865509752a0e3bd849094f30b2c17d4a7387c2160a503c55f0b952816283842b09f1273628489cb82c613ea4d2c5630ac200ca0ebc3750ce1073e0eb81cf018106060788180933f0b0c1b049938aa6171a4c1c47709d124e603e893892fb19bc228495b8a0e13fa091c1230b211bc60e186f1010d24ee02b80a2926b380486583bd1fc9249e872875291fb0fec47e806a91ff00fc476811504a21ad2476c17d010d239631a8631042123062b285ca9157143c0d3489d807a10141fd889b91fa01a244cc04b0145225e0d880e102d513ce27984809113021c37881c4910b039c166816a90ff032c427c0511fb521362c0840b07d5210624185030a5613e241fc4b9024120c60218445011520260278807882201ca0acc159044508d62b682349007144c33847ff84e619c23f0c0790516421212ec07905160d6412e47db8a1a11420a6c309029a418c11047d98e360fa2272c78909c91f4623b84e48f970e9c1c947c983be443482e82208f830b2c17b419d833a09a23dfc037081211143dec06921d202223ddc44508d91ebe1cf83a106ee1eba3dcc28d1b291ed61d087af85a63fda3d6c1bb1fd517be2f885ef0f5315942e847a3876e0fe23d0c5e901811e6e0e280890de343943784799808a0b7c07947978e360fb23cac45f0be11e362af85d08eff1b4435c4775a1f607123b4c2c306b91d9e22280888ec700c4108475f81660e823aec62f0ce11d5681e907e8ea310f4236474f860243da3a5c6950e4d1c36386870e8e930edc1fd474780aa031413a8745832a02823a1c58107d91cd606b86b90d6a261409b810f02aa1cbe180835307351c4604387110d71065e0ca81970ce11c6e1e083bf0c591c66033905f1b191c4687780668e1b440441d432fa2fa20ea193c3270c3e0cba1a5c0630695049e03a81268403040c100470980f229ca367c0d50d9d1c1e03a912c8a6701d4843400b801614ca0aac07702a9022e03a808a84b301e412c415780ee055a0adc07702b5021e03a8086883b01ec20e441b80f6106a044c0750111108603d84208e071f443c646ff8fa21e82348c7cb0d211b463e586d08c231f6430846fd8fb21d7237dc74b0e5d1bd63a5871a8ddb1d2c38446eb8e961bb2370c79b0efd1b7e3cd87688db71e6c37546d98f7e1ed236bc7bf0f591b4e3df87668d931efc3d146958fc21a52363c7e10f5d1b163f087a88d871d243de46c18e921e6235bc7490ee91ab63cb87ba8d471ee43ca46a18f721bd233ac7db0ce91a763ed874e8d331f6c37d460d8f92183234ac7c10c19005635080148d231a6400a46758d2a0052308c691002910ce0408432815301f405440a580fa029217dc63505f50bf631a82fc845b018c1164435810210d221cc0810871173633085cc8463018c118422f80c608ba119c06304650dae332836a89f7198c27d45d18cc2174227ec66309f913fe33184fe89f3198c27c412180c20482051c07d0145028603e80a0814f01f405345838c62160a251c6330945173e33085ce8b9719842e5407380be01ca17cc63505f10bfe31a82fe85ef18d417b43718cca0dc21b4c66506d1120603f848082db01fc0b6416b80fe05aa0b8c07f02e114063318500811f104c04745f78c6a3fba2f5c04f1fb9178e0058cc08b17002c65e4587801632e2294c00b196913860058cac8877002c65444378016329220cc00b19410fde0058c908767002c64643b1801632521cbc00b19610e4e8a88066871f01dc06a817702a908d62b58032833f44cc135819d8e5606163df871882e7067c337819c82df0a141d482aa829b0c246c6408f8042296c0108665011e0e7209dc7490ec5023e33280210c321894047832d015b06dc1cf408f8602023c3328021073e02cc05d80b7209e41b433486670c4a188431180ad029a012c52a8073027607c40d080eb0066028c1eb8450829b1994010839f01660ad483686690cce19840d1827d222204ec42791130d1222ca056c301011e0084332839f0376002c33186610a6602b209bc7d90dbd023e0a3800b1942329414485bd011e3302056c93b16f9023682882288043002c33486110c4a1864332802102960854046813706561cd40568cb91bea376c6f48d3f231e017c1d28a79029a373c129838f04f609dc893804b0186079c17c823100e61694108414d8c4a18640108215026e0cac04680ad1a7e376c6fa8de9074a05bc6db40ad8042052c3128619042a04dc1958735011a01fc00586630cca01ec05681a9212a41d40b98175030a00b4011814d229632c46ec8ce31a1e032401f83931b9216f413184e1010e1ae406082350f96117c2c28755216a37da1c9c14d1b5e04dc0a68de5011a376411e80210296452c1838663015a06a484a86250c3208541958735072e249c20b8920871f19944e089bf070e271a0a6c021042a04dc05681a90c4a1864195814d0cc6199403f8173029f008c1c7414d8042052c3128619042a04dc1958735015a) (ReplayFast.packedGroup 6 0x149c6f0900f046e1fc47174de18bea02f402f85850bb217c471d4843880e062c02f865f011a018471284ad087a10046f0884300be0c3405e846f0eda1e4464e903d0a4638dc03a84df1b0238326f0c18b00be101c04682eb8a860baa421c5f50b7120e61298fc4905f1e0437d82e88317017c0c584a1080e38c20c5c08d080220e402f8519080e38c409c8e5b0a86153402f84e100c2391425687e5105e19c40c584c91c9e210c06b81110cfa377e36e86c10a4d20e6200808d080e017c2708027002e127c1f487e50a0e3784224850d1c623a0c72784e3027220e42a18e5a892b035c24a4dcb8a8612b44174d9d85d2212e684857a8f9308ec3e448378a1a0fa2419c37502d51a9611b8d9c8877017c352843a8fcb009c00b86330c620fb2046c407011a017c3f2813f1d091fc605882bc8fcb023440684071b52018c030805f0a8e04fc26684e11cd6391465586710316393c06b87e5051239ca3f2c40300be3a042008027002e0fa421e87e700c639ac3a18e6703be018472280b1207a44543b683f508de403c2fa8237057a39e2352c0bd00c6017c01390d1011f023c2c345ef8eea4432046c407011912560bc8df6811b36a402f8e39011a130c3f584a500c638b40308e2519160ecc20080bb004e005c1868dc9097a0fb425984b70afa18b46f88b2f194238cc1808e2706ce0e8a186c05f00c638b40588291050638ec8ac8e2e811b017c718808d05d70514714408d80be018c7168e3900c238942008027002e372c26c84cd1b92100c1f687430afa38ac0ef82eb1c761634148830d0b3e194c6ef8e3306121f9404642eb80be322c03085470766372426684010ce21d0c7158027002e0fb42be840309b2389471880bd004612541fa830d0b420bac24684f10bdd125641a867d106d0c36425882b106612a425784950d4a196a175c05f00c638b464583b3016216842cb862d05d60c3415e8e331c5e0ea411b87f09b97017c6e58e389bfb1d5c8618ff11b2a00240884da98a7e20326b2c6351b511d0e01380170e85062e05d8023002e062c6b28373021537e62c08271041d37de03a803701121ae435a90ef130a40f4033821b021d1dfe0be877e9beb113c3ff4df38856172a6f8c309051e2cba6f6c09f08b137a61bb839e9bcb0eec20d4de18176008c0b68d6f203d0bae17583509bbf02ec1d04ddb83f244ca6eccdd51c5238340bc8e269bab3754709817b1c9137560be81771c211dfe044877f01e91f9e02f807500f61f9c70e844b1d051fa688a84bd0fd123f614882831d0e17f473c40058026001447e4db386ee36ca6e8c43d07dd373e2a885729b9702f405d853a9b93101c02f84031c69371e35b8dc388d61a2c2364dbf8dc23ffa44ec3b711392c8e56c8b229b7741841564db7858207e42a88b230c92416a422c69d07a5203640688450d1e206a406c6810d062032592c37d164936ce2848163034136be1b986709b530dec7e647838a1219c2258c4b10f0612426d2c23f04763dda66ac66d19a9368600e822c84331abc3ab82189b3b0a0c8074d998d26088a6c8c6270c5607c26c4c2910445361605a85f29b03112c6bfc3bd086535f60668d7b8a92076a6bbc3a720f535d61438d948dcf07bc11646bd86b2098c37381550006003c35e46e78dce1b9438986bb0e1200140434d71814202946b7c3771f99056e271815a8d7b0a0435e4d6d878a18b26b5c2890451359e06180729acb062c5824d4f88ba17241e28434839f073c6a7478b8db21e2a6b1c6c70e4d1f5e37d87d70cb53586031822f005603026aec2c702a2401223dc47b1aaf19543164d55879a12643be87810d921bec2bc860905c9354e1e68cdf8aa615ca301c6030c0a337a6a7c50f0a992ca61a48b289a970f2c2b946df8dbe1e9207ec2d101fa0bf26a3c5530f3a1b1c2e04d4386fa027c13d41258036049269fc1f7054609b269dc05701511ea604087a89a6f154c2ba8ad995b21e9a699c3051edd34be0fb857a9a5b110421f8eaa9a533ed479e83071f3534862868ce89a3b0f3c306c60d1a371b842484d178a2a115268aceff1dee05e474e4cc999921cb2687c5751a131b243954d0585820b8a67ecefb02f23a52679c26504c23b82678c0b9016e020403f8cc10a7613f2676cec904c63de2674c08100fa1152671c5530ae92126343867d10913366040807f0a0a336266fc49305c6337637d878099b311f427f48558b2618b240cc8190d06215266ac8e504f91cee36c873a99a31b242b94cb583ee2c8a658ccb519623c040bd8ec0999b1cdc3994cb5996a3d22664c6e109253306040807f197b120c27f4cb9806e01a48748532996b3be40be8eb8996305dc0bc8e9e92ef417c087496780ae02924acc97712ce0f2c4ac4cad80f20a048a64ca98a9214ea652c3bb0b1a0ffa650c0d72229327603d903c9933040c17f4c95819a06b40604c91819a32360d780c0989b1a146264c8998a2322433f868317513226642868d1759320660e868316d93146342867d189b1a245d549cb8906272a623c5530af13116220843f1d411c5620383fc8d7b098c35e46c38d861c5235ec0870d7a26a260fc6e50d7602225f4c0d702a92f0e06980d71d212e8e073901e96ff098c0f289a896fb01740194b7b8ace194c3164b71813209ea5b5c28103c2098412c4b3f816a2cee117801d00e5)))) (q (q (ReplayFast.packedGroup 6 0x88241ec45f037614e241bc1e51ad520d602c810a90670f3c62348298c8e18f43218c7c8fff1ffc5e885d517a51ffe2ec85d7179d1fee1e783cd12ad1c4601b87108fef017c0618fea8feb030c44c47f190d621c41e7886c8fdf140c3f6c47d09f51fae316871b0fcf15a401943b9877210fc20d47e5851e0c0c41e47e388b613d429c47438e861f8c43381f910e11f8e0fa81f710f91d0e42b886103f6216237cc50f1f9d149e30d86130c42189c0ffc1ef045d072e02b80a0811b16346c44015802a203200bc17d1c49005600a84070fce149c0468401106e1f9429f806100be0fdc0138017028a13342618e3d07da0fa43a18571087a38fc0e587ed1c85072e02f806100c639040ef8283046e1f8c02f806100c6390411b81df008a02c400b86b50dde1be43b68de103fe11bc707825f054e02840ba81ca8fc7424411183f50fed149e20385268d4b144425145fb8c2a183c25d43f3830e028a186c4770921056601f8dc88277077c35240ef8cbe16e200ac4010fde005441b880c802b1f8c3f78015010610043f58027002e11541f44015811a1f9c20387ef0fc61fec20087e500c6017c00a8e711c2e36a403d8e0701de0c3473440ef8802381c02f8063028a395c3f280bb01de0a1473686710ffe0e7a077c4010fca034c031805f20f242c40e481c506020ea40bb8e6d1c9637dc3384015811a1f9c20387ef0fc61fec20087e5028a034c02f8027002e2034266883707d2115400a8e5f027601ec1dd8743061a0fd472a8e59008a077c11b828302b1005620087ef004e005c40684cd07d210f420387e3106e115429f87fb0fca017c00a80ef07e601ec03b8e53106619c21f9c5fb0d3d03be20387ef0fc61fec20087e501de01ec10fd079083e1a7a077c05f061a39f200ac08d01a61fbc40684c309b210040138017099a0fa421e87f107e614fc05588290dba1bdc08a81c50436087c00a80ef0fe920a621e853f0d6e11bc342867f10a11fc629f883502221b7435b868508dd04ee2008027002e0fa421e80d3017a017c72f807b07761d0c72a804503be00543ad813b194a0ffc20e8e610b0a16ec2f947e38fc6005c20087ef004e0fa43f5c4cd10191f8e3f78027017a4344203843d0892112c3f187eb0fe2023420087ef0fca101c3f38145007e02ec058805f0046197c33882b504be0df41bc837501160d440b586b90602261447f88288fe3101c031805f1c2e36a43f885f50bfa1a7c1488e228fd7017c03c80751c311f8e3f7844b0802101c031805f108601d470b8e1b1b521fac26687431c2a08dc3f148438fde112c21e84070fce0514046805f10863964709803f00be018c72b828301a610044f9812713ea099c7138e5490871fbc225843d080e1f9c0a2808d01a602ec031805f0046210c70b8e1b1b520a0c88a9079095a071471081751baa23f627a816c9087023401f8da91b9120a66c68e488fff19b4058801706ea35c23fec20b0b051fee05d904b00411fbe02f84070ff61ffc3f3814519f21ff442187ef0506023405d80b10046005c2018da9105207140ba81770142394412f816b06a639d40f2882b93521c4c656482980be20a483c47fd880e1fbc02f87fb0ffe0a0c3f3814519f2023403a817d20f2382a3fdc7fb0fe11bc60be86f08ff7017c203808d0bfa1fec3f780d308061ff4414c0791ce91ff614880bb00be42c4180830907423a223fdc4031d191fbe031805f080639ba3f6c0b10fe219c42d082b506fa0de43fd87fd01e21fb41fa87ee8ffb20a41fa882a8ff71fec1fa87fc8fd3123431647e7811a1004030805f002e00942038e4501a6100c7408e29095a1fa473c87e7007e011470e8df91ccd1f9e708843d0fce017c2038401011a018472280d308063a0471484ad0fd239e471586d513ea43946f880631cd602c471687431cce077c33a83bb1d06112c70e808b222a097c47e82ba9c5b017c0308e4501a602ec058848f01ea05d426681da9c23017c2038401011a018472280d308063a0471586d513ea37c4013801707d20fac24785811cce011407a8175099a3f8a3f3ce2b0daa27d4203805f08063a0404680611c8a034c200807500021f9c70e843d1c211fa602f80611c8a018c7358027002e0a0c88a87e90fce10f41f44e299be2101c02f8e289c5737c4203805f011a018472280d322da38a674285491019381e0138017089e381a708c0b1004e005c05183e902ea3842713c017004a1d0c2c08211091e0b7407b4e2584ce021a70fc48f07d1384624780f49c1736a40e24e07893e0fa2701c50708a937de05d8363073537c604680ed00c2017c0a44833817602c40118017031e20cc0504de182fa02226e5c07903ca19d241bc027002e142c41b4dc982fa1e6a3bfc03f0efd33e602f84031cb9210e2018e1e8fff100c73d408d880e023402f87ff105b100c74047ff811a04fc6e4452780c2017c2018e468017146405e80bb00c2017c01380230c46186433183f721a2408425d84ad001620b2175c30919f1062e133808a811b1004013801705d60fa4250818b011a018402f84cd097a05142038e251b9638a2175c18b027e0baa186c0b10ffe0ad2175c08d0316018402f84071c4a12b442182eb00be37842c08e2b061a10f4293869f8d3e11ba6f0c07500f638342258e368a4f17d402f80631c5a077c18681bd0d82) (ReplayFast.packedGroup 6 0x3fdc15f82d30ef6021436f8c6115ae270c171872d0db615140c149c3866e26723bdcc0517f23f3c0fd872b0e5a1b243708c4716420f345f184c5176d1d961d68413114629247fd80f102ea38543b280850dbe060463b83c9179a13547144765980a2fe40fd8b611cfa1a3c21a8bf30062007c1de810b04263c241e684d5176d0eb64518a4901e227541d6866f0a0613bc7fb82bf05a61d9434089ff13861dec171872b0d9220cc3c2c1f911f51dee19b88fa8ecb282c4e383cf0eca1dae1718f6f0e591d9619b8902875b228c52484131ff627540788175075a1a0c4ee83cf0d063854451866513c639f43ae8435003e0f0c1de810b09f63c6c1b186771e310eb670a88a313aa03c40ba86651436282c3ae83cf13ca39f421a801f07860ef408584fb02960d8c78c83ad0f09060607884470eca1dac3bd86eb092e0604239814b09f527564f7868313a93fee344867d20522d840428b990dbf07ec1e786de9493228c5248fef8ffa3fae73e84348ffb00c400f87fc9cfb02d473e4fe38aae17742e04a499146104c7f1855314920f3c7f58085088e1d9437f85729fd726f434189b0949329243418a2a9fc728d43418a6a9fbb18543384c1b8cfa306a46cc68111b13f66471868111a92fbe5f7868118013f5637d82e69f9b3f3c3408ab31f9a27a27e7c9ef15723f360fd82c105cd3eae5f5868117f139f615a8e2c8ffb0f141de87fc96e3160c2d783e891470dd43328b71114639f43ae84ef06da3fdc16c82d3074202cc05f8435003e028c13e85ad042139f66fb8b711cda228c73e4dc98d0e372273ece5f1caa39f43188fab01e23f0e7808e338d1238ca7d5cfc31dee3f343418b97079e3eac0fc89529f9b31dc1e78fab03f226ba7e1c6890cfa2d845cc83cf1f363eae4198f798f4a1e9c37d86e11ef20b9a7cdc1f912a93de630584969edf1b8424c4f498c7a2de236fc8330dbe111a79ec33712a531ae6358e0f8d0e383a780c8f51df31a0c45b4ef796be1a0c6024e7d8a06075a70ac48b02d213ea5e8c3cf1ffd228e28481631c291136226863103ae14343c7c5ad1cbd11365b88bd106ea1e3c226827d10fa3bda3c7cb7106ea1994209875d03ae395472f8df71cea185c1b7814b1c6a260c1e3878f09ae116437580830302228c341868911e9228e45783cd11452f461ba83690c2e075c286844d1cbe09f42d68e7c96e30dd43328081084a141c3ae8bd102ce2dc472f4ef78f6a02fc0d990cb1ff60f723dac16d0f6939f61b4836d05b239f41084ee197063f0c5bc4ec185a60e641b44b7186ea15340eb86170c1e0da45b8806100c60e840a2832c96e334045b880c09d731a3c340881c83af19940eb464d8c9a167a746c6ff188d3a2605f83a09cfb006c00f816d017e432a2c5c51506fa199433886310c5e027c2098e5f126a162c21183c708160fb402d81a5029638d473ace710d0619f45c04e7197061a2462b473d8e7a0d82737cc0f09b237da703c95d0d1e25026fbcc6f0d0637da637cb6f0d123072606ce071819298e53a8a630cfe299a53ac6810d1629d2342c6850d1a1a243478c6e8d0b39bc3438685171539be5d4868b171939b687686832255397e72f8e618d0e1a2433e8b8e9cbf395c3418e5d8d1e31ca72bcbad0d022e32635cba50d1e31aa72ace551b131a246c44e5594ee1a0c51d4e538db2264a1eec01f042102f61ee858a804f009c05e90ca9ca3125c725c6e10f4939260d880e102d9391e3e787290ef20b8c30584929c83197c72d4e3f87320caa71ec341066a24c271dcf5f0a863eaa71cc5d70bba319271bc03305b6121e243862c9c6b11dc4c1900b092138ce33e88b89c5f0d041a189a69c5b11742ff4e2b8c5e3222714ce290d061a3c6304e299732389e3408b849c4b1a0c3448b409bdb36646f6868314cd1f564cf87d52265303e71286830d1e303a712cb650d022dba527ca4f0d0628b2711c7030f66171a705ce230d1a1a3c7054e239c461a0433f8b8a9c472eac3458b8e9c432de43408b729c3337b453386831465385e1e68ffe97132e245d3c68322712e265d38b889c2b13ec30a866303ad2e9e3408ba69c270ce46824e1196561a0c5794e0f8d122e22705cc710d062e2a3c2c0f109321e140bf482f905e1262703c68f1bf32dbc6fbc67d16d937c633e8b989bdb1a3c3408a3c9bc3036c0854dd58bfe16842f94c0d981a19f46074dc98cfa23726d4c6310ce136960d481da9b3328ec6c4c67d14791af614286bc909b01744264cf3837220fa676ccf319d935d603a8d74829b0a3c0a64d718c520dc23fbc07d0fed062e020818a9ad709046d2447b8c6611ea654c1af195123b601f88ec8e130a2c3844b19851a4412383c0370e0d1f8e0da87e2939706d447e49b786f62c623a7c03f1bc1162e28a8dec887706ec1d044198a12272a1d1c6630cca05c4017866120e602fc86581b30041002e3328661004602ec81089b700c2017c1fb83b101ae009c33180bd219610ec03184190506002c2c5853d094a00843a783a291330b3444c4d678b2a149a594c0ff165133e60258d6689e706d42794cad8b1a2182652c16317a313ec5e7c62b1fed0e4e3478392935307ec135489986e60da243ec02d00360842435d0f1000200344c54745818a1d12002c0050449219e027914e82df09840b74861800a3662421c1df0472)) (q (ReplayFast.packedGroup 6 0x2f22464ca61148e118c52046e9987e2f942318bc08a2f31b4600846317a51136736802782fe1994013862f089a145c28681d70925145e0bf844d004e18bc3328e01087202fc017849306ea075c28787b4889b009c317818302fe104c28b82e7089a16b437448bf866e0b82374cfd90aa616c43a185750f4a1b8445f86810dd122fe46988bf0b1711dc1e684908a2f009c317817f1c0210e405f8031003e16b41088e7d06ea075c28b827d03222322173c6651add084e28a844c804f05fc01382e702fe27bc72f4027830605fc2c58e5f042614342a68e7d004d084e72f84390062007c1de82131caa293c55f86830cca3be44f18ef713e22e5a55fc665180a31dc50d89f111e9293e344867d0cca3f0c4f28b61173227c61bb850f079e07ec6c986708b17060c0bf8e7508ee3f0c2c589f11dee19dc524cc770d062e5a4f8c67d0d122e6433b8b6093df18c41ba81d70a1e14345df4027804e02048658935003e03140e780a093c301741f648c98f5e0db2375c3cf157d19de1e786770efa12420c1cbcd030605fc3328e6d1712124e73e89ef1c01060e5e6817f03060b9e3fe8e7d2195060e5c98bcd03062e9c078817f0cca104c24986830d020b9c28688c901e22e5c4f181fb14910b9e7148e5f13b6154c0fd8a4f05cd124e5c98bcd03062e9c0bf866502ea124c73e90cb006200bc00f8213021627bc37548c993c21532375c0f11c521bac0fd8f0b0a8227c45c746eb93ca1a3c501449381e239d472f8c77143611dc28681fb0a9a06fc46484928dbf39f47004183974e05fc32c8bcd0dbe03c473a8e5f08ee14342a681bf09261e043758183010639f449a46df8d1219f407881750826380421c80b5006200bc00f87fd014e084c085902916c2021436f8e9503ea26725e6c17502fe0dd42268bbf9c0210e405f802f0f6927862868e7d0eba432c4f08934976f0b4c7fb8ec102d92e9e0ba817f0cca2e4c2268e551c3227be73e89ee972705d40bf8e01087202fc0178e7d15b30dd43da49efa19624d4286854d0eba278600f87448f6b05b43da836c9207303c6fb84d5177e1a0c5a248b39c6623d2457c4750d2922b60788f79188d228e3448b6090f707e448146c788ea33220bfc17f1cdd060616082e082ff0604283817f084a0204363854d10f616b40e888a3115a19f440a80c0915b206c06048a38d121a0c42880c090f703346ea47b38ca60cb2363c78f02fd0eb66648d0482ff060428388a302fe0eb43d988af1c662784363887a8f670604283817f075a0eac344868309b223d21d5c7b3075622b23d9c6830d1e2372363c1fb1166104c671879d0d8e22dc45c85a71fc622c2374c5530b4e15d446b879d0d8e3f8a0bfc17f0db61ba45d284d917111ba65d384d91cd905fe4518181118a141c0bf86e90aa603c43d989ef03f6343c1734a4f8e561b643648c47079a293c3408fe3170e16a45a442e785ce182c2498e4b0ae9293e395872d0d921b846238b21079a38842628b509493397c2a681bf1192126424983cd08ea2d3c25f8b7691931df43c086c90dd6232462349ef8cca0d4c4f1875d1fc21a0426c89da8f671a0c34787b303f627bc26c89f183f626641a082e90e561b246238cb5079a319c2d48bc693df1a0c72f89ef068226ba4f7cd5509ae2f623d9ca1b1406135448189e7068207e46aa46e98dd22e643408b9709b22e12374c6831c52136463b417f81e21a2433e8b9902fe27940fd855301e2343c70982e9068a24c20bfc5530cfa1a2432c8507084a27940fd817f0dfe15d20bfc2d30aa6020420986e90f6617042e98e5f103615342ff81bf192a05fc0a583709193060c1e3808308b1231672a84d91c31229e160833505c11d96160833503f60b8233bc55319a106063b281810cee232434188a68cef060433b85ad1bed19de0c08a4f0cee23124eac5d30bfd238e02a80a88cef1a0c3b288a30cca37dc60789d71cfa2d4c5b38503086a02140fd875d0062007c1e180a9042613ec76683630cee3b22462c18111462294527876517ba30744f88c15010a07ec60a8bdd181e39f421a8031003e0ef405482131d960f2c26a8bbe914b19646fb467381960ad20c0c765030219cc441c8f10d0622ca339c8a31fde228c3b28181110627544f08413114a231434188af0aa607ec1e78e7d106610d43ce8031003e0ef436382131f0e19cc2e048c5914a23d447188b903f60f3c347883311ba1e9426086e11ffe233a452c8c50d0622924f0c8790d0621a24eac7651c65270e19c8ad91065220e441868310f51d9628483ad86ee32920c0c3ad030216b4736418191460eb451c80f102ea104c36d876513c202144e1868317122e4c28183cf0301270e63a83cf0302140c5c4476591462fbc4ea8bf51802140c3b2477b878635b236dc6591cd90eb64518fef149203c445184131ff60eb436d86810ef619bc28184ef1fee0afc16989c3010a1b7c62f8acf13de0b8c39586d91fc6169c62c49ef866e263a4e1c68117e23eac5598fcd0aa607ec322872b0e4e1a543648475188e2f7c1e684c517611dee4518a490db61a0c1d684131ff603c40ba877b010a1b7c0c083c91c522e5c26a8b4a8ef71a0c5ad876583f6385445186651dee39f43ae84350062007c1e1810b042613ec78583630cee3c1a36dc3ad0826228c5248ffb01e21d94337850309de) (q (ReplayFast.packedGroup 6 0x3072601cb5116c20f245b74c018caa40625fcc09f1a2d2fbe07f82fe97c318ac1944a8b95161372540c38707122a025ebcf8d1ad639e254acaed071a2a52526c979068229325e6c389070e2a325dbc1b9064d2e365eb84631805037e06e80df0c592d5e330867094cb2fbc53b4a418a2a115a512c91b1c7a25523c7ca250f1e168c72f478f944a157c2e8845d0f1e17c24cbc997171a0d144a44a3194ca24441a38a3284bb079412e4a2b80c202ec1cf8326940724145014a258c6228761be86611269280e5e68a2514760cec48c49358a1e19c204ac09504f52416600890488473fa449a84231fd9212e42582e093b3154c6a5471184ce1c424e6c6411869270e55288238d062b9a3b2c1fb03f22402175ce671e4a3db47bb82eb1ef5130620b8be086730ce426684c4802b005441144198f9e196a19cc4c10cb239b420c82d3059a185c15f84c10aa6317c34482e7139a1d944e184770672270454981fb1405270e4ec8a9916ae07ec4e147659462287451584770c7e347220cc4c10cb239b426086890982106433e89e488331d942608c5f08322fe426286590a1e0ddc33e8e751caa38540fd8a41078e0f342288b5113e23dbc5db90c088331a2431a82e706ee106470ac6590cfa39d470a8b608833131420c867d16f22d84640c4750ced317e45284c08673154c19c476598a213062608f0b0ec92ed61e78bb48ecb185c17382d3059a27346408e550eca39d47e781fb1482284e1e78ef68ecb284c5ff8c4f15be2e941e78764939b0b4c31584c506ee058c4e6852f18bd3e1e34189e68ecb1d9466eccdd06192f3e5eb8683169913065e784c11cda2f3c7e684c11fc6131420c83771f0e39d470a868316bd3f8e5e784c11bed106629584189fb345242374fcd979e13047368fcd1f9f278c3418a1a9f9b2fe46fb86651aca39d472a81fb1ede29041e68fcb97b23eae3418b4e948329041864f6f897e1312260c4c109892f3e5e78f0b1edd3e1e62b8e1518093dbe1bb8df717f239d47368e151ded3cf60fb89ae979f3c2c5e74bb786ee05745db4bcf9cda0ddc3328bcf1aca2fe473a8f071caa1a0c4f18b7703f614847fb814b09ce1e2437f8ce28c8b190c3228ac4979f199450d8c3d183a11d46b28a7703f63cf45ec83cd179d3cf626b84c49e3302d429e4f0b898a0ddc28786650eb92ed61e68bb49e130f346974dbf9b7e1cb2783c47708f2301a3c5c78b1f8d1d2e3a582e08fcf0a3488345678ace1f9a19cc63f067138e653080329adb01741f58c718062083a5fcc37702c63fda457c8af0f3913162628e5e971345242354a03879e20cc725830c90570a04415433985820ce434a87cd0cb521ee0fd887a914f392c41944c59baa38a4264862f06ee199440184c48e97342462344e583f607dc48844c5a022280c2628377114e2e246078d6d04aa11dc20b84e505a63852272c5531c3209543a5868316e62a6c29084e48e971d2c5c74bb1879e0f345d84bcf892229067258c46898b18bc1bb866510061a3c3408a03181e229c8088b8316c228f45c489e508c60f3c20b855303f62d442bc84c514821e72353c6a70f39299e20b8f8494070ddc3328bf8914f13245e744e59e0e13923a5cc431406154c56a8c2f14ce07ec16084790c961d2c45349db9c72276c6384f078582192c381487b90f626f25fcc5150eb927ee2ee89fa979f058c1bb8bcf0a12058c1bb89cd09fe2edc5fc4ef984d63b8637a87a69d9b08742c84ec188b614d2745c031091938d624b8e4b19bd38be0fd81809c2b105c1e78e3502963fda709ce4b0af5375672f8d6f8b5a382a6b6cb590d062fca6aac3351291346e23a860c999302d429d4485890a080a652c45f0a69325622d8e0098eb121431648bf858207d445f4bbb88ce118c5dd4c6d828a445a4edc5d518cd23ee63689db055223ea636c2a7054a252262fc3a106d9316e22d8434987f0f247ff46d38da61df2616c4171c6930a600e803107d12416482833d067e241a482c905068e287260acc01179b2f3419a8f3c98030d0c1a28339123d265e1a18341132d2fe622d853a97eb2f4c1b44bf18c7218fc31d8adc97df28f41a3891a97cb01fc1b64bdd816a14d25e9c2d905b600ca5e6c92f06822a925e4c68d153503d607a905903892f061a88148977f18c433282d90ac618b25dbc1bb06d92ece31882e6974f052c2744b9380a6028255fce2f174927c601384d313e11e160fd878494c3194c2b4862c8a3b148428e8c2c949f0d1c4874a4785a62edc06d8ff69483402477049f19192009a4f7c62906d125861a1834512a9240e7e5865a91b30d1c00a48d396c202144f248c9899a397a441c50508fa017402c84a2804f220c2d380270992240c464868318320fd460448c996d20fd45b148ad8c5e1994169864f0c59220e0138df68dd30b4c1b8451788ea0f346a98d1b0f49124e1e788ac889b11d4611421383f607e447b4191879e38d20c1c19104f905fe116859e804f05fc109844d0cca124c109844d0c5e009c0c181d70a1e220a109c44d0b5a05fc013844d0c5e060c109851711b20b9c36f45178c5e23c417385b10a2d084e0bf8027089a18bc0eb82131c0210e405a8031003e0ef410885b100e6145c37488c911a627bc4b085210a3a132461449619f0e3a2c0fc840712c127be1e783cd1765234e62d8bf508c6) (ReplayFast.packedGroup 6 0x23c1e385291fd210ac33e83f79caa1a0c4f18b6d15fa24fc1fb8b808a53397c3188661126a0dec68e808f13ce281c29488290f1a2fc60ea817309ea15325e6d071004219c2533c6791ef524fe51d81f512a5099e7ce8f7104ce3b62414c55f0f1a160c02d88288fc7020449f41d386f603fc0e981a68a7314e43f1836b83760daa414c82916e126fe1c48387137d247e51e895513ca07d448f4a658906355a50ac671142a068a522c5e70b9928ae129835c940f017481183e88ecf010c3b345298f1a281c2944a11859a0be2503c5e91c5a281a4f3c55f139b17f42e644c18366407a1d9cc23098230e2005c00b0346069c03f83b301b6446402d8021127f0ef4019493188721584414c3bd0b051fe600e803116e11d1e06981108c8b157c2e685d10bd214a63fe8432890b246c33e8918886f031c78544058b7a09621fbccdd22650ece018802d0cc6407c83280bf042b43440104195878610ca047ce5f099a023a04dc631126218c423d8484811f36040478cf90bea18c472f809b05ba0dec49a80ff0a5207541d980470a1e14fc0ba81a1042a0fdc20180d308e203cc4fa876e8137023c2d0809b0666280c20285830c52158c6008194880b18c404785a11cbe026c0ea8a03066628ac287843700fa015410580310ac6079c202854d098612cc05284511fda116c2e68a110a7912ce0598f18880b143c33189350e8e153429581959fc6258204dce5f0a1e10dc04785a10c6210142c1854f0c4215842b1855f126a063c0cc8195013612cc322867d0d062d7c5c08b4f14762bf45cf8b6d07920b0c32084770c1919164be8fed0a9912ce2a68fed08a212cc50d89af14ee30745ec8c0501fa07d41e48f74896739b473a8e550d1227944aa8b61180607d45334405886e015410580310965067e41489cc813718a4313850f0a7e01f40ba84fb09fe14b42958435013619143fc803301d604cc08c8231033e286c4d78a7701fa07d47b8419f873a33e40418bf1033e279c32d8a450f9e1cdc7fd8405147a07d44aa4405927e39cc7d1840514c91916314862719f201f4041867d002a00cc075813302320e741188645033e29145e68a3b12a607d44f14a459cfe3e442f78f628c330ca409983308967397c2878437011e168467c863100aa082c016856303d2291430c86690e8e153425980550cd2082c01681f3091a404230cc50f126a18642704a4580aa082c01681f30a1e33e40418663126a063c0cc87470a9a14bc2958f6f029204846a5861d0c6e13fc0cf842b0b9a17f47f189e7148a196c4d78c05175a0a8c62f8fa89a97198c0f381e900aa07ac19484f11a953dbe33180550416079c0f481f306a204cc7b7901183d618dc7f18a450cb6403e63e8bd9200b0fd461e4fcd8d063f320cfcfe313ce291432d8a77168203f40cf4a458f9e1ca47fd913314b229bc1fa8a449ff72cd458483f516393f8e341867d1f9b2d3c5cf8fc587ea2dda7b7c61d09e20cc46a5c45120560292600c22f180103f607e8a1a98db12b46504a7196820e0c57349318596355a3c7c42708a1178e1a3833d1261161e2038e5a886f023c2d0863106fa027c21b8e5f0a1e24d433086210cc6160c21c82711edd1136783844d181510de04f837d011e168467c86310ac2160c10382710f1e352c72f850f126a198c21b8c6d09c225847e283f10b0e178c2de867d14e131b6287802f0c330d4430c8c6d02664194816833082bf057c27d4d4b86fa18c43128d4a9f8b38b4700408f811e3606318866506ee352a047c5a1011d2b8632982d70c59296e5e68a5a94f70e1c53d491f947a44cc57f490992820d0c484408f811e097c8a9891e927f0e0c1298ae0923f397c48f84cd15e1247e047825f1cbe17fc28780570c620fc43a2854d08be1e342f9491d926224fc1c1895491b3236448e891e904b20947338d6b1ed933ce52b8abf930e0d045bb4a71957e29c25ebca4f145e0d161a28946976f07d489940fd9906094c5a0408f811e454c07e44b3896612dc0f5448799e6052223dc655090d03f6047805700fa18c42be8581176e2bc41de844b12ce02c405980b501fa43446c08bd708f6280a5ebc47d12ce02cc05a85131f9a0d441198fc509f613345eb4fc58a263f125ebc39f19f214ec25c8bd69f9b259c05980b50162015c03e847b85ae11ec266847d0a2614ec27d8fc5831e19c27b7c3f10bfd0b4616782d1006503f61bd83db01f90b5e16a82d69457018c51543f187e219c25dbcbb70bfd3c2e6c285fe976f023c5db80570c62361405285151cbe0fc433887450a9a385622f85f297af0bac4129036976f15f42e84a118f5a2eda4fcc68313c5279e4f389f907ea2842412c82517ad023e2c0808e8f1f1e3c2e642d785ae00ca46cc389071a24ca1f8d01b0041023e04f837d0c6223640478af1077a144c1f88438949f0d0c52740fd820e03f252dcafd071a2a92056c0ad065128c628f8c22811f0df4318808f0a260404518867082c3058427f4a31804241b452d81a0811f0df413b8057013e33e431883e9006208bc0478d4a81fb03f417e82cf0065265e4cb8a3094cb2c247e28aac91b30df43188e14904b091411b8e6a8ff3214441287f911b2206a4b0ca6512c226bc1a08bac9c7b1a044a441cd834e06940e6901e9c2b19846a5c6711a3b143c72f4a4d949a2db262fcbd90792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ca834c62f0c6a0d445018caaa0cf45242365065a05a09f2831c13106593356018801f19a94186400886f1b25417e88a8dfd20bb00441fc4bb786662edc694505b86de06cc1b44a85870e0e245424e3d8d0638f282cc68110c9415e82590558d1e1a044aa504f81ce05aa825c9490d06266253dc38914f52af655e8b1507062dba58ecb1d158e0e0c5bc5049920e084c4a54bc7a0922d443478bc6a0931a0c3408b4882ab035c35c86b50d76261409b86a11b1a45040aa504780a201ca275c4d909920822224c44909d63ad27a1c01d00620fb2406c4d910193bce1a48a7880330064015821099fb33f47794efb9d763d0c0bd8efa9d7b05ec75e504381021742820c179038940fe25083eca07701fc81cc37506d92b0e03f837315853606017848912b6360427c503786ea3fdc0d980c0a06b109429684f88f1b02043c6502f86ea20a4814c27d018e028a619c67d18653b86199862f0c6a280c08e84c719f20522136c26d1dc215e2811c3cf12152afe33e8b78949f18bc8118a4f068b2afc1a18344949f18bc31a8a57149e28ba811c62f0ac53f9e44e8d3894bb13d47f349ff8cfa25ea4dac91114ba07dc4da476380ba1d8c1f647858f0a27fc0fa898ea03b07e4431501b8aa2416c2b9474da1121d3280cc44b07dd40463178e5ea00b1a0c61e4ecd8c923b32401c63306fa200a7fdc1f9066e0b0469b4fef8b3e1b9c18c862c9fc70f0c27890ca9f8b037c0194fa380a602a2052c0a500650dae0da836a9f3b0874163830a9edf277c5cd825315ed071e2a181c695430a0488342ab954209141554f4791d61a0446b40f581a603d2795c5030a1e05b2047c04b011d085610a83bd00411a9e23b8553079e15cc20b86a69e470e34163835c948b15945224eb79e463adc0bd8f468947144c25148c18bce2302791c17d1d6d3ace0be81771d652f8630e8be0953f2e8457b838d153d3bf60f3831f045928c6324821d14613bd674b8ef502f23bf275bcebf02ee3ada78cc99b123207ec4804a6983ea07dc53448218b7a208276cc45b09ea35fa75ac45b1afd39f626f816c9ce719f44c442aba0c20aaa077c58101dd0ec61d183b09c5b0eec1fd4dbb806e01a21afc2c706bd36060da816a9afb01e403b8eb49acb01e414082612081358e79283031e45355e0bc8041011128ce19d83371465352e446885f043a235a68dc7c70be133761de8c5a99b310ac4ad4ca181e2341263acdbb00d5317e168803301f60be2620c37305f9308e31384fb09fe0f1462d4c0388b610ca0cfc635033d28462a986c9142215d2600c05d0fc5289e1418860944b2894513833706822a9a513ca3d0676289a392c2ad08da1adc3924015807203540bb8157002a01a25f8c3bb07f12fbe2af85cc8fdb14143f646c78d8e34125e6c1c321f601a25dbc30506063caa59bc4ad1f2d29c6161869494cb16347354a41895a1f5a518c2c707060c2a508c1f304ed281e1ba836893cf27bc2e6498b8422083c49fc37905960d2417c4017807e005a48fc287166d220e04f8a4090830dec5f747f783761fda414c37504ed041e28181068ff30dcc50847ef835a35f23efc07720d11f5e10c84071fe20444008800313151b7e03b8ca08cf7013c80944c58a521312295c77d0d9234ba23dc3790ce1082e02d83e881f301fc04084fe814b0b5c23d408f8186029200ad08f0d55002e047800b002a144c10540158a56002c289801506fa023c31880f91cbd147628e8a31188119165388bac8c6f06b40b943f79f2208ec73f400b8c6e14540478459002a023c31b83f70ac614541be863109ba0754005893487ef14541fb4637802a0df404786311a3a14ac31b80f983aa24d445581a3142a198433180f9098202fc70080208c6f13742b1c4c31cbd14ae68e83f7802a18c40eb43f18ac61fe2134c65518e900562d08015066609a472f837b0c6224d431289b684d3397c00a826912c10f8633e896084d319f42618fcc833f0b2c5bd419d84a609a2083c52b161500562d086311cbe14a40478015020e3f947f483d91cfa43446b283f70339041e00a86311cbe3474083837b126a198c36f83f0820f18c472f8529002a041c0cec3e1175a286c4d78a77168203f415181f5033a2eda083ce5f011e067c31b837b020e075445546379cbe0054318852907ef19f44fc8e6d1caa1a0c5cf8afd12a6155c2ee8253176e358c2e1419f93ce0fdc72f80150c62198c49a837b1fde2104294867d033e39b472a8df70d062e7c57e8b770aae0b0c68d43f793ce397c00a86df0c6214a468e867d07ee0dec1f8c6310a520fc45e685fe8a5319941bb8934802b005472f86310cc224d41bd837707c22f6463e84c320090f863448ba1123e18ec3eb40159a3a023c294801504170f8422c40158a52397c32286310cc224d41bd83770cfa005423e86610c62220c10581eb0c6e157c0f481f31caa1a0c5a78b9f15fa19ec1c687df1549005600a8cd90abe1984318858307b60f944fc8e550d062d3c5cf8afd127e190433d838d154a0b5c3efca651f8919ee89987270fbe442c0a587ef0b9a14642e9867a8c8b18c4330893506f61912294c55f1cbe023c29485831fca397c3188661126a1e340f9837b1a3a023c322882913cf19f43418b6d169e0f245af482986f639546fb882f01da2fc2294ce5f0c62198449a837b06ee) (ReplayFast.packedGroup 6 0x3da0a6c6350c5e003c1a88133027e0c0400a803b1a56340c07bc1151fe21abc8cd402780f244da007c0490686003c15981fd025a18d43178a030c6601f4335860f0c2e19b430a832b065a06b434d80f70fde076c83587b509f210bc81a842d004d03de0d681870f5d003e1a18015009218cc31a800f0a7e05341c98d731a16064c0ba809f038a43ec07b4393801e135c00a84070975053600a80650c5e18d40768149029a091c16f8484829b0184007866b002a37142a681b9022e117c0a6400f801e07f600a8dc50bfa05366f78dff051a01e481e40f78c6218cc400886f08020f9c6f3400f8686005401d80490c62184c31786330c6a0acc12f85f5048e265c0078193029a3b8426e840100da1aac35989f50d321adc236843d127617f42e680f70382252c4838945128e253c16f83cf08ea38d207bccf701ee35e2007c6350c5e280c1808997002a091c1a1803b00ca097c0ba800f029206240fe8d490e32347a0fec24700760e4a007c247007618bc3198129023a1374200806d0d521aac84889f50d321f2c68181fd001e1e623e5c301048e00ec0f0883b03fa33fc67b831f0f9634321a1c01503e6096e336827c829b18bc31a885910ba0d0c43140f78c6218d40fe82df001e244c81180f6802b101c0a6801519aa17d412d89cd1592339458c886e9593053400a8cd504b6273431886350bea017410881e719ae17f4677846d0ee22a2e2c68a41a18643bc67a49cd8c6218cc21e89cd00ba0fba4e6cce510de1aa42fe8cdb00f233bc146903c84b7053400a8cd50c6a012433586130c66185412f825b08b232e422084451bf61c1c0ba89cd004d096e318863300ba096a013c43518b610e405f802702d613ea00ac14d19a600dc20380690d661adc12f870702ea32e421e80150c6218cc15985f5088211146cb8d93077a0fbc02d8cfb08e205ec29f8da51a9905362fe814c8327014c085414d84e2101c6c38015056617d46cf8a8b0bde365c2de83bb029a10f4520846c829b18c431983e7029a24ec2d48187032608bc6a68cfb1b0600e406a80691b961aaa2f7c0570c6218cc2f74a8b84e2361c6cf828d080e01e46c9803d159129063b790df08390056203801484b7374465c4015802a0124319863504be096c5208a8b1af23394383817502fa20d46884a8b8c6218d402e821103ce18cc66a83ef087a012412f85f5151620d465c8cc3007201a458cd0770d652a2e318863319aa0fbc21e862f0c6a097c0ba870719b6335c850877121de4404037824119c217f41a88cef06022c62520c6330c6a35a46c98cd30e0e05d40be8cfb0ea3016c08545ef877a406212dc01504e2364c02b80490c6218cc31a85f50bde01a401c8cfb0216027c12d45ef8c6218cc35986b708da10f412dc40b07cd005612f85f5007a17bc12d8271081201a487786b30ee200545218d96802b09c402485f50d6e459c6cd845b002a1d4430989cd1c01005626f84f51a9a18cc31a8069002a1aa467d813700a6042c0ba815701ae04a4691425b84be17bc01e83c7009219ac33686330c6a17d422c825b19a6102466a80690d661adc8b38ceb1482117c5218ce70866137c27a8ccb0346005441a8cc2948710fc2364a418c26173462d846d087e339a12dc25f081200f412d45ef807a35a452a8409199e096e8848830829b18c4319801d04b5045e318866d0c6a340406cc07d003209f2024c117027e00b43078617022e036431a862f029a280c196822f0b0a0c0406d80490c6221f4017801b0c6617d42f7803b048e290420083ed0812357c38c8d38948318bc25d890989ae397a2f7c6310c66348c6a68d8d080e227436e8d930d6e1d4409244bb8c6a091c4848a42829b045c06c8d31009218d4318887d1b1e053401180291a020344017801b0c5e18cc2fa8d4507da379c43784090d521acc12886b7022211c4252853f09b9053608b80d91a62036c6ac86350c6221f46c78049005a05340dd8a411bd505fe180822c829b34c430786170656378c1168dab0476077c0a6411782fe185c30a811701d618d4317804900ca06a40a48351036a19ac319854d151600b40bf86170c2a045c07581b30c1e18d4317804900ca06a40a48351066216a4117417f809218d4318887d005a18bc0bf8119025a04cc0708a03045a35cc6ac8d8f1a1636ac0bb85450bdd05fe06886350c6221f4024802300523404017801b0c6617d40bf8cfb1a4600e425d840100d21aa435982510d6e45b42368d9b087a116c1f78d97087e364a25dc6310c1e18bc319861507da364c204886f0d661adc2368471087e14fc6cb84dd08b612ea0bfc0d10c62012401180291a0200bc00d802d0c6635141f686310c5e17f42da8db102fe37fe3548db5880e20020bfc62f0c6216d412886130c1e42640bf4a438c6218bc31a8bcb12c607e45214db18b0a3f9a6a2c04900760344017801b005a18c431985f5080201a435486b304a2424435b846d087a0fbc2fe85a9045e36c46a28d270b1a3f9a6d8cdff1b6245b421f8db908b636d26ffc23b03be45b40468dff1c1210fc22d8e048093006c15988070c6618c40248125087a41d48348119191e0c0406885f5021e1b7483bc6b708d901268348119191e0c0431a863110fa326c0688cb30092043c36a8ca300f207841db8674a0eb006c01786310c6610041f6906d8806)) (q (ReplayFast.packedGroup 6 0x12b45e182911d363a9403f8ea701961eb21abc23904863a5c74d84110196167c039801d045e095e2c2887f1d420edc18080cb02863a4c42c805f055e100c75183fb0eae3fc4089810f095a2f0c1ab82b51d4a06d422d8d008443050c74982211d2e0c141d3899704ae26148c98e9884af044c08784ad00122f0c752910700fe06d414282931d363a9c0658256932f050c74986a10a8a0722110c30503be08e414782210e0244047f88d9512af002408749418192213a483c3a903911f76252858508021f7247cc24511f123b674788e5863e3a7a455c1e1051208ec11148058196383403c80b50166101c3eb84ad1002129475286a90d6640f435b828d1d4e1e542fa88050a751b0e25284ad0d8521660408855855e3a8a39fc5850bfa17c21c8c05f01960302055c4071d4a04b474981331d3a02ac74f831f1d2e090403786af0d661a8435b8543083e459a055c73f02320c0405983a7015640f414787cb1d2d02ae03b80ab00023a441c88bcd06a605d40b547ef850a40f23e5c31f1d3e0c5c74e811902360c040968e931d320e9c03c828b220e35dc8c08175159a0e44748835302d51ebe4e58e908e3b091c11d8e9d062e3a5a158c71b16f90abe03d87af08063a84028887f1d361edc81e86ef0e3a1ed40a384691d3a0ebc15882af047a090c12f8e971d2a160412747af80f61f2c74d87b70f5e36523f3c37711551f2e43f8ea101960eec3e583fb21861dc48818a428f97104c43f8453188a032c2c28411028e202403989571d3a3a5400e8239045e3a5a3d7d0c317e21f2c3d78ea48f971edc1dd90c307f616145f884a500f640f44f986ef0e3a437c3e58e95028e20243da8e9d016602d429f83af205a14d474b84df047a106c23382b08f9710440a38e9d075e090c4a047bb816a17c2322c07b08063a8443f8e9b0f6e40f432247b785023a62322c6451d26150c2018ea110fe3a6c37787b5828e3a741d781c88f5f12b43ccc1311d1d1bc674d8245050e17e415686cd84c23a62361c1211d1d1a6674e8e99100e03240658e931d360ebc1218d648c8b101c0a18e0c844f089c74b87b721860b7c2f7c58520590b7e20382df1175167e6d0807284b30a3412c86c30bc112ee22d8fe2890b3a64216c07922790d0e11b8e95044f0d0c7068227047a0e4e0a38e9c844f17e4148858d044e0e4c39087b7123e1a0c2f243938b1a430c88083fb00260232113c3431c1a0a442c68401070203240a381311d263a7474783af060e247c7fc822686870a4411f8329880e32b216fc3b71d4200341da82870bf206f48a6812b0d6e1c4c21e847105be213474a8b6b1d310b7e21e83bb1d460ed42dd8c5b0a823a9212dc0791d3104be09780cb0472202474a412f825e3a720fec59710a906fe75b8d14830f2a7c59a838315b9057e56b8b9907062cb20a6c14d153a0e3457a414d87120e1c543413f953e0e241c38a88822f045c4e089c9071a279208bc9bf138e0e0c4e8406394b61912030ca9b071a2bca024c37520b501165b688b701e228ea00ac50902bd003e0078049002a325c0a28015001e32ac0248c9720d2183c30b8139025a0cb41958c8f00c606b408b8a4f008a326c030902c808b32ac64582df008a129464780d30c5e18cc2568cbb0a921fbc22d84dd02ea32dc2d480f300f60eec11786cd03ba1842030c62f0c66293c25285a9095a13742a48cba802b01243178635002a0d445018060802b051c00a4061828635ca00ac60f0c2e04c41968187002a096a024c00f00920c04834813d0c6a18bc024830114060d44685825f00c2338400790690bea04fc0988d30827f23b435f86b70d7226140be803f0c6a18bc50183510c661d1c44484a50a7e137420684010f76379a030c0490602003c83482b3213d01260df800f00c205340fe9069191e01240a48c8b0622034c6578027194501263078617029a003c0fe9069027e0cac647806100c6012433682b306524194115825b00b22392194c6330c6a01f40c98189194605d4649807901ae36348588985051a1bcc65f81c50f5a150c65d41fd80c2061c33682b3100e012c13e4187809e04720a6c061001e097c0989069026604a418f8cab191632bc1d3814d1936295408e8c87006a1bc20a6c62f0c6a0b7c1f08a3a823b18c431a81e7042101860078061193e183c30b862f0c6a051c6d59063140501860df800f0cd618c4309860f0c2e18bc159814d00c2061c834811b023a045c05c813319560ca40fe84d70a9a1eb42cf85b483fb02e431786330c6a17d426e89970802150c65d845b0f5a102c65b8cbf196601ec21f82910255061e098814d829a003c12f818703fa323c64388ff027e322a0fec14d028e061e007860f0c2e18bc31a825f065a280c8348ce11a6223fc09e8d0a829b0534007860f0c2e0cb400a9068829b17f400781870c62184c307862f0b3e16d409f8411191e328c645807901ef034c8584015882233e2007c0490c5e18d400a8343001e0d4418080f706220c4c2fe814d0f92061e14482911ba505366d1814d1b7a01e47f887e6829b18cc31a8d27022a363467f8d510312064a07bc14d00f2003c0998015007603dc69a828b1fbd03de00a814d03c2003c09f834304be03dc686828b00f217f468c89f31b2a4364877825910de16f468885ef1a2503de00a86350c5e003c1a883010076) (q (ReplayFast.packedGroup 6 0xc24011c0131d1e0d2c06890b1029e3a940728e91004600a4004807b1d46116c27a84b3018103a60728e9101d200bc00d8023005200b46628cc3045a08bc2ca8ae082ff116c52e414f80263a3c256834b01a2096c88a40e581ca3a5c0098e8f00ee0d2c0688c6d21623a94180814e81cb03940098e8f00ee03441a590b082b700241d0414f861210ec74f412f8a7e14ea072c02d02fd004e072800900263a7c0a78e9701c23a4403b834b07423a641809051107503960148023001204bc06080131d3e053c74b80e51d4e0d0c74d83911c1a090474e83130ebd039607180e5025e3314661814f1d2e07f40098e9f001217c41d085fd06263a6c11e8e9c825f004c74f814f1d2e0384748807701c60d2c05a815b025e3a9c22f845d1d4a3a8c2718385193a441c3b686a30a8211c4181c67f0a4904be1a18e9b025e38341208e9d209a0dbc15a415b829e3a5c74c80131d3e038474880770696034400483031d4e117c22e8ea51d46441c8a686e520a6056c397883a86070d2c2c6842c84bb116c7514229848204cc74e401381c23a44068801304521b9412e845f08ba0c0c752425d802603940718cc5198607f400980e11d22053c74b825d0be50c0e751815b06b23a6212ec5bb04ba3a62114c0e11d2201dc1a5910680273a9c0a78e9701c23a4403b834b1b2a430c8a690530b1a04cc74e83030fca08a442183430482004c74a8e9b1c1a0fec20085ea829f04640a7434b86960ff47534385880e1914706434b823e00b41c2432f860a1f748cd4305800e000c01d810f1d2a1b74816875b0b0a22ea155c2931b2908861238e94811b3a5c0ef808d0e023fc48808291028e04c474e8e8f1b2a0c1c4ab41bd880e0a3403c9107207a06f47f886a90eb60884155858d1d2e40b41198e95060200ec03584851d1e12b482e810e855701e41468c20844306f43ad903d0d52101c2c28cf4843308bc74c81dd03db0a3420241ad828e3a74816823d1d2d06ae6fe83f881df1a348b340bb8d6e11aa004c0091d2e02fc05d8e8f036e06c40dc81ab1d3e3a447528e93051e01dc6ca90c3035a383420385370bea03bc10c8ea703da0fec1db840b1d4108660d68e0d080e002474b80bb1d1e06c47488077036e3a7c1478a8b1b2903be0048e9701763a3c0db8e9f051e06c4748807703563a4c0dc8ea5035a383420385370bea365486180ef0b1a086475340ef90c20fec11d8241076e3a5474e80ef1d41086605d8e8f03563a4c0d88e9100ee002474b81b71d3e0a3c0dc8ea5035a383420385370bea02fc0f6c5850be106b605d879882df100c3d140bb80123a5c05d84ad1d4a06ec0da8e9f1d222f0c147830913a102ee05d8e9f03663a4436f8009023f3a5c089c2891d3102ee3eb8e0d0166202474a8221072500961d282850d9a0aaa004c009004a383408d8218804b009400481b71d3e044c4e34025801202ec05b8cc5198600ec01e8e951d42079c117822d0ca60c7408f82b08013002410c80251d4e3a3c05987090b0a0cba012c3850166007440380099d1e00940048e8e804b3a4c0d68e9f03523a4401283851d4e0a4c1a540259d2606b474f81a91d22044c0f68e9906e20d640e889370d1e24ca004ce0d02260024753838503ce3a5474c803b00ce1aa435882510e46009474f816f060900960d989c117860442004ce0d02260094004800100060ff48584009822600943568067001225da356c113004a1c648558e91052606cc74f42198166086411641138d5a3a3c09881128d5b1c7435681128e3b08b400e80b3100e044a356c6ad0b0a166475387098166213c7508301076e100c4e683fb1d3e1d5c0d98ff11786043a356c0b3065d086600e880682273834089902d04663a5438e82471d1e3a7418889c88227383405985850b32166c75381131d1e06dc0d881b91d3e3a4475282930cf201dc44e89f3229a3a8486c86ad0bca17d410c822d03ba3a64384825f054a0ae474d4219817602dc6628cc304561c7418e811f05623a52089ce0d0432044c75281bb1391086670680b3045a079c74a8245048e3a6c74e82bd056a169c13e837906a1044e256830102263fc410c430593ea3a6a012c5d3060202cc116823303ce3a6474a8079051a0c1485680251c190c161808e99051a01e411681e71d2a3a7c1828e9d028e42b470649c99c1a3a7c4e4830114ab40c474a8e99232643bc6da49c99c1a3a7c4e48e95048a3a6c4fa89cd1d4d27d60599158939b0a4c4e684ad1d4a06d47488bc313a301dc85849cd84b62cba4e4ce0d03ce40c48168585113a3a8402e85811315271e03387dd9d3243bc8c9434b81ae01dc1a543fd851a3a62012c01d00e6100474c8ea7051a01e4115802d0b0a00941fe8dfd1d1e1f744cb4025805a12944cb8e8f004a12b40dd8ea480573a3c2568ea5045610ea012ce8f095a3a940158025003a030422d8ea30f56201c70649c18b323a640f38e95094a00ac01284ad1d4a117c3d688051952033a4dfc28d1d4e0a0474d85991009265e0db81208d330de480b4485a05a08cc38e8e94844b08841128e9e865f104459d42258b0a089474b8333045e007434c422582863a4c02f82250b1a3a9c1578ea3065e032c74d8283075e210c4cb8700865f117404080c103663a441978e98844b077c0a18e9300be08943808ff1132e044c0878485075e) (ReplayFast.packedGroup 6 0x8a624584890405089e5408a96844b1474639422183f205fc1744219808605e460f815683df00b400d820e83db0dd413e41e5878a10e20f0c11b05a638fa0eccb1f0e09070e1e78572837b0b2c1a4810305f506b61be81a082ff34242bb415383f234da08fc6591ce9044e2fb902a81d30de454740e58102116c64640d1836a3b02058c61d0c560caa055c6630a0e023631a847a80cf094c7914023837614ea009c56d001310ac2e84007836618da002c5ed0be211742e84003800e0c040688e97000a3a3c001802320623a544df8e98800f02340558023019e034474b8003000a3a3c01180b1015e02347068013198a330c03380091d3e3a644df828d1d2a3a9c81881e70b3a001a004c0d11d2e00240028e8f011a383418289c681a3044c001402b8cbe0d42004c003023e000c0468e0d00123a7c1498ea702fe03440728e9c80130234706802b062200241108e9c8157000c01180cd0f6e3a6a004c02303ce08bc32980b1015e02347068013198a330c003c31901d1000e01180b1015e02347068013198a330c00480031d2e001c015831106320c8474e824702a500ae0028e8f011a3834116823300561f5a012c2cd1881000e001800784b60234706903d0d520092001c0051d1e0234706825b207a365435490c30156001c00190b1043a22ea055c08d23363832004c0051d1e02347068e9f01563a5c1848008815702ac74f817f811a2954706415b8a9205fa055c301000a3a3c0468e0d0013096c81e90b10d52000c8cd4005800a002474b4005800a12940468e0d080e3a64144886a801302ac844802300120014252808d1c1a019c2c287148157008c0048005011a38346628cc301563a5c0338651096a07bc116802300120334749800509723a942a180ab1d2e1bbc18f83171d3e3a741d381c881571aa40468e0d045202347068025880e01ba004c08d004604b40674005804602c4057808d1c1a004c0048cc5198604840028e9b01563a5c18f8317064a0c7474f8e9d004a054e74a81e701d30ac475085ef1139009604680251c1902ae0028e9b002600240908023016a0234706823f019e101c0ec806f0d5214ec0554005802600240908301011a383420380e91d3e0c7c1898e971d3a090403786a92122001401180b502b503a601180130012048418080b501d23a5c0a9815b8b1a1cfc7534153837a3a62074c01300121f2c090402380463a62036c4ed02d9008e0368e9700f2023470684072152008a036c023011a38340048cc5198603a42c285990b36165475382870bf2056c036824504923a5474e82270ec240c42f285e11d3e0c3c2dd86790c5a3a943d58ea308b613c40a9406d811a38340368035000e00f401d88bb1d423a543ac858103ce1c8c107825f0559056e0468e0d0d52422416f40e980460a540468e0d001240b474a803b048a01b435887230de208bc0748d60829f0a040a740239d363a640ad8ea3011a383420381c3001206b474b8d671ac2008c34d85cb057a16a44108ea6835b06b40468e0d212e1d4c86c81e522b23a9c8bc81ec82b7056c15e41bda326440441b415b83860024040869b1d2e023470685fd1d4e0a4410c82411d3a08ec74a8cc519863a640de8ea502b619c413782ef041a40945f7858108b2316a0adc08d1c1a3a640de8ea5035a11240ad41c3835a023470681e10cde26e48ac82bd1d4e17d40e18e9720ca16a42d082251d46116c75281bd1d3108960468e0d080e425c8618771148611b4750843d093e0f9a0e1c25f011a383474c81bd03ca070a10cc08d065238320f0c9b904be06b40468e0d198a330c8ac82bd1d4e17d4338826f1d323a540f081bd0387096475285bd04b901b6203806c835b456475381ad0b1a3a5a0d6c5851d3200248ac8ea7051a01e46b0808d1c1a06f4752845b1d4626e412f8dd70431056e44e8ea0829f0984156408d829e3a9c0a18e93055e3a8c22e81311d1e004c004815b094a12b4752808d00ee3a444e584f50a6a1f9c80f408d811a3a6c3db81311d1e050c749903d0dde056c2568ea5094a053c75382af1d461174004812f0f69056e0988e8f011a3a6c3db8dfd04b64454597801106020ffc2c2814704663a741838e96829f023474d815b1d2e0d0c0a7408d82863a4c42c81ad1d4e10440a385eb1d3a3a540988e8f02b60d5c04641ad82863a4c004885508ba0e420adc1431d260abc7518131028e3a3c74e815b2186070c74d82251d4207742c2814f048606b474a422580be004c02887e303ce053c1218e9483bb100c3a441c3882221fc06585eb0b3e3a8474a830108060edc1ab822507f5056e0988e8f0822050c74982af1d460204004815b1d360e44065859f04ae2cfa0adc6f302863a4c0a38e9d00260a1c1d787b51b2a070c2a1807702ea1ebc752414f82863a4c143814f0e46051c74e83af0fe645320a7c1431d26247c1d7839281d33a9c22e8ea308be3a941c283bb00f607740098009042e079c74a8e99050209848a68d9510561c4c8618b6b07f20fec2df86c30956129c25681231d1e0d5447240e5848e105474a4067846640b474a803b01a23a74123806721de3a648c9880511d90346180831706223a3c1978e9e8053157c2c140238b323582009c25b0046004c747834b01a24452011c023060200a40ad8e9e80471294011402980263a3c25280e91d2e)))) (q (q (ReplayFast.packedGroup 6 0x358c79343d3876e0f4a2f5c237193d167e72d85431d09127e1e68551093d129e2818b5688ff1414558431981ae0c621eac4df08650c6626f815685df0df413b429b81fe1fe214bc80d0d360a5a11ec23d1cc90a662c68f80852f0a5c33e881a852f203440a424f86e63f220eec1dd1602119c58341dd88c611a458641ab8c6219945df8e36833b110429941958a2a1162097c7851369045608a8cfc823b1f6c3fa41159df605f40bb8eb0814b1bd40ce409b84c23b1a02fc415009e1e2c67c85eb00be079c2c0824f04220de413d405f80be1e2c81681e7045a161467c80a5013607743ab8ff1027a0c0408a8002813702940f3878b19f2013c11686a30bd601cc81685850136017c08e8301016a02cc7768ec3032a04f40a385f90b4204bc77483af102502960f3878b19f2013c11686a30bd601cc81685850136017c08e8301016a02cc03a80a5027a051c09780f71e0504be597903d2162129425686ef01a63c6c78b83af025e07220cac04f03ce08b409e898a814b077405287530ae24394127825f10610476027813d0602262c2b8811d00063b8c2538114823b01d405280f71e25017e027878b205a079c11685850bd61a8c67c813100be3c74754813d13163bbc2c0817d1e621d9c49381dc80bf013c3c5902d03ce08b4098858519f204f44c585710b02017c7578f41014b11140218403076e07743a683d480bf013c3c5902d03ce08b404d813d131616042d085a3028e04c43518cf90bf2017c08e84031d5601d4052411d969a1a245ea40a59e423aac79d8f370e763bc202fc05f009e1e2c039902d015e079c116813d131616042d085a3013604c42ca8653016a33e408e831921163fbc3ad80a508fe137429f8fe5032a0bbc413869e813706ac02f804f03ce04743c58073205a02bc11685950ca61f9443382cb0eb62ca42cf85810b42168c05985eb0d4633e4086878f21163fbc04d847f09020a5c14682871e9e3b5c7ac8fa102f21cd43b34297860233e43ee813d09ba14fc14b8ee51ec23ec478a844502b10a5e14c829705362542253c4a70db91f9612f878b03ce08b418085eb0d4633e43ee81ab826206aa3eec7dd051a0a1c7ac8ed711fe04f478747dd8fba0a0476e8f5d027a23fc78847dd9dca3d8409e88ff1e2906ae3c585eb03563cbc1408f3283571e2c2f58293051a0a1c7968efd1f3d003682f800d03551f2e03b90b289e313c422d8194816f02dc561839e8f6f28641518baa8f6b105c0c847af96ee2eb42908b808f330a8c1548a168bdf18f42f74269888211ac8a4808a814b09a4052433d8f320cf45bb833f128d0cf619e833b130d1e664928ac5068e2a5a3c7c6530ec11e2e03888088ec30b2c1a4832a8eb7198c316848989161224019419f8786067a075c62701d50bbe69682ef088a3ab23acc37905f11d265d4867f17590a9e4d58901054e254a39fc5f908e11cee0be8d768577033415d472f906a1d442c14723889e24ea38fc5d108ba173238ec37504f51c664ed8c688e2b05bc493883086cf06cc1b3904e8e27101c513467995522b441fa8ac08c3b19e430e88a08aef15440fc8576860f0c1c699470980be01347e247058ae6246c0fb81f913791c061eb856c885b01e41408d94880b10b420246f19bca44bc5f846e5836a116c810802f21a11b7e22a81cb08a10d7623c815106b91b361a08dda86bf0d7c2dfcccd0b7d1b0e13a858315e21742358c4c31cc1062e0c5871f219d1ab653d8b088d4703241c0469b8d061a24428410b805e007c0854697954e19f455246798d2e187630e8679117119ee33e8a5a8cf30e3444346518882049a322c4c30992397a075c0eb0acd0d8639b83608c6f296c642435f87060d7a30ec387070622522f8c68116c114c63148390851f3e9c2fc8fb682a70b0c0a941db890636940ed853109f5057e147828b1f1105360a6815e81c7038c4cb417182e213fa2f7c63f0c722b1a2f2c4cd09a6397a2f0c51d18ad0f1632083c48baf0a0c5bf45cb884e36022dfc33b146116f603c8aa08b3f013c127406b806e01aa2cec0751af9164602f867a8a73116c29c457385ba21ea2b6c5070f1d150616a8a608a7b031449d43f3818a0fca068c4f501a1016602c901289db12f4578418d80ae0ef422583ea80db06d406d818d00d912d627a8fec8873154421c44ab8c923e7221cc4391ffd129e3ad81dc83e308ac0f8449f8872385a242c5511d9911ee1e7843917a1115e3198b16889314342a6443999a21df2216c42d18f6177463f442d8bae176463c440598fa32142ea8c8287ff141c21383d908ad0ff61a48c5f0206405a1e2c5570bba16421d3cb6f01e222e21d2c5f10b950e4e02d903e872307fc19643859f0e274a1aec4170f1617021acc15106bd0d5e2a881c281370b2c04d4355858e1f0a1a5d0170f82040c12743438012189c66c432f846a1742194cf6d1ef60c247924325881a0f9a18fc67f135d0c7618e81bb063e0e7c0b1845f0a7a130c41e431f9bd2068a18ec5090a1e20f218bc2c310950c462af8008861f1664119417182d605c40da84f885df34b479f42bd857a0bbc4b543058106098c13342ef92b20af41e4895e85bf016c3cb42bd8ff62562158c0f1105d0abe02b8796855b0e0c1c68b5084df0f3c71a425d8b861cec1ae425b8596067c71c425981b605b212bc0530145) (ReplayFast.packedGroup 6 0x89616382530bba097210ac51d044a178428d8c3c8043199c33186610042085412449358b0216d245fc8bf1bb11e2e02e878a8f5b1eb42ff4905805e0fb2481c90308c611a44b64903932a11944b448bf822a08ec4da48a9880e39aa428ca4517de16d218fc31f1355173600285cc905b016c1f6480d92ca19f44b147dd8b021e2a144c289052239da3d8cbb71a523ce41848f968f1731c41f6424988b23802120c249048e09047b547839a8e338a36dc039006e000a36bc98707ea2682358c8db0cfe23722e2c4071059170603e808108a514461e68e131c2d0ce63318338883319f44b841cd85a6073416b43c596f6159c406400b801625da1b0c5110c66075a1aac607092d002e00586da834b403418680ed0349002e358800a867318c43c141a18cc61e0a005c689001503a60ea878a8017314433e85e30cfa0d8473084190342135c005863f0cb603a45bc87cf0f621de433e863f0cb237dc23a8fff16420f1c07685a110b20ce41aa824f1fca1f6c86e84130bfe174c2e085c50aae3dba1aac7cf0ef230fc1fa8b5c8673160c012854f06aa2bfa074c5a116f2081c3e7877906723ffc59083c701da03a42c141a18cb2280c20c8e61001618fc32c84cd09ae196c3e787d30e521b5c1e281a116c50f166fb85a1078a32844e98a28878b21741e288b083430684517441988321b9633e85e2883324dc73083610c7e229420c879f1aa6112626b885886c3133473040e98c5203a219ccb4507ea2da20d0cca11151002e73081d50a1e002c199833901fe0dec0d381a11662052426b8cf886732414005ce610672135c628865900150ce6730850f03aa18fc19c836110a20dec0d088e50cb61f3c3cf87790fba0dec31a824f089224d41ce86e50041214619c8e6103aa0d8426b863f0cb61f3c3cf87790fba2c9439488be8fbb123c4ec8d530fb90d8631f80ed01fe135c32d87cf0f3e1ca46828a351aa628a219cce610a1e075431f894510a20dec0d0814b09ae240c2668b670672196c57689cd0f9e0b1c1b048519cc218fc4a284d71206196c3e78729099a2142481c1d5164a133448189d716cd251608080ff16ce28b47fd894493b32d9c5ba8b4b187e2d6a4ebcb5313b22d122b6c3d90ad918160fc8180817b02f400543db85c2181432d43c5843a0f1445c42d187b60b424e9c3f5146d26fe11f89be93a3198c281808c936308fc7d348bf9362252c4ee88bf146926c66718213842641240fb89b0939b2bb412989d6928f19f45b0485196ce275c7178a2c8f8b18d44a346f5873221422e5c6630f890c6e1ba86f4839b141c2e540e38636038a025ca0d00360e8c33486670cca198c025804d0399096e31a825a902701f44094305852a0c12403cbe5100d27260d487e6927319f449c450589fe10d405f8b050a09271e38d805b07dd27062d08c88893b18b438d849d041506961e381a491973ffc46549bf850631d234dcf671d7e3d9434d8f1e937b40345908c24830f27c427e413f827e061a4dacef51d663af47a249a59572265e5b083831621178e2f18955067e2a9a4c9c151185925de34488438cfa2a9a3b5c2c10ed51b4e1638842888f1b4c223476b81e21daa4b5c1050049257e28181709237246c340891092b3026422a4957891213e22a6c1390a99251e1bd893492731a244698e3283a307440a446f98cca1be249bc6891be1093e332824e924f140c338420f8062007c10740b1816207fa282c7ed08b613fe23e850502e2036c27f491f8c4e13e247fc0b3199123b6319866308fa18b2472c65912110f8632c83e091430e6406048878cfa1a244aa48838a0e380c27c809309110abe22882af08a921ee096854c90d706ec06042f7823200ca100c379059624fc1a4820105ed219e1ba89e68e9b1d345d748619f96216633e868916a1068e04f851503451ab6286808c834b14540d242ad8d5a2a4435682ad15d11ab6356838314f62ab242ac2c70e7b094c39e485185a606d41b8484b88f236da421c2531c4520ee1608b228e7b105c23c81510e7a13a241bc1051de520be129899290570a047c448279d1a1ce2410c2d706590ca61be8328903705b412c81ef0049029e06380a68eb734242bb46ed83ee32d415187a70dda3efa14bc2970eb5122614b848881d70a5c07541ab852e06aa02cc29700b10ff614b83fc865f0a5c1974229852e08a2072c29701c9073e14b81ce8acf0a5c2b3425b852e096a3d0c2970f41205614b8c0090270a5c81b480d852e2b82404c2971349201e14b8bf48fc70a5c3f142d1852e0b4216bc29705ad201614b8bd28fd70a5c3f547fb852e32423f9c2971a011f9e14b89388f5b0a5c3d64201852e0802101c2970405030614b80c080670a5c019424f8c6a093a37cc50f06ee1be45ab83388fcb11d432385510c19029605288328fbb2d0c5e88b468f1f18d41bd8b568dd71bac20c478b81fe2c921afc15106bd06961be809f110606942098ba68f0b0294671473b8d161cea3a2c0570e891d5e65a81f70546029605287a686b7154c20b8477079e1ed45e8860d0efa0d6c729474d97762ee20c8c41303211cee3468b488e2b00b4745470d852e33640b48a0508560cbc2e787ad0126380a37ac9ef0ba11b760548d3b00aa00a234fcbbd176a2f2a11ac2970469175e38685d68d3712b438a4329813e09f2183c329060e)) (q (ReplayFast.packedGroup 6 0x153e19b86048a630cd430244ff847e1c4a0f8c56903e11276057888288ff157c361447d818e204a21cc1fb1075105e2e8871f086510161e7857a87ef01fc04084fc87e31f8c4ab435980a6178219cc47914e10c7e31386210a610bf606f872e83e30b540f842f18a76117c2ff42d186fa0ce2167c0f10c06391c32d42a78cde09fa137cf7b1f2208dc7d3422988161372113c3490f81089611587b317c2046c1cf41098212168462841098cb204242d78c88821319f408441e590fe3c2c82341098cb2158c34480a797422d44017c3f516f100a62b18029005e029c4648229124e1a0c08489f5172d029e014802f191216bc2d08fcc805f00a447a8c05143602140178c77044e029c60e83cf02130e740318ec91a763e0a053cbad099a3972017c029005e0b3c31488f5180a286c04289af15ce0e740318bad0d1a32142d08583046231f469d821d1da500a601488c90cfa17bc2f189371bee1a240844029805e029c00580290dca0f1c33e85ef0cb61f3c3bc8df70d123ffc5bc417187ee3dea053c2d1001500be053801b015207941ce806302e2029c00d81e51192322401785a116e2153c2af82251212018c1ce80a907d21a0c6028a1b183a2f641e4856a83cb002c0a681e5014e002c464802f0036157c0148b711ffa16942e6417182e208a44938ec882e323d46028a1b044e021476440a7814e0e7446489c102e2018c72f822909ae0f9c2ee8f828453089c3418953082e278a113cc771e7a286a0b8c00b029b291464441098dd62d82053c6350cae029c33181710212089c4e3814d073a2514005864900c621546fb8235079e3e0c34181f71435053631a81710cae029c0848663044e271c0a68855045208d419d8822846b1a0c4d7422980c60e7431a8e5f094e0bc426b85dd1f650536372839d1f46053411489391dcd08a631a82f11419089e32b80a702e2042431a839d044e002c031826f07e2040c32542278cae029c0b886630c6a157c014840b093904263318635021223b411a84fe82e305c40f2c9090b6905360a6866703ca19f41e789a483cb053409f82270872199a0b8ce5f014e0bf417d8171073a195c31a81e50016018c13783f109ae192c118801f1fd6257c1148d3b0dae002c031839d054e05ac837831f01fa33b44fc431f9f3e3dcc11b8f8a854f051441c8f0084df0adc2f682a7080a3eba0f2c2fb0cc6195c31a86dd0abe18b426b85d109ee0e740a282ad04dd05c633786630cae18d4266847f11da11f4268871b02e227644288684814f029c0f286570c6a0c7c08183590cc208d439c431f820a0792053c1e50cae18d408286d300160c7c4f7873d07e2271449882310b7e16bc05346d38cc21c0a0f2ce5f03ca0d721acc00b128a37dc226873d06b21b4a1aec4d70b69079617e86690cae18d41ae84d7099a1fa438183f103ca002c11889ef0e7a227c43b47398c5a12343bd85d086bb0bf433486570c6a1334381831e854f0d7415347038abe1fa212dc48904b5192e40482968c9327b45fe8bff12de2d7c3ab8b0e82e3308c0b8816b017e10d231bc0b317b90d763cc8ba90f320d7220bc1f7172d0f9616683731fee0f9440d435f96be2e9420b8b8086bb0a944f140eb8c5203aa114c6270452160a1acc359151a224c55b8acb02a21ed21acc677161e230c5fe8b5f06be2f9a18fc00b0c92113418f86d30c96155c1ac8ac5151a224c5718ab706ba2b2a1acc637058e0d62325c9e718f50d6610e855702461c0c2ea873906b10c7e005831e8c931924562864715b51926324864b18690b463c682d1005121565cb895310aa2db2369c00b15be2e9436988ee90ab21544f1489f814e16fa39ec73d120121565528b9f16ee2bf416386490aa222bc65a4839828e22fa36bc6d712c51cf64c689a710c6261c497893d10aa25ba369c9cf167116fe46888c3119a227c474889311de3c1c20b86470da5029e4e282a311e6029c4c982c7139e20e42df873c93272aac55b8acb15be0f244c949cf989e0d7c63c40a796662a345938b0f1672087420b80851f1e029c76a49c5920221de4e28a0f139e21dc1af89fc91e7302c55d8c1712f20d7c58946d38aae1b4a3f4c7e90b0518de57e868d16790d664798b3d0c6e2b8c1ac8c52941b129c72f49f5942637da34fc4d91c1517762ee869e8e7b1cf459945058a0a1a343478c5c8e7b23a461a8c4917fa1cf45074505970a1a2c5ca44ff8a0a1dec27f49ef93c622dc5528b5f16ee2bf45c088551749279e3468b9e86bb17541ae49d98c5a353c0b849d7a05e014c0f647e98e361fa24e9c4370141273604080af0dbd03e607c9042936b00cc218832e81f3189c07c4383879e406a112c00b00c6278c5cf8ba5154a2eb41128afc80c30e0c5428060935714245d141c3879e39440e1436986d20e841f2c36903663fda1c6ccb107550b461f282d0871326ac1c6838915d526ae53e8387152526863378458855b0ab411383f5027d15ae7d28f8304ca3baa124c56b04910e0e5958b8f07062b52113cb1d044e0e345408aee92e32e7c3418c7c92db19f47d545e1a05209da2eec5dd0bc2304a4b2c937149125160058a48924f3f0c34189e3010a2d7a333cabd152a0e1c1c48a7e8bc30f241e68bf68bbb0f2c1e68bda8a3b2f8c557838916a910a6331892684df32c47e1425d88ee09ba124c4290ba1) (q (ReplayFast.packedGroup 6 0x6f4039455f880e14122a6c131064d141636d8068893f029c5014485900a0dc20f5c62d03d6039c40a447d8466166c373445380f63652109c213209228d40fa89dc847308e4412444d85c2395221cce831d0a138c7274423970e1a045d044178eb61b321e2c43f1a490f0e06184528723100c236435f84a24224256905d22d90d7646c891c86971a3c4aa434590ea0aa443442f58cca0e741568396833f006c48240fd880e393a056c4071c39029e32280a701fa168405680a701fa169c17a40fd814e03f42d18c8881fb322426c80fc829b093c72f40a7829a067c26b834506960d1c33e80a6869705340cf84d7110e0d167e6900e840f0de410387c0829b05342d6869e85eb096c17a8a48829b02b40a6896485eb0d1c6f8425b933a19f44cd414d89b20532115cbd719e5083e2b1886483a3240c703419f9cbe35bc0a6c0ad1c51013e02781311041044e28a8a1482070f641f182d681fb1414056c0ad082e044c40c40ad8722130c1a28b2907220b2c0898635082e0ccc1ae80fd0d320de410080ed01f6040c08287c1006207cc12d844d0872067c0568df71cda157c77b40ad8a1a108c86e80ad0bfd03f61ae8391068a0b2c08984170ae20ccc1af80fd202e0d2c09487b281fb15c40a681f316520dcc26b81d111c635b426685710bba3f3c6fb852d1f8639b477b8c47010a1e9476d86e101fa30fc4b641d189ae0bd41b984cd0cde083c4f0845908fa01540e8839f04550d7e0898345082e0ccc2b8839106ba0b2c31a87c10bee29e441b81bd0cd203ec24283c50ace00cc12d83bf0786174411a84d70fb6177424f8f851eea0d7c34180fc893f07dc7e744239f921534331842286bb0e44089835c846b08d44a94345822639541c884d70722044c4b08417099a293408984170d0625b44a981f90a22130c1a24439822632221c8c1131cbd0e16078897882271364089424384860dbe4d6868312a1090e33f868d12a9044e089833304861a641bc82271c16193c2d38129059610e2121c4db0485091e5c783411331090e2698e0b0b4e1324123824306de0e1451f834116910e161c28a5107ea297a1c2c3cd06822e1c5b985771c96385a1b7c99112fe127c4ae4243848625d2123cbc706de415470c84c90682091c2df436f89a6303a123c1f90a21090e525834116c909062b28994847b15a41b7411389b6044c26984c90b9609045e38c0f0a221a0c6174113866608f42698b290596193c317857103e61f042fb8a790cd20b7c2648139025204f43b0832d022641c45c990a31c16169c1c8822f0e2a137c82b81f70486091c1c28e1b1cb239ec7218e4d0796035c10c423d847a134c26485a50ae6172e5e3868f181e14442dfc68116f1169682a895d12ea14444bf457384820d0451f8a510a22292a120cb4916ca14445b9423d8ae2084c347812e8163193c31780b1064d08e611c8241047a398a11cc2430472091c73445698d16159633f89988ac71a0442f455f914e10ba296d00516ed14ae1698a06889330141e78c1c882f19642b184170cb219f43448e5f110e2de44f281f7099a37dc2888448890b08941e242f78c723d22109c5710425096e331825a8457194c16b8619065608ac17b436f86de26b223eccf908b1105e73084c307c20de411381f306661a6408280ed1cc2274423e84850f52105a242cc5108fa39841f089d106f2089c0f983330d3204140768201082e067e330819f118111f6730865906bb15c41ae441788fa19f420b447d8cb21df43648ce31cd910e6816832c815b16640eb80ac882f26f45b7834712f502b632980ad0f65074608d81d087bb01441f6404180821e6a1acc13d02862c92197c543025d092e33e857283b300c41ee402f8dca19646448659005e002c33083590cfa1a2444389771cbe1ab452289e503ee2e841398551043a1e740ec824b0d8a0a544ea848484e72e844aa8cb513c900be0178c50813b0dd441481ed049201f404e8805100e3a2423e402f8cb2397c0058a4504e6191426588590cfa1a240178ba084e70d640058439148a059432c8e751bee395433e868912ee11dc4aa8db717410596690850d0856105c800845500ae026413985ff06860cbc0b287a08873002c33e8a45087110662b28008882f141c21585cb0c2a184c27c895b1be606d44ac87a0874f10ac2e8831b0c4e1c321b7c68113290d6632c8e5f074e13344bb863f0cfa178c32c86eb1bed09f6414827d001e129a13ec36f205e18a400f8416804b0424012893680530d6413e4025805200944a3834708310096730867d0052009429588370a5914ae344867d00520ccc01286590a5a1f042618df716f225541bc83cf17a214ac4f2452d8cb22582217c3cf092d00a601483a78d12251a1b7c1ed205e0dbc503882908fa006c0d9816d1e561c7c296842f123d02a60428d3e805300a401286890cfa221c1a48227037a0de4054893913ca07dc76340298cb2232433e86591b121a246fb83a7079e25540fc8d9c804b221c012833f12ed009634489470d12210c44386590cfa00940fc82c10a9e2c8c39586c90af60f2c42c8c890b522e82012c659110e19f445c88430c7e28f472f802509ae2d42012c00b0cc210041e5802506f2115c3758b6e804b207c084865911a600a44f2802512d607dc7d183e71d9510e632c868912ee39545d0843913c9) (ReplayFast.packedGroup 6 0x18146d58dad00ca00dc3718651024e08e47ca844503d63e4a00bc017001a01aa00bc0591eae0334064801704d23b4202cc00d1f2e08642a180af1f2201c47948059001a2cda06dc44517121d9a057c00d1f2e150c00b8ed1038a021e03a86ef02be40f200bc00d1f2e086430280c7018a3e347ab8543002e01c47c883a9050a071c377840f207a135c407407181c6129402cc5230d821bdc0e24017801a3e5c0628f570a86181479481c506be1bba006c2190c0a003402c8f57002e3e4c0388e6b10de00f435486ab0d5e04dc87286a1010e3d340578767179a0714768853f018e18dc7c684df0752055c7c880d703d102be0578ed1002e0bcc7c94087802e3e4c0388e6b10de1aa437e8087043202cc073816d13960a7a057c0171f2601640388e6b10de1aa437e80871eae0864059817901b63d347ca80e702da137c1dc407180b23d5c0618ed100e205f42604071802e3e4c0618ed1010e086400687670d6a04dc03880e306ce12cc79483191e9901c6065808700b2181403883ea810f05d400b8f93010e39ac3df82f31da1021e0ba80171f2601647ab86050196030c7c68ed1088a1d9c35d86bf0d421adc2ef8f990ace172a00bc0591eae18140578e6b0196030c0288f8d1da201d42068211002e04f4786803f0c42021c35a840f207a3e44143831d1f31005e02c8f57015e39ac02880c31da2084420680cb1f1a003410c860501660fac07183671e523d3439a801687d73e347ab90451f21084610c80b302ea05e40be8f4d1e1a22142508de083d3038c79440db82fa036a057c0591eae019429980c700ae3e34324806504321814034864b007207a42c0821080b3126c7c980af016a1fec7c680b30fce3b440648e6b0432187c31586051b5636b46dd86a90e160fac21e84411f2a0ef42cd8c5b1e9a16ec310870702f63c3406e80591eda2dac7c4449b816602d43f38ed1088a02bc3fd8f8d019239ac1f5c6050c4232e214fc4df07723e52006c4a509723ca414f860501963e34415800c842308441768f0c853f126c73540db81b63c3212cc2591e99086614f83eb1da213c42fc8f93088a03247ab80cb1f1a181410c8f990b4a177a10cc4450b923e443028219107a12cc29f84a508d63f4c0b745c981923d5c0658f8d00ea1fbc35a85e08433111430284df04323d3427a8f950de212942e44219888a03247ab821901aa13022fcc4f1081a180a2e4c0c91eae181447f853f08d616963b790e50bc113c61f58ed11cd613c43028dbb1b8e1aca278c0af016a0a7c1f585331eae1fec768843d088211147ca8f93077a13c4877884d0c9513c621e829f07d63b442208f95088a3e4c66e84f1015e02d42998f570ff63e346548dab1b5a12dc31685c91aea3e62299ced11cd6181432b86f30ee2106c7c9854508d6410421e84411e9a3b647ca441b888a370a1f5c6050186031c73582f31f26015c1f5864b00d200e4786840b0942050404c87dc87d70a7c1798f930c0a1aa435986b7083611b4238843d07d5126e25284b9086b1f5c79443eb8a7e42243858057018e3e342058605016a0fac7ca88ff094a2fc220dd089053e030c1798f93018e3e347358dab1b5a17d42fc8f9908161e542c281fd212e126c5788f94881f0ea440587ee85e7030c7358605007a01a487782f286071e547cc42f3818e18fc7c6429f85e601ae05980b51f2e150c7ab87e71da20c0c7ca840f016602d42a18f570fce3b440668f8d0c4202cc05a85431eae1f9c76880c91cd600dc0668f8d0c0a14cc35c86bf21de1adc035846d053e049a181c5431eae03347c680b3016a1f9c76880c91cd618141dd84410c42067435c86b521861bf45f8851b08350bce7cb82f306063b42134c43504d23e5221ac0c91cd603347c68605081e11ac3b790e50c4214ca207c0cd1f1a03247358605016a10f42228f931f120ef421a85bb081e1694387440f877a2dac4268f6c860701d430280b5060640f46ca89f30eda195c86c846b1cd610f4220844501963e547c98f8d00a2103c1f54303860639ac06586388607181405a86570ee21e4c2358471087a11042228f951f2635fc26f83028caf18142d2464b9cd608e485b8f6c85e7031c7c682f30c9343bc31fc42d1f110bce0638f8d0c7e3e2421682f321861922179c0c31cd6181417946498c0a031c7c6873f1f3211c42fa80c31cd622ec2c287ba8c7f030c73586050002031c31cc82b1f1900063b8876d21de40f4000806884d339ac01b8f8d0c0a09a4310c2631f11181620088a908063e4c301c0cb1f1a03247ab80c31da2005c87280cb1f1a030c76880751f120a044f945ef82623ca21f5c3bd086a0fac7c485bb0b022dac7b6401780a2178421e84411f2a0ef400b83e909423c322f0c74f098304f478640178982005c2c08f6c81b705d40bc8f4d01b623f22e5c6cb1f2113061f58393087a1d3c78642d188d629043b841618912058401941a3866a2432089c95b1b22122205ec63106fa027c05e8b250346036c1738fd105a2044c26080bf004102f66a18fd70b5a02f22dfc16913690da62bc83558dc20d520a0c58107cd04d6351813502820bfa166c2cd06d116968778dba8b3713d4601457789360fb22b9c0790f7115c62038e868acf1fdc18e420989be08222b2cf190aca29a43b289ba8acb266c5348a088ac7380c7f48ff4837b))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc35786a10186020400680710181030e00b8f5700223e4c7cb8543017607140e481750fea39ac204800101dd02ee0088f930de643bc4378e6b21863e5c03cc08702dd00fe00884031f25005e00b803f00223e4c0a18e6b10de1aa4128800d22da031201fc0371e1a034c00b4011806e3c3403c8ed1002200fc0be817b1eae3d340a18e6b11521414354812d1e520d7c0ad8f9680f3102c02b800d0896028c4b383bd1b5a200c1f4407586fa2d5a035c0371e1a01660be803f807e3e3403a8e6b11521884383403f80ea22a403a807904be39ac02c80371e1a01ac06a8f4d01ca00fc3de843d08823e541de859b1f2e038c15d8f5680eb016403a805d017501d602c80e700e902ee0068fda80eb039403a80799cd622a4383407584be003415c80c280d700dc786803f00ea39ac0358f95088222a43de406b80ea39ac02c80371e1a00fc04188a90abe1ef435486b304a21adc03c8f5701b601ac7cb916d002d01ae01b80830022157c35986b7077a152403580d10175036e7ab801108ce036c7cb845b195101e62a2807880eb01641e380371e1a014420681431eae04c479480751f2a0ef407a801101e503d601f815901ea10f470f40f38102039429f85431f2e116c0688f4d01e6118c2338bce81e700dc786803f001a02240aa886b1f2101d601f807508820eec044877f0d721ad436889850d221bf40798747058a107425484af0ab6183202ccf930f7e1d9c73586bb0d42050c02c8f568223050c7ab40e58bea00dc786803f01ca3e4c014c445080600a2072c0e501cf003442740e58bea00dc786803f1cd61efc7c988a91b761ef435486b3087a110435b8f95002211c429f80db1f2e034475a80bb9e9a137c05d40dba2ce0d7c00b8f56818739ac7b68f8d04721c42008c40b018639ac25e80108187030c25287d71e5212e47cb80e301b63d5a071c0371e1a05f42a1807881b712943eb8016818b03947cb401195e23b4406183bd094a01441f4843d006e3c340a181311eae3ca43a780110d69030e1de84a5006e3c3420088a900a213b40a184bd07d23b447ab8131087a1d3c79486b9130a1d1a05dc0371e1a05ec06a86a9026e055a057c0d3095a377c8b6408ba2de3ca2043c4ad0bdd01c601b8f0d035e06d47ab8f4d02ee0712037c86f10220f12035d197180500de006803700de04f4735853f1b5a01c4454806b1f261284043843d05a211ac2c2877121de36ec4008ed11eda2e4c286858104ea1d742da408780d63e4c03780370a7e003449d820b1da20ef46dd8f950d66110405d407189ae00da035c06f006e14fc035886f10223492037c06f00e23b42037c03702ea14fc09e8e6b00de3d5c45480798eea36ea037c1d5006d00f61288137207a36345f4838b06020d4c1cd8f908023422412883f900220442000c7710ee6000487786a11b7601bc40081c91da20a747b690dd1f1900de01b840b007901b600680c108be3e642b98f88807b04a4794813d1cd61f5c2568f97006e131c200800d1f2600f443783b7113a1aa435586b321de094435b841b1da201e47a6818900da0344228825680f31f5c25484af00ee035c6c68675059215643e181230e660aac185406b801a10f412b84451da100de03c800d027a39ac01b8f9300d621bc35986b7010e095c21e873b0721021e7c9886f0d661adc20d8ed080f304f473580371f2605d403887bf1da101c60cc819b1b5636b4338403b85da20d201bc03b087a00dc03c81391eae04a4794813d1cd6137445487d7095a3e5c038882d077e0f041de84eb1f2a137c4ad80091bca06d437e853b0eda117c2368f990c9a1ffa038c4dd0b5a2f3c2c085a31eda200435486ab21de422437e90e500e23e5457880d11da2355c7a640718776114c716841d0bb616ec038403b827a39ac01b807902523ca426e805b078e03b46d58dad04160f9c1da83bd1f2a01ec45487d7095a12bc25485ad0e9a12643bb9009028219747b687d90076200415f86a90d56183484486fd03c622ec33a855701ae139c2104079894a04f47358129086901c62f68f98806f01c421e803680e312847c9806b091e04f4735803d10de1aac34e83d280d7102409e8e6a80b315140e2403789423e4c247800d08060edc080813d04ae39ac768803d10de111442286aa8053419c0444017825a3ca2006c0171da2030c73580c71f1a00347cb80291eae18147c4854300f20a042de842d0a6e1a8487781c9055201ba00bc00d1f2e00a47ab85430c0a00dc23587730d42071402c8f0d00523d5c00b80b302ea05e412c4037888a00dc7c94059801a3e5c0148f570a86181401f817d01b63e4c01b8b89011100de00b80b5087a11046bf8f94805302d405987e7019a3b447c6862100521ae405980b50fce3b440648e6b006e005c418819d01163e4c7ca843d1afd00a605980b50fce3b4406486571cd5005e26f801700b23d340148ed102f63c340bc81391ead00a600682190c56137c02c84fb0a0e19bc3f68f4d002e05d40628f5702ee3c3406e8fa303260bb40144059802e05d40068f9704320d9c7c88f8900b23b4406380c51f1a3d5c2de854307521a840e440598432005c0ba83671f223e2402c8f8d019639ac32b919280b3086400b81751f1201e41b38f9102be00347cb829504c6016473580c91eae150c043890680b30864314861f0c56) (ReplayFast.packedGroup 6 0x7426987968003014c0008507014202ac331808113e2109c25a80710116030c22c802708760dc424282db00b6014400580930176127c1a8802b1e963b1c0bd8f048177169c6c28d7a812717f405d80cf012500ae44088ef11c2224c7fd8862804f17fc03880270ebe0ad2013c50700a611642ff887f0002198c05080ab010227c421384b500e2022c0618371090a0b6c02d8027019a00ac24340278a0e11642ff887f0126009c1998d7b0291009e01583071e963dec7b88f2501ae009a049c1210986076c08a83aa80a700042838663014202ac04089f1084e12d4049805308760dc416d883e812702ac2838663014202044f88427096a021c21280710116030c16986e9114210dc04980c703e2194c14b85930bfd014e03880a10116446c05580010a0e198c04089f1084e12d4061843b090a024c0298d7b017700ac0a440018a0e02840558663010227c421384b5010e12ec21280710116030c1a9852f037606e40d7906f0dd20dc4005861f0c520b6437385ff0be6169c24f83510aca000488d82ea8003000406280bb0e863d2c7bd8f711eee1af476340bb837e02ec38482ea818b3d8c7aa8f5b1e3e3d7c75f8309046e175a055c0710142022c05580c38a0e273205dc12f0382084a055c50708aa01c4050808b0dbe031c2ff808f0b3202ac27c8d91093902ae283845508a2015c03880a101161b7c06385ff011e166408981690b2e16a42c2911b0cc617d427980ab0ce202ec0618dc11b4e329c11d84070d2622aa061c0c31b46327c130840711f1030e11b81df0506088c8808721029e328c3d58dcc8177326c6c584ff1b0502ae33683650fd50286283842b01f20d0c00985d10b9e16fc0b386270f4213e40498562811f115421b86de8117058c26280878cda01da040c6351b5d01ee2b28689042501c628383750cc619c46d480ab00e2003c30b837501b209ec50380990f5901e619081fe80ef185c7fb40718a0e0fdc03885070cc60dd47ee84f880e30e9c05589f080df029c4e1406d814e1a04553406b89ee1202034ca23043a245a02cc8cd07ea22f201fc0f111a900f623b81a480732b9c19d8bac806f0dcc166401b922a253419a892c802f29947434011921e07dc4d9400d801a3d5c0968011001a0442008c0011f2a00dc7868e6b00720044454889b17e1004673580111e5212942568f97115200347ab8549035e00dc786803900023e541dd80690d521acc84486fd0d6e38b46f2841d08da175426f8ca51f310046794843d00023e540068f57088210fc7688f9300ae14f41f981751e9a00dc78680d3001a3d5c0008f9500221b544c2908f08a6055c2718f97035e1f9c22f8f99051a3e22008c0371e1a034c0008f95001a3d5c03d916d1f2e06bc0a18e6b115200e4034803d0d51003601b8f0d001a004403585431da2006c7c9803f087a24ec0ba81c50de6261400b808a807f00442a180011f2a01ec10f803f1e52016400bc017026222a200bc0011f2a0eec87790c3006e3c341fc8017160639aa02cc06b1da2006c7c9805700fa00442a18519000200dc786800d0de61dc40e281c908de05d40bb82a101421c8c7a68f8d04e2038472483f11b2213e201fc0110a8600fc02c89850de6107a02cc0371e1a034c8b68010807f00dc78680d30022150c2378771130a45b200dc03f00d63b44008854300023e54037801a807f100401f840b1f2500fe0008f95077600442a1843f00de11ac7358771002e430c1fc4017810e00467cb8017002201ac4548cf91da1004601b8f0d1f2e0044735803900d21aa409b825121de00047ca807b00d63b4402c8f2901a6043c81e803f036a06ec7a68f9107160e3a02ccf9700d63b4401b8f0d002239ac01c806921de06e401fc07d00d900460088017001a411a00dccf91cd500460008f950776006c7c9805900221dbc01f83fb00f6290c4f985f50b0a176c18140599f2600047ca80371e1a14fc21f806f08d639ac3b7877321ca1a843a78ed12306047201fc01b00023e543a990c30ee2004429f843f08d500460008f9521be004200dc0011f2a00dc00d8f0c802f00047ca80371e1a100420584d7002e006e25284b917e201c479440179f2600047ca84111cd621bc35486fd002308241dc4001806e3c3400b8f57000201647684001806e3c3400b8f5700f23d340bb8077000200fc00d843d00223e4c040800d011e03040dd815f1f21023e201812b0d161d5203cc03f001a020400081b50181000600d80111f26100c00b8f57087a3e5c05d8543038a11ac0ba87710002430c03c8e6a807f006c0088f930806005c7ab843d006e3c3422d84251f2e02ec2a181c508d605d40bb876d1e9a0d7c7248f288037005c7ab80111f2600dc786800d007e02fc22d845d1f2e02ec7cc84030a8607140ba81770fea028c7a68e6b003621bc44e800102da1aa48b384df0f221764292403f80223e4c01b8f0d018600fc25284b91e52100c3d180719fe61d1a01fc0c3002e00dc6d5803f1cd61fd4047837d00e2151c0d68b5709ea3252038c03f1cd6023c3fa81750186005c01b8f0d01a23d340d680d50a1214d40dd8f910fc23e2201fc0111f260edc01f80c30a32005c7ab80371e1a011c209886f113a1aa4844813702de191c038853f01a23d3403b80d502ee1b3c0ab838f0c223f0423c82c30ab2400a038c0111f26)) (q (ReplayFast.packedGroup 6 0x1d52060c111027502de088812a815b117c011403383ba3842002c033000a017626c8bc6806700147e58859000b0d2405380050b8a044c019805f027a1fe4815854c806729e409e8005014e1712002c0050066001409480a706920014056813109c2017431a893f13161e2c26980d50a8216d2056c0050b0200ce0948ef2800b0014329864f0caa16d42db8935005620dc114400586920b2c31a8761065a02dc002866506e617dc38d81e707f900163b0834905960cb405b8b290c6a029c81590a320d6044c0a484e1020a016c16f80fb0e36034c1018207006618b40609071039603342d680050b9a15c407e8587015a05e4091887313f621e2066c06f0b6d03164438234804302d4845802080db0f3c0fc803901de182430585791c9610ba01cc03906760cfc062806d0e910316036869e818702cc4db829b1356074a05dc379040a3262036c06d09ae0312036c0bb119202ac01c833f067602ec5cb8b4f00da18d45b680c3020e033423a81390cc6395c2538fc9174a19dc5af4139817603340558039067e0cec5cb83cd02721ebc18683f50a2e1ddc4b88ba52012230420987d0820f130c062c0bb1cbd030e01c833f06762eb41bd837906e622dc4f18afd03ee3c24288879d16ee397c8799125029605440838138817713642d380390676108c26484d900720cec71084d909b60fd45e3406d80da16c424f406d807201b419f833b147628a42d384c9146e0fd451740ab8b5a01be0158e5e807302ac03783470072029c4728a908157136c01c80a701762ab201cc039015619f403740ab89b202aa01cc0ab014e031426c80388157029c0aa80ab01862b942d38add09920fd456340ab82aa030c20080a70d022b4c2d380aa82ab01bc33e80c500dd030e053868b179101b60618155066e0d04036415585ba1364044414f8d022b5a09cc0a702722a640a0c683024d04e619f833b026f2e0426c81270d020952093cb83023e315c09b8127178904de73881390b4e315426c81368273312c26483f5184904de3458c42824f13543478c428247099c18282651eed04861c28918823b31644c7821d159d045677c883282270e040de411182221a24088867d1039044608888170d06214a088c4d91d72203c3418846821f029c32d83db0c02343a084cc65043a2b4a045c08b002d01a60348a6c81df07e41e782e50e561cb43648368802303bc0088a5281df07e407740f9843a0cdc00640f5986e2b7460c89a308ea0cdc1d640f391d603c460c40818102235a077c1f513ed03ae2a18f3881cf087455940e585520a8c50040e3814e0e72070c37d030503764ed8c6281b715442a781f91a1d036607880d783f20ba411083550e5903561df85768087186c02140d38aba149a066c0a70679031e0538a248077037401d40598c760162062c0a70bc5030e0538c14818318ac11240438c260c7a014c043005102ee3418a908143028454d40ab899219e2050c68315a9023e1678c0e8113022405389291aaa2442044c0a714662a6c1a08a1e808f07ec2a982c304a644cc3ea874b0e561c9c02381850db243cc4d485c30b8e1da40bd844305264352040c0f1181d01e61a7884080ef197c73c40718a1a075a02cc6410c8e30f202ac5610b05014e5338f7e805716b42d788610b5a1684261810912e204241fa852c804f26c473f400b91463012000c0710002002c33185070102083418885810b42116402a89d28017141c331816306ee01dc338400180020c4428380010cc62ecc2d0808100e2002c01389f1011d009e2d084f50055002e2838001004e2ecc3318081030e014c03c85a1001616b44b88351093e29cc2c183c701120164045809384660032045c23b053101661e3805881130c3c2fe800d1ad60166497886312321dac4bc40538002168401385070016198c04081870b5a25c41a8849f1b5201c4029823300f2160c4a08745002e380c21285f280a7141c3318081030e0004013800b0b5e2ecc2d0849f06a225c4044805300b2000401385af0b4201e40f2858280b3396c7278e1d02f20162044c0270a0e00043318081093e0d4402983ff19822c2c24184590afa0f8c25b81aa80a700042d08507001625c45d980712236393c0298b0b197a112c2c18079887635c2029c07100022ecc88d8e5b0b5e168402c81771c6210dc5c940278a0e00045d985a100e2023c000805307c615b42838ce9004e0b4c05383010cc618c42d785a1010201c421e89f1096a112c25d85ad0afa079431684851c2a0c5419185ff001a401c03c80891e963d5476384951e49022611d87c9101a0a442b840799c8a393c14487ca80a700042838ce90cc636a42d0808112fa116421289f10dea10dc06040278a0e000433185a1010201c4013800117661684038802b8a0e023a013c6310ffa27c425a84bb00f21ba2000c6630a0e020405080ab084e27c425a84bb010e000401382d30dd20c8403c85950c59009e04389f1097611f2000c0710002198c283808104261a0c382899d141607d453540018a0e014c22c840b0a0e198c04080a100e2022c055842713e212d425d808700021ba402980c308b2009c169859d0bea16d432981fd1fde17fc8038e5f014e10f429f8393022a00ac18980eb006a3f640448ecf1d8a3aec148875480573d5476381591e09009e16986630b62193c45685a70ade) (q (ReplayFast.packedGroup 6 0x19140b0867d013e068407e85070cc6097c3448fe1015d03f601780f70f9e1de4472805d1c2e18f400087290f3e1f34161914701da03f42a98cdf0d121a541e384730d4a041207ec02f01ee1f3c472805d0ef2385c00486590d1204142668c6a813f0024000802f01ee1f3c3c387370e521f34180843d0342012404f817901fa069423c85530aaa19f434488f102a2267c8a284e905160e5420e90df0e8103f604f80fd0cfa000401780f70f9e1ca425e913303f226220b0c68902dd03f601780f70f9e1ca4000809f226607e43bc88e500ba01242c589fe813f027c34384cd1c21027e01780f70f9e1de4472805d0092162c07e40098cb2002464440138b162292004c6591192239402e802f01ee1f3c3bc81a10cb239840b280490b1637da000cd89034200bc00082011a422122000c02f01ee1f3c3cf81a11b120de411381f319c6000403d893f01da027c07b87cf0ef21c04024900d183500060d08d89005e00042e08249040100066c4807b07ae0f7c0d083790cc231440a0802f035a0004283842b002633c40b08419001106b601783c701ee1f3c3bc8049061a362403d81a10cb2027c1bc866102823032004c661039a122466c8a050012225c80a861b02c60cc20d5c4f90091069631e83388343069412581a11b1106960d0802f01ee1f3c394879f014e19642ba86090899068603d802f01ee1f3c3cf868918a216a433e8272833b0c041c48996833740744404197879201720c9c50f012906264138a2a830f36cc0244185802a397a0c1cfbb1f72138c7a9417d83f60ba20bdcfb31f5a0ebc7b4416f9c4213640b74179a26607cc194416f957e2dda03dc00500f5003e0078a1c80eb003c03a416d801e37d20b1c00f03fd057e00782ae82b7003c2144157801e06820aac00f0df105060078fc88277003c5ab4137801e3f42099c00f032d04ae0078590824f003c294411f801e1f6206fc00f01bd030600786e6816f003c38d40af801e19c2056c00f0c59027e267812a812b003c0eb408f8cb237b40478dc8810f141c024407b8cfa01ec0558c4c80f700bc49b40718a3e3ed2036c00f05cd018e232805c8093050408f8136807b0f3402e4015801e01c2008c00f06e6199401584290f8a0f92007c00f028e04ec0ab805d0022100c6f34011801e19ac318863300a20f9c1f683bd19f21152007c0491c56003c2ff8015002200f426b80ac807b01b40088e2b001e00f428c860f0c2e18bc31a82f10372127c198835100c501b626b80148093131c00a403d802a100471585f5001e18c433686330bfe16a420a822f04ee0074018815f1936362c6c38281085a02dc877843d07de418200ac05d027241b400a86310c5e16d200ac6310c6604e431a80150ec6003c318866d0c5e18d40ad8c9a802b16143188633001e329c715863500ae17fc1f6859903b2327c0608c9a80230054252803d0022293c6554011807a00440998c8e807b00542638138802b0044715800f0bfe17d43358615002a100401e80491a82102c69c886f0d521acc84486b702de459c2388a430722347c28d851f1a7a1114093845d198e272427d4049807a38ac00a84010bea18bc31a840b026604b424f8de71bd635cc0aa886e807b0044647862f0c6a04cc24f8caa802b0044335862f0c6604e4647887b09b9004608685fb1c56003c2ff85d30c6218bc31a801103e60064106887d082a097c03d822b02c605e401e80490bce16d420080150c5e18c4618863514ae18cc60381f31c5617d40078835119a03c41588c8b1a0e33fc1e889be802b003c2ff85e90cda18bc30a81cf042a005404a87a0809318bc3188c310c6a295c007866b0c2e19b430a8c3902a61e0c58d8413010e012427c827b02da027c1d9403d8c5e18d41158631186600f433e86330c6a302452c8687015e01b201ec6330c6a19f452c8be3005e03dc60482cf119e003c33686150f9e1f4c3bc8787142230ec502803d024d05e6317817882c718bc31a822b001e38ac2fa86310c6632ec6ee8db90506101c11f84ff0e4a26044c389730b1e1baa03dc00f1c5617fc31a86310022083412f84150bea18bc31984ad197637746dc8283080e08fc27f872500f616240b1847b12f101ee31886330c6a0f8431e865b0f9e1e7c33e897b06ae2672008c00f0c6219b43178635002209dc03d84ad1b35058e318862f04b50046715800f0bfe18bc008859902c605e2008c62f002205e673989868023003c31786310b6a19b413b840b0022362c6c38d93085a430c0b740118c6218d400841778d0604120b4cc1101e2237a0b1c16302d2326c11f8d8282d309142f54163801e329c6c5823b1b4d057e318862f0c6a01ea0adc27f00f5003e0ab86310c5e16e400786730c6218d4106815b0c5e01ec64d415b8272055e26b901080c7185c336862f1bc637ac1b58e6100c5055635986b722cd04ee3178635093d04e6203805c8257132c72f4123827a050c67c81be80bb0174430405380a63e0204dc2670246026c76f4113935e07dc63b411186962662087c03920aa0222079c0f314dd013e0a3804e81eb000429c89f081e703cc07a41078b620012082cdf909b2303a07ec67d162903ee0158c5081ef029c32d86890cfa19646448e5f00562e6417b80f71caa3e6c08740f7897e0012077c63105f9011e088804681a7044407b40cd8222) (ReplayFast.packedGroup 6 0x4140808d990022058432281a51cbe11d4321802b12ca00943bb8a710aa2154c0ad40258c8a3ffc0d24011820a0004322816f08ea05040058d99001e397c015896502aa07ec0228f7900aa125a007cdf71cbe00ac4b284d70079002e005800101c637dc0088179004a38940078e6d1cbe00ac4b2801102f2191464081a4801f397c015896506f20004007402581c6002c6fb801102f2397c01589650c8a06941bc8001020205840128e6d001f04ec051800f00b23f0c460815103210096321802b12ca0094046835b037500960de85210d4d004672f802b12ca19140d2847506f20004356802501d206ec1d18e6d1f86154c008810102c2190c29081511aba356c1a4869680230e8c0dd8e2502a20ec40a38d5a8017002c00881ad018a1a0c72f8df705461434015824f12ca044c71287851cda1e3c459802b0226259403781b50dda021407b4011838601ec0a0800b03ee00440b080671cda00dc0418e5f1fca3fa41e38413024e311a033c011020a002c33080670f8a397a033c161028201ec0fb8101013e01bc0da8cb51cbe1e7439890f300ce1a5c042c4d7000901be4608413039605444c187890b521bfc01e857a806f050403d81f7020a00440b0825304d61c5c37f8cb5188e06d42d4803c80230534005c0c5006e01bc4b2800b02ee02940ab8141013e19140d28e5f002211d40fb8085079e05840548e6d011e06d42a8847a8153094c08a408f918216a42098447011d0296341800b806e031481388b300160214637810105461a3c07d802b12ca044c0d780a904da1c5c3038a82806f031468e837b025600dc0058101204e31bc07e82a300de2594089878f014a39b201bc06f1bee259468e80370295019e180867b02c205040db806702b706d45228e6c806f0dec09583010cf606b43418179006e1e3c0b083cf1cda0b1c0c4414b8d062ca434b412b8cca36a40aa40e380720312051c1bd0275027633284e10336038c053835d072d02467eb8148807704e421c401f80ba04e474040018002397c0de80948003322400088990076052c0f38965003e39b40c9809d0122061432281651bee05e4217900b1f8d02761ba866501450246022868303c900ee64480012071007e64480012076079c0c983750cca056c295831b10ce281c1b685e90c56187c16d803b003e02440d481b102ce0274124812b178102760ec83d48123219c2f4903b0f421fcc048871c803f17a41ba866504ee02740f682b3015e007c0e3403b991200042958a0703260dd4332803b013a275a01dc03b0147115c72f401f8146007c1ea4091940e0b6c1ba836d063602cc0488e7d039220120f3c0ab1911079607a8c6e8387079472f40cf856e033a047c105032e124202ccd1d036a023c0f381eb03d20f3c23b85510cde373c0e1879d1f8619140d280ed2012054402c84e70706148415f82c705f20d2407b41eb9cbe14340bc41e99cbe142c6fb41e7837a397a0aace5f02aa25920c9c1931cbd0796015896483c700f43f240f581ea03c445941df8d0605ba02ec40300b90776204805c83b711a402e41d787ea01720eac4df0919074e26f9072839f137c80f404989fa01220e6c5010091072e215804882cf059c02441c9886201220e3c4ef009107162458048837f142402441bd8a0601220ddc663009106de01c84aa834300e4126419b80721382013c039004d060e01c826e82e300e40b8415b80022262040c0811c3103ce34080f282a7249419a890e824f2be44174125929a28dc5c88af702a62e6a090c68f02dd02fe0fd817d0e561b24671408f9c4a058202ac5790f0218247ea403783ee031200ac46300b9000672f837502b601243328457024e0054015819b000202fc1cc81b7036606ec01b849f06a201540478183024a1d441928148811f135c0d0405586ea056c09380150056380421981d904f900de0008399006d00061ba815b024e0e8402a837502b601240938015005625943328457037e000472a405586ea291c49f40019cda06f400081f9011e0154090825c837f0dd40ad8127002a00ac56c887d04f906f67368fc31bee124c0bc419b9cbe066c83541b984f20bbc3fa419b8a960252071c66501c61382000c0010335044e00081128243000409041b5800225c20d7c001089106b60008fce834b000429641a1800217720bcc0011ded0116000804482cb0004783416180022bf20abc00116bd050600089e2820300045d640fd80022d0207dc00118e503de0008ae681eb000453b409f800222da047c00112dd01ee000895280ab00044bc404f87b20152017c05f009d0096286813a80270a8c55140099196231a000c6591cbe03ec49b8001014e00ba000c0010012004c01780f70f9e1e7c03d809f004901ee0d0807b0c46200c004407b805e023c004807b09963982047c009000203d4012810101fa023c004800101ea009407b87cf0f3e128c1e38cdf147207e4344894e81fb002400080f5004a144c03a81a081eb03dc3e7879f0026002404fc1f30af60f2c268805c811f004c07b87cf0f3e15ec00483cb00ba132c6718e0e801300bc32c8df701ee1f3c3cf800903e61014009c6890002251a004c0f70f9e1de4472805d0012004c024400983420004012837d02ad00060d0802f00020b74004809f0cca0dd416980fd18a2050407a8bf9011d03f60d08361013f)))) (q (q (ReplayFast.packedGroup 6 0xa628a837d06b202740574027800a022415b820d025e23ec7bb402592921a0c0474021807a36fc29840138d1e004c2f28104802700440628037002608f4022864502de0314026868b172a00f40fc8078802700fc008c045006e004c01280ab002217941f34011806e0044010801e804b00840128092802700dc013802900260902013c0090a2a10f401b80110042027400285f5015602bc060806d041a0e74119802700360d7402f401b8bfa006a013c00d073a0274004823906ba3e9c7bd828303163b9c09980268053038c009c00900da002401b80110466004a013c1990291004e010809d026e00341ce82b7004e08e409f81170b66160410e801300aa01da010c005021d00460048037000a01142f28645027a050c67c8021015601440088089002a03ea008c5e5006e00240228645027a050c01080ab19f201441f3800500523864607803501961d7c11980fd001a018408e8187176203e400840358bca00dc00480450c8a04f40a1802119f202ac02883e70052303c0ba8005070201cc00e80350462003408e8bb11eca3ba47be84e5111100a600a8029073a01a2014ccf902e6061c0ae8209074203f428e80e900ba3eea010ccf902e6001401480cb0466008405e800d004a01b409b90331a2e03443dd804b06de042471d86810f6d012e0ed8061051d00960258059004a076c0738bec80b30dbc5fd821d1569012e00a806302120dba014c0730096411c1c08cf902e600a40ca803906fa0a9c0d34039800a02f402c809b007101a607a80fc807327a40ed89ea80530adc07080c08007000c0148f1680131794004401b873a022a004c009009a002405580f31cde00143228037003600e4119800d00d20424048813d0286020c0788eff038205bc3638aa2812308cc32280090036011401c80ab05ea02cc04882390b02007a059c03901fe02cc00f40ff807200143a8801e81bb037404740f38012006c01c8037008a01343228005046600340ed8e19181e352c02e876b0cf1006e00480ab0485002601b8005001200e40228645017615a41b780c503ae006a004c037008a1914004807b80f6415a004c045001200dc0028233001a020473780f301e2246a079d0591a9502060068645000a020473780f31c3203c40eb888a81e72884078888e8103087407980808013031401b80c90c8a002411e807b81fe01ec7378101159e1b1c6134101829e1b1c090407b80f639ba07fc0051c3100fe00280c514e9002601b80c5047a00dc06280c9000a298c01b8009007e076c0b44009806e191407f8e6f007a03c400488b511221e0437d853081ff076c60780f10d6103f602e8fb281f700e407d40dd81ba176438c401b8072006a07dc9430072242c19a8920811700340b8808b027d0236046810481bf00e44a58913066a24aa02cc005017a0054031805901be2e2c1b782a31f5103e60bd8fa907523d9207bcb9d03b62e1a067c32d064e0b4c83540bd8072038c0444097815602f404b80ce81eb06741c48ab8800304e400040ef9baa3d0a074c51b0a42023a05dc0bb02dd038e0ed836e80e3042c038882c81bf065c60740019c82000203bc077000102c6058800081b722b400040d78c9e0002064c5ab000103162d3800081870d3400040c186fa02ba05dc039014e054a046c039014e0232028c19500a2067c7a187e31a2d02ce000865d0afa037a054c1db1719029601b811081471354000409f8d1e023e00084d30002021470c82471c1616b46308c0f007a023c4cc81f901b223740368bf3080a1e943d386e10df60b843058490811f000470585ad18c2303c01e80851c3238444cc80010b5a31845c784170b4e319a046c1a312450216000834f0009020e44880f911cd01ee01c803d01ad00fe01f8c0e80f3384c7ff40718afa03ba020ce671cb6167c0208e1c80df08347be8f65065e3eea033c1391c61016600a8063140100ae02e8fbc804b076c0318968800b000401b8059004a00143408039069500960028039006e412a002c00109b60094015800500bf04e473f4025804a0e72015c001005600dc02cc1071c1501560ee8fa8809b168c000402b800200ac01b804d027e169c705404d80021324022802b0b0a0ab2022c4db000100ae00084db0049004e1528012800b00141a78000800b000467c800506f601e407f81350702030c0b940058002134c67c8005004a0e74015838100e6213c00e804d01760bfc17d866f0c5211642c18143008a413c837822d00aa0d7408b8039013501560c182bd0ad605ec47b4045800200ac039804d0286136467c8025000a0e74022838c805700042648001019233e401080b3004a197409e84d911fe016417d875900be01540e9816b038a00ac0f740558002136447f813d000a04c40648cf9004a0e7402a40598002136409e8005026233e4012839d0c5622140608055808a32c402a87b1041e00e40068f511ec63cd410d87de80ab0014012839d1116223442d8895007201c2022c025000a0d7430e8039024500de26c8000805715fc056402586e60014166401182de2e144a48a9b10962e1a007ce190d021a0c5c38a9b01b62522000ce5f099a0002005c4750c861a52000cc890022003c0058e551cbe37dc3418025005625843c089650df600dc712800102aa06b407a817c806f397c01589650d9a0312008c00f0016) (ReplayFast.packedGroup 5 0x374743400d8012001c08d853b02520114053800300ce007c09681190032003421e80130002063402b80d5002d00060048045014e000409c859f02b2387200bc009014e009444b81cf0a2a06aa009c009008a000c00c8007014e007c08d853b001a0464009839f008a0024053801f07c6035c30c8be105aa040c3f1807f0049004e00180450012029c00f8019000e046c29d800d009e10f4096812900ce046427085e501ae00140b181d5010e3584057809706fe225c04c8eb700410036004811b0bca01141f38c290156004c01981d1045e0024053800d0472346c1cf805302e208ec1c3801701ed001e00480450006029c003801f008a17946ea83e6800f00240228003014e007c00480450006001c05384e10bca035c002801d029201c428a80af03320024022800301ae179405384e1000a001c00e814900e21454674817500b610f400c8d17077a0b5c1959015004304e4020401d80120074010862b01ae058a00ec00901ae41ac19540078012011400180a70bca035c169832d003e03bc117400380321794022800901ae029c0328131028633e409e80430006199416981e101b60cb41958473042e2cfc1178d61004600b401880cb03aa09e404d8187000e021c00e83c707ba02ac73780af09220d8c3be812321ea215c1a281a0803b0f0c4d0806b1fed001e00480a704f217940228005185200e4055805d00dd000e004813101ae000c19586250161000e00c90152056000c0228cf9001204c4021904700e600742c180d7045e0cb4053800d02861794002819506ce16cc0918459000e17f4153809b00de21c401e886c800f0024053802b0b1a3d1a001ce0b2056011400c8cf9001204c4021904700e600742c180a7045e003480a813d0286179418085f5073e001c0d98123000600a412f869b037217f40158291019a034c07540298012029c002867300de026c3f840218012035c09680ce803337542f280450012035c05380050ec6076400c802f003d006e11782388013011401b85e50c8a009c0558009021a001400d80c7011a02ec04480df007a008200dc027018a0024322823302620bd40968129006e17940558005006a00a40338081030e06fc060820d003608e2014c035004e0314004864504662cc40968129026200dc2f280ab041200a40b9808100f500d601b90568053007c0c6803a804f00dc705402580760732010c64308ea147c25840138152023a008c0c51c15002600880c9002600440628009006e009402685e5181e19140028e19004e00a401a806317be2d64559802117d500d65698b8b18ba00846154027800a022415b820d025e009c7bb80e51715)) (q (ReplayFast.packedGroup 4 0x542f84011800a03145c3400f973200dc7134005800a007401b8e28800b006c0028011001e2a9c34780370141003e2c28037001d002e0b7800b0e4d004602288c5003e004432281de802300f42a880a503f2004200fc8c50582078a00ec0ab004d006e2f28e6e802305fc0084003800602fa00cc0030249005e00180468027000c06c401180060602006c003062d00260019132800f000c1714001828a0002002c0c30001000e1998001806e004432280070012046c0228003014e13842f2801f000a00041048dd508b60f9c2d9808705e211540b689b88003001c09480450012029c0018067003e04b408c811b09c2179406b800d07ce10f40008af100ae113c0af80d505a6005a006c005016a02e40038129008a0024053800300ce007c096811909c200642f280d7015615f43e3800d087a013c0818001015a2bc422781d508c2012405785ed031e11fc36f400d8bca0114614801b03a100160038129008a0024053800300ce007c0968119023613842f280d7000a14ec00682d3016e004c1f3811f015615f402b8e1901b600040ea801500c6061c60780f111b5004e00480a700061384022801f01ae00341698007023614ec0948067025a04642f2843d00da000403e8af100ae113c0af8809012a02ac36f83a50f7604e400480a70b3e) (q (ReplayFast.packedGroup 3 0x7401b80010d06027a000c8c5001e004400d8001000617940fc8105018a032401e8013116a01b40068afa8007003c00385e5000a2314007800103f20044082851500da2bdc004872b0d92000c01e8d2f003201d44ef400380062e82003c00517420054001c68101462e1a000c011001e0014000894d118a17940138a45020a02944a7885d0aa603c40038e3d0586000c2868933012a23da000c011001e2314036801f0002009c52280a5129e24cc2a982c3000e03b400b8b2511ed001e2f28105000e1914005401f800a253200dc5f5004d00460228037002100562f28105007a0014462894d002622c2008c0270022) (ReplayFast.packedGroup 0 0x45010a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35606 : (runProg 6 (evenMask 217) (s35606,get4 s35606 0) p35606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  intro h8 h15 h35 h40 h64 h76 h84 h85 h87 h96 h99 h104 h108 h116 h118 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u39 := (R u40 (R u35 (R u7 Z1984 7) 35) 40)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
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
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s35606 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4371 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z895,Z5295,Z895,Z895⟩,⟨Z1818,(R Z5749 u127 127),Z1818,Z1818⟩,⟨(R u57 Z2939 57),Z6628,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4950,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z5422,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z5870 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6840,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5071 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1341,Z5521,Z1341,Z1341⟩,⟨Z2347,Z6120,Z2347,Z2347⟩,⟨Z3503,Z7073,Z3503,Z3503⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5159 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R Z5630 u96 96),Z1553,Z1553⟩,⟨(R u116 Z2602 116),Z6348,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3715,Z7530,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z938 u3 3),Z5322,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z1897 u39 39),Z5792,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u121 Z2958 121),Z6728,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z294,(R Z4978 u127 127),Z294,Z294⟩,⟨Z1191,(R Z5439 u96 96),Z1191,Z1191⟩,⟨(R u108 Z2177 108),Z5980,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3327,Z6893,Z3327,Z3327⟩⟩,⟨⟨Z545,(R Z5091 u84 84),Z545,Z545⟩,⟨Z1385,Z5561,Z1385,Z1385⟩,⟨Z2413,Z6176,Z2413,Z2413⟩,⟨Z3547,Z7194,Z3547,Z3547⟩⟩,⟨⟨Z701,(R Z5185 u84 84),Z701,Z701⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R Z5646 u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u116 Z2693 116),Z6400,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3778,(R Z7635 u85 85),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4648 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z978,Z5359,Z978,Z978⟩,⟨(R u40 Z1928 40),Z5821,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3029 57),Z6751,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5008,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1239 57),Z5474,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2274 108),Z6028,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3382,Z6937,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5115 u84 84) u96 96),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1405,(R Z5586 u127 127),Z1405,Z1405⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6222,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,⟨Z3608,Z7271,Z3608,Z3608⟩⟩,⟨⟨Z774,(R Z5209 u96 96),Z774,Z774⟩,⟨(R u65 Z1695 65),Z5683,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6450 u85 85),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5399,Z1077,Z1077⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5842 u127 127),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6792,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z5045,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5505 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2308,Z6062,Z2308,Z2308⟩,⟨Z3443,Z6983,Z3443,Z3443⟩⟩,⟨⟨Z632,(R Z5134 u84 84),Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5607 u96 96) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6264,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,Z7443,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z817 1),(R Z5243 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5723,Z1755,Z1755⟩,⟨(R Z2848 u39 39),Z6532,(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4420 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,Z5301,Z910,Z910⟩,⟨(R u40 Z1831 40),(R Z5760 u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z2946 57),Z6706,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z269 u8 8),Z4955,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u7 Z1141 7),Z5426,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z5956,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6848,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z486,(R Z5076 u84 84),Z486,Z486⟩,⟨Z1358,(R Z5531 u127 127),Z1358,Z1358⟩,⟨(R u126 Z2384 126),Z6128,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3515,Z7087,Z3515,Z3515⟩⟩,⟨⟨Z683,(R (R Z5164 u84 84) u127 127),Z683,Z683⟩,⟨Z1560,(R Z5634 u96 96),Z1560,Z1560⟩,⟨(R u35 Z2629 35),(R Z6356 u85 85),(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3737,(R Z7568 u85 85),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4554,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z943 u3 3),(R Z5340 u96 96),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1903,Z5798,Z1903,Z1903⟩,⟨(R u121 Z2962 121),Z6733,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z298,(R Z4982 u96 96),Z298,Z298⟩,⟨Z1200,Z5447,Z1200,Z1200⟩,⟨(R u35 Z2204 35),Z5988,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3351,Z6906,Z3351,Z3351⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5095 u84 84),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1389,(R Z5565 u127 127),Z1389,Z1389⟩,⟨(R (R Z2427 u15 15) u39 39),Z6184,(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3564,Z7217,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5189 u84 84) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,(R Z5650 u96 96),Z1614,Z1614⟩,⟨(R u116 Z2698 116),Z6408,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3784,Z7689,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4672 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z987,(R Z5372 u127 127),Z987,Z987⟩,⟨Z1955,Z5830,Z1955,Z1955⟩,⟨(R u57 Z3033 57),Z6764,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5020 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1250 57),Z5484,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6036,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3388,Z6950,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5120 u84 84) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1423 76),(R Z5591 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u108 Z2487 108),Z6234,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3613,Z7298,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5222 u96 96),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1723,Z5694,Z1723,Z1723⟩,⟨Z2757,(R Z6460 u85 85),Z2757,Z2757⟩,Z3840⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z4924 u96 96),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5406,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u40 Z2047 40),Z5847,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 Z3199 126),Z6807,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5049,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5509 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6080,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,Z6993,Z3454,Z3454⟩⟩,⟨⟨Z644,(R Z5141 u84 84),Z644,Z644⟩,⟨(R Z1495 u85 85),(R Z5612 u96 96),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2548 121),Z6294,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,Z7453,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z845 65),Z5261,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,(R Z5731 u127 127),Z1760,Z1760⟩,⟨Z2854,Z6548,Z2854,Z2854⟩,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4456 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z914 u84 84),(R Z5306 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5776,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u121 Z2950 121),Z6715,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z285,Z4963,Z285,Z285⟩,⟨(R u7 Z1148 7),(R Z5431 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5964,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3317,Z6885,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5081 u84 84),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1372,(R Z5541 u127 127),Z1372,Z1372⟩,⟨(R u126 Z2391 126),Z6138,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3522,(R Z7117 u85 85),Z3522,Z3522⟩⟩,⟨⟨Z687,(R Z5173 u84 84),Z687,Z687⟩,⟨(R Z1574 u15 15),(R Z5638 u96 96),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R Z2635 u52 52),Z6368,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3750,Z7588,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4595,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R Z5344 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1914,Z5805,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6738,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4986 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u8 8),Z5456,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R Z2212 u44 44),Z5996,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3357,Z6918,Z3357,Z3357⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5101 u84 84) u127 127),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1393,Z5578,Z1393,Z1393⟩,⟨Z2440,Z6194,Z2440,Z2440⟩,⟨Z3572,Z7240,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),(R Z5195 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u64 Z1624 64),Z5656,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u116 Z2709 116),Z6418,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3803,Z7711,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4730 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,Z5383,Z1027,Z1027⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5834 u127 127),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z3058 121),Z6771,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z387,Z5034,Z387,Z387⟩,⟨(R u121 Z1271 121),Z5489,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6044,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3415,Z6961,Z3415,Z3415⟩⟩,⟨⟨Z609,(R (R Z5124 u84 84) u96 96),Z609,Z609⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5597 u96 96) u127 127),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u57 Z2509 57),Z6242,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,Z7353,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z791 76),(R Z5234 u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1732,(R Z5701 u127 127),Z1732,Z1732⟩,⟨(R (R Z2770 u85 85) u118 118),(R Z6484 u85 85),(R (R Z2770 u85 85) u118 118),(R (R Z2770 u85 85) u118 118)⟩,Z3861⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4931,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1114,Z5413,Z1114,Z1114⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),(R Z5851 u127 127),(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6812,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z459,(R Z5053 u127 127),Z459,Z459⟩,⟨Z1326,(R Z5513 u96 96),Z1326,Z1326⟩,⟨Z2332,Z6100,Z2332,Z2332⟩,⟨Z3470,Z7045,Z3470,Z3470⟩⟩,⟨⟨Z650,(R (R Z5147 u84 84) u127 127),Z650,Z650⟩,⟨(R Z1499 u85 85),(R Z5617 u96 96),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2560,Z6308,Z2560,Z2560⟩,⟨Z3691,(R Z7502 u85 85),Z3691,Z3691⟩⟩,⟨⟨(R Z859 u85 85),(R Z5276 u127 127),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1764,Z5736,Z1764,Z1764⟩,⟨(R (R Z2876 u87 87) u127 127),Z6568,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R (R Z4138 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4464 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z919,(R Z5311 u127 127),Z919,Z919⟩,⟨Z1888,(R Z5782 u127 127),Z1888,Z1888⟩,⟨(R u121 Z2954 121),(R Z6719 u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z289,Z4968,Z289,Z289⟩,⟨Z1184,(R Z5435 u96 96),Z1184,Z1184⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5972,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3321,(R Z6889 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z522 76),(R Z5086 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,Z5552,Z1378,Z1378⟩,⟨Z2401,Z6166,Z2401,Z2401⟩,⟨Z3531,Z7137,Z3531,Z3531⟩⟩,⟨⟨Z695,(R (R Z5177 u84 84) u127 127),Z695,Z695⟩,⟨Z1591,(R (R Z5642 u96 96) u127 127),Z1591,Z1591⟩,⟨(R u116 Z2646 116),Z6380,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3757,Z7596,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4622,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,(R Z5348 u96 96),Z972,Z972⟩,⟨Z1922,Z5812,Z1922,Z1922⟩,⟨(R u57 Z3019 57),Z6745,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4990 u96 96) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5463 u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u108 Z2222 108),Z6008,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3375,Z6923,Z3375,Z3375⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5110 u84 84),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1398,Z5582,Z1398,Z1398⟩,⟨(R Z2451 u127 127),Z6202,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3593,Z7254,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z749 71),Z5205,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5665,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6438,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,⟨Z3823,Z7742,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4905 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R Z5389 u127 127),Z1046,Z1046⟩,⟨(R (R Z1976 u104 104) u118 118),Z5838,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3071,Z6782,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),Z5038,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5499,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6052,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3427,(R Z6972 u85 85),Z3427,Z3427⟩⟩,⟨⟨(R Z623 u15 15),(R Z5128 u84 84),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1461,(R Z5601 u96 96),Z1461,Z1461⟩,⟨(R u57 Z2522 57),Z6254,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3649,(R Z7423 u85 85),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z802 76),(R Z5239 u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1744,(R Z5707 u127 127),Z1744,Z1744⟩,⟨Z2830,Z6500,Z2830,Z2830⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4936 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1125 u85 85) u118 118),(R Z5418 u96 96),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R u57 Z2095 57),Z5864,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,Z6829,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z467 76),(R Z5061 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1337,(R Z5517 u96 96),Z1337,Z1337⟩,⟨Z2342,Z6112,Z2342,Z2342⟩,⟨Z3488,Z7059,Z3488,Z3488⟩⟩,⟨⟨Z654,(R Z5155 u84 84),Z654,Z654⟩,⟨(R u126 Z1544 126),(R (R Z5624 u96 96) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6318,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3708,Z7513,Z3708,Z3708⟩⟩,⟨⟨Z879,(R Z5284 u127 127),Z879,Z879⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u39 39),(R Z5742 u127 127),(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R u35 (R Z1787 u3 3) 35) u39 39)⟩,⟨(R u40 Z2888 40),Z6600,(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4392,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R Z5297 u127 127),Z899,Z899⟩,⟨(R u40 (R u35 Z1819 35) 40),(R Z5751 u127 127),(R u40 (R u35 Z1819 35) 40),(R u40 (R u35 Z1819 35) 40)⟩,⟨(R u57 Z2940 57),Z6664,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z247,(R Z4951 u127 127),Z247,Z247⟩,⟨(R u7 Z1135 7),Z5423,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R Z5871 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6842,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5072 u84 84) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1346,Z5524,Z1346,Z1346⟩,⟨(R u126 Z2377 126),(R Z6122 u85 85),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z7074,Z3505,Z3505⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5161 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1554,(R (R Z5631 u96 96) u127 127),Z1554,Z1554⟩,⟨(R Z2611 u118 118),Z6350,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3716,Z7531,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u3 3),Z5324,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1898,Z5794,Z1898,Z1898⟩,⟨(R u121 Z2959 121),Z6730,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z295,(R Z4979 u96 96),Z295,Z295⟩,⟨Z1193,(R Z5440 u96 96),Z1193,Z1193⟩,⟨Z2187,(R Z5982 u85 85),Z2187,Z2187⟩,⟨Z3328,Z6895,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z573 76),(R Z5092 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1386,Z5562,Z1386,Z1386⟩,⟨(R (R Z2423 u15 15) u39 39),Z6178,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3550,Z7202,Z3550,Z3550⟩⟩,⟨⟨Z702,(R (R Z5186 u84 84) u127 127),Z702,Z702⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5647 u96 96),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u116 Z2694 116),(R Z6402 u85 85),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3780,(R Z7644 u85 85),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z981,Z5361,Z981,Z981⟩,⟨Z1931,(R Z5822 u127 127),Z1931,Z1931⟩,⟨(R u57 Z3030 57),Z6753,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z361 71),Z5010,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),Z5477,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6030,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3384,Z6938,Z3384,Z3384⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5116 u84 84) u96 96),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1407,(R Z5587 u96 96),Z1407,Z1407⟩,⟨(R u40 Z2463 40),Z6224,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3609,Z7293,Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z5215,(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R u65 Z1703 65),Z5685,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6452 u85 85),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4919 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5400,Z1079,Z1079⟩,⟨(R u40 Z2041 40),Z5843,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6793,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5046 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5506,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2310,Z6068,Z2310,Z2310⟩,⟨Z3445,Z6984,Z3445,Z3445⟩⟩,⟨⟨Z635,(R Z5136 u84 84),Z635,Z635⟩,⟨Z1476,(R Z5608 u96 96),Z1476,Z1476⟩,⟨(R u121 Z2542 121),Z6272,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3670,Z7444,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z821 1),(R Z5245 u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1757,(R Z5724 u127 127),Z1757,Z1757⟩,⟨(R Z2849 u39 39),Z6534,(R Z2849 u39 39),(R Z2849 u39 39)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4423 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z911 u84 84),(R Z5302 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5766,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2947 57),Z6708,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z270 u8 8),Z4957,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u7 Z1143 7),Z5427,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6860,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z491,(R Z5077 u84 84),Z491,Z491⟩,⟨Z1363,Z5534,Z1363,Z1363⟩,⟨(R u126 Z2386 126),Z6130,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,Z7092,Z3517,Z3517⟩⟩,⟨⟨Z684,(R Z5169 u84 84),Z684,Z684⟩,⟨Z1564,(R Z5635 u96 96),Z1564,Z1564⟩,⟨(R u35 Z2630 35),Z6358,(R u35 Z2630 35),(R u35 Z2630 35)⟩,⟨Z3738,(R Z7569 u85 85),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4570,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R Z5341 u96 96),Z958,Z958⟩,⟨Z1905,Z5799,Z1905,Z1905⟩,⟨(R u121 Z2963 121),Z6734,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4983 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1203 u8 8),Z5452,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u35 Z2206 35),Z5990,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3352,Z6909,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z577 76),(R Z5096 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1390,(R Z5571 u127 127),Z1390,Z1390⟩,⟨Z2428,(R Z6186 u85 85),Z2428,Z2428⟩,⟨Z3568,Z7224,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z736 71),(R Z5190 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u64 Z1615 64),(R (R Z5651 u96 96) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u116 Z2700 116),Z6410,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3786,Z7694,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4702,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z992 u52 52),Z5375,(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1957,(R Z5831 u127 127),Z1957,Z1957⟩,⟨(R u57 Z3034 57),Z6766,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),Z5026,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),Z5486,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2279 108),Z6038,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3390,Z6951,Z3390,Z3390⟩⟩,⟨⟨Z599,(R (R Z5121 u84 84) u96 96),Z599,Z599⟩,⟨Z1424,(R Z5592 u96 96),Z1424,Z1424⟩,⟨(R u108 Z2493 108),Z6236,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3620,Z7310,Z3620,Z3620⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z5224,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1724,Z5696,Z1724,Z1724⟩,⟨(R Z2766 u118 118),(R Z6464 u85 85),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z4926,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5407 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z5848,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R u126 Z3205 126),Z6808,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z436,(R Z5050 u127 127),Z436,Z436⟩,⟨Z1315,(R Z5510 u96 96),Z1315,Z1315⟩,⟨Z2323,Z6090,Z2323,Z2323⟩,⟨Z3456,Z7001,Z3456,Z3456⟩⟩,⟨⟨Z646,(R Z5142 u84 84),Z646,Z646⟩,⟨Z1496,(R Z5613 u96 96),Z1496,Z1496⟩,⟨(R u121 Z2550 121),Z6296,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3679,Z7490,Z3679,Z3679⟩⟩,⟨⟨(R u65 Z847 65),Z5265,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1761,Z5732,Z1761,Z1761⟩,⟨(R Z2872 u127 127),Z6558,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4459 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,Z5308,Z915,Z915⟩,⟨Z1871,Z5777,Z1871,Z1871⟩,⟨(R u121 Z2951 121),Z6716,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z286,Z4964,Z286,Z286⟩,⟨(R u7 Z1149 7),(R Z5432 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5966,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3318,Z6886,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R Z5082 u84 84),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1373,Z5549,Z1373,Z1373⟩,⟨(R u126 Z2393 126),Z6146,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,Z7120,Z3524,Z3524⟩⟩,⟨⟨Z689,(R Z5174 u84 84),Z689,Z689⟩,⟨(R Z1577 u15 15),(R Z5639 u96 96),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u116 Z2640 116),Z6370,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3753,Z7589,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4602,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5345 u96 96),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1919,(R Z5806 u127 127),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6739,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4987 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,Z5457,Z1224,Z1224⟩,⟨(R u108 Z2216 108),Z5998,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3359,Z6919,Z3359,Z3359⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5102 u84 84) u96 96),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1394,Z5579,Z1394,Z1394⟩,⟨(R Z2448 u127 127),Z6196,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3574,Z7247,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z745 71),Z5199,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u64 Z1626 64),Z5659,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6420,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,⟨Z3805,Z7733,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4731 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,Z5384,Z1032,Z1032⟩,⟨(R (R Z1973 u104 104) u118 118),Z5835,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z3059 121),Z6773,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5035 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),Z5491,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6046,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3422,Z6962,Z3422,Z3422⟩⟩,⟨⟨Z618,(R (R Z5125 u84 84) u96 96),Z618,Z618⟩,⟨Z1447,(R Z5598 u96 96),Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z6244,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7354,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z795 76),(R Z5235 u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1734,(R Z5704 u127 127),Z1734,Z1734⟩,⟨Z2825,(R Z6490 u85 85),Z2825,Z2825⟩,Z3862⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4933,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1116,(R Z5414 u127 127),Z1116,Z1116⟩,⟨Z2083,(R Z5852 u127 127),Z2083,Z2083⟩,⟨(R u64 Z3219 64),(R Z6819 u85 85),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z461 u12 12),Z5054,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1328,(R Z5514 u96 96),Z1328,Z1328⟩,⟨Z2334,Z6104,Z2334,Z2334⟩,⟨Z3471,Z7054,Z3471,Z3471⟩⟩,⟨⟨Z651,(R Z5148 u84 84),Z651,Z651⟩,⟨(R u126 Z1533 126),(R Z5618 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6310,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3692,(R Z7503 u85 85),Z3692,Z3692⟩⟩,⟨⟨Z864,Z5277,Z864,Z864⟩,⟨(R u35 Z1767 35),(R Z5737 u127 127),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6572,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,(R (R Z4139 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4466 u96 96) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R Z5312 u127 127),Z922,Z922⟩,⟨(R Z1893 u39 39),(R Z5785 u127 127),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u121 Z2955 121),Z6720,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z291,Z4971,Z291,Z291⟩,⟨Z1186,(R Z5436 u96 96),Z1186,Z1186⟩,⟨(R u108 Z2164 108),Z5974,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3322,Z6890,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5087 u84 84) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1379,Z5557,Z1379,Z1379⟩,⟨Z2402,Z6168,Z2402,Z2402⟩,⟨Z3534,Z7149,Z3534,Z3534⟩⟩,⟨⟨Z696,(R Z5181 u84 84),Z696,Z696⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5643 u96 96),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u116 Z2648 116),Z6390,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3763,Z7602,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4630,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5350 u96 96),Z973,Z973⟩,⟨Z1923,(R Z5813 u127 127),Z1923,Z1923⟩,⟨(R u57 Z3020 57),Z6747,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4998,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5471,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R Z2241 u99 99),Z6018,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3376,Z6932,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z586 76),(R Z5112 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1399,(R Z5583 u127 127),Z1399,Z1399⟩,⟨(R Z2452 u127 127),Z6204,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3594,Z7257,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z751 71),Z5206,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z5669,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2719,Z6440,Z2719,Z2719⟩,⟨Z3824,Z7745,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4906 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1047,Z5393,Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z5839,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),Z6783,(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),Z5039,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z5501,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6054 u85 85),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3428,(R Z6974 u85 85),Z3428,Z3428⟩⟩,⟨⟨(R Z625 u15 15),(R Z5130 u84 84),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1464,(R Z5602 u96 96),Z1464,Z1464⟩,⟨(R u57 Z2525 57),Z6256,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3651,(R Z7424 u85 85),Z3651,Z3651⟩⟩,⟨⟨(R Z808 u96 96),(R Z5240 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1746,Z5715,Z1746,Z1746⟩,⟨Z2832,Z6512,Z2832,Z2832⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4939 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1126 u85 85) u118 118),Z5419,(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨(R u121 Z2112 121),Z5866,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3237 u61 61),Z6831,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5066 u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1338,(R Z5518 u96 96),Z1338,Z1338⟩,⟨Z2344,Z6114,Z2344,Z2344⟩,⟨Z3489,Z7068,Z3489,Z3489⟩⟩,⟨⟨Z657,(R (R Z5156 u84 84) u127 127),Z657,Z657⟩,⟨(R u126 Z1545 126),(R Z5625 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6320,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3710,Z7522,Z3710,Z3710⟩⟩,⟨⟨Z882,Z5288,Z882,Z882⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u39 39),Z5744,(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R u35 (R Z1788 u3 3) 35) u39 39)⟩,⟨(R u64 (R u40 Z2898 40) 64),Z6606,(R u64 (R u40 Z2898 40) 64),(R u64 (R u40 Z2898 40) 64)⟩,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4408,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z5299,Z907,Z907⟩,⟨(R u35 Z1822 35),(R Z5752 u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u57 Z2941 57),Z6670,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z267,Z4952,Z267,Z267⟩,⟨(R u7 Z1137 7),Z5424,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),(R Z5872 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6845,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u76 Z482 76),(R Z5073 u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1347,Z5525,Z1347,Z1347⟩,⟨(R u126 Z2380 126),(R Z6124 u85 85),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3509,Z7085,Z3509,Z3509⟩⟩,⟨⟨Z679,(R Z5162 u84 84),Z679,Z679⟩,⟨Z1555,(R Z5632 u96 96),Z1555,Z1555⟩,⟨Z2613,Z6352,Z2613,Z2613⟩,⟨Z3733,Z7540,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4510 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u3 3),Z5325,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1899,(R Z5795 u127 127),Z1899,Z1899⟩,⟨(R u121 Z2960 121),Z6731,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z296,(R Z4980 u96 96),Z296,Z296⟩,⟨Z1195,(R Z5441 u96 96),Z1195,Z1195⟩,⟨Z2189,(R Z5984 u85 85),Z2189,Z2189⟩,⟨Z3337,Z6898,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z574 76),(R Z5093 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1387,Z5563,Z1387,Z1387⟩,⟨(R (R Z2425 u15 15) u39 39),Z6180,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3551,Z7205,Z3551,Z3551⟩⟩,⟨⟨Z703,(R Z5187 u84 84),Z703,Z703⟩,⟨Z1611,(R Z5648 u96 96),Z1611,Z1611⟩,⟨(R u116 Z2695 116),(R Z6404 u85 85),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3782,(R Z7652 u85 85),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4670 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,(R Z5362 u127 127),Z982,Z982⟩,⟨(R u40 Z1937 40),Z5828,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z3031 57),Z6754,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5011 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),Z5479,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2276 108),Z6032,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3385,Z6946,Z3385,Z3385⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5117 u84 84) u96 96),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1409,(R Z5588 u96 96),Z1409,Z1409⟩,⟨(R u64 (R u40 Z2474 40) 64),Z6230,(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,⟨Z3610,Z7294,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z5220,(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R u65 Z1704 65),(R Z5686 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6454 u85 85),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3837⟩⟩,⟨⟨⟨Z141,(R (R Z4920 u84 84) u127 127),Z141,Z141⟩,⟨Z1082,Z5401,Z1082,Z1082⟩,⟨(R u40 Z2042 40),Z5844,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6795,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z5047,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1312 u58 58),(R Z5507 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6070,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3446,Z6991,Z3446,Z3446⟩⟩,⟨⟨Z638,(R (R Z5137 u84 84) u127 127),Z638,Z638⟩,⟨Z1479,(R Z5610 u96 96),Z1479,Z1479⟩,⟨(R u121 Z2544 121),Z6284,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3674,Z7445,Z3674,Z3674⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5246 u96 96) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z5728,Z1758,Z1758⟩,⟨(R Z2850 u39 39),Z6536,(R Z2850 u39 39),(R Z2850 u39 39)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4442 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z912 u84 84),Z5304,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u108 Z1859 108),Z5772,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6713,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z271 u8 8),Z4959,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u7 Z1145 7),Z5429,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z5960,Z2131,Z2131⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6862,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z493,(R Z5078 u84 84),Z493,Z493⟩,⟨Z1368,Z5539,Z1368,Z1368⟩,⟨(R u126 Z2388 126),Z6134,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z7097,Z3519,Z3519⟩⟩,⟨⟨Z685,(R Z5170 u84 84),Z685,Z685⟩,⟨Z1566,(R Z5636 u96 96),Z1566,Z1566⟩,⟨(R u35 Z2632 35),Z6360,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3739,Z7578,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4590,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5342 u96 96),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1908,Z5800,Z1908,Z1908⟩,⟨(R u121 Z2964 121),Z6735,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u39 39),(R Z4984 u96 96),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u39 39),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u39 39)⟩,⟨(R Z1205 u8 8),(R Z5453 u127 127),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u35 Z2207 35),Z5992,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3353,Z6911,Z3353,Z3353⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5097 u84 84),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1391,(R Z5576 u127 127),Z1391,Z1391⟩,⟨Z2429,(R Z6188 u85 85),Z2429,Z2429⟩,⟨Z3569,(R Z7227 u85 85),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5191 u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u64 Z1616 64),(R (R Z5652 u96 96) u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u116 Z2703 116),Z6412,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3789,Z7697,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4707 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z995 u52 52),Z5380,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1959,Z5832,Z1959,Z1959⟩,⟨(R u121 Z3046 121),Z6768,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),Z5027,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1268 121),(R Z5487 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6040,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3412,Z6956,Z3412,Z3412⟩⟩,⟨⟨Z605,(R (R Z5122 u84 84) u96 96),Z605,Z605⟩,⟨(R u76 Z1430 76),(R Z5595 u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6238,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3632,Z7322,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z785 76),Z5227,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1726,(R Z5697 u127 127),Z1726,Z1726⟩,⟨(R (R Z2767 u85 85) u118 118),(R Z6470 u85 85),(R (R Z2767 u85 85) u118 118),(R (R Z2767 u85 85) u118 118)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z4927,(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5409,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),(R Z5849 u127 127),(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,⟨(R u126 Z3206 126),Z6809,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z440,Z5051,Z440,Z440⟩,⟨Z1322,(R Z5511 u96 96),Z1322,Z1322⟩,⟨Z2325,Z6092,Z2325,Z2325⟩,⟨Z3458,Z7015,Z3458,Z3458⟩⟩,⟨⟨Z647,(R Z5145 u84 84),Z647,Z647⟩,⟨(R Z1497 u85 85),(R Z5615 u96 96),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u121 Z2551 121),Z6300,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,Z7491,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z851 65),Z5266,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,Z5733,Z1762,Z1762⟩,⟨(R (R Z2873 u87 87) u127 127),Z6560,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4462 u96 96),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z916 u84 84),(R Z5309 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1877,(R Z5778 u127 127),Z1877,Z1877⟩,⟨(R u121 Z2952 121),Z6717,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z287,(R Z4965 u127 127),Z287,Z287⟩,⟨Z1182,(R Z5433 u96 96),Z1182,Z1182⟩,⟨(R (R Z2160 u44 44) u58 58),Z5968,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3319,Z6887,Z3319,Z3319⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5083 u84 84),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1374,(R Z5550 u127 127),Z1374,Z1374⟩,⟨(R u126 Z2394 126),Z6148,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3525,Z7127,Z3525,Z3525⟩⟩,⟨⟨Z692,(R Z5175 u84 84),Z692,Z692⟩,⟨(R Z1578 u15 15),(R Z5640 u96 96),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u116 Z2643 116),Z6372,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3754,Z7591,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,Z4614,Z35,Z35⟩,⟨(R Z969 u87 87),(R Z5346 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1920,Z5809,Z1920,Z1920⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6740,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4988 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5461,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u108 Z2219 108),Z6000,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3372,(R Z6920 u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z583 76),(R Z5107 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1395,(R Z5580 u127 127),Z1395,Z1395⟩,⟨Z2449,Z6198,Z2449,Z2449⟩,⟨Z3589,Z7248,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z746 71),Z5201,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6426,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3806,Z7738,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4732 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,Z5386,Z1038,Z1038⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5836 u127 127),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z3060 121),Z6779,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z392 1),Z5036,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z5493 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2285 108),Z6048,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3424,Z6965,Z3424,Z3424⟩⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5126 u84 84) u96 96) u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1458,(R Z5599 u96 96),Z1458,Z1458⟩,⟨(R u57 Z2515 57),(R Z6248 u85 85),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,Z7401,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z797 76),(R Z5236 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1735,Z5705,Z1735,Z1735⟩,⟨Z2826,(R Z6492 u85 85),Z2826,Z2826⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4934,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z5416 u127 127),Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R Z5859 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3220 64),(R Z6821 u85 85),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5056 u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1331,(R Z5515 u96 96),Z1331,Z1331⟩,⟨Z2336,Z6108,Z2336,Z2336⟩,⟨Z3472,Z7055,Z3472,Z3472⟩⟩,⟨⟨Z652,(R Z5150 u84 84),Z652,Z652⟩,⟨(R u126 Z1535 126),(R Z5619 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6312,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3696,(R Z7504 u85 85),Z3696,Z3696⟩⟩,⟨⟨Z875,Z5278,Z875,Z875⟩,⟨(R u35 Z1773 35),Z5739,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2878,Z6580,Z2878,Z2878⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4467 u96 96) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z5314 u96 96),Z926,Z926⟩,⟨(R Z1894 u39 39),(R Z5788 u127 127),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u121 Z2956 121),Z6721,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z292,Z4975,Z292,Z292⟩,⟨Z1187,(R Z5437 u96 96),Z1187,Z1187⟩,⟨Z2171,Z5976,Z2171,Z2171⟩,⟨Z3325,Z6891,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z529 76),(R Z5088 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1381,(R Z5558 u127 127),Z1381,Z1381⟩,⟨Z2404,Z6172,Z2404,Z2404⟩,⟨Z3545,Z7191,Z3545,Z3545⟩⟩,⟨⟨Z699,(R (R Z5182 u84 84) u127 127),Z699,Z699⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z5644 u96 96),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2657,Z6392,Z2657,Z2657⟩,⟨Z3775,(R Z7633 u85 85),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z975,(R (R Z5351 u96 96) u127 127),Z975,Z975⟩,⟨Z1924,(R Z5816 u127 127),Z1924,Z1924⟩,⟨(R u57 Z3021 57),Z6749,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z329 71),Z5000,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5472 u127 127),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6020,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3378,Z6933,Z3378,Z3378⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5113 u84 84),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1401,Z5584,Z1401,Z1401⟩,⟨(R Z2453 u127 127),Z6210,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3595,Z7262,Z3595,Z3595⟩⟩,⟨⟨Z754,(R Z5207 u127 127),Z754,Z754⟩,⟨(R u65 Z1692 65),Z5670,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,Z6446,Z2735,Z2735⟩,⟨Z3825,Z7747,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4908 u84 84) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,Z5397,Z1049,Z1049⟩,⟨(R u71 Z2019 71),Z5840,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6785,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5041 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5502 u127 127),Z1288,Z1288⟩,⟨(R u108 Z2289 108),(R Z6056 u85 85),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3430,(R Z6981 u85 85),Z3430,Z3430⟩⟩,⟨⟨Z628,(R Z5131 u84 84),Z628,Z628⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5603 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6260,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R Z7433 u85 85),Z3661,Z3661⟩⟩,⟨⟨Z811,(R Z5241 u96 96),Z811,Z811⟩,⟨Z1750,(R Z5716 u127 127),Z1750,Z1750⟩,⟨Z2836,Z6522,Z2836,Z2836⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4946,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1127 u85 85) u118 118),Z5420,(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨(R u121 Z2115 121),(R Z5868 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6833,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z476,(R Z5068 u84 84),Z476,Z476⟩,⟨Z1339,(R Z5519 u96 96),Z1339,Z1339⟩,⟨Z2345,Z6116,Z2345,Z2345⟩,⟨Z3498,Z7069,Z3498,Z3498⟩⟩,⟨⟨Z663,(R Z5157 u84 84),Z663,Z663⟩,⟨(R u126 Z1546 126),(R Z5628 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2589 116),Z6328,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3712,Z7523,Z3712,Z3712⟩⟩,⟨⟨Z885,Z5290,Z885,Z885⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u39 39),Z5745,(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R u35 (R Z1790 u3 3) 35) u39 39)⟩,⟨(R u116 Z2911 116),Z6620,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4418 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,Z5300,Z908,Z908⟩,⟨(R u40 (R u35 Z1825 35) 40),Z5759,(R u40 (R u35 Z1825 35) 40),(R u40 (R u35 Z1825 35) 40)⟩,⟨(R u57 Z2945 57),Z6672,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4953 u96 96),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u7 Z1139 7),Z5425,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z5954,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6847,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z485,(R (R Z5075 u84 84) u96 96),Z485,Z485⟩,⟨Z1349,Z5529,Z1349,Z1349⟩,⟨(R u126 Z2382 126),Z6126,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3512,Z7086,Z3512,Z3512⟩⟩,⟨⟨Z680,(R Z5163 u84 84),Z680,Z680⟩,⟨Z1557,(R Z5633 u96 96),Z1557,Z1557⟩,⟨(R u35 Z2625 35),(R Z6354 u85 85),(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3735,Z7543,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4543,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u3 3),(R Z5326 u127 127),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1902,Z5796,Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z6732,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z297,(R Z4981 u96 96),Z297,Z297⟩,⟨Z1197,(R (R Z5442 u96 96) u127 127),Z1197,Z1197⟩,⟨(R u35 Z2200 35),Z5986,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3341,Z6900,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z575 76),(R Z5094 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1388,Z5564,Z1388,Z1388⟩,⟨(R (R Z2426 u15 15) u39 39),Z6182,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3563,Z7206,Z3563,Z3563⟩⟩,⟨⟨Z704,(R Z5188 u84 84),Z704,Z704⟩,⟨Z1612,(R (R Z5649 u96 96) u127 127),Z1612,Z1612⟩,⟨(R u116 Z2697 116),Z6406,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3783,Z7688,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4671 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z984,Z5369,Z984,Z984⟩,⟨(R (R Z1949 u46 46) u54 54),Z5829,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z6756,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),Z5018,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R Z5480 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6034,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3386,Z6949,Z3386,Z3386⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5118 u84 84) u96 96),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1412,(R Z5589 u96 96),Z1412,Z1412⟩,⟨(R u108 Z2481 108),Z6232,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3611,Z7297,Z3611,Z3611⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5221 u127 127),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1712,(R Z5692 u127 127),Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6456 u85 85),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3839⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z4921,(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1088,(R Z5402 u127 127),Z1088,Z1088⟩,⟨(R u40 Z2044 40),(R Z5846 u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 Z3198 126),Z6796,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),Z5048,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5508 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6078,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3447,Z6992,Z3447,Z3447⟩⟩,⟨⟨Z641,(R Z5138 u84 84),Z641,Z641⟩,⟨Z1485,(R Z5611 u96 96),Z1485,Z1485⟩,⟨(R u121 Z2547 121),Z6292,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3675,Z7450,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z840 65),(R Z5257 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,Z5730,Z1759,Z1759⟩,⟨Z2852,Z6538,Z2852,Z2852⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4443 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z5305,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1860 116),(R Z5773 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2949 121),Z6714,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z273 u8 8),Z4961,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u7 Z1146 7),(R Z5430 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z5962,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6884,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5079 u84 84),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1369,Z5540,Z1369,Z1369⟩,⟨(R u126 Z2390 126),Z6136,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,(R Z7107 u85 85),Z3521,Z3521⟩⟩,⟨⟨Z686,(R Z5172 u84 84),Z686,Z686⟩,⟨Z1568,(R (R Z5637 u96 96) u127 127),Z1568,Z1568⟩,⟨(R u35 Z2633 35),Z6362,(R u35 Z2633 35),(R u35 Z2633 35)⟩,⟨Z3741,Z7582,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5343 u96 96),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1911,(R Z5801 u127 127),Z1911,Z1911⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6737,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4985 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1206 u8 8),Z5455,(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u35 Z2209 35),Z5994,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3355,Z6916,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z580 76),(R Z5100 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1392,Z5577,Z1392,Z1392⟩,⟨Z2431,Z6192,Z2431,Z2431⟩,⟨Z3570,(R Z7237 u85 85),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5192 u84 84) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1623,Z5653,Z1623,Z1623⟩,⟨(R u116 Z2704 116),Z6416,(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3801,Z7704,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R Z5381 u127 127),Z1025,Z1025⟩,⟨Z1968,Z5833,Z1968,Z1968⟩,⟨(R u121 Z3048 121),Z6769,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z5028 u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1270 121),Z5488,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2282 108),Z6042,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3413,Z6958,Z3413,Z3413⟩⟩,⟨⟨Z606,(R (R Z5123 u84 84) u96 96),Z606,Z606⟩,⟨(R u76 Z1436 76),(R Z5596 u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2507,Z6240,Z2507,Z2507⟩,⟨Z3633,(R Z7332 u85 85),Z3633,Z3633⟩⟩,⟨⟨Z788,Z5233,Z788,Z788⟩,⟨Z1729,Z5698,Z1729,Z1729⟩,⟨(R (R Z2769 u85 85) u118 118),(R Z6472 u85 85),(R (R Z2769 u85 85) u118 118),(R (R Z2769 u85 85) u118 118)⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),Z4929,(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨Z1113,(R Z5411 u127 127),Z1113,Z1113⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),Z5850,(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,⟨(R u126 Z3209 126),Z6810,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z458,Z5052,Z458,Z458⟩,⟨Z1325,(R Z5512 u96 96),Z1325,Z1325⟩,⟨Z2330,Z6098,Z2330,Z2330⟩,⟨Z3469,Z7042,Z3469,Z3469⟩⟩,⟨⟨Z649,(R Z5146 u84 84),Z649,Z649⟩,⟨(R Z1498 u85 85),(R (R Z5616 u96 96) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2556,(R Z6304 u85 85),Z2556,Z2556⟩,⟨Z3690,Z7492,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z853 65),(R Z5267 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z5734,Z1763,Z1763⟩,⟨(R (R Z2875 u87 87) u127 127),Z6566,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4463 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5310,Z917,Z917⟩,⟨Z1879,Z5781,Z1879,Z1879⟩,⟨(R u121 Z2953 121),Z6718,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z288,(R Z4966 u96 96),Z288,Z288⟩,⟨Z1183,(R Z5434 u96 96),Z1183,Z1183⟩,⟨(R (R Z2161 u46 46) u58 58),Z5970,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3320,Z6888,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z520 76),(R Z5085 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1375,Z5551,Z1375,Z1375⟩,⟨Z2396,Z6160,Z2396,Z2396⟩,⟨Z3530,Z7129,Z3530,Z3530⟩⟩,⟨⟨Z693,(R Z5176 u84 84),Z693,Z693⟩,⟨(R Z1579 u15 15),(R Z5641 u96 96),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u116 Z2644 116),Z6378,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3756,Z7594,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4618 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z5347 u96 96),Z971,Z971⟩,⟨Z1921,(R Z5810 u127 127),Z1921,Z1921⟩,⟨Z3018,Z6742,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),(R Z4989 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5462,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R u108 Z2221 108),Z6006,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3373,Z6922,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z584 76),(R Z5108 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1396,Z5581,Z1396,Z1396⟩,⟨(R Z2450 u127 127),Z6200,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3591,Z7249,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z748 71),Z5204,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5662 u127 127),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6428,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,⟨Z3821,Z7740,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4904 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,Z5388,Z1044,Z1044⟩,⟨(R Z1975 u118 118),(R Z5837 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3069 u127 127),Z6780,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z5037,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5498 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6050,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3425,(R Z6971 u85 85),Z3425,Z3425⟩⟩,⟨⟨(R Z621 u15 15),(R Z5127 u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1459,(R Z5600 u96 96),Z1459,Z1459⟩,⟨(R u57 Z2518 57),Z6252,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,Z7413,Z3647,Z3647⟩⟩,⟨⟨Z799,(R Z5237 u96 96),Z799,Z799⟩,⟨Z1739,(R Z5706 u127 127),Z1739,Z1739⟩,⟨Z2827,Z6496,Z2827,Z2827⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4935,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1124 u85 85) u118 118),(R Z5417 u127 127),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨(R u57 Z2089 57),(R Z5862 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3221 64),(R Z6828 u85 85),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5060 u84 84) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1336,(R Z5516 u96 96),Z1336,Z1336⟩,⟨Z2339,Z6110,Z2339,Z2339⟩,⟨Z3475,Z7058,Z3475,Z3475⟩⟩,⟨⟨Z653,(R Z5151 u84 84),Z653,Z653⟩,⟨(R u126 Z1536 126),(R Z5623 u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6316,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3707,Z7512,Z3707,Z3707⟩⟩,⟨⟨Z877,Z5279,Z877,Z877⟩,⟨(R u35 Z1779 35),Z5741,(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R u64 (R u40 Z2886 40) 64),Z6592,(R u64 (R u40 Z2886 40) 64),(R u64 (R u40 Z2886 40) 64)⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4468 u96 96) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z5320,Z928,Z928⟩,⟨(R Z1895 u39 39),Z5791,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u121 Z2957 121),Z6723,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z293,Z4977,Z293,Z293⟩,⟨Z1189,(R Z5438 u96 96),Z1189,Z1189⟩,⟨(R u108 Z2173 108),Z5978,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3326,Z6892,Z3326,Z3326⟩⟩,⟨⟨Z531,(R (R Z5089 u84 84) u96 96),Z531,Z531⟩,⟨Z1384,Z5559,Z1384,Z1384⟩,⟨Z2407,Z6174,Z2407,Z2407⟩,⟨Z3546,Z7192,Z3546,Z3546⟩⟩,⟨⟨Z700,(R Z5183 u84 84),Z700,Z700⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z5645 u96 96),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R Z2665 u99 99),Z6398,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3776,(R Z7634 u85 85),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4640,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,Z5356,Z976,Z976⟩,⟨(R u40 Z1925 40),Z5819,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z3022 57),Z6750,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5001 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z5473,Z1235,Z1235⟩,⟨(R u108 Z2273 108),Z6026,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3380,Z6936,Z3380,Z3380⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5114 u84 84) u127 127),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1403,(R Z5585 u127 127),Z1403,Z1403⟩,⟨Z2454,Z6212,Z2454,Z2454⟩,⟨Z3606,Z7266,Z3606,Z3606⟩⟩,⟨⟨Z758,Z5208,Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z5671 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2738,Z6448,Z2738,Z2738⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5398,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5841,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6787,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z422 65),Z5044,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,Z5504,Z1302,Z1302⟩,⟨Z2295,Z6060,Z2295,Z2295⟩,⟨Z3441,Z6982,Z3441,Z3441⟩⟩,⟨⟨Z629,(R Z5132 u84 84),Z629,Z629⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5606 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z6262,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3663,Z7434,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z814 1),(R Z5242 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,Z5718,Z1751,Z1751⟩,⟨Z2840,Z6524,Z2840,Z2840⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4948,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u118 118),Z5421,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2117 121),Z5869,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6839,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u76 Z478 76),(R Z5069 u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1340,(R (R Z5520 u96 96) u127 127),Z1340,Z1340⟩,⟨Z2346,Z6118,Z2346,Z2346⟩,⟨Z3501,Z7072,Z3501,Z3501⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5158 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1547 u96 96),(R Z5629 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u116 Z2590 116),Z6340,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3713,Z7528,Z3713,Z3713⟩⟩,⟨⟨Z887,Z5292,Z887,Z887⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),Z5748,(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6626,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,(R Z4319 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35606 ok35606)
