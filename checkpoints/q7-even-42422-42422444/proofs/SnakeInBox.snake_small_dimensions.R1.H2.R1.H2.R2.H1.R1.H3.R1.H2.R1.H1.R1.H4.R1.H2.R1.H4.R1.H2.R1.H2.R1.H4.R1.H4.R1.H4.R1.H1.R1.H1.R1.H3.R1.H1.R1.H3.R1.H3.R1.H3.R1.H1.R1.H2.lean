import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s29451 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131950455947354) (lf 57349) (lf 57349)) (node (lf 11611185315) (lf 1053942375476953142) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 6272613637970259607564) (lf 15235342531) (lf 15235342531)) (lf 140203773452495)) (node (node (lf 1138699) (lf 125351037042712) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 1144019866924679232) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1071957876316946452) (lf 5436465223) (lf 5436465223)) (lf 140204310388927)) (node (node (lf 14027071633) (lf 139646433034268) (lf 14027071633) (lf 14027071633)) (node (lf 3557187619) (lf 136347495645268) (lf 3557187619) (lf 3557187619)) (node (lf 1549287205720621080) (lf 7674737335355692335136) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3260715)) (node (node (lf 102265185853578) (lf 864790089602433076) (lf 102265185853578) (lf 102265185853578)) (node (lf 32438948806682) (lf 7674566185375712411656) (lf 32438948806682) (lf 32438948806682)) (node (lf 16040911015) (lf 8781623064364780814404) (lf 16040911015) (lf 16040911015)) (lf 100064886702108))) (node (node (node (lf 1335429) (lf 139646432673816) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 1053942375477100598) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115943859833552900) (lf 909828289194442764) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132507191877809)) (node (node (lf 774698310208405636) (lf 136347495645208) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 126450682921032) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 7305631311597431685142) (lf 14966972615) (lf 14966972615)) (lf 3326211)) (node (node (lf 14161240211) (lf 1144039658134208540) (lf 14161240211) (lf 14161240211)) (node (lf 3557179412) (lf 1144040757645852762) (lf 3557179412) (lf 3557179412)) (node (lf 1826975) (lf 909828290939273254) (lf 1826975) (lf 1826975)) (lf 3260743)) (node (node (lf 2080595991) (lf 98961684267060) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956063) (lf 882806691161735176) (lf 69823350956063) (lf 69823350956063)) (lf 2040039) (lf 1116987274916986924))) (node (node (node (lf 1409392645) (lf 837769590141796376) (lf 1409392645) (lf 1409392645)) (node (lf 1450151) (lf 9372062982216054931510) (lf 1450151) (lf 1450151)) (node (lf 44535120453701) (lf 828747003763834900) (lf 44535120453701) (lf 44535120453701)) (lf 135255098540210)) (node (node (lf 1302673) (lf 98960878764060) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 139646433181768) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 7674737329858134196246) (lf 48933972254741) (lf 48933972254741)) (lf 3260687)) (node (node (lf 98966046916740) (lf 9150449846254446313516) (lf 98966046916740) (lf 98966046916740)) (node (lf 531458844581576742) (lf 9372063014101892137072) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1859683) (lf 7231979457584931782704) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 1318945) (lf 1080962874132348980) (lf 1318945) (lf 1318945)) (node (lf 140200551866527) (lf 7674737322161552801800) (lf 140200551866527) (lf 140200551866527)) (lf 130857656139946) (lf 1053942377423388726))) (node (node (node (lf 73735) (lf 1026922976333217816) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 1080966172667232314) (lf 32438613270563) (lf 32438613270563)) (node (lf 99739700883462732043010058) (lf 828752501322055700) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023607)) (node (node (lf 3288473613) (lf 1144014369366392860) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 126450682986572) (lf 12953460911) (lf 12953460911)) (node (lf 14161600663) (lf 7010528444612839030810) (lf 14161600663) (lf 14161600663)) (lf 3178785)) (node (node (lf 48930482233367) (lf 9372062976718496792620) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288719541) (lf 7231790284410349322248) (lf 106115288719541) (lf 106115288719541)) (node (lf 55531914428452) (lf 936859785516154954) (lf 55531914428452) (lf 55531914428452)) (lf 98965375057944)) (node (node (lf 11476967587) (lf 9372062981116543303732) (lf 11476967587) (lf 11476967587)) (node (lf 106115288670369) (lf 7453151215494289850380) (lf 106115288670369) (lf 106115288670369)) (lf 110620845065368920025317422) (lf 128652189450312)))) (node (node (node (node (lf 548869) (lf 136348770959450) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 100061195894838) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 7305631306099873546252) (lf 1613893) (lf 1613893)) (lf 8855513644349823500462)) (node (node (lf 614411) (lf 136347495497752) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1144019866924777536) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 7674728321559367811092) (lf 6375989323) (lf 6375989323)) (lf 140204243271870)) (node (node (lf 1543675923) (lf 136347495530524) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 1117018059967332436) (lf 3959840787) (lf 3959840787)) (node (lf 50033349713947) (lf 7969759141945038684196) (lf 50033349713947) (lf 50033349713947)) (lf 3244337)) (node (node (lf 18143888236557) (lf 8633941016587685855284) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816351084699) (lf 7231862342004387381256) (lf 102816351084699) (lf 102816351084699)) (lf 131407143526567) (lf 9328820252))) (node (node (node (lf 1204363) (lf 1116987273641295896) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 8855464076158700388406) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125357547602052) (lf 7969876222341210996748) (lf 125357547602052) (lf 125357547602052)) (lf 974931)) (node (node (lf 253969) (lf 1117018059967332376) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 139646433067080) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 6493992586751244533782) (lf 62127843418185) (lf 62127843418185)) (lf 3260681)) (node (node (lf 46731190509587) (lf 1117021358502264860) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740181) (lf 1144046255204073562) (lf 101716973740181) (lf 101716973740181)) (node (lf 17114587295) (lf 1071957877524906022) (lf 17114587295) (lf 17114587295)) (lf 3195211)) (node (node (lf 6375596055) (lf 1116991671688069172) (lf 6375596055) (lf 6375596055)) (node (lf 96114251522628260181950494) (lf 999900281473581064) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 2040049) (lf 864790088797028363))) (node (node (node (lf 4630683653) (lf 100061195714584) (lf 4630683653) (lf 4630683653)) (node (lf 12416589989) (lf 102259682246714) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 7674539170375017906196) (lf 44535120453641) (lf 44535120453641)) (lf 8523800679)) (node (node (lf 1433739) (lf 1035926877187244060) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 1144039658134208584) (lf 16040583343) (lf 16040583343)) (node (lf 48384216432660) (lf 6051252716781923729434) (lf 48384216432660) (lf 48384216432660)) (lf 3195157)) (node (node (lf 84022336846697872777953286) (lf 1116987273641525292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 6051162634893771505672) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181492323) (lf 7674737344151785357360) (lf 7181492323) (lf 7181492323)) (lf 3309935)) (node (node (lf 87045020344130017658339344) (lf 8634103146174271488052) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9371810785588751548574) (lf 7969930263337716285448) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1957999) (lf 1116994971498381370))) (node (node (node (lf 1122439) (lf 1116994970222805016) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 8855473085556978401338) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128656686538890) (lf 828753600833699860) (lf 128656686538890) (lf 128656686538890)) (lf 8121139288)) (node (node (lf 5435957257) (lf 1144016568389681180) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 128649974726732) (lf 16174686381) (lf 16174686381)) (node (lf 16577519767) (lf 828753601639006240) (lf 16577519767) (lf 16577519767)) (lf 3293473)) (node (node (lf 48929945329673) (lf 819754094268170292) (lf 48929945329673) (lf 48929945329673)) (node (lf 136902151184567) (lf 8191020976244990836744) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369543845) (lf 1071978769453793374) (lf 15369543845) (lf 15369543845)) (lf 9060286488)) (node (node (lf 12013854883) (lf 9150422830154240180278) (lf 12013854883) (lf 12013854883)) (node (lf 106115624206496) (lf 8781316788803793485836) (lf 106115624206496) (lf 106115624206496)) (lf 132507192090855) (lf 136347495497739)))) (node (node (node (node (lf 548875) (lf 100059182235672) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 100061598613558) (lf 15369412773) (lf 15369412773)) (node (lf 55531042021443) (lf 7453232280287582666764) (lf 55531042021443) (lf 55531042021443)) (lf 1974385)) (node (node (lf 1663115) (lf 6040485912) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 9371972915721065496640) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 7969885233938512265236) (lf 7449862223) (lf 7449862223)) (lf 3162371)) (node (node (lf 10134659219) (lf 131948912214044) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 1117021358502264916) (lf 12148170899) (lf 12148170899)) (node (lf 50033282596890) (lf 1071957877390688292) (lf 50033282596890) (lf 50033282596890)) (lf 3277119)) (node (node (lf 17594132414476) (lf 98961147363380) (lf 17594132414476) (lf 17594132414476)) (node (lf 102816283967642) (lf 7674593206973476683784) (lf 102816283967642) (lf 102816283967642)) (lf 131407143297191) (lf 128652189450268))) (node (node (node (lf 1597587) (lf 98961147199512) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 8855473083357955145782) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 828744804740546580) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 679987)) (node (node (lf 385035) (lf 1117021358502264856) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 128649974677576) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226540187664) (lf 882806692101259286) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3195149)) (node (node (lf 46731190509573) (lf 9150395803058917769260) (lf 46731190509573) (lf 46731190509573)) (node (lf 101167217918100) (lf 9371999957110039068772) (lf 101167217918100) (lf 101167217918100)) (node (lf 14967054545) (lf 7969876236634862157862) (lf 14967054545) (lf 14967054545)) (lf 3211601)) (node (node (lf 12819112095) (lf 1035926877187506228) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372703) (lf 7674701293364533772296) (lf 106115691372703) (lf 106115691372703)) (lf 60480320979018) (lf 98962086723595))) (node (node (node (lf 11074084997) (lf 1053942375476805656) (lf 11074084997) (lf 11074084997)) (node (lf 1515685) (lf 1035930175722291258) (lf 1515685) (lf 1515685)) (node (lf 48933166948361) (lf 828750302298767380) (lf 48933166948361) (lf 48933166948361)) (lf 16712130791)) (node (node (lf 1695879) (lf 837769590141796380) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 1144040757645852744) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967054535) (lf 7231844337501482516506) (lf 14967054535) (lf 14967054535)) (lf 3227927)) (node (node (lf 10256632915856606773254) (lf 1116987273641558060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841239) (lf 7305541231908302716936) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007363) (lf 1071961177267748926) (lf 15504007363) (lf 15504007363)) (lf 3219847)) (node (node (lf 12953329823) (lf 8634112153373526245428) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 6051198665889813790732) (lf 1581121) (lf 1581121)) (lf 69826572574823) (lf 1144019866924613643))) (node (node (node (lf 1122313) (lf 1026926274868150296) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 9372062984415078187066) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921869) (lf 7010555462912068419604) (lf 44535388921869) (lf 44535388921869)) (lf 136905708208312)) (node (node (lf 9731940489) (lf 1116998268757737500) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 1080989262411497548) (lf 12953460881) (lf 12953460881)) (node (lf 1108004269683425430) (lf 7305703374689027883040) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3211559)) (node (node (lf 32437539397651) (lf 8855256909476329340980) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711688377) (lf 7305586267904576503816) (lf 16711688377) (lf 16711688377)) (node (lf 61029808136231) (lf 8781532989073698357310) (lf 61029808136231) (lf 61029808136231)) (lf 9328820248)) (node (node (lf 8338730055520019054755) (lf 8633941017687197483062) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 6493929530858903093260) (lf 5033730115) (lf 5033730115)) (lf 140203907735783) (lf 136347495530503)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6040027160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 1080963973643927606) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 828759097855049740) (lf 55531042086981) (lf 55531042086981)) (lf 62129789599792)) (node (node (lf 81000833945388945089052676) (lf 131948912214040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768634470564) (lf 9372062987713613070400) (lf 96768634470564) (lf 96768634470564)) (node (lf 16040730831) (lf 6272586621870053474326) (lf 16040730831) (lf 16040730831)) (lf 3252619)) (node (node (lf 10403111059) (lf 126450683035676) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 1117018059967332442) (lf 12550824099) (lf 12550824099)) (node (lf 1576329145188204574) (lf 828759099599880230) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3342661)) (node (node (lf 2214846491) (lf 1053941275965325364) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 7305703361494888349704) (lf 69823350956091) (lf 69823350956091)) (lf 16711999717) (lf 819749699509993516))) (node (node (node (lf 872488965) (lf 1053941275965161496) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 9150639002936354357302) (lf 11879637157) (lf 11879637157)) (node (lf 13893165251) (lf 7969669061156398088212) (lf 13893165251) (lf 13893165251)) (lf 2023603)) (node (node (lf 647215) (lf 1144050653250650136) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 125351037190216) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 7231979443291280621590) (lf 1728595) (lf 1728595)) (lf 3326221)) (node (node (lf 98966046916740) (lf 9371765739143089799212) (lf 98966046916740) (lf 98966046916740)) (node (lf 1499191) (lf 9150666050922397696102) (lf 1499191) (lf 1499191)) (node (lf 1777825) (lf 909828291207708714) (lf 1777825) (lf 1777825)) (lf 3342673)) (node (node (lf 14966579355) (lf 1144013269855010868) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309487) (lf 7453367386077380771848) (lf 105015911309487) (lf 105015911309487)) (lf 131407411962027) (lf 100064886882358))) (node (node (node (lf 13221601413) (lf 864793387331960856) (lf 13221601413) (lf 13221601413)) (node (lf 1450121) (lf 1080966172667117626) (lf 1450121) (lf 1450121)) (node (lf 50032947060803) (lf 7674566191972782178324) (lf 50032947060803) (lf 50032947060803)) (lf 2089207)) (node (node (lf 7600842271574581133446) (lf 100061598367772) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124835161333678096) (lf 1117024657037197384) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14564253847) (lf 6272640667264605274138) (lf 14564253847) (lf 14564253847)) (lf 3195163)) (node (node (lf 18143619768341) (lf 9371972904725949218860) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925142) (lf 5682263782215928414216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8634112179769926238370) (lf 972885284000301124) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9060286475)) (node (node (lf 2617548835) (lf 9150639001836842729524) (lf 2617548835) (lf 2617548835)) (node (lf 4362469408) (lf 828743704692031500) (lf 4362469408) (lf 4362469408)) (lf 69826438324303) (lf 9328820296))) (node (node (node (lf 9740205143286557491204) (lf 1144019866924613656) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6862972516324592599178) (lf 1026926274868215872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 42336164282380) (lf 891813891221798932) (lf 42336164282380) (lf 42336164282380)) (lf 69826908110910)) (node (node (lf 10805715081) (lf 125351037042716) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 1117024657037197388) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865737) (lf 972878685319921696) (lf 66526426865737) (lf 66526426865737)) (lf 3326247)) (node (node (lf 85231410240267290920763402) (lf 837768492375031860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 7305604282303086018568) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007367) (lf 7674737355146901635140) (lf 15504007367) (lf 15504007367)) (lf 136348502523928)) (node (node (lf 55528894275589) (lf 100061195862070) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161584323) (lf 7010456379322219577356) (lf 14161584323) (lf 14161584323)) (lf 131407411994831) (lf 136347495596043))))) (node (node (node (node (node (lf 90117) (lf 131948912263179) (lf 90117) (lf 90117)) (node (lf 12148056227) (lf 1080963973643829302) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 828750301761896460) (lf 14161633475) (lf 14161633475)) (lf 140203773452463)) (node (node (lf 106507) (lf 126450682888216) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 1080969471202000960) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 7231979442191768993812) (lf 6376005711) (lf 6376005711)) (lf 140204310257855)) (node (node (lf 14027202705) (lf 5637767196) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 139646433181780) (lf 3557187603) (lf 3557187603)) (node (lf 1549304248486395928) (lf 828753601907441700) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3309867)) (node (node (lf 102264984453258) (lf 864790090139303988) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911276715) (lf 7969714090555602108424) (lf 105015911276715) (lf 105015911276715)) (node (lf 16577781959) (lf 7969930297422576746566) (lf 16577781959) (lf 16577781959)) (lf 102263909990428))) (node (node (node (lf 1597573) (lf 94562832187416) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 1080963973643976758) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15302435010) (lf 936849886958714892) (lf 15302435010) (lf 15302435010)) (lf 16174948529)) (node (node (lf 79174300680324) (lf 139646433181720) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288719403) (lf 128649974612040) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 7969714098252183502870) (lf 16040714439) (lf 16040714439)) (lf 3178761)) (node (node (lf 7748434236364146507923) (lf 1080990361923141660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140413874196) (lf 1080992560946430042) (lf 29140413874196) (lf 29140413874196)) (node (lf 17114587343) (lf 936849888703545382) (lf 17114587343) (lf 17114587343)) (lf 3293511)) (node (node (lf 4228112411) (lf 1026919677798481972) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705591) (lf 891813890416492552) (lf 69823216705591) (lf 69823216705591)) (lf 16712081637) (lf 1144008872681259052))) (node (node (node (lf 2483134469) (lf 864791188308672536) (lf 2483134469) (lf 2483134469)) (node (lf 12416508041) (lf 864793388674187322) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964805) (lf 7010456383720266088468) (lf 48933166964805) (lf 48933166964805)) (lf 8523817079)) (node (node (lf 1433745) (lf 98961147199516) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1035953265466703944) (lf 16040452267) (lf 16040452267)) (node (lf 48384216547396) (lf 8191246163922941165590) (lf 48384216547396) (lf 48384216547396)) (lf 3293455)) (node (node (lf 12080816260) (lf 94563100852268) (lf 12080816260) (lf 12080816260)) (node (lf 531458844581576726) (lf 5460866824533992112136) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6913040483) (lf 7305793455477668479024) (lf 6913040483) (lf 6913040483)) (lf 3342687)) (node (node (lf 35736342749213) (lf 1116991671688183860) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200551833759) (lf 7969885227341442498568) (lf 140200551833759) (lf 140200551833759)) (lf 130857655943338) (lf 1053942377691824182))) (node (node (node (lf 188423) (lf 1035930175722176536) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 1116994970223067194) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 7010501419716539875348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2039929)) (node (node (lf 5435957261) (lf 864793387331960860) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607919) (lf 131948912214092) (lf 132504104607919) (lf 132504104607919)) (node (lf 16577716423) (lf 855785094605422618) (lf 16577716423) (lf 16577716423)) (lf 3211553)) (node (node (lf 48929945346057) (lf 819754093060210740) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639157) (lf 7305577260705321746440) (lf 12416639157) (lf 12416639157)) (node (lf 6778552356) (lf 999910180299456586) (lf 6778552356) (lf 6778552356)) (lf 100064886702104)) (node (node (lf 12013838499) (lf 837769591081353270) (lf 12013838499) (lf 12013838499)) (node (lf 869299194036617376) (lf 7674512144379207122956) (lf 869299194036617376) (lf 869299194036617376)) (lf 110621361578709332567638062) (lf 131950455947336)))) (node (node (node (node (lf 155655) (lf 1117018061242564708) (lf 155655) (lf 155655)) (node (lf 11611185285) (lf 1035927976699068470) (lf 11611185285) (lf 11611185285)) (node (lf 46734143692867) (lf 7010501415318493364236) (lf 46734143692867) (lf 46734143692867)) (lf 9372026984762365821102)) (node (node (lf 1155211) (lf 139646433034264) (lf 1155211) (lf 1155211)) (node (lf 26391299309580) (lf 1116998268757950528) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449731147) (lf 7969876226739257507860) (lf 7449731147) (lf 7449731147)) (lf 140204243140798)) (node (node (lf 1812111379) (lf 6040485916) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 1144039658134208596) (lf 12282405043) (lf 12282405043)) (node (lf 51683154083914) (lf 7010555471708161441828) (lf 51683154083914) (lf 51683154083914)) (lf 3260721)) (node (node (lf 15944730714125) (lf 8855301945472603127860) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466155454634) (lf 828753600028393480) (lf 104466155454634) (lf 104466155454634)) (lf 127008828350631) (lf 6040027147))) (node (node (node (lf 1335435) (lf 819754091852234776) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 9150611981338590085174) (lf 11745419427) (lf 11745419427)) (node (lf 15302434948) (lf 5682272796012252938260) (lf 15302434948) (lf 15302434948)) (lf 974899)) (node (node (lf 385041) (lf 1144039658134208536) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 6040485960) (lf 3154468903) (lf 3154468903)) (node (lf 12396576851988690042896) (lf 828753600967917590) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293449)) (node (node (lf 29139004497941) (lf 1117024657037197340) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 1144050653250650202) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827033) (lf 7231979452087373643814) (lf 1827033) (lf 1827033)) (lf 3244363)) (node (node (lf 6375858207) (lf 1144013269854945332) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405495) (lf 1071957875511640072) (lf 106115691405495) (lf 106115691405495)) (lf 136355549855972) (lf 98965106786356))) (node (node (node (lf 4630814725) (lf 100061598367768) (lf 4630814725) (lf 4630814725)) (node (lf 11879620745) (lf 102260219117626) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964745) (lf 8781343814799604269076) (lf 48933166964745) (lf 48933166964745)) (lf 8523800631)) (node (node (lf 1695883) (lf 1053941275965161500) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 1053968763756265544) (lf 1450033) (lf 1450033)) (node (lf 14967054547) (lf 6272613645666841002010) (lf 14967054547) (lf 14967054547)) (lf 3227925)) (node (node (lf 10256524826167014998022) (lf 1144008871808401452) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802505339063) (lf 6272523563778688778248) (lf 135802505339063) (lf 135802505339063)) (node (lf 15504023779) (lf 7969930285327948841008) (lf 15504023779) (lf 15504023779)) (lf 3342703)) (node (node (lf 10625473221738958618640) (lf 8855464075059188760628) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 9371810785588751483038) (lf 5534689831825006821388) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 62129856929895) (lf 105562176553024))) (node (node (node (lf 1237127) (lf 1144016568389681176) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 8855491099955487916090) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128656485138570) (lf 6494019607249497178132) (lf 128656485138570) (lf 128656485138570)) (lf 991320)) (node (node (lf 3288604689) (lf 105557948629020) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 131948912263244) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568621060294) (lf 7305658338692754096160) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3178789)) (node (node (lf 48930482233353) (lf 8412535051706494795828) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622839) (lf 5903633718300100444168) (lf 16711622839) (lf 16711622839)) (node (lf 125909249589412) (lf 7305793463174249873470) (lf 125909249589412) (lf 125909249589412)) (lf 9060319256)) (node (node (lf 15235080355) (lf 864791189650931766) (lf 15235080355) (lf 15235080355)) (node (lf 106115221553312) (lf 5682272791614206427148) (lf 106115221553312) (lf 106115221553312)) (lf 140203907735787) (lf 139647037456456)))) (node (node (node (node (lf 286739) (lf 102258473926680) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 1026920777310175286) (lf 15369281669) (lf 15369281669)) (node (lf 46734412161093) (lf 6494019602851450667020) (lf 46734412161093) (lf 46734412161093)) (lf 62129856716849)) (node (node (lf 1155085) (lf 125351037141016) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 9150620994035402981440) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 8191246162823429537812) (lf 14027448523) (lf 14027448523)) (lf 3187075)) (node (node (lf 10403094675) (lf 136347495596060) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 1117024657037197396) (lf 12550856883) (lf 12550856883)) (node (lf 1826911) (lf 7231979450987862016036) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 15944663597068) (lf 98961684234292) (lf 15944663597068) (lf 15944663597068)) (node (lf 855786745484361882) (lf 7969741112153366380552) (lf 855786745484361882) (lf 855786745484361882)) (lf 135805189808295) (lf 136348770959388))) (node (node (node (lf 1597603) (lf 98962086723608) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 9150620988537844842550) (lf 15503581351) (lf 15503581351)) (node (lf 12027736542807803314182) (lf 7010438369321756573716) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 64877763379250)) (node (node (lf 385031) (lf 1144042956669141016) (lf 385031) (lf 385031)) (node (lf 7449468967) (lf 131948912214088) (lf 7449468967) (lf 7449468967)) (node (lf 16174948559) (lf 909828289865531414) (lf 16174948559) (lf 16174948559)) (lf 3244301)) (node (node (lf 46732801187861) (lf 6863008545114027376684) (lf 46732801187861) (lf 46732801187861)) (node (lf 828761849185206420) (lf 9150666049822886068324) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967054497) (lf 7674737338654227218470) (lf 14967054497) (lf 14967054497)) (lf 3244369)) (node (node (lf 14966595743) (lf 1053941275965423668) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117047) (lf 7969849198544423469064) (lf 140200686117047) (lf 140200686117047)) (lf 60480320978986) (lf 1116991672963498036))) (node (node (node (lf 13221568645) (lf 1080963973643681816) (lf 13221568645) (lf 13221568645)) (node (lf 1351817) (lf 1053944574500208698) (lf 1351817) (lf 1351817)) (node (lf 48933703852041) (lf 7010483405318030360596) (lf 48933703852041) (lf 48933703852041)) (lf 2040055)) (node (node (lf 1433759) (lf 864791188308672540) (lf 1433759) (lf 1433759)) (node (lf 62126769446929) (lf 1080992560946430024) (lf 62126769446929) (lf 62126769446929)) (node (lf 16577716441) (lf 7305631313796454940698) (lf 16577716441) (lf 16577716441)) (lf 3277079)) (node (node (lf 12282159251) (lf 1116987273641623596) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322647) (lf 7453115184498247565320) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007331) (lf 891820490707484740) (lf 15504007331) (lf 15504007331)) (lf 9328361479)) (node (node (lf 12953329809) (lf 8855473082258443518004) (lf 12953329809) (lf 12953329809)) (node (lf 35738356162593) (lf 6124985642184786214924) (lf 35738356162593) (lf 35738356162593)) (lf 62129856897071) (lf 5100863495))) (node (node (node (lf 9739988966106397196292) (lf 1035933474257109016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 105558217130048) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 7453277320681902964756) (lf 42336231399437) (lf 42336231399437)) (lf 2089087)) (node (node (lf 10805715085) (lf 1144019866924613660) (lf 10805715085) (lf 10805715085)) (node (lf 16174817457) (lf 1117018059967332428) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568620961942) (lf 855785095008075808) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3227943)) (node (node (lf 50031738724379) (lf 9150404814656219037748) (lf 50031738724379) (lf 50031738724379)) (node (lf 1116998273120780468) (lf 7674521149379438624776) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 531485236082262086) (lf 7674737351848366751806) (lf 531485236082262086) (lf 531485236082262086)) (lf 9060433944)) (node (node (lf 1351717) (lf 9150449851752004452406) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 6051225687487578062860) (lf 5033746499) (lf 5033746499)) (lf 140203907735759) (lf 136348770959436)))) (node (node (node (node (lf 1106053) (lf 125351036682264) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1116992771199762486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412128261) (lf 7010555458514021908492) (lf 46734412128261) (lf 46734412128261)) (lf 7583957040)) (node (node (lf 81000834017446539126980612) (lf 136347495596056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470540) (lf 5637767240) (lf 96768634470540) (lf 96768634470540)) (node (lf 13893198023) (lf 7010456384819777716246) (lf 13893198023) (lf 13893198023)) (lf 3260675)) (node (node (lf 12013723795) (lf 131948912263196) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 1144039658134208602) (lf 12550824083) (lf 12550824083)) (node (lf 12913288357382577569822) (lf 855785095410728998) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3162439)) (node (node (lf 2214846487) (lf 1080962874132201524) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 7674638242969750470664) (lf 35738356211759) (lf 35738356211759)) (lf 1892581) (lf 94562832187399))) (node (node (node (lf 1409359877) (lf 1080962874132037656) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 9371999931821271629878) (lf 12416508069) (lf 12416508069)) (node (lf 15503777987) (lf 6051225691885624573972) (lf 15503777987) (lf 15503777987)) (lf 1859795)) (node (node (lf 81605370723245044590002182) (lf 94563100622876) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 126450683035720) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 8191210135125922136086) (lf 6107603027) (lf 6107603027)) (lf 3162383)) (node (node (lf 10000416900) (lf 9150422824656682041388) (lf 10000416900) (lf 10000416900)) (node (lf 34638307680295) (lf 9372063008604333998182) (lf 34638307680295) (lf 34638307680295)) (node (lf 1712289) (lf 936849888971980842) (lf 1712289) (lf 1712289)) (lf 3277145)) (node (node (lf 12819095703) (lf 1026919677798596660) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 7674728314962298044424) (lf 105015911309471) (lf 105015911309471)) (lf 131407411765419) (lf 100064886947894))) (node (node (node (lf 11074183301) (lf 102259413696536) (lf 11074183301) (lf 11074183301)) (node (lf 1515657) (lf 1116994970222952506) (lf 1515657) (lf 1515657)) (node (lf 58829040083011) (lf 7969714097152671875092) (lf 58829040083011) (lf 58829040083011)) (lf 17114783927)) (node (node (lf 1187857) (lf 1035927976698888220) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 1144046255204073544) (lf 11879702701) (lf 11879702701)) (node (lf 16577667223) (lf 828753601236353050) (lf 16577667223) (lf 16577667223)) (lf 3244315)) (node (node (lf 13745439023113) (lf 9150620983040286703660) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 5903624711100845686792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876069) (lf 1071964475802632260) (lf 1876069) (lf 1876069)) (lf 9060319243)) (node (node (lf 2885984291) (lf 9371999930721760002100) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389105) (lf 7010429357724455305228) (lf 106115691389105) (lf 106115691389105)) (lf 69826438324271) (lf 125353386082376))) (node (node (node (lf 9740205143287027277830) (lf 5100863512) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633859947400709554314) (lf 1035933474257174592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 43985633050636) (lf 936849887495585812) (lf 43985633050636) (lf 43985633050636)) (lf 69826907979838)) (node (node (lf 11879456905) (lf 126450682888220) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 1144050653250650188) (lf 1466419) (lf 1466419)) (node (lf 48933972287513) (lf 7305766425083811184672) (lf 48933972287513) (lf 48933972287513)) (lf 3162411)) (node (node (lf 85232590831888008332066826) (lf 8412553066105004310580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34088820293674) (lf 828750301493461000) (lf 34088820293674) (lf 34088820293674)) (node (lf 15504007335) (lf 7969885260326791331908) (lf 15504007335) (lf 15504007335)) (lf 136348770959384)) (node (node (lf 10773132750418740527108) (lf 100061598515254) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 7231817308207136849932) (lf 15235326147) (lf 15235326147)) (lf 131407411994799) (lf 136348770959444))))) (node (node (node (node (node (lf 155653) (lf 131950724382810) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 1116992771199664182) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 7010483400919983849484) (lf 15235375299) (lf 15235375299)) (lf 9372026984762366017742)) (node (node (lf 221195) (lf 128649974579224) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 1116998268757835840) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 7674701299961603538964) (lf 7449747535) (lf 7449747535)) (lf 140203773386943)) (node (node (lf 7674638256168252833928) (lf 128649974611996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 1035953265466703956) (lf 3959873587) (lf 3959873587)) (node (lf 2040025) (lf 828755800930730020) (lf 2040025) (lf 2040025)) (lf 3178801)) (node (node (lf 837756402512576650) (lf 864790090541957172) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 6272631650169745866760) (lf 105015911276699) (lf 105015911276699)) (lf 15503777959) (lf 105557411463179))) (node (node (node (lf 1204359) (lf 94563100622872) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 1116992771199811638) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13222035588) (lf 1071957875780075532) (lf 13222035588) (lf 13222035588)) (lf 132507124760752)) (node (node (lf 94567664820362) (lf 1035953265466703896) (lf 94567664820362) (lf 94567664820362)) (node (lf 3288719399) (lf 131948912148552) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 8191075027137100775446) (lf 16040845519) (lf 16040845519)) (lf 3211529)) (node (node (lf 1220629) (lf 1117019159478976540) (lf 1220629) (lf 1220629)) (node (lf 3557064724) (lf 1117021358502264922) (lf 3557064724) (lf 3557064724)) (node (lf 17114587295) (lf 972878685722574886) (lf 17114587295) (lf 17114587295)) (lf 3342663)) (node (node (lf 6375596059) (lf 1035926877187440692) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 936849886690279432) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1974501) (lf 819754097556504628))) (node (node (node (lf 4630618117) (lf 100060390408216) (lf 4630618117) (lf 4630618117)) (node (lf 1515687) (lf 8412580091001303466042) (lf 1515687) (lf 1515687)) (node (lf 40136939708425) (lf 7231817312605183361044) (lf 40136939708425) (lf 40136939708425)) (lf 8121147495)) (node (node (lf 1695889) (lf 98962086723612) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 1053967664244621384) (lf 12819226791) (lf 12819226791)) (node (lf 48384216547348) (lf 7969930271034297679894) (lf 48384216547348) (lf 48384216547348)) (lf 3326223)) (node (node (lf 1237015) (lf 94563637723180) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 5682227753418909384712) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181475939) (lf 7674728336952530599984) (lf 7181475939) (lf 7181475939)) (lf 3260783)) (node (node (lf 35736342732825) (lf 1144013269855060020) (lf 35736342732825) (lf 35736342732825)) (node (lf 7084410014100092207262) (lf 8191246156226359771144) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 129207784521898) (lf 1116992772475125814))) (node (node (node (lf 319495) (lf 1053944574500093976) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 9150611983537613340730) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385788735498) (lf 7453223277486374420500) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121139288)) (node (node (lf 2214731785) (lf 102260219002908) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 136347495596108) (lf 12953460909) (lf 12953460909)) (node (lf 14966907031) (lf 8191210137324945391642) (lf 14966907031) (lf 14966907031)) (lf 3244321)) (node (node (lf 18143619751945) (lf 819754093328646196) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297269) (lf 7674512142180183867400) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369789637) (lf 972891881070067792) (lf 15369789637) (lf 15369789637)) (lf 102263909990424)) (node (node (lf 15235063971) (lf 837769591886659638) (lf 15235063971) (lf 15235063971)) (node (lf 106115624272048) (lf 7969660049559096819724) (lf 106115624272048) (lf 106115624272048)) (lf 110621361578709332299202606) (lf 136347495497735)))) (node (node (node (node (lf 155659) (lf 1117021359777448042) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 1080963973643862070) (lf 15369347237) (lf 15369347237)) (node (lf 46734412128323) (lf 7969732107153134878732) (lf 46734412128323) (lf 46734412128323)) (lf 9372026984762097385646)) (node (node (lf 1269899) (lf 5637767192) (lf 1269899) (lf 1269899)) (node (lf 26391299260428) (lf 8855464081656258527296) (lf 26391299260428) (lf 26391299260428)) (node (lf 6375989319) (lf 8191237155624174780436) (lf 6375989319) (lf 6375989319)) (lf 140203706269886)) (node (node (lf 5570207763) (lf 125351037141020) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 1117019159478976596) (lf 12550840499) (lf 12550840499)) (node (lf 51683154083866) (lf 7969786163542802956324) (lf 51683154083866) (lf 51683154083866)) (lf 3309873)) (node (node (lf 18143888187405) (lf 9150449850652492824628) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155454618) (lf 7231871349203642138632) (lf 104466155454618) (lf 104466155454618)) (lf 135805726941383) (lf 125353654517788))) (node (node (node (lf 1597579) (lf 837768490630152216) (lf 1597579) (lf 1597579)) (node (lf 12282290339) (lf 9371972910223507357750) (lf 12282290339) (lf 12282290339)) (node (lf 1630279) (lf 5903633724897170210836) (lf 1630279) (lf 1630279)) (lf 811091)) (node (node (lf 647185) (lf 1117019159478976536) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 125351037141064) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 6494019608349008805910) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3326217)) (node (node (lf 46731190542357) (lf 1144050653250650140) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 9371981942711529554020) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827025) (lf 7305793449980110340134) (lf 1827025) (lf 1827025)) (lf 3342667)) (node (node (lf 10805829787) (lf 98962086985780) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117051) (lf 7231979435594699227144) (lf 140200686117051) (lf 140200686117051)) (lf 1925227) (lf 98965375254580))) (node (node (node (lf 9463472261) (lf 1026920777309929496) (lf 9463472261) (lf 9463472261)) (node (lf 1450149) (lf 102260621770810) (lf 1450149) (lf 1450149)) (node (lf 48933703852101) (lf 6051252713483388846100) (lf 48933703852101) (lf 48933703852101)) (lf 7986798647)) (node (node (lf 1302663) (lf 1116991671687872540) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 1080990361923141704) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564352199) (lf 828750302701420570) (lf 14564352199) (lf 14564352199)) (lf 3162391)) (node (node (lf 10256632912558071889926) (lf 94563637755948) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 6493884492663606050824) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772459235) (lf 909831590682116158) (lf 15772459235) (lf 15772459235)) (lf 3252619)) (node (node (lf 10625612834976808796176) (lf 9150611980239078457396) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9371810785588483047582) (lf 5682263784414951669772) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 69826572574827) (lf 105558753935371))) (node (node (node (lf 1368199) (lf 105557948629016) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 9150639005135377612858) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053955576127045770) (lf 7010528441314304147476) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16712130745)) (node (node (lf 5436088337) (lf 105558753935388) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 136347495645260) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917878626533526) (lf 7674593220167616217120) (lf 999917878626533526) (lf 999917878626533526)) (lf 3195173)) (node (node (lf 1269787) (lf 8486322028001467220020) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 828744803935240200) (lf 12953526453) (lf 12953526453)) (node (lf 1892455) (lf 7674728344649111994430) (lf 1892455) (lf 1892455)) (lf 9060384792)) (node (node (lf 12013887651) (lf 8412580088802280210486) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 6051207673089068548108) (lf 1597507) (lf 1597507)) (lf 132507192090831) (lf 139647305891912)))) (node (node (node (node (lf 548883) (lf 4832067608) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 1035927976699134006) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530505183301) (lf 828755799320117260) (lf 55530505183301) (lf 55530505183301)) (lf 7584202832)) (node (node (lf 42334217805837) (lf 126450682986520) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 9150639008433912496192) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 7674755343157132083220) (lf 14027448519) (lf 14027448519)) (lf 3195139)) (node (node (lf 12013707411) (lf 139646433132572) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1144046255204073556) (lf 12282388643) (lf 12282388643)) (node (lf 1576312102422429726) (lf 7969876235535350530084) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3178821)) (node (node (lf 17594132365324) (lf 1026919677798449204) (lf 17594132365324) (lf 17594132365324)) (node (lf 1564735) (lf 6494019600652427411464) (lf 1564735) (lf 1564735)) (lf 9076870067985174806694) (lf 139647305891868))) (node (node (node (lf 7158066364012550996100) (lf 1026919677798285336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 9371981917422762115126) (lf 15503646887) (lf 15503646887)) (node (lf 12027736546106405347334) (lf 7231799298206673846292) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 2023651)) (node (node (lf 385055) (lf 1117024657037197336) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 136347495596104) (lf 7449600047) (lf 7449600047)) (node (lf 16174948497) (lf 936849887629803542) (lf 16174948497) (lf 16174948497)) (lf 3260685)) (node (node (lf 83418980732527781374738436) (lf 8486322023603420708908) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99517749035156) (lf 9372063007504822370404) (lf 99517749035156) (lf 99517749035156)) (node (lf 14966988961) (lf 7969930279830390702118) (lf 14966988961) (lf 14966988961)) (lf 3260753)) (node (node (lf 10671579287) (lf 1080962874132299828) (lf 10671579287) (lf 10671579287)) (node (lf 140200686117039) (lf 8781505937789120135176) (lf 140200686117039) (lf 140200686117039)) (lf 58830449360938) (lf 837769595577647158))) (node (node (node (lf 10000375941) (lf 1116992771199516696) (lf 10000375941) (lf 10000375941)) (node (lf 12416589961) (lf 1116994970222919738) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 7231844334202947633172) (lf 1663051) (lf 1663051)) (lf 16712130743)) (node (node (lf 1695903) (lf 100060390408220) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 1117021358502264904) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967054487) (lf 8191075029336124031002) (lf 14967054487) (lf 14967054487)) (lf 3293463)) (node (node (lf 12282224791) (lf 1116987273641672748) (lf 12282224791) (lf 12282224791)) (node (lf 7010591510958326464662) (lf 7674476113383164837896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772442819) (lf 909834889216999492) (lf 15772442819) (lf 15772442819)) (lf 100064886702087)) (node (node (lf 105563922088080) (lf 9150620987438333214772) (lf 105563922088080) (lf 105563922088080)) (node (lf 4362584112) (lf 6272559594774731063308) (lf 4362584112) (lf 4362584112)) (lf 69826438324327) (lf 5100863499))) (node (node (node (lf 79791760533807327459983364) (lf 1080969471201902616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 105558754000960) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 855785094202769428) (lf 44535388872717) (lf 44535388872717)) (lf 69826438225983)) (node (node (lf 11879456909) (lf 5100863516) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 1080990361923141708) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568218308758) (lf 882806692772347936) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3260711)) (node (node (lf 50031738740763) (lf 837768491569725492) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 7969669054559328321544) (lf 1531963) (lf 1531963)) (node (lf 531485236082262054) (lf 7969885257028256448574) (lf 531485236082262054) (lf 531485236082262054)) (lf 126452897726488)) (node (node (lf 55528894275619) (lf 9371810780636921724982) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 6272586616372495335436) (lf 13356277955) (lf 13356277955)) (lf 140203907735727) (lf 6040485899)))) (node (node (node (node (lf 1138821) (lf 126450682527768) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1144014369366638646) (lf 1368103) (lf 1368103)) (node (lf 55531042021381) (lf 7969786150348663422988) (lf 55531042021381) (lf 55531042021381)) (lf 16175194321)) (node (node (lf 81000834017453136398098442) (lf 139646433132568) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119165653132) (lf 6040420424) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972619) (lf 8191048005539336503318) (lf 14966972619) (lf 14966972619)) (lf 3293443)) (node (node (lf 14161207443) (lf 136347495645212) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1080990361923141722) (lf 1482805) (lf 1482805)) (node (lf 1827023) (lf 882806693175001126) (lf 1827023) (lf 1827023)) (lf 3211591)) (node (node (lf 4228128799) (lf 1116991671688036404) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956087) (lf 7969786148149640167432) (lf 69823350956087) (lf 69823350956087)) (lf 16712081639) (lf 94567328809004))) (node (node (node (lf 2483101701) (lf 1116991671687872536) (lf 2483101701) (lf 2483101701)) (node (lf 1368229) (lf 9150666024534118629430) (lf 1368229) (lf 1368229)) (node (lf 15503843527) (lf 6272586620770541846548) (lf 15503843527) (lf 15503843527)) (lf 1859763)) (node (node (lf 1187979) (lf 1116987273641295900) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 128649974726728) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 7305793441184017317910) (lf 1728707) (lf 1728707)) (lf 3211535)) (node (node (lf 12080816274) (lf 9371783753541599313964) (lf 12080816274) (lf 12080816274)) (node (lf 34638307581975) (lf 9150666053121420951658) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564335777) (lf 999900283755282474) (lf 14564335777) (lf 14564335777)) (lf 3162463)) (node (node (lf 14966579351) (lf 1035926877187555380) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866551) (lf 7969876220142187741192) (lf 140200551866551) (lf 140200551866551)) (lf 129207851638955) (lf 100064886997046))) (node (node (node (lf 13221666949) (lf 102259682131992) (lf 13221666949) (lf 13221666949)) (node (lf 828759099600830600) (lf 1116994970223018042) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979623499) (lf 6272631656766815633428) (lf 58829979623499) (lf 58829979623499)) (lf 2023655)) (node (node (lf 1140957193) (lf 1053942375476805660) (lf 1140957193) (lf 1140957193)) (node (lf 106114751783085) (lf 1144050653250650184) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005383) (lf 6494019610548032061466) (lf 14967005383) (lf 14967005383)) (lf 3277083)) (node (node (lf 48929945346069) (lf 9150638997438796218412) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 828743704423596040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778798148) (lf 936857586492899398) (lf 6778798148) (lf 6778798148)) (lf 9328361496)) (node (node (lf 2886000675) (lf 9150666023434607001652) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389089) (lf 7231790286609372577804) (lf 106115691389089) (lf 106115691389089)) (lf 69826438291535) (lf 126452897726536))) (node (node (node (lf 9731907717) (lf 5637734424) (lf 9731907717) (lf 9731907717)) (node (lf 8633913991695816810634) (lf 1053947873035092032) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695823) (lf 972878684514615316) (lf 1695823) (lf 1695823)) (lf 69826371108926)) (node (node (lf 14026940553) (lf 131948912115740) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 126450683035732) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 7305793446681575456800) (lf 66526426865689) (lf 66526426865689)) (lf 3195179)) (node (node (lf 85232590957989897410068490) (lf 9150422829054728552500) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820293658) (lf 7231844327605877866504) (lf 34088820293658) (lf 34088820293658)) (node (lf 16577847527) (lf 7969903274725300846660) (lf 16577847527) (lf 16577847527)) (lf 94567328481308)) (node (node (lf 10773348923200854310916) (lf 1026920777310076982) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 7305604284502109274124) (lf 13624729795) (lf 13624729795)) (lf 140203773485263) (lf 128652189450330))))) (node (node (node (node (node (lf 286725) (lf 136347495645195) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 1144014369366540342) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 7231844329804901122060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9372026984762366017710)) (node (node (lf 352267) (lf 131948912115736) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1116998268757901376) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 7305793440084505690132) (lf 5302214727) (lf 5302214727)) (lf 140204243271902)) (node (node (lf 1204243) (lf 131948912148508) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 1080989262411497556) (lf 3959840803) (lf 3959840803)) (node (lf 52232909840411) (lf 7010528450110397169700) (lf 52232909840411) (lf 52232909840411)) (lf 3211569)) (node (node (lf 18143888236565) (lf 8486367063997741006900) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 6493992579054663139336) (lf 105015911211163) (lf 105015911211163)) (lf 131407143526599) (lf 5637373963))) (node (node (node (lf 1597575) (lf 94563637493784) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109417990) (lf 8486529194683838267446) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125357547602052) (lf 7231979437793722482700) (lf 125357547602052) (lf 125357547602052)) (lf 974947)) (node (node (lf 94567463469188) (lf 1080989262411497496) (lf 94567463469188) (lf 94567463469188)) (node (lf 4228259887) (lf 136347495530568) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 6272631657866327261206) (lf 1712209) (lf 1712209)) (lf 3227913)) (node (node (lf 29139004465171) (lf 1080992560946429980) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740197) (lf 1117024657037197402) (lf 101716973740197) (lf 101716973740197)) (node (lf 17114587343) (lf 999900283486847014) (lf 17114587343) (lf 17114587343)) (lf 3162443)) (node (node (lf 4228112407) (lf 1053941275965358132) (lf 4228112407) (lf 4228112407)) (node (lf 96114251527134608588390430) (lf 972878683709308936) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 2040037) (lf 837768496066019380))) (node (node (node (lf 2483200005) (lf 100060658843672) (lf 2483200005) (lf 2483200005)) (node (lf 1368201) (lf 9150449853951027707962) (lf 1368201) (lf 1368201)) (node (lf 48933703852103) (lf 7305604288900155785236) (lf 48933703852103) (lf 48933703852103)) (lf 8121147447)) (node (node (lf 1302667) (lf 1026919677798285340) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 1117018059967332424) (lf 16040452263) (lf 16040452263)) (node (lf 46734747664404) (lf 8191327228716233981974) (lf 46734747664404) (lf 46734747664404)) (lf 3178773)) (node (node (lf 30238650343447) (lf 1035922479140896812) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 5903588682303826657288) (lf 105015777091751) (lf 105015777091751)) (node (lf 6778806339) (lf 7969876242132420296752) (lf 6778806339) (lf 6778806339)) (lf 3285391)) (node (node (lf 35736342732817) (lf 8486529193584326639668) (lf 35736342732817) (lf 35736342732817)) (node (lf 9371810785588751548590) (lf 7674755336560062316552) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1071985919098699946) (lf 1116994970222804999))) (node (node (node (lf 581639) (lf 1080966172666970136) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 9371972912422530613306) (lf 58827831861283) (lf 58827831861283)) (node (lf 113263322349706) (lf 6272640663966070390804) (lf 113263322349706) (lf 113263322349706)) (lf 991350)) (node (node (lf 3288473609) (lf 1116994970222805020) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 139646433132620) (lf 11879686289) (lf 11879686289)) (node (lf 16577716375) (lf 7305649331493499338784) (lf 16577716375) (lf 16577716375)) (lf 3277089)) (node (node (lf 48930482233365) (lf 819754093865517108) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526455) (lf 7969660047360073564168) (lf 12953526455) (lf 12953526455)) (node (lf 125909316706469) (lf 1071971072872398928) (lf 125909316706469) (lf 125909316706469)) (lf 105557411430407)) (node (node (lf 11476983971) (lf 8412553067204515938358) (lf 11476983971) (lf 11476983971)) (node (lf 106115624272032) (lf 8191020978444014092300) (lf 106115624272032) (lf 106115624272032)) (lf 110621361574202983892762670) (lf 136348502523976)))) (node (node (node (node (lf 286731) (lf 1144050653250650119) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 1116992771199696950) (lf 12148056197) (lf 12148056197)) (node (lf 55530505150531) (lf 828753600296828940) (lf 55530505150531) (lf 55530505150531)) (lf 9372022478413690945710)) (node (node (lf 1400971) (lf 136347495530520) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 9150611986836148224064) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 7674737328758622568468) (lf 7449731143) (lf 7449731143)) (lf 1148553160883421374)) (node (node (lf 1812127763) (lf 126450682986524) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 1144040757645852756) (lf 12148170915) (lf 12148170915)) (node (lf 51683154018330) (lf 909828290805055524) (lf 51683154018330) (lf 51683154018330)) (lf 3244351)) (node (node (lf 17594132414484) (lf 9371810779537410097204) (lf 17594132414484) (lf 17594132414484)) (node (lf 104466155389082) (lf 7305658325498614562824) (lf 104466155389082) (lf 104466155389082)) (lf 135805726941351) (lf 126453166161948))) (node (node (node (lf 1335443) (lf 98960878764056) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 8634112154473037873206) (lf 15503515811) (lf 15503515811)) (node (lf 12027628456416746422278) (lf 6272568606372032331796) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 811059)) (node (node (lf 253963) (lf 1144040757645852696) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 126450682986568) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540220432) (lf 855785094336987158) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3178765)) (node (node (lf 46732801155093) (lf 810742495758942252) (lf 46732801155093) (lf 46732801155093)) (node (lf 101167217918116) (lf 9150639028225121796196) (lf 101167217918116) (lf 101167217918116)) (node (lf 1826977) (lf 7674728331454972461094) (lf 1826977) (lf 1826977)) (lf 3178833)) (node (node (lf 10805829783) (lf 1026919677798547508) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372719) (lf 7305766411889671651336) (lf 106115691372719) (lf 106115691372719)) (lf 61030076604459) (lf 98965375320116))) (node (node (node (lf 10000343173) (lf 1035927976698888216) (lf 10000343173) (lf 10000343173)) (node (lf 12416491657) (lf 1026922976333332538) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 6272613642368306118676) (lf 44535120437257) (lf 44535120437257)) (lf 17114800375)) (node (node (lf 1433735) (lf 1144013269854748700) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 1117019159478976584) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564352151) (lf 7010483408616565243930) (lf 14564352151) (lf 14564352151)) (lf 3211543)) (node (node (lf 10256632915856673923078) (lf 94564040409132) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802102669463) (lf 7231754255613330292744) (lf 135802102669463) (lf 135802102669463)) (node (lf 15772475619) (lf 999903583229689918) (lf 15772475619) (lf 15772475619)) (lf 3187075)) (node (node (lf 10625612834976808763408) (lf 9371972909123995729972) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9371806279240076607646) (lf 5903624713299868942348) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 62129856929871) (lf 1116998270033264704))) (node (node (node (lf 1630343) (lf 105558753935384) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 9150666026733141884986) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 7453250299084138692628) (lf 44535388921925) (lf 44535388921925)) (lf 16711884985)) (node (node (lf 5436219409) (lf 105559156588572) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 139646433181772) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568621060246) (lf 7305676353091263610912) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3162407)) (node (node (lf 32437673631771) (lf 8633895980591412068404) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 7231799291609604079624) (lf 16711622837) (lf 16711622837)) (node (lf 65428391780423) (lf 7969876249829001691198) (lf 65428391780423) (lf 65428391780423)) (lf 5637341195)) (node (node (lf 15235113123) (lf 8486367065097252634678) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 6272568601973985820684) (lf 4765294659) (lf 4765294659)) (lf 132507192090799) (lf 131950455947340)))) (node (node (node (node (lf 548899) (lf 5637373976) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 1053942375477051446) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 7969759128750899150860) (lf 55531042054213) (lf 55531042054213)) (lf 7584202800)) (node (node (lf 80999653353768227677749252) (lf 128649974677528) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 9150666030031676768320) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 8191291198819703324692) (lf 14966989007) (lf 14966989007)) (lf 3227907)) (node (node (lf 14161191059) (lf 125351037190172) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1144050653250650196) (lf 12282388627) (lf 12282388627)) (node (lf 12913288357382577569822) (lf 828755801064947750) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195205)) (node (node (lf 1302559) (lf 1035926877187407924) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 7231916385199915925512) (lf 35738356244535) (lf 35738356244535)) (lf 16175128805) (lf 810742500255236140))) (node (node (node (lf 1089541) (lf 1035926877187244056) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 8855491097756464660534) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736546106338197510) (lf 7305586274501646270484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023635)) (node (node (lf 647199) (lf 1144046255204073496) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 139646433132616) (lf 11879702699) (lf 11879702699)) (node (lf 131955422773392) (lf 972878684648833046) (lf 131955422773392) (lf 131955422773392)) (lf 3293453)) (node (node (lf 83418980840614172431630340) (lf 9150404810258172526636) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101167217803412) (lf 9150639029324633423974) (lf 101167217803412) (lf 101167217803412)) (node (lf 1777873) (lf 7969786166841337839658) (lf 1777873) (lf 1777873)) (lf 3293521)) (node (node (lf 12819095707) (lf 1116991671688134708) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117023) (lf 7305793433487435923464) (lf 140200686117023) (lf 140200686117023)) (lf 131407411962059) (lf 100064618414134))) (node (node (node (lf 11074117765) (lf 1144014369366392856) (lf 11074117765) (lf 11074117765)) (node (lf 1515697) (lf 1144016568389795898) (lf 1515697) (lf 1515697)) (node (lf 58829174317131) (lf 7305631310497920057364) (lf 58829174317131) (lf 58829174317131)) (lf 17114783975)) (node (node (lf 1695919) (lf 100061195714588) (lf 1695919) (lf 1695919)) (node (lf 11216124826914795126800) (lf 1144042956669141064) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577667271) (lf 6272631660065350516762) (lf 16577667271) (lf 16577667271)) (lf 3326231)) (node (node (lf 819742003734659206) (lf 9150611975841031946284) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 5534689829625983565832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772442787) (lf 936856486981271620) (lf 15772442787) (lf 15772442787)) (lf 100064618266635)) (node (node (lf 1335331) (lf 8855491096656953032756) (lf 1335331) (lf 1335331)) (node (lf 4362584096) (lf 6493920523659648335884) (lf 4362584096) (lf 4362584096)) (lf 61030076833839) (lf 9060384840))) (node (node (node (lf 9740205138888510980100) (lf 1116998268757737496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 105559156654144) (lf 129205167022243) (lf 129205167022243)) (node (lf 43985633099844) (lf 882806691967041556) (lf 43985633099844) (lf 43985633099844)) (lf 69826908110942)) (node (node (lf 14026940557) (lf 5637734428) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607889) (lf 1117019159478976588) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 891813892027105312) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 50031738707987) (lf 837768491838160948) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 5903651732698609958920) (lf 34638576050203) (lf 34638576050203)) (node (lf 16040911075) (lf 8781587032269226901566) (lf 16040911075) (lf 16040911075)) (lf 128652189450264)) (node (node (lf 55528894341157) (lf 100060658991158) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 828747003226963980) (lf 13624713411) (lf 13624713411)) (lf 140203773485287) (lf 136347495596039)))) (node (node (node (node (lf 1204357) (lf 136347495137304) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 1026920777310224438) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 882806691430170636) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175194289)) (node (node (lf 95117487743109) (lf 125351037190168) (lf 95117487743109) (lf 95117487743109)) (node (lf 96768634421388) (lf 125351037075528) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714443) (lf 828750302432985110) (lf 16040714443) (lf 16040714443)) (lf 3318163)) (node (node (lf 12013756563) (lf 1117018059967332380) (lf 12013756563) (lf 12013756563)) (node (lf 3557179428) (lf 1117019159478976602) (lf 3557179428) (lf 3557179428)) (node (lf 2089183) (lf 891813892429758502) (lf 2089183) (lf 2089183)) (lf 3227975)) (node (node (lf 6375612447) (lf 1144013269854912564) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956079) (lf 855785093397463048) (lf 69823350956079) (lf 69823350956079)) (lf 1974503) (lf 94567328858156))) (node (node (node (lf 4630585349) (lf 1144013269854748696) (lf 4630585349) (lf 4630585349)) (node (lf 12416589991) (lf 9372026953419035902006) (lf 12416589991) (lf 12416589991)) (node (lf 1035941177349128326) (lf 6493947549655459119124) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1728691)) (node (node (lf 1187975) (lf 819754091852234780) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 136347495645256) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 7674728322658879438870) (lf 1728659) (lf 1728659)) (lf 3244303)) (node (node (lf 98966046916740) (lf 864785691287486508) (lf 98966046916740) (lf 98966046916740)) (node (lf 65425170161703) (lf 9372063010803357253738) (lf 65425170161703) (lf 65425170161703)) (node (lf 122060287901856) (lf 8781505956480817807402) (lf 122060287901856) (lf 122060287901856)) (lf 3277151)) (node (node (lf 14966841503) (lf 1053941275965472820) (lf 14966841503) (lf 14966841503)) (node (lf 140200551866543) (lf 8781532959386884407304) (lf 140200551866543) (lf 140200551866543)) (lf 130857656139978) (lf 1035927979182309430))) (node (node (node (lf 13221798021) (lf 102260219002904) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1144016568389894202) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 6493992585651732906004) (lf 58829979639883) (lf 58829979639883)) (lf 16577781943)) (node (node (lf 2214731789) (lf 1116992771199516700) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 6040485964) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967005335) (lf 828755800259641370) (lf 14967005335) (lf 14967005335)) (lf 3326235)) (node (node (lf 18143619768329) (lf 9150666019036560490540) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 7010429355525432049672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778798116) (lf 972886383511928902) (lf 6778798116) (lf 6778798116)) (lf 94567328481304)) (node (node (lf 11208532131) (lf 9372026952319524274228) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 7305577262904345001996) (lf 106115691323553) (lf 106115691323553)) (lf 69826438291503) (lf 128651921014856))) (node (node (node (lf 79174032212100) (lf 6040387608) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 1116998268757803072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436465227) (lf 999900282278887444) (lf 5436465227) (lf 5436465227)) (lf 140204310388959)) (node (node (lf 11879587985) (lf 136347495497756) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 131948912263252) (lf 3959857203) (lf 3959857203)) (node (lf 66526426767385) (lf 7674728328156437577760) (lf 66526426767385) (lf 66526426767385)) (lf 3244331)) (node (node (lf 86871821664394) (lf 864790089333997620) (lf 86871821664394) (lf 86871821664394)) (node (lf 34088820228122) (lf 7305631303900850290696) (lf 34088820228122) (lf 34088820228122)) (node (lf 16040911047) (lf 7969930296323065118788) (lf 16040911047) (lf 16040911047)) (lf 98965375057948)) (node (node (lf 10773348927598900822020) (lf 1035927976699035702) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161600707) (lf 6051252709085342334988) (lf 14161600707) (lf 14161600707)) (lf 140203773485231) (lf 131948912263175))))))
set_option maxRecDepth 524288 in
private def p29451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3892770c05b02713b5e0cc8ed69cc706c47314dd7811e375a6eac08f1ba9371e02d8dc688cf024423340a78116029a235c09108d508de036823684ff023c13f4279811e09e213dc08f04f509f6047827c83cf023c0f3443f80de10fa0abc06b02ad028e04580a28143022c05040a5811602926c5c08d1b1505fe046817e830702340c14edf80a636a26c2c06d1b093b761648e669db719343194ed9835e383e0358e0e9daf0214085818702f101ee229807a9dab155401a4ed386e6094419a4e5181ce3942768c06b035e055a71bc2a701d60f4c16a46fd9c6e1bf2767c03102811b7604286dc8e0338cc38746dd82fa09b438086dc8de71bcc3a6870e9967348419e8cb28e5b1c4c3964ecd810603841448043012d3b2e084815902913b2604681b91d7d3b1e03681af069a055a762c1af01b1397e72f826c9b1f023c6c74ec380a636526fac2c30c1d02ee05d86131be9088e03282228d831b0405d4ec18206125406c4ebf82063af624b80d891c71bbc04d48d191a20e744714ebb85c2036275cc61309593ade1e981c89d6b14cc2784eb387e63882758c0870d313abe38d86a29d5b1b6438e4e759cea073a718ce31017537ee1558dfa8e531d44394471f811e0adc06c4469812211a235dc06101761aec3a786a300ee001c6ff42ef85de036235fc0bb0d761afc3a7874d0d461c7c03a8009085d3a9605d86bb0d7e1d3c3a686a30e3e3a94217446d812211b2755c06d05720362754c44f095501ee03d8ea79cb2073a750c1a3010a3a82752c00900ed3a8e19e86f69d43043c19e86989d3f00e404d4e9b88fe01841f98e9a9d3b018474dc44908613a6639784ac8d8b1b1405d4e978cea146a74ac67507513a4e05d86bb0e9e1a8c03b4e9180c2057c0a54e8f8d4e1cca746c3790c653a2e35d80ba9beb37d416c4dff9bfe088a744c3f508493a0e0308e828e131a9c3844e8781ca3a16030807a9d0700f40394e8182be039415286f69c7b01847144e0d87a60b6237bc0611c7a1d0437b82210026001c7064e3d80c21aac36a8e3c9c6338c411347118e8e1c4270ac0bb1c2a073a70dc0190176386c34a47038e821c0a73fc1111cc91c9638987248ddf1bbc05d46bd8d7a02ea70ec377017638740bc4d9b817612c46cd86ba9cfb018406e809700ea39ee35386b29cf30aec1e54269810e09a273bc39907a939d671986e48e031d1c3804e738e721c4c35c4e4f8e061d0435b4295811603d414a8e4e9ce313f426246c38d8602ea737c159064139b617f83209cd706dc1e74e69860a0e8c1be46c98d921d443524e67893203626f8c0c1018e37c2732c06b03760d240ab4e6387ba03e40ea4e6185fe0c7a72fc0bb1c361bf237dc74f0df5397629884f09cb71d343794e598dca1a9e3a686a69ca30194728469980c61a6272bc367079d1b4606a83ce8d3302ec35f86990da2054272ac6fd1c6e0b5a729c04f1b51394601d80728d631d443584df79bee0b5a727c05701413906043806503ba39041358e4d8de2392e3a886fc9c6338c43794e4980ca3902716c199031202ec04c86ef8d761d3c357469f81c20a2416b46938dde1bdc349869f0d461c8c7164e478d7e02ea716ce2d00ed39163a6871e9c871bdc3a087229c8307741114e3f87e610da71ec073000a052271dc09705aa38e63588e378ea21c1a71ac09109260362717ce2f017538ce3a686d09c631d3435f4e2f8d8236e40a4470d8d3e1c32716c00908611b363a786cc9c27018c7094e2b80c600f4072815f1c5301cc6f9c0bb1be61a8a713c7470db9382670486ee9c4b06840a44e238e9e1bba36cc7510db11c6e3a7871a9c4302ec35f86990e3e10ba70fc0bb1c3b1b6470dc7510d7938661ef83ca9c2f1b840e54e159be61b820c0c08d0301384e0878e1181761afc34c86d10295383e08881568da71b4c3a386f49c1b05240398e0b8d9a38263a786a29c0f1b8c702c7510d9137f60478dfc9b6302446d84e038d3e1bda700c5450b6137fe37b80bb0d3e1b0a6fec2c104f9061604681849bf707741104185823206126fcc2d51bef02ec6fac7051be71d3c35d4df180aa02826f7c0c101860f3a6f6c6430cf137ae3248678879302340c243c78c86199a0f5c3c901a60f1a0f4c1e903d619026f4c1c107d5379e0b9818e9bcb0b2c1ea4de386160cc26f0c1e50069377e25d850c9bbb192c33d4ddb86e219c2171c2f705c603626ecc02f006215626ebc1ef058609ea6eac2c104f1374e325839d0681374600f80310849373e61482891a8d37361c68391011e0784160827a9b970eb41c64dc989ca13740914dc78656045409c44f387fa13ca6e2c09109360ff42364dc386da0cba6e0c111027136fe377874f0e0936f6037865d087d36ee3908db98e8e1b4a6dbc43f0af2160c3204db5861a0cba6d9c0cb01a200d20f2c1e303ca19026d8c49d08d901fe034810100fd36be25280d89b5b18d431d84ee9b5711fc2574da981f2369e034807e8e7b1d3c39e4da5822204ea6d1c64f0ce1368607f82f89b3f12ac6cec71b1b371d3c39744f38122126c23344ed89e618dc2764d9381220fdc6c94d99892a365e03783f5087d365603480fd00fd364e24984669b2311742854d8f858609f20f3c1e704f1363622e85109b1704840bf46698c8e19a26c4c2d10c35361e182839706f536160f382bf046d) (ReplayFast.packedGroup 6 0x2f2a811c06f09d940862518686a03f04040798be2a03b0a0c1344e558b5e395280dc03908e2026280cc50708c13b8e2c8823686e70ce41ee86391dc60c6c7688372a02f147c2774ee383623b8a1b9c6390c7e0c341ee83730a0a14bc2774e39808638e280acef50d653c7e0248f1ea027023c16080d8a02317046e2500f88a2140626085008d93114426086c900e90e1608f83850791043e084810f17991b2636481349c23018c708500d850a0774134500b80be00d2804c1db050e09a2771c3c503d60b2477150078aa2197c3205005818a030c342860a8dfb0a8c16a86fd04d1400e15181db050609aa71cc4710512026c71c82d69fd3126c7f45001836e0e1c16083c49fff0e1c6ea4ffd8b663fee1ca825f07153fe607a80a09fef0eac7fac31307153fce2a1855e9fe30b941f54fef84120cba0a1c113079104f60a1801f02793fb62e686789fd70b041e64fe987fa10fa215c6530ce1108e211802308553f9e02c8fe587ee10927f1c2fd063d3f8631e856a9fbf18bc2ae4fdd861a0e427edc30d06693f6633084f49faf084419b434385fa0e741a14fd586160cca7e9c27507213f462a685be9f9f02140448fa69f9b190c3324fcb85e60faa7e4c2c107953f1e2628fc58c5219927e1c6270ab90bbe16f82ee8beb17d406c4fc185a20a2a7dfc2c90c113ef609981929f7719643454fb984ea17027dbc27507153ed6176862487030bfc1c04fb383c209ea7d8c089010e3ea27d7c2e507c93eb60e083e89f57125c25a80d89f5315142da4fa789761442735c2c1070e39aa7d2c6590d1d339603287231c8a380c723800f044532ee04580f301b1327602c80a287530ddc1d44c9b9936068465d4c9b993a326c0d48ce4993b069c0d181ab193932ee0d281a319753e8e358871c9f4310c47cfceaf00ed3e760d981011d793e6e0318e3f1b7605427ccc18d012d3e5e2a785be9f2b3abc03a4f9382fe007c0514f9182323b420c2c1b503093e3e32c86889f1b187c17c4f8b823e0c341e44f89836a055a7c3c1a7067a05227c2c113035a0f227c1c0e3008a11d404d4e558506076c72a4ed58aae3b527c0c5870b1a19027bfc345069e0ffe20083ff0c813df6392842e9c3b021c1568e1c9cbf021c15683771cbd32ce6598d4c9ef7125421f4f798be61a1a7bbc4bb0a1538260ec8e831c1208827bac30b065d3dce24187429ee301ac0dd80d89edf196428f868a9edb00e422784751ed701d47b4ce7b01313d9e0de81569ecb17f43434f6387b60f127b0c6110bc1385e3668e169ebf17ac2e14f1b8556077404380651c8e1b0c72d87031e353b160358ec49ebb013c6d34f5b81a607527acc5430ac13d5e06e803900e53d561578e469ea706fc1e24f51879a0c4c1c84f4f857606fc75f4f4d837e36ba7a5c13b028604541974f498c1a182c7a3c54f0b893d161f7842e9e8717b406c4edd837601ac76e4f418ada10fa79fc3f908513cde2528f369e7b0d4c1a886409b5f0b246d74f3b8a9a171279cc6cb0d65396672c81ca9e6f1a147904f3581e23c2a727c0eb031a01047274f3388ea0262727c2851c9d3cc63668f029e5f052c796cdb90d353cae17f837a9e53114c7424f27860a0df2792c009085d3c8e3a18e169d331d0c74c4f218592183278fc4c102693c3678683c49e3b077471186fb1e37088413683391e330dd41e24ecf9d9e3a1278bc37502f13c5635380769e27128c6cb4ee981ce114c7744f1183620f740ea4f0f83d60f1432c8f0d85921a1a785c04d1b4d3c261f784309e0f19643434f058376383a781c1a1021e052a72ac2a31caa09aa780c72f09553bfe6dc814a9dfb1a1416483cc9df700bc08d833104353be61ca83d69def0dd41e883c49deb1a9c0394ef38ad23bc61fa84289ddf1a8c366874e9c9f025c727826a9ddb38cc0a543fb9c1601ca1fcc3fb07f21902775c1a50e853ba6309848509593b9e1e281eb05923b9632c8ee38a3e1a1a767c6a30d9a052a71dc0e100860a2471d4ecb895211da760c4bb0826130a754c6f51b720542750c15f1c490d76330835686ab0d5431c835c9d3f043c0a8407b80c201ea74ec0231d9d38ee0418e3a91c7020c4714dff80ca37fa718c0651c6138b606f8e2c9b6f01bc6db469380ce1a4a715c19b1c553a5e0748ea89d23120c2584e0d854e3832745c4911d2d3a061588ea09c7f122471f4e7d810639f2720c19b1d951d460378ec08e9f066c748474d83363a023a5c4811d391d260418e9e8e8f0aac720407780c201da039c06100e501e6030807880eb018403a4179810a05e2110c0650441026e041809a84d7021c135417b810a05ea0bec08502f910ce03384328863019c21840978106025a231c08908c510be033842e886f019c21b443580ce10d2112c065044908a60328228844f0194113415180c605420a5c06302950536031814c829f018c0a7414980c60522230c08908c102660418098813b020c04e426d810e09b2232c08908c91a5e3a686968d971d3436547438e9e3a2a348c74f0d211c9e3a787268e271c4c3a547418e261d0a39cc7130e711c6638987188e7f1d043a4473b8e8e1cfa38bc7470e751b9e3a386e68d2b1d4434a46ed8ea21c5a350c7510dd9006635080188d3b1a7400c469b8d36006234bc69700311a5634a80188d231a4400c4dfb80ca37ea712c10f00c6)) (q (ReplayFast.packedGroup 6 0x36e4723800d029541ae31d863509e138b60428e2ca0bf0ac47515055979e066c5e54fe189ee384a7efcd5d1e5b11146ab4cd3831a3cb25fecbfd19a6062c6044bfd831a061c5fe4fa380de01ac650815b18ad3e8632186769c2719ac3bc4b7783b22baa5acc3f308c12d1e0d08e12968b2d145ad8b4303122d625a2cb45168e062c5bb4b45831a061c5a24f3983ee158a796c0991e7204d278acd0b17453aa600b80071f413a7e17683ea9d2b113c65e4e4180d22e82643c06f1c8211242278c869c8301bc0348db396c611045b04c9980d601a464c4d0b8892113c6a94d078d461c6c2174ce19f46026266ec12f0991336674186a3043e1d0a66bc6490ba219da665cba702c22db264ccc5119322d740358069196b05645b64c9980d631440348b7a98a331440af816518613146628815b193d31c6754822898db056c65a4c6b873a3772633c3ad07d12c8e189835e963b085c7f0832e95ff1aa43908449085e002403a4af59c16053a575c2a51bfd1a4e349822294d70c4c1c64a6987de110c2174a6183b229661598222946312ac511cf150e65249e6d9843e9247128c21f490d8a9e171a483c0c501861a14307480587ee119a401c65b0d11200615480e11c8d1ffe283817c8fdf06ac15a8e9488b7068474f445780c606a43614405897a1014320441b855608a20b7c1a702a104c632286471ede3b94098816e82e33104320416f8b9205c41de816f146105c62e48a6914b229842fb890d14d504c6322813112463dbc3228131163a0e5457a41319ede3b9409883950c5617dc591905f124d04c677285c90c8e04c40b7ca23121a2832098cf6f1dca0b242e483950c8a18ac314862707862bfc3f789071002180463387ff100a200c57580d901b60dec1be85b104ce09940b7817108b6115c7238697083604c42634c67920e2bd6315905e90032c744868af48fdf1fbc486880095ff2bfc4868ae2989f07141eb4907923624344834a31946217dc51b4c41893e16dc202846c921b189c3c448c786ce0f9a40dc8c71882206c097890c988304ac0998892918f20d4463812d135d30fe04a8194987b17c4619c6570d0d30be32a836b0ce130ae31685609837105c609c5450ab9302e31484c497eb196c1d9868a97d710542ae47f38c4e199a3e2c1b120251ef62a1855c88f7025423d47bb8cc213aa3dccfdf06411ed62e585490b611ebe1ce83d68f4f016405347a38122023c7a3479f87ca0b2c30b479d971634742228d1e8f33345c69085af1a511e06040808b011e0b943afc209052d098610483368103020413087c920ca1ed2040c75f025202043af87a10f26022c04687f3012a20240b98bf68ec70c141d190508eab12a430a44598a8618ca130c75f025314142154081a0d21d8c83287810f7a1eec3aa808b0102023c04681731f4e1ee404a845917ea2fac0c9819104c204c40948f2d1c811e5e20c855c8ec71e643b1877c8ecb3144620818917b11d8e3d181730f3d1d7e3b1876520aa1e641b687970ebe0c143ce812f06411e8e1828e6906fa1e8c3d2c3951edd1e4617e87908f070bf419047638ec61d963da836d0eca1e9c17e87830f2304ac19047718bca1cfc361476386da41a4014801d02721ebc1f083dd0f221d8c6098029003a04e404583770ec22f6c1428c708ec70f741f08029003a04e4047808d0ee21e943b1812b187a05cc3de47718052007409c808b011e02343e28c0b0ec22f54144877118da317419e823b18cd1f165fa8c9919ba338419e828919b208ec66b47918f020c14048808f1ede1e541d187c51e7641443c847c58efe0a04045801d011e00ac10d878d03ee1ff468347af86da1ebc3e247fb83ee39823e2c77f0ec239b23d7c3710f8a0db43d747bf989a06245e847af8052007409c87fb04c602440478c1b0f5e17142a787bf0ccd306e014801d02721fec609c761011602345e68285050e30fc1248c3a8f7f191c32287be9817022c0478c13031631aa600c2870506306a3fecc0b050a342a3fdc08f19961fec0c4818b189d1fee665808b011e2f540c38c008f5f1ff43c8478988ba16c23b8c7fb18560f7461947618f121ebc3b081330ee11ebe096812b0f5d1e263ae877f025e1e22615cc2b1796062461647fb985e0ddc61547c58f921f143c987fb20d60c14839c133064141c622e85b4a0df04bc262506d8116023c14d506b86da1eca834c0c70052055a2bbc5770c81332e045808f011a2fd4665818d1879419e1318ccaa0ab023c0459054a0cb191c33350638a92098c2d950618116023c176829a8ffb05cc3fe505585ca0a6a667c5450abd3016104829c97f330145fc4c5388e6131a602d05518a6062c6024bf997f2333a82fc17306f9417601c80751cf61d2282dc3050641416625d84c4a0af12ec2614c438bd618925fccc43031a2fe282ac18703122f6a284c5090a8218ca829c05901414146131837aa09f07b40f78640a09b021c15186c28d2301940ec8690a097122c1f98571086d412604484890e85411e0ec81faa08b058c0a7504381ea0a440505041836e0e1c1e4503f81fe40f60d880d8a07703fc81cc1b301b140de15b828f206b078413c503380a2369a818c5d115b1408e0359022a05f15142b0502da02603640468390a05711c42378bdca0530b441ea502787e6121c2258f959f2a10ba812cbe502c6) (ReplayFast.packedGroup 6 0x118623f84609cb306e40bf475780821d5a728c2c71dc539060df8efc9c0b04647c44dd786da3f5a3a4c0dd0e9136be186838a981306e46044d698372362a6b1c5b91bad079e15f81e69abf167c21f4d598ae21a4a69ec62d0a2133f625282c301b133ee2a485b499ef18e41c54cf586260d5a678c3b310051afe35f800300223e521ffc3ff1ef533be3a18ceb802210ba112cea90449339e0af905e99a7039c3494cc79c1601d2662c30d0719330e1f78432996303dc0524ca1850638da64cc49f058616ec30446939d521a4a20dc1dd0835324e40b881509f2207a636cc1915a2172c56b4c198ba217345654c1187220a3c6e64c0982420f225e3c06901e236ba5e2c1d9056208820a1c1b902852efe2a9803488c30fc4237846097570e441e74ba98afe248a5c0c5bb08d9181e08c8e6483bf077c11b46058c0a035c3034b7384ea0a620ffc1d9044207fc35086f096c7113423a80e30902367c5344b5187de12047c186b314b33914217477980a6369a068c2fd0c65009e2b88a58803701ac068802700361de42258449198a42042968cc68ef301ac0348b75088e2f1c5b94691831a1a42068c5370036009c83c806b211a11142248cbe804f034401387790cde2d445b1477981a214dc83c80d116c61de40ac853917011de60688ba90a0a1de25d4cb2301a11dd637882208daf066c36b477384d21c0c826476d867240023b5c083011230421f0c2a90e8503465b180d102b6006c222844b0eda415c3b940d180360f84221844700d241dc5b183e10036057483c806b00de13b422180d1019e01b40348b8d0eda13e43bc851f0ed61dd42b88c93177d1dae06880bf0b3a12da1f0c06907c241e43b68bbd08261daa36bc0eb1c210f86034801b16c605645c19079177a110429d8bc8804f2d8c034802707c21b5c0ad815d174d1b5e1f0801b00d601a45b6844b196d0f865b18125004e3264034801b00d60f845b684490a7a31b21f0cb63004e056c83c806916c604940138c9900363904220853d1749009e034802707c22e9400d844120f22e821f0c06900d6009c5b6806d1716006c83c908317422e9c1f783e10dae2f145bd819b0a622eac5d44bc5803601a4841853d174d0f860348027003641e48418ba70a7a01a40138b6300d62db40848b7b0336052a013c02701ce03745e283e118312f1606880bf178a188c25b4bc58036112403790791fbd009e5b1803b00e641e40134ba39ad2358c2d78d3c96ff066c205c109029503360d4814a804f1a8c366801b089211142258b6300d635646ab8cb1021214f43a78cf48037006c29c802700de033400d840b1abd033683c80cc8d230a2404b40cd804e01bc5b1801b0a760334337869116a3056c7f04b2389ee19aa3adc2d107b11a46037806b1d2a3302205c53520450336066845308a235e2066cd7b089e360a00dc06f164633dc00d825719e1006e5b1806f00d62c8c650810900da33ac67b8125004e3e8c06680251ca20a9435186fb0d9a3e1c67d840b003630245fe9041079233bc1ba900c80372d8c0138b2300de01ac6508109024a3e8c0368ceb1ca21a8c3668f870d561c3415280e7017e006c050828107ae0b52205c06f00d6328408481251f4601b46758e510d461a94702803b026a41e467e841308160944673875b0d212c8e013806f00d62d445918b7f03363304227907919792dfe0138b6302ca039401d8e5896f3070c16a4b5196a2066c035806f033e14b46614b51804e2d8c0b280e500762d4477a86e496a3009c5b1816501ca072c591c0cd004a01bc5b183e102fe2ff21f0c0bf0036028a013c06f00d22d8c5d1802717860f845bf8b230a6e2f02591c06900de01ac5b8819b021205640a58e330dca033405f80ed039606340c38b511f262de23abc18d01be02621f0c06f00d2009c5e1806b16e20424036806f00d22e3c0358b71019a02fc012853303aa2f141f083dd0a7a06a45cc8baf17820a94077833d09063a0434c8b790eae2c8c1e4402780d201bc013801b19a613042128bb699a701a4037806b16e205743b64c8f8d961b6a643c04101be334a5c0c06f00d22df65be8b8108822dfa5d5c06900de2e8c24680d1019e1c943a084370a3215b42b8867319262eaa5b1cc8f20f22d8c012801b0a6e04ec643508d80d601a45b78e1388822dca643c069190e2d92649c61d0c19323e5b185371c26113c846806f1926323a849c33d0e99396672c8072a1230a2404d4e13a11a41e45b1806f1c2614e467e4e1380de01ac65e815f1c25423e61a815f18a9384e27b85051c254236224844520f22d8c64985371911422e36285158e821452844c1d90441421e2e88572a10b17441ce8deaa107112c2218ba096c72d8c840c513204541fe07382a51acb1d0c70886a3000a01ca6afcd5f089611246b24d5f9abe114c6ae507d83ba37fa83dc1f7064939261558e48a0ef41e45dd4bc78a5a408a5aacbc708e62d525b1cc9316c533fe67e844919fd324e012801b0275324627c866a964719845914c8d8c560c825b4c6450ccd2d8e5b4806f00d22d8c6468c8f08a632442958c92991b01bc5b4852d19252da65b4844508961124013801b20ee10946465077804e006c83b8425191141de013801b0a6210946454b6980d22da4034907708862d8483cc0270036109283bc0690a562d9a83ac7211c8a))) (q (q (ReplayFast.packedGroup 6 0x2c5c82b8b2a98b7011477a4c39861a0cc25bac3f700692d9e5ba8c5b16ce057c61c4ca385da0a7a5bacb8316ea05946514b8382b2056c5c151df85da0a641f491dd858209fa8edc5af04d547662018466880f18fc31e8406a3af0b2430751d5894210fa8e1d1c312c10d0e3258342a3a729c41cb8a40a3a313dc27651cf87320f5a6a4cb9b1a8a11146a451cd897e048a8dbc65f062a19028d7d1af236d472e084819b1c2147261fa91b8a38f0d6c08e8640a38b030c06083caa3872cfc1318a70a383198484a51bf8b8a17bc13c51b9861e0c4401a4315862a46e28dec3450c8146ee06180c50c1d46e618b8034a0ff019483f51b7948e0e8c4f951b58cc212fc18b8640a3671eec330863f06ad46c61cb886a8d7f019c35f4a4394860e8c4f551af873a0e644f451ad87320dea8d5c115022e190272fc1dd1cbd46a61cc90789bdb0e746f64cbf914613ec5604cbd86e204a2413c82709f213f44114827928a13fc4134897912e13e427e8884912f2ac427f889696df32fc5b784491979469e2788f6709d528fe3218647147d469606180c10799101e20383189a2325440fb89a89a1f11bc5184d059a0a34442d78d0ea34712cc25a902ca3430aec1e6519fa2fe0cba8cec3bd1edd466e2e48ee4a31710648c551998a3e30f28cbc3ad1edd46568618ee49ce739cc257519386d604a28c8c36f0251463e11e835aa31b0e74814518b882e2a9a8c3c419230d4626291868ca30f105c54e513f877e44fc1c551858a9216ca8c1c2e307d5460632e8641177f15445df50fd86ce43f28bfc203041e00d223cc09308f145f617e864b0c6545ee21e8594a2f312f480350eda1da2c428bbc4fd0cd545d673984aaa2e71c9c35751718cca189c2af516f999e185c14191668ee70a8c3b9516d8832105c552516b825e3f82646cc8d0cf545a60fb831f0c5e157a8b3c5450b65459622e8e00a2c71054609447788ba11da8b0c41720ad457e0978782a2bb106482b50a3824a428a8adc3951b5d456632b8688a2af12f485d515580361f8a8a9c4bd0c8145462e690b0a1a30bec8684feb87223fac1c6514f83b61a5c37f82689b97142c6e585109f8b3f1426150a18a82428289bc3ab226d453625d8d8ca297008401984248b6b11742da51498c8e191450a46f38c9619e21d2c6f307491da600d8768946b190c32386451469451e234849d093e43ca6e5c16d1b9545162a485cb0b65450e1c6838f011e0c626e5c5131b954506046808f071d0c6618c831b0069372e6e5913ca27f0b0c3444e078716358c3204135826a381c0e5513d875a1a2a89dc3f708d93ff62a485d51ffa37aa89cc24d0ad544de3308cf4a26b174430a51338506185a898c62f063d44be2e685b10c4e19e2896c313077a0e32895c313077a0e2a894c39514d5449e2e88616945f19143238a2ea24b172430b51238ba244861688616a23f0a24192446b87ee11aa51dc6430c8e28ea7fcc0551ff144761c8838d058209ea88dc63d0715446602e8426a22f1974320511586260ee41c55113873a0f52888c3cd07153d467a884690cb23de2887c419082e2a8a7a8d10f08d211ac06b80d5212200cc018827b05e63d42887c46905d24242872c23521c944360978fc6a2171064263510984f60e2a883c4f915914416096883e9ea305fc7a8838ea20719541b48356a2031e0c515496d8c8a25b287fc3951bc943f617983e4a1f7197c1ad50f983e60c9240ac12f102943de0fb9076a1eb0bcc31250f38c9e1a1a878c64d0ccd3d660fb8f58a1df015c05350ed83ee333a875c1f71fc543a62a485d50b61439e18983ab0719439632f8cf4a1c7006c3db50e180ae028a86fc1f321bb0b2c14c50db8a8a1e5a86cc41921af04cc86550d582da3ef2869c0f7014543460f9831ea123124c8484dcb8c72372a867c3bd219b196c34550cb9fbe131a864c1331f8d431e20984c8a14b42944ed50c5841a0a627a8c17f1ea133de67b868aa187172470050c186260eec1c550bf87220e2c0db817ea17b0b2431247d187a619d43e850bb8cb21902328c6510b2942e606a83cca16f006c3f550b580361f9a3e5c01b0f9542ce25e8034a163192c1ce8678a15f19742ca50ad82e60e0269ec1331cd916d669e85b4a157195c2ca50a9872a19e21acc359214f06d408c817ea14b0e744b750a389ee1312850c1f3081215aa84fcc8d0ccd4276099909b8976131a81fc2e5207d3b6e17e8eda959b17342ea8acca13304cc0978820a12f00d418d9095897e19027ecc4bf02a63f6274cc0ef1d31424624f862498330b9414f4ad398322b4a846c1330f05421e12b829e98ff31d4640867518fd420e3178320a10324ac0998b12a0f317446f5507782660c92823c20d0ad51eae00d87aaa07f083414f47d780361f5a806c64f0d15050608981409fc313147efc63106413f5e161860a946303a45184e1d8346387272fc1a31cbd01ee074807a9df7044477d4fa3893e2e02348c0eb0d213006324908695ff03a457f47fd98021ff2400c08310013e6e20a87bc9f33120c28c4f93837e0e127c4c1a91f350ea615683a89c9f0a8c7274bc781162f1a7b6c1ad02fd3cce02190908fff06943ff4efd807a411a77ac0e31e653b8e15d903e9d5301047cc4e9581c63db2748c0ed1d2138360758e0c9d1706ac7454e3f80ce38fa73ec0391cf9) (ReplayFast.packedGroup 6 0xe5c49e41e989ba138c0f44879908246c443c48419082215a5bdccf916f6058c64f4c2da35e42525f8c16302d205ac6164bed97da0a1c1418bf097db2fb41428ca8a55f2a1c478813313194416467889ca13313a43204a23944632542398be2944711d42378be0895b03a451184aca0bb037482e44ad88de12b2487c0e908a612c474780749193384483a8015085d210e1c881b70715207640e890f025e2322420c8411085233e84c9105119d3f0631e85b9175519462a78650999303f47ae4a898982110c43e4a5f943a297c1cb8a888f1315243c44caf812a098c7e04c5f838a063a602c08b011e3012626c26322cd300e143828518bd2ffe1d98f6e8f032e543c0490d8122023c4864bfd9e92170a5c3ccf302be32ba3dfc7bf18752d365ff8cc9031631325a5cbfd18052d265a58b8716920a0c5a64b87850a0a1c5c3526b8192031c04083c49fbb024404785c49d5b06240e54e3f8e4a49aa5cac08f011a3f725c2ce3f1d5a1ffa5a5cb4b170a0a245ca429185220aec1c881b701b14ab62a6803104ea3ee479d849f08cd4aae04780911e754aa613a8b73254f0a7407a80a2a54b0e2432052a184120a62181c303024e0c82415d2a1136d2046415884902662042951c2350b554a8620c89a8a53f0f74720529d8212053294dceaf24454a6607b9297892612da94ac24107c94a4e00b8222a5231ac43ab4ce181c6488c2388ce0a51f08dc12e528d834e102a88fc0e9223d4a2e2388a309ef3149c7bc5289907a07dc4545287922604bc46640bb81de02ea1d2c2b1067a0e9411352858c960e8c33c52838a9e1702703c3891ad2381a86ec3711f5d3cae86e8f2aa5030e5c6c390dd87aa097c86e455f8596157a201c40308d949fe1d98faea4fb039c741527b80aa029a93cc44f1a8d47a68f48034a3e712948f952778cb214a43454c178372305a652c1a103320694652527586020c8271dc3d3054e38ea384c7091d0504d6084819b026949ce2e685b2a4df09d41c7838b24c7047c72c4d09894a498a666c54f1a112fde9378ccd17ed151e30f8c9883fb0a2400b80090de21ac43508f3303fa151c207855ca4e30d8c7ba513f811e0b0c89f526f831a2fda6acc48f1ab149b606e8076a4d7067407686c4a4d3181430484a50d153346161827e980f47c43454bfb97f6062c0c38c0697f72fec0c68cd09807300c5ef526784b20faa623cc4503123152601cc570312311a5fbcc03030e2fda666c18b1999202e40587a103ee1eca932c03d00e9498e164860a99971b9c3854cb7999605ac0af8cb6a4c300e404b525fa09e09e292ec49d1009496e8278dd48e131c2416a5259854e385292bc6e7039d495601c8074a4a70304928c0d5096d44ee249913aa49f025441446e38db21b8a05dc2a901751bf60ed82830df905260cd81489ceb066c92681499cea0522926c15917b1492e0ec8222a4931c6435c524781da072a922c04f027d490e67284312483004491fc0171bfd48f622384aaa4773cd412e52399c66102a256c47f095948de32c8687246b127423352338c7e18e42775203a4063fb2918c3b107c5480e1ca92028f3f0e543cf436186c2378a903c3611ee937e607784831bf1157e2a292070abd48be17683e896eb017c5ba4cd3854a334a75cc0ef1d7148b61f8804b0d3538660d88e189d270184749522b8b0a365a914c1a9081529a62468a68a44f12045344ebd81fa01a40df8ebca44b023c15f80d8a447121c1f9842e82f7042c0cc817a9ed711442398f6a84fb09f413c81ef0b7d488608c8e588d9300ec364521f8352054290ec5bb1fad486e07b84932433028c0118466a42f15342e052158bd61702909c0e700ed48462a78fb8a41f11542df520d83ee3fca905c2ff06f9482631e863506b5481e8b381f304be0a62902c0a3053d480e16583e4a4033ee413a911a8d2301043484aff89022bfa1d4c1a307512dfe0ac8b7e978f06fc5e34f3381c23cca754c0df1d5133660328cd89ddb05747764e2f80c638ba7c6c2bd1f193c761558f1ca0eb018c83a4e438ae2412c7218226a23f113c01f80749f2b1bd43548073000e088a510c15f15fe11246dc874f002a00147ca48dd810a2d1a1ecd11f07b10b7617582dd01b11f0650b88510f8228e427e8a210976131446e47c18a0a1f0251bc05d1ba204ea3e0ca370f82147c29f51ff8c9e1a1c164900c946f129c8ff91fd146d180e32b86030d1147fe30e8ee4a3fb466c30a51fb8b9218528fcc05d084947de1888330a27f04047334ef98b421822517c689058644fc1c7811f02fd27c60e991f08beb17cc2fa47c19ede27c41ee87c093e307044f887c39df23dba3e0c6590f821f0c0e991f10a4621443438601145d47d625d84c5825a1312517c539142e19c451c84fd145e19928f9c2bd207547c61db83b501b147be0e983e8974f31f45d3815b196d47b606980d50c15079e2e081e70b2947ae0a9835aa3d30c548e051e78c6e18e40914975873225d28e9c6d90d49454e2c7864090830e6442050e980ba04fa84ad1d3153132d6330915298a331445bd8cb516b934de22e90e89a1b0a0c1ea4d098bd2170260ec65d21292dd60488b74982f06fc1c64c0d981a34dc60e82871a19303660682830512305a606cc0d050a3422499c39d073224ca8f2c39906f9478e15b82bd0b81478615b82789deb)) (q (ReplayFast.packedGroup 6 0x382c750532b9b2e2f72990c03f1d25145e75a8bd326422f2c0dd8bdb056238945f181af179e03b49958b4308921204349857117d238945f19321179606bc5e780ed090206d45e68085032e3ad45e9806503762f6c15881bd17ce4cac5a184491b361844360873b01aa034c2b6860d0ce6145c2838be11d26201401f8bdca6573ad45e980651c4a2f8c9908bcb035e2f3c0768481036a2f34042819703762f6c1588e471c8a03046d3805317ba4ca62208f44a64f096c92653219c4a2f8c9908bcf090203b45109314a64338945f184811d6a2f4c5fb81ad03622d0c5e68bdb01d23a02964d2c9168541fe246932117bd389698a8e2517b606c40dd81b7179e2f2c087907f263736e43a7507f9c4a2f6c0df8be7263e06dc0d88bcf01ca41fc5ef9321179a021475a8bd300ca065c3548e8317a24c6c360532189221224987cbe9261e2f8298dceb517a60a94990507f9c4a2f6c0db8bcd010a06c45e780e5037e2f9c0dd8bcb021e4c7c75a8bd3032e1234066907f1b722f5c3548e83264d389671292faa61f0ff45d44e25a61e38945e581af179e03940cb83d3039e4c3c7128bcb035e2f3c07281b5179a02140de8be71d6a2f4c1588065032e1b8437387431f2a12342b6931b17bd4c3e7128bcb035e2f3c07281b5179a02140de8be71d6a2f4c15884a700ca065c949930f17b213645ef848d0e861c1412b8bd71c1b18547064e259c4a4c3c992c15f264714f45e74e259d6a2f4c19e82b1264a38945e780e5212638249915327849a2f42992c6d51c063ad45e9833d032e417c5e280e726472f44990c24d17ad382e7058e84a63f06c40dd8bcf02be2f2a98ed04f04fd339e75a8bd3032e06f40df81b317962f6c6738bcea637122498ccfe917c14c5e07393149c4b06bc0d68bcb1c4a2f32750c1b1037606dc5e78ea117954afe95f8bda9987330c5ee531597ee2d0a988c73b0e414a4e949930f97ca40940b581af179d4a4e98a9293179e06bc0d681b117962f345ed8eb517b22f4c12b930f1d014a4e5ec9293048a2f4a949d31502be2f2c26c8bdf01ca065c03081bb17b60ad40da8bcd010a391c72d8e4526224a4c21b53118ae24c4298ac49126262f9c0de9024a627123c2488bdf09a22f9a988c4d917bd4c3e0738bd6a61b1c3416c4ea19d422f32985ce8317a14c2611f8bd8a60f03a47495305807a4b92981c2a7056a2f5c5f4810309323aaa980c0ff1d894bfe23f83f108c54bf61208bd6a5f72f5c97cc25717b11d165f48613090a03bc2b682a101ae1d145e58063034e4b145e982bf0b162f54826873f0bc216bc8088be0a58b069c031833d18e2391c34c8e5b002608a2638c00d001e31c26dfc61301de0a8416282c117a62f541278bd11c9236fc962474588761d1297bc08703ba2baa932c2a105720aec5e98bdb03ba0cf411486d308b53a663098e988e8f2fa4247848b17be2f849418dc4819f2f2c0d08bcd0ada07745f292f717b60aec5eb82c917d2197406b80cf019213c421d92651b8a2f842d7874717a2079401a811f1b6d4bde15080c3034e0cf411486f51b724114979cda71685499612f85fb2505492e2b68be50542014c02f8b4317a24094074845324ca1a8c71192f317aa0afc9258bd2a5e72f442b692f304662f4a97ad2eb039d4bce0ed82ab04454bc60818be30902120c9598bdea5df12042418bdf03d22f9a976c3db1c814bae0af8ef782ae2f2a134c2a305061c2477b8268a3830b14017811f25d619048e0865d046d4bae01782c50b124afc11b4d9b8906366a974c16b1d094b9e30982d69ec73d8c5ec52e597b208ec5e852e389a22f92970c5ad04fd4b7e0098222844b1124112856d0c3e183296ec06901f6036296dc44908962f8c2988be4a5b3067415387428a8f32642a3861d0209402e1fc900aa5af2f641a68bcaa5ab13545f24f9183b20a94240806701de0314252849f17ce2f840448f91179e067c7238e45244611043bc8bdc9f2302242408067258e488c3918e451c06391c11081a9034a0ce45e58f9117994b4e9638bd701de00f403b86a30e3646bc5f4849f24462f82968c28317a94b3e07c901f16864b1c01e92cc9d7b123475e8be6a59b03a403b52cb97ae4b2612a8bd8a58f11242208b431dbe2f72962c28305ad4b0e1a68bd8a583123c21a4403893a100a95fc34717b141f6043907ca57b2f548008bcca57713545e5424f9ffe093a95cc571091e391472d8431256f005c0134fff81de0acc2248d588e8f0a0c3a34ebd890e12045f08be301223af26ffc2a500ca37fc3618df703ae077439f828117aa17847ff8dd50b5a0e0c88e424f9686093c5ec47378e7e1cda95acbcb256713945f34ea39796409475152b199522f628d8c23b17b146be5eb82a901de11246ac909597a63ad61228bd89b2b06ec0ab84d5003e2f94223844b17c636545a14cf985921a147e091d6995332a45e78ed102322f340d281a317ce2f6c1ee8f110a3e4692654c1991c0a2f3264fc02717bd2fde12d8bd88e8b0ad4242843f09ca15b45f38675035617947cc873b0e892f262b883ef091e10da548ceb509e915de2be8576948b29145de84491afd29162208445179127b61978de300b604ea4f3c2e925411d965fb8764927b28b4548839714cd24e649c89ed0746291249cc39d0732279a26bc4d7099a1902499c9331272) (ReplayFast.packedGroup 6 0xcfc5f48e471c8a0314083801f005e2f84218827f06ea1ffc5f384a1092e2f7c5f185711d364bca218cbe117d211f404280b100ca1b143968e471c8a1b0c39f85ad1fa20ea42838be70942125c5ef8be30ae20fcc2f084310952118a1d4c47d0062007c23283f1084e2f7219fc47d020e00bc25184a5093e2f7c5f38be10a0e1ffc1f98c10867715ec5e9806502322f34042811b0162041c017839503463a2c750870b1c4e0cec23e84a3094a127c3628bdf17ce2f8439685070ffe0fcc1bb900508c90cee7458ea102322f341ca857b17a6047408d802f067615b47c08bdf07520cfc5ea43a9834602c401881dd06ee41f472484870de22f84725846d0b5a09b219fcdd50b72445a19dce8b1d4204645e6857b17a6047408d8031235e48fc19d8be123b636c219dc0311d1648fc7508119179a068c2bd8bd3023604748d7870b0e22389c1ca8107005e397c6ea860f17aa19cc33f8377075219040be833f0676142272fc0650b5a139c32085b91cbd48fe7458ea102322f3404280b1034615ec5e980650062046c08e91af0d8a1cb43858e27072a041c0178be7247e2f8428387ff06ee2f546ea85b90b5a190423283f309d22f7a91fcbcd08da476e03285ad0b76397e72f8bd4a35f46bc5f3848d09122f7c5f09075a0ea42628d7c4e517be46bc2438be0a35f310427386408e173a2c7508119179a068c2bd8bd300ca021408e811b016200c436091db17ce1c2c24084e517bd1c2e018811b023a3a2c08c8bcd03460214058857b17a6019475086c100520094087847d01b2476c5f3870b0dea0e540178be3203e3afc5e78bd707a60b6430891af17be121c5f0923f0ada39245ea85bb1ba948fe304860d0b6e19fc32051db891a2f7c8d7cf8112453a860128029021e036c70580d909322f8a745c119179a15ec5e980250052043c5f48ea101b6382c06c8be3092a125c2498bdf17ce2f842838e8aa00b16b46ea8bd49d17412c9888e8a9d432fa408c8bcd034615ec5e98065010a02c47508e750d82391c39d8e45200a2f7c2b89153a47e10da802c119179a068c01884e517ce19d47cc8f7b17c53a8632e856d17d204645e681a3072a15ec5e9811d023602c401786410a9e37545ea907d1ceb046c08c8491091e2f9c6e48bde9bab0e3413f457ba58615ea2c9c241235d162e2c585930c813046232858986ea4b822bdc11d023600bc11b865d0af61902058c2a10b122fa401780b11822160411b4c1181624c245eb82a7257d1b7e0178e510b6e46d22c4c5890161181e1c38bcc8b130aa497e45158ffe2f8217ac44926290bbe17a8608851f16248a940b181560a840838031003e0094014802f021e2f4c15982b1054a0aac5f48bdb17ae2f540588ee301b24b745e78b43051e0dd418c8387179a145413d8c1105de2f44802860917ce15dc08e8bcb08da057c5f08e8323a61ffa28acbd305562f541588bdb051e0e1c0188029004a007c18c82b317d200bc2dc851517ce12fc84b84e7024514565e982ab17aa0acc5f485bb17c20ac45ed828f070e2f341ba80b9016a041c28387ff0a2a1b7a147cbd3054a2f5c0878029054202c41588bdb004a03641558bd505662fa4017827f1baa16e417591b5078902c65e982ab17aa0a945eb82b117b60acc5f480ab0542041c017810f051e02c41e78e19079609fc19c8317179e0f441ed85b9238e0d4c73a8bca81630acc5f4849f17c2128c5ef83f3094a2f9c01282ab17aa0a945eb82b117b602e405980b1020e00c400f802906ea0c641c38bcd0a0e1ffc36d86df0e5a11942d68c1117a2076434b803d25910a3e1598be9093e2f842518bdf07e612945f382ab17aa0a945eb82b117b602cc05882a1020e00bc2fe827b04fe0a3c1ba838717a22f340ec87ff0db61a5c01e9314847f0a84241810f0c0e0d247328bcd020e046c25f84d909b62f7c3208449047e2f8428392230e3a1c8436c873b0ffe146c1ba8673079d08fe73280311d422f5c83a8be9056608fc5e95075893e3e1e2db846c9d430aa41518be91f462f52733c1ab19520d245ed4d9b833e366a387c485091e122c5f18bdf17c202443a843a78ce62f3c0cd833901b602f45eb810f00e2057c0828bd9068e2f6c98183d3074e1c3c353823b2615389624282b51c8d339e15e8e66998f03940b580748a2f0abc8ed421fa0ea10ba0a4ce030835043e98a810f1c4a2f8c705851717be3ad45e980d508a6113c5f28bdd1b2e13442b6857f09b22f9c5f48bcb20fe4a4c15992c511ba2f6c0db8bcc821f38945f18e0b043e120c5f3810f19ce2d0a087ce2517c6087c2418be70a2e2f7c9718eb517a638945f1821f09062f9c0df8bdb037a2f2c19e81b3179e06e40878e0b02c23e1c0a4421f998e2d0c7128be31c16087c7508eb517a6065c060903317a22ddc965531f8046369a7c3c3d325953a867128be31c163ad45e9808501622f340da81b717964b145ed4cc79d422f3c7128be31c163ad45e9931f010a000c0068bcd036a06dc5e58bdb02be331c7c3531f9d422f3c7128be31c16087c75a8bd3032e1aec15882a517b64c7c74286a90dce0f540e74ea19c4a2f8c705821f1d6a2f4c0cb8bf7035a06c45a18bcd17b6021415886ba9c1703a498a421fa62a15b428b8bdf032e035410f843f1fd20fd45f08bdd01124c8210fceb517a60ac410f8bdb263e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c5f08be317a606a40448e0b067a2f6c5ec8e111b4e3c445a1815f179d001e19d8bcb0162041c003847d0942126c24a8be717c22f8c0d480891c161a62003d31504522f5c0038be3006212fc21f833b1796041c0a684d117ce06a40a88db9264a4c5c2b6833b179602c47ca8bd30b16164408f8be9179a124446e414d84522f5c98b8031087e15b425f8dbd067602c42779025029a16266dc8f9505df16145e94229800e2f8c018843f004a00a408785890206339c38f8746800f00c421f856d067602c470586bb17ce13445f28bf716861b4c0a6902508a62f5c36a8db905de380c3548bd300ea001c11446d38d762f9c2688be5067605346dc902508a61aa430746bb9c1600c421f856d097e0cec5e580b1020e06a42418699010a31c45e68bd3023e162a307d3171d090bbe014810f0b120ae475587510e1e0bbc5f145b98b7201da2f3d2130b73001c110414d86762f2c08384d1204a05322c4c33b1796041c018858905720aec15b8bd317b62f5421f856d02de106e369841a8b130cec5e580b1020e00c40128029021e036496e80db01fe2d0c5e7815f033638bc0428bcd0af7047c0908db68a134c245e942ef88fe2fa45f085910dbe0bba22dc4a109362f9c2838be0875308dc19c845a867f0cf4110433b8162041c0188119023604745e6808506760ea419f8be9057a0b2416182c717ae2f6c5ea8bd3262e0ddc032850917be13945f3907517c21ffc2448e1e8a130cec19f8be9058e2f4c28482c317aa0af45eb82c917b637ec5ec833902322f341bb931702360e4c1288bd1052e0a0c37e8f6f1265142619d833f17d20b1c5e9806502322f341648bdb05862f541bb81dd057a2f5c98b83a901ae021405880310de2396c7258e4704da121c2d68508867f0cec19f8bd7056e0ae45ea8bd30af61bc42c4856d1c9116262bd86f106760cfc5eb82b917a60adc5ea81dd193e0cec06b8031087d15ee08c8bcd06760cfc5eb82bb17b60adc5ea837705722f4c0ee80d7016200c4725826d0b5a16bc284c46d17c10cfe19f8bd302322f3419d82c517b60afc5ea83770186043c28483d107a607545e74509a62e1bf4972433fa62e0cfc5f384910752019408c8bcd010a02c47238e450d86380c2bd8bdf0ae2009e28480268af70cec06b811d023600c46db44318d763a4c2b6803f26550cfe73a9317262a0ea40328119179a02140588e4709ca2f7c19f92b887530cec0618119179a02c40128029015206940d18be717b63d345fb82c517d22d0c5e984e517be356419fc44b25a90cee08c8bcd0b122f7c19d81a525650cee0148025021e0cfc06c8431179e407c1d48be926022f5c309848501b60cec5ed857b17a604645e680850b7237fa218c3a917d239d421845bd8b5a11b22dcc58917be0cfc0188f40886304645e68199067e16245ef80311e8215ec5e980b100520094087833f01b2036c2c48bdf08622f8408e811b006241f45ea846d0b7a42622c4c3a917d200a4012810f067e036406d857b17a604645e68085016215c424785b9179e066467291528a13005c21b443187522fa40148025021e0cfc06c80db06762f6c2bd8bd300ca04645e680850162041c017848b0a1219cc2188bdf0ae216e45e781990d821b0c307907d1c4e1cfc5f38bd50ffe16242f345b981b62fdc80f85b7a58e35645a144318a1219cc1d48be9091600a4012810f067e036406d857b17a6019408c8bcd010a046c0588dc917ce0694218450987522fa42458029004a043c19f80d901b60cec5ed857b17a6019408c8bcd010a046c05881070a122f7c0a98dc9079e2f9c1ba81a51c3e1ffa284c3a917d215ec5e985710b710ea6087833b17b6046408e811b0a121b741d4864102a63f021d4c509067e16dc3068611021e046408d811d06762f6c36e83a917c200a401280d901b62f34058810706a60f3c1e6837507a20b8c5eb82d90e0e1b643ff84e717cd16de08781190236047419d8bdb0dba0ea45f085090ada3e042dc8bde875316dc2dd83a90c811b76284833f06762f6c08e811b0aee475a2dcc029004a043c19f80d901b60cec5ed857b17a604645e680b1020e121c2dc8be70c1e06645e78bf7203e4b1c3498b428c1f02147189243067236522dcc065010a069471886c10672389c1e783750ffd14260148025021e0cfc06c80db06762f6c2bd8bd300ca04645e68085023a046c05880310ce61a04342864117ce06947c38be1091210c628386c10e76146a1d4c68106a62eaa19fc57b17a6142419f8bd503ba11f419d8bdb00ca04645e680850162041c08785b917be128424d84a317ce2f845f481a50a0e16bc36186c508621b7478d8e030e5a37ec1d48dd720b626fa2dcc60f17c615ec5e98509067e2f5423e806502322f3404280b10b722fa4252849f17ce2f840d282f51d6519fe72292228b73077423e8119179a02c400f80270ae21be483e8725034a16e45f383f3093a2f82307c509067e2f5423e80c506762f6c2bd8bd302322f340588029092a3b7424b8bdf17d22f9c2b881a520f914265fb8b4301ce4bea19fc33b17b60cfc5ec834919510cfe23e857b17a6019408c8bcd010a02c400f86c10d86391c3628e271c063914396833f17d2142424d849317be2f8c2b892b70b7303143a592f28a1304645e68085016211f42bd8bd300ca1b0471386c50e5a) (ReplayFast.packedGroup 6 0x2f2c058810705920b0c5ed8bd5034e0cf4758412182420afc5ea808701620ae45eb931706762f2c03182c517b6069c7238e33020e106c5e78e110e9e49341218b4288372fdc5a1812105722f5c98b833b17960b145ed81a7057e2f54043814d17ce02c40838e110a664092090c14d17ce009c5e68121023e0cec5e580b1020e00bc12a841b17d20a3c28a823706721a640d391c117b5106e20d82471686001c2c98bde883705345f3825506762f2c0128029021e2f8c7ce8497179e03640cd80fd1686057c0038bdf06762f2c05881071c221afc044844505df2f846c98bdc84ab0094014810f01b6382c06c849717c5053684a814d179e0bbc5eb800717be16245f4857106762f2c0588bd90836039412a441b8352052a0a6c2ef17ae001c5ef858917d215c420d833b1796043c369858d029a0ce419e8f6317b5106e19d8bcb020e0adc15d8bd517b60cf420d921e8da716245f482ef17ae0cec5e5810706ea1b4c15d8bdb067a1fbc380921e8da70bbc5eb80ff000e2f7c2c48be90ae20cec5e5810f0b1a053419e8bdb17b20f6c0ea458d800e2f7c2c48be90ae20cec5e581a90162052a2c4c2ef17ae0cec5e581a90162041c08782bd1d42145434c8589067a2f3c5ed83df01fe075228ac0310a2916261778bd7057a3a8419d8bcb035202c40838e1102be493412ac25516850bbe17793148af716ec668451b8ae2052a177d31706762f2c0d4800717be02c4018814b0ae22fa41778515810e02245ea8fa317c10bbe19d8bcb016206a45ec8027179a047c0838e110d32057c8128339067a2f3c3378bdb07ba3b4a0a5cce5248210da013c00717be0cec5e58063016202140d08eb517a6146c5eb814b262e15b40138be7091a1b143929152804f15ec5ed80290a362f5c1778025021e4c5c28a80d9004e2fa475a8bd3067605b40038bdf179600c400f86850b1a121c2408ebd17c22f8c80f8b43179e1d3430e8339243a16222c6c02717d215ec5ed86850052146c5eb82ef004a043c19d816d0062007c2c68339079e0c648e6458d810a3ad45e9833b1796068428d8bd7262e052c2b680b11c6115ee28d857b17ad146e0138be906762f2c042800717be02c40128029021e0af4750851501b24b7407f810316862f3c5f1815f09022d1a28ac02717d20cec5e581a1010a001c5ef8063016211f424f84990d8a2f845f187250a29052e0138be906762f2c0d08085000e2f7c03180b117ae4c5c2c686c50e4a052c24f849917c22f8c28ac3f305ea10ba0a5cbd7262e0cec5e581a101620214031858d0d8a1d0475a8bd302960cf45ed833905de009c5f4816d23ce00c400f80250052043c3698be70a2a162419d8bcb034219cc28c451586762f2c087816d23ce009c5f48bd705de052c19c8eb517a60cf45ed86d317ce00a401280d9262e0684058808500c6163436287410d7a1b6408380310a2a19cc28d850717022f8228ac10f23760f3c2dd83750a291b4e01480250062007c017868519f2425c1e7458d86762f2c75a8bd302960cf45ed833917ae0bbc0138be902da001c5ef8031003e0094014810f08fa123424380d917ce2f8434289070b7616261e783191755052e5eb82ef1d6a2f4c0038bdf06762f2c0128029021e15ec5ed814b08fa120475e80d9203e2d0c3a68bce82972f5c98b814a8af70bbc98b8eb517a60cec5e58e81000e2f7c19d8bcb004a00a4087847d090203645f180fd203e2d0c8498bce85df4c5c0138be91d6a2f4c19d816d23ce2f2c0038bdf05922f6c19e814b091a12045f38be3097e3972013ceb517a60cec5e581a1000e2f7c0588571091e009c1778bd7262e15ec19e86d317b50bbe013800717be3ad45e9857106762f2c15b926517a9009e0038bdf1d6a2f4c2b8833b1796041c0128029021e0bbc01380db1c164c5c0a680d917c62f5c19e849709262f6c5ec8be717c20f6c78c8b84804f001c5ef848f1d6a2f4c2b8833b17960684042806301621b0c3628e030e4a009a2bdc00717be123c19d8bcb034202c40428eb517a615c471842ef800e2f7c2478eb517a615c419d8bcb0342021405883391c6205360038bdf06762f2c08380250052043c06d8e0b01b22f8c24b849317ce3e245f0414b86762f2c04281a1020e02c434c4007829a0bbc19d8bcb0062001c0d481a117ce2f34250857a800f00c40148025003e0cec5e58007067a2f6c058814d0ada052c3698339021e2f642c48bd707b60f1418c875117c6382c83e8bd5200247322c4c33b1796001c5ec833d17b62fdc5a1814d0ada02c408393170b120f745e7815f1dfe3e522c4c14d0dba161c2c680b1029615b419d8bcb000e0cf45ed86d3067200c400f8025005200bc08785888dbb02c40a5814d0ada0cec5e58007067a2f6c369814d0b0615e400383390062007c0128029005e043c84b8ee5079d1b4e15d82c117ae2f5498b907c82974c540a6800706720cec5e58031003e0094014802f021e052c812815f26262f645e78be91ca216342c38bd3067a2f6c16483dd0b13425c1e2414b815a02dc0a6856d06762f2c05881070b12052a35dcbdb20262f522c5c33b17960094014810f0b1501e66dc86a900f1162e7a7810317b63aac19e8bd2829b00c40a6843e845318443098f3717d10536003833906762f2c0588107003e00bc06b80c508fa128424d8495046e)) (q (ReplayFast.packedGroup 6 0x2d0c97d93171d6a2f4c15284ad02922fa4349844517ba089c37c87131c862f84249913b096e16b47b044ad8ae212b228ac48d17ce2fdc5a192db03d22f8c97d8eb517a60a945fb8b43262e3564256c14917d1119697d8eb517a60a9498b846517d2123c28d446583d205245f141e9885a4bec75a8bd3054a2fdc5a19317021e3ffc0f4844909022fa42328bd5011e0b0c06c806b179616043ac851488cb3ad45e98bf716864bec1528481262e1124349856d1ffe2fa421681e903ba12b45ed82c90a8e16045e58f71011a02445e68be1034a0fcc5f3868509aa475c1a785ad0dfe1cac136817508c91606003810f034205fc5e645479d6a2f4c043848117ee2d0c22492fb054a4c5c28ac0611d4912b675a8bd303ba021c2408bf71686112497d82a5262e0184752848117ee2d0c22492fb1d6a2f4c15284ad04421be471186a3242600247be44ad834e2f2c19c92b0875312dc666913a869b2f6473381a917950d1e22492cc85eb4bac5e742ef8552391a15fc4d117bd093e24084411e1107a65ef8bd3049e2f440f48be91ffe4c52127c2a500ce382c23e824f17d2127c2528be117ce02241f982f51c42001c08781a917962fdc5a192230e461c9470186ad05de16e20f4c2a50596127c5f084a517ce0bd40448e0b08fa3e445a1803d25a63a4c0ebc19f179d02e698484d117ca114c250806d00c2043c5eb84e503d22f2c812860f0d461a9c36681d707522f3404680b901b1075e70582c5057e0b1c5ed8bd517d2069c0438e24829f057c96b40b9895a13dc003810f17ae2f6405c9025069a055a05cc23b17a21aac38686a30df6001c0eb8bdb029e2f2c1a68ec7017206745e7414f8d461bec0eb8bdb04762f44355870d0d9a069c05c8339029d02e606d80c3017208dc6c292ef17aa407c6508bce83af030c11d8bd101b6043c1a382371b0a075c1348bd4895b4b9420dc03d0803036c03b43a789ee001c8128e6517b10d3e1529317000e043c3538e5b1d0a179c81282ef8672055a15cc3f5262e12c43098ba917d108a65ee803f08a608a4256931884872f2c0d38ea283bf112c2288bdf1b322f720a8c54d0ad5052625385c90932187497c8bd7262e2f640a48bcf03be030c07e8b4300c209145e982a504a22f4415c8be502d6090c0a88e850c121a8c35585ad0df61c348018e0d17aa2f6c2a38f3717c202c45f342b981fa2d0c5e880c302922f3c30e84990cde0ae41a782ef17bd0d3e2bf8d97175216ac200856a85df19bc1529317000e043c177856d0c1216ac2a6833b1796057c7158e83001a3bba19dc157099e136c8de42ef83b20a9498b8007021e088c71186a31d06057c9758bcb06922f6c0ce814a857341fc5f380ad257505462bf8bdf0ada077c07e8b4325f22f5c24c8bd9029209145e982a5179e4c5c2e484a702d6090c7428cd30d461aac83f8e230e1a05445f3822707a20f4c19c8e4117b509568208bcc83bf187424c84b682a3185416c41498a7a2f9408093170c3a12640a8825517aa1a8c37d81df17a60b1c0a4425597ee2d0c24c800709ee090c7428077204a00dc01f803d1da22f745e8834f068a15a479f424388a2112c5ee8bdf0afe365a0efc007021e388c7248dfb0ada0ce47688bcb067a2f6c16483dd0c1216b478e415197ee2d0c080861d0932043c04782c3227e3b14037801b17be14f48128e851d5e488c5f08c990b7615b489d8cc28293043c0368581244a08f43048bd517a216b4801412187ea2ea205cc0611b0a077c5ea8bd1010e0ab401e8e288163067c82440ad979e2d0c0af80ad016e02e4058806d02422f4c5eb8bd902922f6c97683390ded052605680b700da417c5e940b1805a043c05882bd1d7d00b6003802b003a00b40488be1090e2f7c2bf89268243057c05680b7000e043c0368bd30e9a424c00d833917b63a1472086a907a21b9c97a40b1979e2d0c5eb802508fa043c06c80b117a604840a483a71f5605362c0860c82932f6c1e98b4302be02b405c91b117a216043848d8525a104865e78b4301622f4c012814508fa043c2988fab1e6e16442c78bdf090e2f848ec84f0816300940af80ad016e02e4003810f0e9a424c19c8bdb1c820f447d592f51e6e1b9c013c56d1f29009616382c917a6424c5ed40078062001c5ef802508fa121c1214025804e2f3419d8bcb0162041c0128029021e05345f3814902a22fa428a84a501b204845f1901f1d9203f45e78bd71686057c36b4121829205345f3815117d2145412a800717be0cec5e580b1020e04845e7819b144238449938b42824305240a88be90a2a05345f3825502422f4c0038bdf06762f2c03180b1004a00a45fb91f3258e2d0c5eb8ea505721c8c3928e030d5a179c0a38e848573001c5ef92c702a22fa40a68be7094a00c4911824388ce2f820a8c149029a2f9c0128027179a05445eb8ec917c6001c5ef812117a615c412a833b179602c40a5819b179e2fdc2db4151800e2f7c0908bd30ae205345f3814904aa0cec5e580b1004a00a40a5819b179e2fdc7ce8b431ffe2f8a0a4c12117a6001c5ef833b179602c40a4824317d215c49628bdb05760b045eb8bd51b7e39245f186f90e4a412c5e482ee8293035c0908bd3029a2f9c0038bdf06762f2c08380a91c164c5c5f18bd70b160af415b815117d22f5436a85710291090e0908bd30676) (ReplayFast.packedGroup 6 0x2f3c00b871b016a009c975816b029e2f645f28bd3069213645ed8bdf033a0ac42248cee804f02d400b8e23004a00240818be301b603140618bf71686009c19c8661019e2f4c17882e71bf600b45ea831301760acc1588be917b6358c1de8641044a13845ef40bb819e2f4c00b8e23004e0ce46fd8bd5004a0024178802d0cc202d407f8bcf01b62fdc5a180611c1208845e8800f04921d0c67a81990c0d02d601292f1001100b60678bd3002e388c01383391bf62f5439e80250012036c5fb8b43206e2f447048bc525e202d41598bdb17d2471434286730a322f9a013c10f000e055a00bc0090a121a8c012800901fe2f3c0818be301b62fdc5a1801717ca136426a8bdf17ce12040cf80bb05622f6411f8bda802f114c974400997ee2d0c5eb800917be136427084e909ca2f945f380170d461cbc0138be30906114c1d482b917b9009e01280db017e02f45fb8b43000e04045e7816b1d0a3a0c03981df17a200dc21d8de0802f00245ef84d917ca2f5c0678bd3054a2fdc5a1802501b600b42298be3203e005c5e781df0dce05ac013402d80122f7c2728be709b22fdc5a18bd7019e2f4c01280db069e1b94399801717c6120c25584b1057240ac309930e802f1cf40048bdf09ca2f9c26c8be517ae033c5e982a517ee2d0c01280db00c204045e7816b033e02c40e78be117b20f441e98bdb06924694339851909222fa47f485f71b8900265eb80cf17a60a9400486a30e36388c0168149095a088c00b843282930024351871b005a2f5c0678bd3054a2fdc0128e23000e2f8c0828481085e005c11083391da100b600486a317ae033c5e982a517ee2d0c224844b17c62f9425684d5005a2f9a004c007021e055c5fb8b4317ae033c5e9802501b602fc05e8007067219840048be709be13545f2844b083601dc5e8803f03d207948058bdc80130a945fb8b43004a123405d819f179e407c96383470bce00247be86f88177009406d8bf7168601840a584ad17c6112405d40cf800e043c961815681773a940018346805b123438d802501b62fdc5a18061086a10dc2248011203e075c3a1402582922f7c05d802509420d345f34025805a2f8c0a48bdf00de2fdc5a192fb1d6a2f4c98b810f02fa2f6c8098bd5004a15b47248e230d46033c26c8be5074e3ca2067cbf716863ad45e9802d17c6043c0a48bdf00de05f45ed901317aa00942b68e491c461a8c1d48bdd01762f2c0d081a9179a2f9c04684dd09a2036492580ce804b05f45ed80bb005a2f8c0a48bdf17ee2d0c97d8025179606a45f384d117ca365c1144025805a2f8c012814917be3ad45e992fb262e2fdc5a184d917ca114c7f4834f17c21ccc25582b9205505f605d8149044e2f7a05dc02d17c600940a48bdf00de4bec75a8bd3054a2fdc5a19317000e043c05d8bd502fa2f7401f844f07523a4c3518089001e388c5f0822109360ce480982bf17b505f605d8bd5011e00b45f1802502922f7c03792fb1d6a2f4c1528bf716864c5c030810f07ea05f4723808917c2126c80980d917b60b0c3a2814917be02245f0849b1b2d05f605d8bd5011e00b45f1814917be01bc97d810f02fa10fc80980d917b60b0c3a2417d9cb62fdc5a1806125f64c5c0128eb517a60a940a48bdf09362f8404486bd0db212845f390490e0a00b45f184a317d2184c16c83d101ae02ec5ea810f04da2f6c2188673079a3f2419c8375070e08845e6801308b605f2218d2fb1d6a2f4c152931717ee2d0c030802502922f7c24d8be101121b143a0802d17c612847cc8be684db4bec75a8bd3054a4c5c5fb8b4300c200940a48bdf09362f8404486c50e8212845f384a317d219d428c40bb805a2f8c012814917be4bec75a8bd3054a2fdc5a1931700c2043c04381dd20fa4134723856d0e061cfc35383a917ba0fd47f48923087e2f845f480d70b5e184c05d826d0bc60f441cc8f1b17b50ea601f844f259900b60a48bdf005a0ea45f3819f0a762f3a1d4c4e50a6a41521a2c611096d00b60168be1011205245ef8495004a01bc97d8eb517a60a9498b810f075241f41a286ba87534bec75a8bd3054a4c5c0168be101122fdc5a18061004a05245ef8495086215b46cc81df17ba2f9401f84d91c524c945e54345804a4bec75a8bd3054a4c5c003810f1c620ce415fc33d1ded089e0d381ab256900b60a48bdf1fd215b40168bdb02922f7c01292fb262e3ad45e982a5258a2f2c27083fd092a36dc0f4c007021e055c1a28bd8805b05245ef8495004a01bc5fb8b4325f63ad45e99317021e404c5ea8fe90ada0ea472492f717ba388c01f86a3242611445f284d909a22f2c0d48be6804b05245ef802d004a2fa42459318804b043c0a48bdf00de00b423e92fb1d6a2f4c152931717ee2d0c0f4802504862f6c8098746805b089c5f392fb1d6a2f4c152931717ee2d0c0f4802504862f6c0a48bdf00de00b47a64227a5f63ad45e982a5262e2fdc5a181e9004a090c5ed814917be01bc0878483092212245f18be917c20b2471a402583d22f2c0a48bdf00de4bec5fb8b43021e4c4c5f4822717ce120c2448be317c238d40129322844f052415f41e982922f7c272907f17cd052628a8007021e052419c8ef708ca2fdc5a192fb1d6a2f4c15281e917c612b498b869303524b6c5f341478672001c08781471ded05260f48be317ee))) (q (q (ReplayFast.packedGroup 6 0x6dc0c046a1893200922d1c5a30a7e1a844ec859d13ae129c832896f0cb647ec34346a18b3a47fc87984991df1168e2d188388d3311a424f8ee48b4726cc4df84bb119604b42d191471ce227622d1c8cb136604b40e085a3012606522d1c13d119626cc096853b137e12ec4d38a23098d16762ce869313b116764d389990b4616744e48f9b13a11a4e4cc89b3134e26fc27c8ec0817702ec6c1462185ca4312307c133031d17563078b390baa2cf2307c5cd0ba22cda303cb3b1682172c59f41fd970e2e7a0fdc1d900ca0a2402180830de207f435886a10d2a3b3418181fa86bb0d740ab46018bee3e5a22dc45b17da2fba2f8c4f10222469a2f7c27703e1179e6748cab02be2e2a2f1cd1706ee346a2dcc25d058b0b1411b45b7838a379a2c9c32f0c7219c22c8c5430f2d128e251868a8b1f0eb4251913c8b1b0e54793458ba10a24da2c4cfc30cf51606022841f249202622a3c417099114768b68ab3082a2b8a28dc2f107d514562408a208a13066c0e544e982ce3c7a266d1f124ee17d2256c6570a46180434344a387ce0f948f9868888fb01bc8e44465977611c45dc442980ba3a74214445b81262fb46538289195910de010802f027510ce1628f528863030c7ad441b932a0f6e4c8841913250e9e40e83a7025a04cc41b43a7912a04ac4d8437381e602921b2cf0d0d150d3e73f927702ad0d3608586c8867f122480c42f5868e1204683426384c64512177c11721650b6628e853f092a13b215fc275255a42fa15ccdf523ae0e2a136c11302fd09a602a90d284ab044c7b6424380aa028a11fc3651bc508ee2e28229893e2012113c3871811089613a829c83d317ac34441df8bd248420ebc5ef1e850686903805b06c1053e12f837a8297053c0a58ee4829f190c45181a10cd5052e0a5814f0c8619142cf8b208343190c27f8ac0829f190c59486430b922b043aa8aee8297052c2f8814f026105f61049270829f053c555917710fd05be253853e829f172430a84a919222b7a0a5c64515fa324455d41498292242c09589ac829304b409788c4828f024424e9038821f24ac09589dc819f2e9c0678c3102d22db2067c16302ba2d7205fc2ed07c902ee522844f178502e62a7854d0b5502d694a9102815f020c15182851bed02b665b8b7a805b09d42e24027890606ac3a14025859240f200bc0eb05dd004e4208879073a0e8c42c400f857a188417c400d81da3dca004c6050c1a127c2e24007a12a2f6400382a504ae2f5a003c009004a036c5fb8b43000e004c5ef8027001a407c2418485002e2f9c5f48bd309a2090c5ec929f17b500360038bf7015a0094082800f17c22f3c0098bdf00122f2c5a1800d17a600b435186cd1c463fa42b692df0e9d003e0048bcb17ee122c244800e805b2f3c0068bd300122f2c5fb8b4302be02b40128105004e001c0098bdf01b601cc016800517ba36642b6931b1f290036972800917962fdc5a1815f015a2f5c013802501b6030c0878e830d461aac37d870d015e2f54650800d17b502be013800700262f7c2c28d84815b009c00380b700122f2c01280db01862fdc5a1810f020603fc3878be3179e2fa4241801702be2f9c5e98bd925da417c5ed4027800e0ce40138bd3015a120c5f3801317be02dc0048bcb004a036c5fb8b430dee134481240ad80122f2c0128bf716862f8c80f8103179e1d345eb4027867202dc0048bcb004a036c5fb8b4323622f4400b901f179e057c57a8e82802f004c5ef8bf71686120c2428be717d2164405c401380122f2c0128bf70902123c2468be3203e003e5f480ad17cd001e0039094801b076c1344007801a00245e5802501b6030c5fb8b43000e043c0578bd103b2009c35186fb1c46088419c8bd9001e004c5eb826917aa005c1ee8bcf1c56021412a401797ee2d0c08780af17a2076401280db0186003401386a31c46088419c800f0df6004c5eb826917aa088c0048bcb002e400466c81a11799003e0048bcb015e2f440ec80270d46388c1108bd9001a009406d8bf7168601840af8147179e1d0c1ee800e804f02bc5e881d917ee2d0c01e800d00122f2c01280db018a01cc03b902502be2f645e7901f01fe0ea41a38bd717ba2f7c01383f51b2e13342b68db715d60dcc63840af84a22f62007c087010a003c5ea8bcd0eda0882013c02500122f2c0cd8bcf203e06a45f38bf71686114c971401780122f2c01280db17ee2d0c0438085015e2f545e6876d0ded004e00680091796009406d8bf7168603fc5e7819b0dee2f6419c83db0026021c04292bc802700245e5802501fe2f3c0cd80db17ee2d0c0308d64801b009406d8bf7168601840048bcb17b6069c0068e471cb638cc00b8bd3067a0cfc009816e802f2fdc5a19305002e00245e58bdb034e2fdc5a18061004a036c00687430d4600b45ee8007021e38a49758bcf17b208ec0138bd0805b2fdc5a1803f0059003600b8bdb00122f2c01280bf000e021c0448003001e2f545f0800d17a207845ba8bdd005a1a8c711833f23622f4a016c02501b62fdc5a18007021e0ea4039901f05e90036006800917962f6c75a8bd3067a2f1437a8db902dd005e00b9094804f009406292cf24562f7a00bc02500122f2c10e8bdb01b6001c08786611d020d7c5e683130791002601280db17ee2d0c0308007021e002408180ff17c6) (ReplayFast.packedGroup 6 0x5d45278a4d02ee294c11fc45d232905de2f58ee482eb05d40bb8a9d153616842b14177847e05dc1328aab230e18da132c17702ea099486d8ab308ba38042e585a1155d09960bb823f02ea2ac488787bd0b422b2a0bbc23f02ee1f64556417794a6293c86d8a4a82eb08fc2c98a9d14922a945518a9b153e466c0ba8ddf0b9e1f4c66781f322de459c30a86171286097c13280b105960a5c049819111e905d62e7845f1826107420887d50fa605d40bb919b22ce185430b826704ca03bc70d43798a8a3b9431985c906f2459a2e7c4bb1826107420887d50fa619cc7008fa91f4e142c2e7826702ea05dc34d873b0a31164e11f85931556292c5588aad08ba1f9c55786571c02172434385130a1e05cc47b47e78f6a2aca31bcc131579164e11f86370fb21064609859315a91f665628ab9097623e46c6463794a6436c52745938fe61e5a219c63723b212747b2423f88661684219823f15362a742b1c4bb153e2a842a18ff303e6158c4c88edb13ee30bc27b906f10f5158e1b783372146164a11fc4330ac61f64525823f14ea26242fe852721e508fe55588f710fa05cc0e28859031e27e4092812b047e264a2b1cb4d08322d1c2198b4d0fce251c5a184190f7a29ec82b856309ee07cc617928113fd2d0e5a184f722b91f9e20c87e6969b10cc5278b4d1571262600d864f06e2128c59482f1131123e60b988f8969b2d3453c850516852d3647c888102e604b462f44338b56153c2fb890d0c0213cc8558245046a09042194b478f7a2aea219c01b0cae30cc2568689131210ca4a3c419128d2d0e3278dda928f2d0c3de89471e72265a5a1d05709ee0dbc6d147eb8bfa43ca3f3c7bd14a11f8e2a785f70b8d1f7e31e83131c8217023eec275223600b202bc0a70f4e015c0a847db956a462c56347d780363b523e5c5f724211ede00d919e8f57148c7b247698aaa48d2349c5f7186511961c3818080db11945a7401b803601b41b8812900d919462228d2e8a57085c14f406f888a3402035c481085d01a61288fda803701ac00d80690fb901ae00d806f1646006c03487dd00d601be2d087e680d7006c034852b204601ac28f87ea80d701bc035902320d6144c349452b80361f72034cb6900d2006c85a836f06d61edc3eb87ab22be1da21cbc3971a1a361a054c0a900e90d560cf81ca80d301a4036d0b50ed245dc3eb40698f9614ac035806d00360d541ca80690b4e16843ed87dd1fe607cc6f2825c8a5716a487187cb0a56006c3f190b100de01b42e485d10b9a1f7432887de8a5742dc2d085a70b5201b4034801b22aa1f743ed8b4304ba0b2c3278da3224a14ac3434b4383e63fca59ec54f0bee42aa349c06f00da1a4c8574b378c820e2492f458f875a45042c74b29a3e2128a590c5bf0b8a0b0c92f475985821d6257ac9b30c290f0e1e19276899b13348f88f8e934711c43a447bf95ea1efa20dc41b135e104c4d14af5969a06340c38bf295df126c8ec4aeb812a001a464c687079d087e4648011043d127624e91d88e6f031c5ca83ca8bcb291439b84850552184c2f24ae3996a47a2091c63b024505160a2819b194a06a466a4a45890a184c2584a2f9dc243a42b54a21805a127c7dc49db8a9a411a4ecc4b50c4907760ee82ab04d5275e0bd91d3133127460b18ece939309d414d49bf811e33f2474c0851dd502c623f80ed01623c02465c1b7070920ce465883311d126ce23785b0935b121474c49a79806001a4ccc03b01ca05940394607810e0a8c72345d58baa181a4c4c9f107d525be2d48866927b10fc27a49399f4e314c0c949338a9615aa479c40902a123960b98e6891bb11542e148d382c22d5a467c8cf220a245409589b891a3017c77948cb90662342420c0850a0e1224845483981d60b5466581ce9067210447983a311a505260a48891026620ca416c8cb107220b2465c12b025a25e244ac5791b2d21fe43f9287025a04ac4db487f9136207c099883c8247048c5df48798c564792087c10f116921661cb8f2690830e641cb88e0907320e4472812f102520e6099812b10bd207615882ad1a2d1fbe0c391ce8ee324e449e476d8732482a3acc6390c7e4c720c1c5272041047e08f81828db3066436c46a182021a821a7c111069d1d3e2428eb88e9b121c5ac474788de4bfa3a2c4812651003e081800e8e831a14684472d86ce49fa391c0dd24a91c4e17682988e2300e4936470f857638620aec15d245105ee0c3817a8e1719647bc470981ee32721dfc3bf145d1c1e2208b508e03042477646fd862e471a37cc0e11c7101ee0b5807a8def007c77d46f582ba2e0a378c0f319391b7e07980a28dbb016c6f046d981be3ab236ac28524c11b4e02c83f7084d1b260db90128d8b06e413646bf858616ec7d94675835619d43b840bb81762914225844708862eea05dc0bb0d7e11442268bc08d7f35e42298bb6817702ec6bd46bb9e2a3572316c2cf0ba6185a261c4c30c5a157234cc6531bb51a4e2e48fa08b3b1a4c4ec869906e226241b5896f0b3a144c28f89db214a377234cc693025227622d1c1730a1916762d189db0b3a0f1c4ec459d8b421a642d189d10b3a275c89a89da8d3316744eb86bf134d168e2ce89d70b4614dc29c89a70d321aec35fc4a913311aee4df88cb136620e409e812d192e325462c8507038a31244c48f6f232e)) (q (ReplayFast.packedGroup 6 0xf2a332c897112613e427f854517d62232321c4f909fe22721e5c6650cbe0c2c11a836306b60f2c90386f713d90f2e33283cb0c8619ac3b180188ccb2af432187630c8628fc332476389f213fc44c45518aa2455a39bc0c90e6d190e3b1830b0cbe0d8c11a835b179e1fb41e592070dee190c7e6477788761652321c30b0cbe0d8c11a83570c860e5427b87bb0fc213fc7f687768f77481c10181a106c20bbc3dd47e19fda1f823ddc1a10616197c1b1823506ae2d1c526843b0f761d0485747ed8616197c1b1823506ae0e541e59207169a07cc3f688270cca45c4315895914ce4144598482789fe22ac66788b28fdb481c3f6885e87970d8c1e58b9510be36d21e5c30b0cbe0d8c11a835706b606ec73c91c507960324413885f8616197c1b1823506b6054c8bc87d8904f0d8c7ea8f5d04b91d8e55e8bcf0ec62e54565866b09f213fc413889d10de46344244763947613e427f8827112e212442f8763113928ee7e686650c8e28ec50e8c1b14592f46107805d066d2f3e77285c9003219ac413889322de225a5e6c43b177d23861688e768c5317349018616883b3f3433286290c8e215c50e841d11c1149e7c7822f8a4e23f20f8c22f03e1081e10382f697970db428dc657095a146a139ca1909fa214a0f8c27303e121c67b78fbf1dc92136455884d073a21c2305c4990c152f263238645144d2e7e6718d4d173e353c6798c7513af141c4eb4215842a027c14f420180420804902496d982e3faa3f3c64712d9099e34282668947128c7bc83b711f21f9a5e1d10716152f0658784fd115d2a9625d8aa4977f18fc18891a68bcb03bc2f24675892219d217bc30f05ed28fe0988a3e977713fc3324a77827a001a28dc4a314ee23e428d4b8397060a62449c4ff09f2224a5dcc5fd08cd2ede8d5813a97570b748f74ba7842249c2109c3131ff90816109820500692e1e25a84b31ee12e162a691b49707438414d4b819bb246aa5bdc30b13da37648da4b7585d22dca5b6c3ab21f9170e1858fd913d909f613e85c28777015414f43b987720eec06c4b59896603625abc4fd09f220ba5aac665025a302a5a9cbf5094a33c21acc31307560d648734b51862a47ac09c4b4f83a60d9c17883e2969b0eac1b390e4968f0c2c1b08b4702220d6a5a3c7d9240d2b2e1b68c39061a370c101820f15962d1c2a78b28968f0bbc88b4a4b897a292a5a1c1d30a352ca61868dc306da083c6e68c3915c7044c09d4acb861a0db47f747af838a1eba09ac15902692b1655e8a0514aa006456e88ff11ca2afa3f4d07315690e8e55e801915ba29fc52a8a050fca1fa447f83a30c9623943d783d5250a19ec0e181c7055212448454abd878e00648328a06957317341bc45f9a4a214fa1afc5f90bf60362132d0a706bd05d62f581e902ea0992558c45b02c62d224f1c17313c52aae9348688954b05cc6c64aa185b62a7e17380d8953b031406a81d49537149c06c4947928e26fe4df847108de307a4dfcd5508ea3082036c06d16aa11bc23a8b52928f308c6b084731aad20561d9926b11f913360dd84f484cf149413391ef0be911662e7881485ef10dc19a426785ee099a171c70b0999099e17185f5231105be1788946803300648cb816f0b5211640b78ab50b3e099a00dc01b137d29de00d8b288247006c091458f8036163a53ac01b15c51b7600d86dc8d43006c35046c980361b22251c01b0945051e00d814685df006c1774a4d80362efa525c01b2301075e00d81d6899b006c2664a49803638d24f8c01b2015264600d8b74804b006c012429180360a424c4c01b236d251e00d8eba9287006c60342dd80360b7247ec01b23e123e600d89f08beb006c2fa48f5803647ca203c01b080d23ae00d91b88fe7006c8d1431580360c523f3c01b23051f6600d917e8633006c18c47d58036450a3e2c01b0f891c7e00d871e8fa7006c81d47c38036404a3b4c01b20591cee00d8ee28d37006c65d466980363d322c9c01b1e9d0b8e00d82e281b3006c06c4035803600d22afc5eb04ea157a22cc4590b5205ba2afc2650d0d11660b78459111246645b4888288b311642af87db11fe04b426384bb157d157e27e8fc50cca1064314841d11e9116600c8ac7110213f428f90cf08b105be0b78a7511ee164c43e416f82de21b453c8a73083223ac09684c7097629da0b7c16f11fa00642af91911336147c867908d140505be0b7855e8c6f168444145cf826604b4417416f8a3e14147b78ee5072a17241eb8615038205ba2c9c1c50f85158e2aa91568abf3b942b18ac70fb6157c2fb87bd159d158e00c851f219e19ac27e90651089157e3ed8c1315a9117e313866488b319a44fe443384fe3344160868883cf153c0f3441d89fa1312208c1f706450de62af861686133f0c3334307a13e130433542978a26168a0bac2c104fa10cc92d4019803216a40ba42659ebe1da490a401982ea099454d8a9d1492167c55384bb153e1f543e98aa10a8619140bb8aa3199e304c22c8ee506f2012c2088309060e172400c85110ae61c94911426796d22aba132c17504ca2ae4555918702ee18da132c17504ca099c14b8ab1156a11745b48aaf187a144c28586290ccd0a5e8cc841921b61ef4565426782ee05d2132c26502ea2ab456384bb02ee2b1422e8d8d1b22144c61e8ac30c8a15247468cfa84cb) (ReplayFast.packedGroup 6 0x207c7e68820888b381426c81570182028429b8444829b04a401b81eb029a08443bb85a50b3605443028847185a17546a8414d959600dc1d1814d09ee00dc1d1812503d6248c0fe866b1136431c44749238cd630b20a6c437006e07ac57184d91c1e044431e832b01aa04ec0118467029a211c61688bb8a6e2dba0a6c0c10a3605322c2c3a304ba16ac2c286ba8ebb41a4045808d18a2004c5fc875c87cf16ac31c8bcc85f310dc01b8ae31c1e18e41958bbf0182034c17c8b8d07cd21064238013105221a482888b0904b475491947818412167c4ac475183fe3cd407d829e8da33fac06a8c171279171e21f89231fd2035c13e45b98062155409d8331187218e428d83fd177d15ae56e8ad121e2281a28dd1bf0b7d0be606980c105f113360bf8fea88fb3814782838c888b07ac5a2883316dd10f65d984451ae910e67c6825c87cf0be4947414d81a6035413c82f90b82053412e43cf96562c5c8fa892c86db18e431f81bf09990b8e13c800885673f7453a42ab95f22ccc59c859116250a1e20c8b12840f2f5c59a41ffa066369c0278336806f0db401b8253006e0cdc72992668343105420b894c806f06841b681ff07d607440e9803717a2081c104853b050e2ca40eb90f4850f0db41f581d303a22f4417183e5217a0f3a0ffc2f3006f00dc104803706da2dc414383eb03a22e5c0ff83310c7e18e41888a9106da04a410887d9087616aa0ffc28716e200dc02d836d07d607445cb81290422080c17785ab0cba07fa143c24d006f0db410382e5006d081e3c0832f0c7218fc19b83eb0b723b640ffcb9d152100de1b6803705c20cdc197863d0c7207fc5d0856b06da36d41ca8781065e0bec09485ab17960f2c4ae8521037648cc27b8ac50a3622ec8288a5d183629920ffcdb505c22d0c3c0832f061e18f431c863f066e2edc0118b9117961b442338b20806f0b841b683371ff236d4197830f23c22d0c3c083110c7a18e431f8129063a3dbc1f38ed91f0a074454880d9087a1d447f4843908fa248c8ea8237124e171c9198c9b006e16ac27b855b040e2e8c3cc8adb1a0a01944df882503fe305466f82b31a72038c42041ff855607fc65982870b5e3092103c36d0252081c55141a1861606841b0920706da2e6a5ebc91f163229944728a2a97a3023c0458b95053602025cecb8d00b60cac101857914952e362c2825c88fb2f4423e4b31971a2cc217ac03f05e92e6e6d28661231d2e5e76c91f702ad2e3e5c78b9708a2114c6a24b97973611345cb4b8f971e2e7226bc57909ad2ec632e813b05de2edc088857909e92dbe5d88b6f088a113c6b94bb19ada2eb42248d6a96972d2c5664ba5992613ec27f891296cb153c5254b4b974a2df40ac8b64968b2d2c5a2844517f6001c5d881891889292e60e8a4b00692e960ad8ba517612f5622784491a852d966d98b64976331542228c56974b05940af8c35088a30da530c3c70c8525769038db5079d22ee45d895c83f707ec5304b6f975e11045d84ae9974a2e2a566cb6f15d22b325b8cb9501012b367098b7094cf2b3453341639a4a058c6554bd3a60e3a4c06e8c2297232e4440a85fd076e148c4644bcf957a22225c8d1e10da23c842e04b8d971a2e442288d2e971b114c2268b8c974b347c2248d22801300242e04ba180ba2eda5ccc1d30be92e4e21180ba971f49e46a545b9865e0c3c2dc4b31972634c42278d349593037c70a494f9a06303c1438d1685670aac15982b11a7d146e3c0836d129e16ac51c851b159119463288b30840f10741038a38970300c4011813a968f3d2c19b494f8cc60f2c2d548bb92a6306c4ab4825929e22ec4a691f510492cc65c88b8d08822e3a328c651089e112469646518ca234ca58ecb9708822e62566cc6d15992ba62278445198116e62dc83e48d771aec5748f2d17492b6e6b38d610b5e34ea566cacd15b52ba6685844117411b4606b86d095c70cbc198805b1b492b4e15e86089547251c5514acb80ba4464018813a95932c4456a820715362cba103cb3f12522c44458812d042e081c53684c911ca104c5744217963a085c3bbc777066d2a6e20b84c294cf2b4c56b47ef8eda1fbc7364a4d8b3628d651a8666858f0b1c3444a45861e215a50bcfb11c023ea4157914e90af18e466887590d1121462e6875490970e44421826c908f19ac423906510a213f450b4847a0ca29141e3866710ae189c77285c9109616c422e8846948b419433584fd13d6235c0e283c707ae1e9450e42199f0213d2103c207061a36d461c911d04322b8a51dcb81027514a62948a9a92b30ba44ac44598b9e116446049ed80322ada4d6c1f312b30a6414f8d852475217e06e885e902b0eb440a48b381de291236ac0dd0da9146624185188fdb03b43f641cd81da073228ac0e50a2922760db8464830719640c1489980322b223acc3830eb10da61c38e06847708ec2e040b586d202d2057c0e1015d225e18589ec91270aa44d6429181160a421dfc0d3077d217e0228f6a85eb112417a434d82d20d32413c0eb25b100360cf800c8a33067c28c47ed890248f20e6c19f03990e960d383a48fc3022491647bb895236223bbc05d1e9508ce11982db04b91d8e42191108ccb197431e877711d509fe14f829d05b609fa1e5c3cb0b3605f455e86650cd51bde6bf8d470c2636021e5c59b0b3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f41b78037029e211c0098a97168228f42ea90b0802700dc03e836f029e211c09d8013042207ac0a684f5006e04ec03e836f029e211c6168304829b211c616814d079d04ee1158037029e211c03e836f03d6175409d8b3b167e44844b0852104be451228dc8ad12b6146c492413b829e00dc423807d06de07ac2ea822b061a151c1ca813b073a0e2c519825f2309151e03e814f006e0dbc182c1eb029b41e40a6422b806e053c423807d06de2a540f58a930a922a644f9864b0b9a0c3433c83950716097c93941eb8b36004a0a7c013042200dc03e836f0862095c11581eb029e154c54b8a3d168230b453783050a8e257c950825f2359151e2a3825f0ffa3f9c79d4547860a46b20a7c037045601f412b836f0aa630b42a38a7115322904182902912c2053c9504547806e01f41b7822b0aa6004c2cd843104ae15ac61685470a563f9c7e883371939151e81485468ad730b483c8a928aa72934009422b802610c41088fdb00ba00dc2a6830d04564aac6e88b810069151e2c5895a8a43082418680370ec60b6c14c451b838a1d6a27aca7115324a0452044cd92ae44845474445872e3fca13bc30d006e082413a8b7305b61d8a115c5ef04ee08ac3b144439c0a3fac0dd838c83e3154c0f8443d9f661d8a1e7c84714e22a6452091c31b0d0e960e288bc86f70254145433d91ce21a46278a4684ff09fc58b43319dea132413fc91314362a1c3d7889a802701f41b780130b5508ce7f48f130b7d081e5c0843e802701f412d801283f72a3c515839d166904ee54a839d1471033e06b84a1221102b648f8c4f151d004e09d8537006e01f41b78251048a04ec0678b23066a18f47ed83a309ee02b485785c90026045c19e81fa822f22a45848b1923ea247a056c07d006e0dbc128813b019e2c8c19a830f05f63f6c1d1801309ee15fc26c8207022e3bc402c827f0159045e1d1801303d608cc2228331023e2eb40ad8cb8815b02b454d8116840f18f417d8fdb07463f6c27b80130b82081c12f8a9b06f50cf621e83ce819f04ec03e824504a2095c01b836f06522b2c06781eb0746004c26b88ba819f10dc1948b9508fa135c067833d003e044c4b68bb0867b197419e863b09ea305c266433da15e47b426640cf865211f41ba8acb09ee15b42a78b73183a42bc2e484cd24a619ac0678651159a110c19e83a5147a448449b4443823e146c77a843d8cf22a6c3258a1a83f722e43798854827701f4128803706de07ec7ed83a303d6004c211813b0afe10f4423811f190635bc5d68d7102d20cc221ecfdb0746004c0f58423027613cc7cb41fb80fa0914128825706de00dc0fd4331916222d42e688b883f715b4565843d03d60e8c009813b0af215fc2c18bb700aa0cc408f8d131ae234ac6a081fb184d0cc619883a2887b2b2c194843d019e110c290811f159604945988b8f01760a942bc857f0b0637145db864100aa12e42b58ba50a8e22a444d910b111d15ae6bf8d1518521bdc37c8d7c8a8f13ec58b8a1b0f5e2a1a067cbcf019e23fc6278a7e8887110c290d25304da3faa221c54f017615fc2c1864115de16fa21ecabd0663298433541fd9fd2171c0198330827707f409d843c83fb35ac5d6844b1add04ee2288443175d004e41981fd002604ea1bdc37b14b9146e5798b3312ae1eec5474013825a004a250c0d7217111166428b5f089e320a218c21102a10f9e5888a5d189a254a19bc0c3018a1832198c5550a350be660b86c51fd508ce5da8d71089e35da0ffd2a7053104ee3b881fd03fe151a08fc11f02762c220ffcc2d09f207f652f8a4307320e744f2414d908e175459d8a93216228ca08bca6514562cbc18281168277104c20b8af2823f105420b8ae4822f29948288956815b0b644a9407d815a07fc03e8253168d02b609480ad061a30e423e8db5041e2e5401b811702762e040898feb071a305c0d884450a7d045e056830d187211f46da820f0422080c7f78b95006e04ec5c09119022e044c6e68feb16ca03546f886d1087e18d423385370b7e17244a386bb13ee15ac5398ded154d033e55e8a7f140a0e7456e40ad815a0074014803703d6031c05e81d502761d72056c11f015a3fbc10482610f0218fc31c83111702033c9198521234e12848ea8233153e2e32067c14d1c1e3d9c06085f8815b047c05683310c7219c401b80ad066e0cc410788eb05f6080c08f81fd05f2033c2dc884085f30cc418886390c7e07ac702814d1ece16e48d388471b8a30b45cf41fd84220f9a056c11f170202b4108832f0b4a18fc31c859b05f220942f840ad970244640948b81023e02b40fe814d0a6a11120fec0ad1702047c0fe84310a5a11169198dad09da1edc60e8f7a88632e0405684b3023e2b8c088863f0c72357c8d342d99622414452e41fd815a2e0408f82f90a5a0b6491984ed1b5a1edc6de91aa815b00dc1d18b81023e02ec0568a9d1abe07f2056c11f006e0e8c05d8b810a7e12848ea8d5f1b7a15e423382f92356137459080ad0f6e0bec42041fd806e10c42d58da10af2160c2c2820f176d047e08f8539025208243bb821709ee00dc0f583a3124614dc2228b6f09b207f2222c4450cd622a2222c66b1536226a0a6c1af172d047e29c8129029a0cc41888337041e084427b80370746047c2118444823f0cc419b81eb18a2004c08f90ef17f2) (ReplayFast.packedGroup 6 0x1ba05cc941151e291c6268a9480fb35245ea8b1c80df01bc05c8c39061a3fbc6da820301a6047c103807c823f01bc05c8db504062e5461c820f05de0c347f7884b2176358c77240b9829e01bc05c807d023e2dea0a7c06f017201f410380b900de49c403e411f80de02e45d3807c81ab047c3ed40b980de02e47f7830f029e035442b89e681ab053c03780b91fde0c3c130820902fa196401b8217030605d451d875104ba007416d82e7155614a41e290f301aa2b4a0c1c0b900de085c2d5414f817205f40378fef0c7a08240ff8271006e19640f4814f030304a42d5414f80de085a05cc0b9029e1694037818116f63dbc7728659006e3b9c51d84370182083c0278175087106060378de3017204ec2d485a50032047c211851f1ede19640c080371dce091c13980c1014a0aaa05cc06f006e147c05c823d10e2060c2e140b980de04a477285ab017208441888b4683d317ac17a81e8850f0a1c57c42c7893e1a1a162c43701a50ace4a98ae5012a244a155cbfb188e001a139c913123a247c5d2916084d322b411bc89b0b2222a20bac237058a0b1a08bc635242901be037811702ea095c12883630026196413485a504e509a608b817500de09441b180130cb2095c1348273877628ea134c175022e01bc12b8363002614ac02a80a3018a21c20afc525078901be134836300261c2c32c85a50032045c1a7813b02ea0dbc194812504b6095c128803724f6108c08f82f71702156421f90bb0972034c139834700de131c44d406f9692116c32c815f1562303429b84cb048e01ba134c175022e0ca41288363002600dc17b80d30479045e0ba825106c6004c7ed8269022e279c5228334822f09a40ba8363002604ec1b785a5003209447ed8659006e3b9428f85c90c3a091c29f84f7022e2a6c1f3427f9ece0be2139cd8f1bfa1a22134c2511fb605d41b18013006e08f2123c36503621a2a11ec8711ede147c06a8f0e82eb095c1288175053e0d8c009823d04d2310c11e82b306de16aa11ec25102ea0cd431e8257053e0d8c009836f047a16ac2f58625243616fa11ec25102ea095c9508271053e2dcc1b18013006e09cc218417584a205d47ed830d04ae0d8c009836f027600dc13f8b81047a091c2f586250a5a1a1a123c2ab065e091c1ca838d022605fc60b868d0b92146c26691210f7a254420c8952848f40a412383d6847b47e4218417586c6004c13f817506de08f42d5433d925629bc45a833d152d08f6218836304790cbe547832f15250d1e4a0893b105222f42db8954867b16dc593433181820f22197ca850b222a1a188c023004217fc2fe827908ce171217cce650d1506060c081b703721a2a13fc3630cb2004a123c3a5105104ee09d803702fa211c009827f0c02153c2fb824704820c42123c13b041200dc0be884704fe166c60280130b3e2af417c832f04c217dc300854f0cae0a7c94c86d300aa23ac1fe8595048e1aea188d0ab087648da13fc13b02fa0be43c0827f0cc616aa17cc13b006e05f4423820905f20c44954805504490c4617c813b006e05f4423801304123b947b785ff078a03041219086860b28fc33342f98276082419a831102fa004c7b7851f1cca2c8c91941ff83fe17142e0802317710bd67a9868684ff09fc01b813b02fa211c159ca37086109fe09d8209006e05f442384310026098412b92a104e214ac7ed8273993a03041e28f6e827704ec5d3827284ef00f41a342738276084401b8847086209cc51b8fda84e704ec01b8847086208f60098ee5229617fc2fe8279100a3cea103c23d041e080c18580370cc20acc1ad83570aaa054c39b87d88277081c185813b006e09cc32f823521f60f2c1ab854f0c821bf48bc84e10b2a17dc39b87b684e719ac13b8207061604ec139801d003e008c3db4273840e196c139813b1476378a139c66b04e609de5b483c7178109ce103830b04e6158c103813b04ee00a444b4277840e19ac101820f0cb613dc1858a750fb218ec0a9901684e749c4103421d843a08ae2a18574840f00dc0098847015a081c5e48666840f00dc0098847015a419433386270c8a45242ae8419141507ee1f782f483d713cc300414f8bd619640a741758bd6053e0ba8686827700dc1b18847002605dc1b18037002619ac09d906504e504ee42386670c8a191c28f8ee50d2617244f791211269033e12290aa815b17dc77240138026169401b807d015a033c1b7813b1859033e01b80ad00fa0dbc067813b029e08241d1833d03d64a0446f8a25143613ec8fa41eba50221520a7c14f019e01f41b7813b03d6313c46f41eb829e033c03e80ad0276004c1b7859f03d6313c45e891f088a24920f5cc4f11cd053e03e836f027602b4067801310d2215445488290b3e1114456413b8026167c51a40cf819e00dc03e836f11e202b45238a9913e6239454540cf806e0f1c83289f4815b02b41048fdb00260ba414f805504ee04ec05191bb13b102b609d8013006e053c06785a50159033e18682b901ae033c21e82f6815b004c03e836f027600dc186814f0bda110c1288fdb024a0be410391d1083a02b413f918b066102b645481fb0159053e09d803700fa004c12b8251029d034e88e80d304d9053e7ed830d0886189417c8b810a6e3dec276414d96fa01be67f844f00dd034e069827b108504ee2cf801383d6)) (q (ReplayFast.packedGroup 6 0x13746db433b83c2004c10d433583e61582199c5cb06f10cc60fb801312e50cbe26f84e703c9093e23a8d9f049d03860708606865b11fc2378e968653169c00c4327807e01d488f80e519d90c5e5b38bf1062e1bd40b38b6a862f2fc44698b5a86233a745a842e3834e3a4a163c4990c19091e9448828842b347c2468d2684031984163415f85ca188481f8faf1686080464e89db0429053e2a682e302a101a62d2812917fe19842cd887f027a0d6403488ff124a24ac4968247121101a6034800700ae053c2ea8605062e0c44625406982be0c9c25d806912a90c9e1948095154e0c9c447432990522524193c4fb09890c5e2ea8b25163e25548318a62862305cc52a886914ba13ec82c430f9052223c09e887f014a2bac40f430d8a9a0022171d14b05c50c26494813316210c1e2678f3c860b022c00e808f0056023440587a104361efc62e8c3b134e0ddc1ef8c62846314e47f84211917a04ac41441fd8b3e2db40fe82f304222d3c1f181d704e61894118853d0a6a46ca17cc17313850b6e0b9920a858f0c5c8f540b586260eac05a427381b2075c848827c84cf0d7c8bd4265882e2682130c3131f6d08f618983bd1f6d0866189821884230744918420f939209341124147828e0b1a104c2fb03e6060a103c275242217ec3b1417d83a2081a0a6d0611f6a02fc74f85ed03a60092082c013040605340098105041e05f4104909f025604cc4464209920a0824609417d918626840be8830841f04141e383090412083c84f813315ce2da40568ae0841f26ac5b480ad134908264618307120507fe00c8aa883073edc0bad0ff16e504160098183020a05d20d0c54f1311060e339823d061105d61e38273061105162a0822c820b0f1c104407d80fa2ffc082807d240e080c0ba4105828a01f41b392070406198c082836705ca060c951825c83073cd460c4175878e09820a2c07d06ce481c101813d028a206c2118c7708360f1c5ff8264828b01f40ba8367240e04165ff814500fa2ffc082417585e60d9c83087131f5e3a7c5a1820107560ec43e291dd03ae12cc7da41458406108c09e83c7119e060c6308c771f8e07dc0d08944820b01f490383c7137226ac0ba883e80fb080c03e81050026051400983c7213e233c0ff866a828b16741e38667028a191c0a5919705b622fc4b38aa512c9053640d909f135e20d427e8fc6820b041405683c7029a004c104c8cf213d05360098105078e02b40a2c83f22ee26e203ec07d0609041600981050cce18ac3228647229241cc46d41058fce199a03ec59f05e6004c1e88203020a0a048308713194636144ac8f35146a006409e8423041e17ac104861d04ce08441f4853f005e00cc0f783b7113a0cec5d48b4b159a194403e814d028a0a9441c420fa0c23ed44ec84b311fa1a3429a922e820b28d4101830d041e108c009813d0c3a17cc2f5801905e618441e886591ede465c1db926b102a23e406d84a3048a096c08280a70042007c011855906762ea45a5814d159a01f4328819b05f10c367728a3485f3073c152930d0dd108f62ad823c85ef03045c142f5856a19d2177c0ed1b350b7e1c187de852303d414842db92f225ec86d8976858b09d49378cf68557097c46e4273883226e2138c2751f72210c1af800884df173457a4265961622ac5e1910c84c324844e78b0b17864322123c5d10ea908f620c841513d908ee71f842e845b1d5476585c9241d086611685ee842f46ac51742158756477208fc3b319e22d4c1e18bab023d08468ef83ad245d083e28f8f6f1dca465c38580810412205425a853e841307445cc420783a6075a101c0130b3619ac5b483a7213e2d5c4d841ff83fe419450484f913ed07fe0f890650f8227ec4fc88d508ba12ec6c68dcb13c507c625491fc83d309d411d41dd854e0f4c41c41b784ca0e320c1c643156e13f4445417d89fa2d520bac79709fa117a0afcae5012a254a06bd2171fa209e406b880482ab187405d41058c3e04120a7c0a7014a007c198413b9bf639340ee41259142117444741239b16429c27741058c3a04142fa411784ea045c2af411f8bfe17f406c40d3a09e10ca067c3b50c05031e12f80b988aa3cea037c0c305be0b045c14069812a2bb2009c06f01722e5406380b9061a004c034847d00de033c05c830d172a08240f8884b04de3dbc25680d307821da4550821505dd033e05c830d00de154432b8b95058a153c2fb91ab0c821edc06784dd0d2501a605c80691871034e32b8ee50a3e086205cc06f0b4202e41b1830b00de08d487d818502aa19741ab817d027600dc069808f012202f439b87930f421f243e7877b10121f8c0ea81c502e6419c40640d380de031e1858363046a43ec8bc81530f6d02e606380d301723fbc01b806f00260c3c1048ee51ede047c6688ee70182090c14e40b981a60494009806f027600dc8cc8ee51ede02b42e483950171034e0638261002601bc01b8ee51ede3b9c93581bb036e053c03783330406083c09140c7802601bc01b91991dca3dbc2e485f7072a3b9c06080c7065a0bdc8ee80d30486095c3af40d3806e04ec09280b9867a034c1a390290171031e0098f6f006e3b9c0dd80c7036e01bc0af8203041e0c9c091c1231495057e0098f6f006e3b9c0378ee5066a053e2bf836c823f17dc941869322b209c40af40d38b36) (ReplayFast.packedGroup 6 0x184041879d042a209c0708d1b1a2e06046818ecd031237448208cda88032e2c1f385311a490f9e228844b1a3a0f160908d1e86b3067c0cd83591a4e32ac692844b065f139468f426d831209b466d41ef824634a4253861d0789054e07e8b8b00c203dc60780390106040467481031a32030405e816b0bce05941e48d2518d2044426c84d51a3e0854693819f02a6100435186a70e36209c0708f45085e346c68b8d1d07da0c1c0f7805d0069054e07e8b8b020233a40b58d250bce059463484d902221e7400990e8824703f45c580f7181e00e408080db0246054c69283e71a4e106c3ce832f00ea107626a85e6865f106c68f848f07ce349c0818d19055203f45c5806101ee303c041810119d2036c351832f0e86066466d441b82a634941f384d11a4d0f9e0a98d250246040c68c82a90b9203f45c5806101ee303c01c8083020233a406d8491033e200472286a700d21e7471e80fd020213642f3406997161c8c2f384d900d2347a0a9c1231a3a040c68c82a901fa2e2c03080f7181e00e4041810119d2036c2288cc70d46054c6938491033e1d0a0a9c0db020603f407b8c0f020233a40918d1d171600e42288cc702a61aa437386a50d621a9c0b580611a320314061832f19b606240cc885f0daa025c0e488011a42345c14083d3091e127481a8d1b1a3e0e0c1fe8db6865f1a8c0818d19055203f45c5806101ee303c041810119d2036c19787430336488465543d981360a148208d16865f123c2458d1f05ab13cc69041538d561c3435286b10d4e34641548b8b00c2340c3488ecd051231a40c482d519b6070c08988011cb2124469341238206346415480fd1716018407b8c0f0072020c0808ce901b6048c68f848f02a634942258cc70d461a9435588270e861ac43868d1b033e06640cd8d2719b632ac1978d031d9a0a245bc432f823202f47b3866106a20cbc4f84153820233a40a98359833e0cae0cd8d2709aa32aa0a9c1231a3e123c0818d19055203f45c5806101ee303c01c8083020233a406d80c1017a200435e87430d4e1ac43828e3d1332179c1e4835918d2133c26d81531a0607944f8832b21d10f3e3ab8c688247040c68c82a901fa2e2c07b8c0f0072020c0808ce901b6048c26884d91a4e179c248819f1c79048e06283f51b7a040c68c82a901fa2e2c07b8c0f0072020c0808ce91a4a05ac09184e519560f3c2458d931a410f3e0cd80db1c79048e07e8b8b020233a4692816b02063464154806101ee303c04180db0182349c248819f1e4606240918cda87972e2c6918ae9089e365c68e43c999d22e2c2f381651c1e31a21e2c61506f10f068f18b82877707141ec8194876f117489743b59cc207cc79543b3961a2b3c492801313aa04cc58f8af70826426a1d8c41719b90ebe25d82fd22fa0c8c850909a867f37a40ca40b984be02e42884305a10616ca14fc3ab04fb0d9c7d7426781ca3c8a0aac42b04ce055429f426786d614fc336826684e714fc0aa900d1b46398c2d38b930031099e27584ed097e3b4210dc64d0c9229020f3c01300d906062b4842280db04142d4806c82df05bc46085cf132505be22c88f7025621f2036c16f0ab603540c0806d12122bb484e8ae480db05bc2ad80d500da07cc43f81e683fb237c0998a1a83cf079c615910a83cf2ad48178f9b162217a4586418182de270c4d489b710fe12ec885416f80da14fc0e0816f139a23344d4887f187e0834498416f80da21fc87c4155975210ac3298031097a13bc0d78f7f02ad01b62d2861f084614fc2d4859f01aa05bc0aa806d1a2a060405d8f351ca60a7c6e783a71915060606a842317523a7443f8c8a82ab16a42cf816f01aa108c0c0815517523a7443f8c888303096c6ab406d8b52167c0b780d50846114c223806d0176096c6a9406d8a7e2ea401186df1752008c27980d508460a7c0c0806d1712344457941819b5214fa0b7cac7154e2ad42c88ace82bf004c2ce414f87e211cc19f91730131021e0438f5480fb175c23140699e8a10d46ad85711a3900ae1b3802b0762079c094814f05e60bc40b7821b0b5600ac1d881e70026053c178816f04360d9c17282f3075e0ecc1208069061a40dc03e414f80560ebc1d98367048207f40c0854d0b36057c0049035029d086e33082668303079c330802b07620ebc10d80d90302099e2a7823504cd06061b381fd0301086e1b38b4283fb079c01583b1075e0d9c0fe814d16862d620fec36703ce090401583b1075e2d0c13941e78056004c120801d00524aac09c81e720da07f42d481050f261f243b0830483fb090401583af0766032c048808f1e9209f20f3c08b011a0ecc1b3801305ca1c3c3b2878d0efe1df43ca81f7078e3fcc3c985a10f1d00ae46381d106ce3ebc01581fd076a198412083e502de126c24f81e7020a004c1b381291f5e01a42d5402b802600ac1b38faf2556007410d802902521d8409c8c61020a202a1dac66106ce3ebc12083b50c7e18f459043b586ce198494a8356874f0844498424186ce0eac1f28241226d0e969088ad4874726b47f9437986f2041456c41e98a9a07a40a8437982520dac4438a030026266c8af8ab286ef40c4567436f8cce0f1c3228ad086cb25d44bf436380ce02242438e4686b70a94844435981d60a2476681c505a90d3e08883f90db90d1e7ba90e8867b))) (q (q (ReplayFast.packedGroup 6 0x3ec6908d1d1a32014c0f74077806603846918483015e02c45c580fb1a320a9c1518d1b1a2e040c39987311c8a1ac403b92231a4101de0708d2301b6030c2dd81a91e66340c0f08fb30af60a041c38077013906a623a8fa307ee3472081c0af01c2348c06d84ab096211c430881031a4102c60708d23090602bc06d80c500d21ccc255847108ea01f60f28d2080d300e403881c1015e038469180c1017a39143538723198e179c0b283c91a4a31a40888661099e1d140358d1d07da1b741a3403380ce03846918483015e036c69480331a3203fc67480691a420fcc23884ab01621ccc39881a90e5201f2034cd290066346407d80ff19d2019c05780e11a4601a41278e910e661cbc0d4873d0bbe1462127c0e11a46120c05780db018a174c12781e5900a34720d4c0af1c8a4b02034cb8b007233a40cf808301c2348c24180af01b6003472386a31c8a1c8c66381651a4a31a4034805d1fc900ce041806701c2348c24180af01b6031406082a90c2622cc17787330e621cbc67486a70d621d0c01388e901f200d40d48d1b19b62e2c1958cab0072348408c83d908ea055c68e835323b207944c840118006347c69380111a4203c45c580e11a46349c057829300663472149c483007e343a019cd2107e603cc674819f01ea346403380e11a46120c05780db0066345c52c86068067016469080f101c2348c0198035052609de2b4833a806b2e2c13b8d0280670fcc0708d23090602bc683401181e633a40cf80f51a32019c0708d23090602bc06d8033096222cc3088d290206345c15186070022391401a41039f4632642be8404802303d468c806701b6031400883ef0d7a3474725805903dd00d605780e11a46120c217403381e633a403380e11a46120c05787330e5e39140198ceb001900ce07a8d1901e22e2c0708d23018a0a9c15482a31a3634a468b85bb08da00cc1f684050af61d2c340856d0571000e6938035000504063538710806b00d416a40778312336a01ac0e11a46120c05780770e661cc435387290d6200d468c80f501fe03ec6078ce9171600e43918cc7020100d605780e11a460a9c15482a31a3634a468b8103181e11c47998d0303c20ea468e805f0e222e2c07c8035079e33a21d4c4610a0e227466d4035818a02f41fa8035087e36f42c391aa820703c45c58d2901c2348c09083a91a3901de05780e11a46036c255847108de303c68e80f51a320aa41e5400381c2348c69380af00ee303c07880f501e62e2c68c8003116613cc6948d2102420cb468e4003971633a40708d23015e036c001816b0203179c26c8d2480070184399872f0d4e0034001807480ef03846918d27090602bc06d808300ee32ac03181a9020101de0708d231a4e120c05780db018a030c05e810319d203e49808b8b1a3200e403b8a310d5a11d439c8d1d11660f2e0908d2886b305a4634432b971600e40708d23090602bc94541018e861cbc08084aa8207070407084d90a7d02be08180e11a4602bc6928453171603ec68c84471a3e113468e81211a520aa424280f919d203c4607808301b603042728cab00c605840cd82f51e46054e1368c688207038469180af1a4a114c5c580f90a7d040623882d4815f04040708d23018a02bc090857f1a3a136426883cb1fd232ac69380fb01e203e469089bf0ed6018c68c8c0f19d2040c35787270e7a00343a38519054616b43398df51a2d02be08080db018a02f4694832b1a4e0d6468e8d9707ea22542b684d70b06136465580630352054c0578d1901ea03fc6078ce90bce0bd4634805d2356199487442f5831a385c5bf40af80c6349c69480e11a46036c06080c3017a0b2c30980af181e01640798319062a33a446483e31a363e943e882f4815f03846918d290c260aa469381a900c6121406d808308ae0bd439f8d1b0bc216b43ac80af1a2d054e0708d23090a036c07d80f11a32303c15480830dde054a1acc0e11a46121406d844f171603ec0788d19181e184c23a8e7302050cae268810181c2348c06d8ae91a3e03ec07880f900ce12042208d19181e33a468e808302a61abc35880fd1a520aa435e800d065503f607d8d1900ce0384691848101f233a40788c0f0106054c35788271a361ae439c87270df6014c06d835901fa349c0808d2107e6118c2d687410c2236aa080c0fb1a3203e467480f1181e020c4138d1b07ee100c68b8401020103f607d8d1901e2303c02980e11a4603e467481530d5e1bec1ac86b90e72120406d819f095e184407e44038b761d642018577120d100637d80c50b7a400a1acc0e11a4603142388d2103df0fdc7d1846d084e345c2d685692006340a0a9c0530206048e2388fe51a41040e799810184a6340a07ec0e11a46120403380fd1a42014c0788c0f010603e467480fb1a32094c681828902021abc7548a3718d1040606d88270e86346c1518d170b7632643ac80f78afa03da07ec05301e2303c04180f919d203ec68c80e11a46120403380db018a030c23883f304a6340c0218f3305121abc4718727104e0a8c2318d1b1a2e16b47eb86090eb21a0407bc59b1e7d038607b80fd181e2e2c0a98f57024634a407e8b8b020233a407b8c0f0206346406280c30d461a9435387270d6207bc1ac84011a4e03840908d1d0c3a15fc5d48fe90c120fb469085ad08e6122423140e19716) (ReplayFast.packedGroup 6 0x3fc68c80e11a4600146938483015e1c445e986a5054e0aa415186b11a3634a468b8759070609e42dd828113463482027c0c10186031434d8c0f010603e45c5803901fe34640708d23000a349c24180af01b6340c3888bd305121a9415482a30d6234a468b89a3013606a4690403d80d2348201ac47522ea316a019c3f71a410046001863d0c7218fc0618281050a0042002c00301c2348c0028d1d006600d45c5911f0d461c6c36687451a3e13946558f0324c6336a01ac033000a347400180af01c2348c06d80c101f603c407c80351a32303c6748d1f010611d42728cab00c6066c17a889318d234a4027803d0d6638cc7818cdb1f16050201ec0030c7203846918c5b1f060624140828519b6345c1b48142806700cc07c8ce9006a347c26884e51a4a05846554035800a34740788277181d00ce0028d1d01c2348c5c5803303f6347a019c4d109ca058a002c0e11a4600142428481078a34a2008cb371a2d00160708d23000a349426884d5195600cc5c580110a6633a2019c0331a3e02bc06d80fb01f23464674819b043e0aa407e4033800600cc07c807719d100ce0018b8b02b600f2002c005000613dc01a8b8b006605ac0b1816919d20d4476c8c68806b13dc00186390c7e02bc0708d23017a03ec0298d19006a13c41fa8319062a47546f7856d0ce61a142f28d28806b000c31c863f06a2046c27291a6806700140018b8b006a00cc6554035806a33a4057806b1b721aa4743406b80063c0c7c98cda806b000c05780c50182030c34d8c0f0e461a8c366803519563c0c4658cda806b000c019c35102363d9a002c003015e038469180c5018602f468d8033181e001467480f90fa62e2c68c82a7006a349403d81a3034e336c65584e51a3e02c439186a30e3601ac91183ed246a3482058c1691c0a31a41898f8480f72e2c01c8083015e036c74940359a3602f406280c3000a33a43e98d19054e00cc60780f9171600e404180af01b613541718caa800b346c00180af01b607040ce8005171603ec0298d1907c60a9c01a8d2509a2135468f8cab043e01de0ac803d98d2004c08a90e8806b00145c580fb1a320f4c153819d0066303c0418003015e038469180c1017a00d40b3816118d232ac2728e0f1a3e0c5403383ed047500d60418767159100160ce8033181e020c00180af01c2348c06d806100720044692816b000a331c35186a90d9a1d0c373881d07361b648228cdb19560e240c2403381c2348c07880f501e62e2c68c8ce907a60674008807b1a49004626880b11a3d00160b58ea7198d000e05780e11a46036c00180331a4a02dc5c58011181e03d40798d1919d205ac01e8005006a331c68d86a907a6067492b403d890a120423f8d291a3e348426e84e302e100d60088c0f006a347402c80331a4a02dc5c580f319d205ac0708d2301ea34640018005121e18443098d2901ee3cda002c0351a3a004460780f319d202dc5c5800301c2348c05e8005007600f46348d0300ee347c28a8cab09ce137c1a740778022303c0798ce9016e2e2c0198d25000602bc06d84e51956066c4e840358066349405b8b8b0022303c0798ce902d6038469180af00ee0c9c3568739065a0b52008c0b7171600cc692800301c2348c0088d1d006a058c5b1832e806b004468e8123017a031400180c3020633a43e98d19016e2e2c0198d25015e0384691872320ba1a8c356828105120a1439387391a06345c7748fb31a5216b42dd87471a41004609180bd018a000c061810319d21f4c68c80b7171602bc01a801120b900d609180bd018a000c061810319d21f4c05b8b8b006634940708d2302c605a4634811109ce139426f83f90dba00d468f4123849e000a081c0b7171600e40198d25000602bc0708d23198e1a9435881031a3a0ae40f24103816e2e2c0198d25007202bc66386a50d62038469180c108ea316c3ab8152816f030407880f9181e33a405b818d02a502de0788c0f01c2348c0918d1d08ea040c68f80331a4a03e46748003015e036c62d86b50d721b9c39c84ab016e491c0b082ef89ca32aa091c1031a3e000c06283f50679040e0788c0f0066349400180e11a46040c68e8123057311c40f7412381c2348c24080f919d200cc69280af0fda1ccc3988e450d623c940788c0f01f20794674410381f233a40788c0f01c2348c23a87ed0e66391491340338066347c0818c0f024609dc68e42939c8a1d1213bc0e11a46120423a80af01b612ac6ce8744824709dc0818c0f01c2348c029812304ee03ec68c8103181e038469180331a3e02bc1498d031e661ae439c874f01fb03f4694429384ee000c02984d3099619042b38f3e84ef040c60780331a3e2e2c13b80e11a46120405780db0e221ab439c84aa806b346468180351cf63cca13bc0030206303c127c0e11a4611c4690847524ba34720f7d25d1a41079606d80c10eae054c04c410381c2348c00180331a3e03c45c580f319d202c626a8515195501de0788b8b1a3e02bc06d803f00ea1a8c0708d230e361d12019c4d1000500461408289050a340c68b805f04ed000e69380031a3e0044607803319d203e4034832b1a4101a607c8b8b007203846918483015e28c40708d23018a11d40f240338066020c03380e11a46120c05780db018a067c03b800d1c8e1af439780691c9612ac5c5847108ea)) (q (ReplayFast.packedGroup 6 0x9e0088c690006136403b402589e6009429b8d22804b00940028b8a804b038c0788d1f09020044634804107ee000c57f80751c4e1a8c38d842f002a03cc65584d51a4e009c674802519b606940c58e7d02f20a041ba846b2296108c11480d6804f0044634818d007100961fb8d1f01e2038c001801118d2010403a84810d461c6c217801501e632ac0da84d51a4e133c0338083012200047028043093e036401282a1004e346a021cd1f00060044634804101c601d43518067010634a40218d1b056a009a079c00315fe36e406692351a4d03c625380010ef22ba2076c19b002231a406f800305e903865bf8caa81b73cd460740bd800614c40e5819f1a4d02de008899918d102c60008a490926004463486db1dae02c468c871f0576178a058c199000229240588d29000601f468d82c1016e347c1fe8dc52022153c7bd40b783320214033848f002d02c600182bd0592346403e8d1a815f0fdc029842481370044634809b171603941a6809d9b26347204dc011195631a408580031d86347478f8f310d8d01f60758eb680f7000404786691a4e004463480030d42126467486c901d6067c66d81870a0e072c371817a80ef48a4655407188e2109402c8c0e80d700446348003037a06cc0dc8cab19d2336c0c3850880d3447c747832c807f00fc663405f8b363bc201cc0dd00061c8c01c86a91a4e1b9c1aa405d892a12dc6cc85971de1014639180dd1ed1011615080d8807303b400187230d4a1ac480d81ee806b112c1f984871a0e1c8a017c53b1a45003629e8d228007000c691800d004714ec67440038006008c014cf351715008e001800d19d2000429c8d2504860d6200ecd1d000b00043bc40038002000c68e800519561de45c5815b002231a2002c00d19d206bc000802302ae383c00f8c69000a136469281691b4e2e2a002cc0f001a33a40d780231c1e31a40208e0519b6062c00e8157005200d400f80e3094e000468f8067000a34846708da715d100160068ce9035e383c63480411c0a336c0c58157020e00c400f802f000200e468d81a31c3a345c15b87d5000900e60d7815700520aec1ef873b094219640a34023804600e2021cf3d0aca108a01ccc69001a33a40d7800103aa04a41b08033820a21fa011c201001a33a40d7801d00063474000805d03aa04e41ef830b06b900760018d1d00021de40018d1d00262e2c12e805f003a34940b181691b8231a200ec0031a3a09742b4805f171600740098c0f085231a40ad8cab09b2347c240802308e200cc2134023807228c200ec4a700021de457488d104b9000e60780e3000211d40018441089e347c5c582531b4e096468180231a320a247998ba90d6e34a438682a925cd000e6078475008a010c028800300d2024469083f1083e004c014801d0f5a04fc0978c6880d32e2c23a8045001a33a401a8a308007010c5c58c0f0e32000a028c04317163464607810108ea1acc39587330e923ccc3a78281050a340c6948d1703c21afc161827b1a4216b497f4043981e010c01180511a0611d412c8d191e661acc35c8e450e721d3c6948ba90e8a347a021c0011b4d00d624284831a5223d4693400d800200345c58035195605647ae8c68807b11d42c04035801a2e2c01e81190086348c0278d2502ce00d4634404f80021de468e84d904a6096468f8f351a06346460782890e0d010e01e808d001a2e2c000825319923cd412c8d0318d2303c68c81670106037c0c68e3b1d9a349468d86af09b2135476e8d1f1a4e08546948067033e0f8201ec00d1716000401e8c6902ce3494021801f1b4d010e26a8d2718d200043bc8d1d0092336c0c390331e6a340c60780df029e348412c8d191c763b3468d86af0376055c26c83071a3e0854620806711d20aa4694403d801a2e2c088803580264912006c1c100e205ac2f38d2509b20032008c0130279003603881c102d6349420e82151a3e059463485e70222039400990e91a3a1e7401f8f9f1e89001604182790af60a046948097056a1bba001c6ad0e21000605e80c1000618e40088ce90002303c0788b8b000a05941e48c690616015418840058002303c0788b8b00c203d468c80051a4e0044674819f01c2348c2418003015e036c06080351a2e00341408e8703ba1a8c35486ad1a361b9c39c8385039e3a4466d82cf11d100d6030819f0906181c3538e86801b000460780f11716018407a8d19000a349c0088ce9033e03846918483000618f431c863f01b6030c0f68279166e0e0c66d8d1b010a0f4c92c4001800a349c0088ce901c2348c24180af01b6020c01e84ab0e621cbc39a86b10dce00d40e680990002010c01c800d1a062e2c1258d19059a027201ac03518d2004467480c104d900f60708d2308ea00f468e403581c2348c0028d27002233a424180af01b601040c680351a3a00f48ba8098807b038469180c508e201a2008c0051a4e000c06280c101861a6c07f8c0f1a32013c634803d0db601ac14082850022345c66d81a503da09e40c5810b1e2d01ae01e86b30182030c062869b181e03e45c580e11a463e0c4d1807c80d32014690403d809e31a406080c3018a1a6c60780f91716001469380af1c8a1a9c391815b02d232ac69284d91a3e488c01e404f800a349c12a8cdb034a000c02781e30182030c062869b181e020c07c8b8b0072) (ReplayFast.packedGroup 6 0x32ac0088c6916fe38cc372800f000600bc0558508805f002c00e8cab002231a408480251a4212240cf80890006384436b80e500ed00760078ec31716007466d808d036a00f40178d24807b039403080251a42002c244819f0112000c000803d008a099a017cec3171603940088c69001e266435486e7017900765c5801118d2009469089d70015003e0088c69031a1c24607400b804a34840088c691a4e00bc692800b090e122c68f8d29001e00745c5803b198e1a8c36684e501c10076693802f004a348400584871a3e11fc6918ec31a3a139400dc01118d2349426080251a42000c65581090135003e692800107ce2e2c98f8ba8801700bc692800b1a52006c1f3800f1715006e0058d2900a2346c0ce802f1a4a349c0128d21011200446348001001e2e2c01d80e5198e025c354881d0dce01ac00d400f80a2346c043801d001e0a9c039401d9a4e019c68f806305dd003e693800b1a5212940288d1b033a00946908089002231a400086bd0d861d0c358870d0dc2003c607808b009a00740c380a119b60a040dc80d9057a38dc68c401d833a009469080890e861b84001807d00e5003e0ce801118d2000c0c680431d5201f40e482811a320f44007400b80a2346c0ce802f1a4a00946908089002231a415a800b1a3a0174607804101be010c00e80971d862e2a04bc061012d00760088c6900ba303c06f80511a360ad40ce802f1a4a349c0128d21011200745c580610896391c68f870105dd0076005801c80bb002c68e802f1a4a027401480590002114c2258d2300ba347a04ec0511a360ad40ce802f1a4a00946908089002231a479a8b8b00c200ec07280979be6331a005c0511a360ad40ce802f1a4a00946908089002231a400184c1007e2e2c04b800b0137036c2398c86812f00946908089005e34940288d1b033a0ad401f8b8b002231a479a8c0f01be11cc94886bc810f03ac039403f80c211440728df3007d01460178d251a4e0094690801118d200040df8051092e1f0c68b80971a3a012426083f101362e2c030845101ca00fc35286a70dda107c2398c0f011619a469480870332066c66d8cab030a04641dc8f6681370044634802f1a4a025c68e84c11a4e009469080030002026c6948bc70cd2303c0468473190e042c66d409b802231a404b8d1d0092349c0df800100a2125c3e18d170382009469082af0136164c046808b19b61d94607875308e638b204dc0251a42345c2d7801118d234641298d0303b6393c06d40979a4e014404b8b8b037e000424b87c31a2e009412982591a06346404d8d290c3a0b24342860b1e8e3cda04dc0eb004a348400083451ca9025e69381bf0002014424b87c31a2e00bc69280251a4202240088c690006039404b844b07ce347c69484e5055e472c655409781ca0044634803b1a4e06fc0008051092e1f0c68b802f1a4a331c35286b10e12303c0c680970daa253c1268d1880a300bc6928d27004a34840088c69000600046918043181e022c3348d2900a22e2c01d806908a6331c4878d1d0d46184c02c86fb1a32028482182950502345c68181db0a2d014602180da805f349c268802f00a2010c06d8ae880a314c4693402f805e349a021c01118d20634002402f89a2347c0128d21002231a426a922300a232aa012c025181e010c674801118d20634017800480a336ec5bf4025805e348c0128d1d00063cd45c5911f00a21a8a017c537005d010e017853d1a46009468e800300a21a8c88f8043171501460128d1d005e1c6c36687451a3e13440138d268087036c0128d1d005e13cc68f853d1a46038c23a8745090211046cf4025805e3f9c0128c0e805f00bc60784550086348c79a8b8b01d20142021c02f2436303a017cd25002231a4020802f19d2037c0c68043000a349c04d8cdb1b2634742609221026a32aa04dc02f19d2010c693801118d206340028d250216026c0de80b10d9613a404e40b18dca02c2017c455005e035a057cd25002231a400180011b4e014c5448d1c805f34940088c69000600046d380531a3a130443e844d005d010e22a80d7002231a4692800301be067c0c681cb015e1b9468e8e4514d2010a06bcb8b01ba014204cc0e501d601de5c5807384b23462028cd251a4200446348b8b0076000c0288d2308a601d435186a90e2e01cc40285011a3901ce38d8d210006126c24f8d1f1a524b042b786670a050146692801118d22e2c01d800300e61aa438b8051201e3472028c01500024a5a01ec01118d200ec0018493092a34848138d1e80734a6c03a401597160604681800300021844311861d1a3234a407382a924fa1aac386869f05ae303c1409052800b000c69180150072349401e8051000a2e2c39186a90e2e108c101850280a3111c021c4f31a3d00f601c8d25002a348c071801118d201040018d2108e2026435c8739007a2e2c02184471a3e36ac12c81211a32184c6944043802231a40208d231a4211c407180990d721ce423f84aa807b114c02840399a46038c0088c690082000c0028b8b0072348480a901a8073009400a4005800a005669180031a3a3a545c580150882113468f80391a4900566918d1d00063a545c5801118d20054692803d0072347a01ecc5b05261aca00acc5b0d661b2c07184c11e3e005401e403989a2349c01386cf0d62316c68e80531d11)))) (q (q (q (ReplayFast.packedGroup 6 0x458c43085a510a2219a03bc07312de01c40f8885c80eb01d402f886680eb16a4039c8690026204c027882d213d00e629c803880e301c4039837880e301c403b807d108a01d4015888480fb0ce403b83710b42220c03e88230b4e0b941d1806280fb01dc2d08883006e013c03dd20d00f3169c031407790da01dc194888b0b4242144414077a326211203ac0710b4e01c400c888b00ea0dc42d085a911060de4324862880eb0064445807100ea192431b40758032222c031886d00e60de48a888450b9a19e48b383950732097c7fa885a80e716a4038c8890026013c0b7909e80d70e7488983d705a601aa034c5570431003e00789dc80cf018c03380690b4e16942cd837906de2b7456a83b3154e23fc2a48ab504de435a034c0690b4e166c5c292ab048215341898cb5040a16940f4837904062b7453f894906ee4482034c5a700d2295447f806d85fe1fa2034c59b06dd019e0318a070b4e0f1c502406380da16a40318a79006e265403489fd00ce2b1c05a8a4f05fe0c840318a79006e2654556812f110101b60338ac680d3018c53c8037132a2ab48af888080c701a444c89fd06f201b40348abd00c501b68428ac280d70bf48588c6b1fc6374c248819f16ed01a60339193158d019e1e3889880c716845634061875a0b1202fcbeb082a051202ec1f705a20a34192818d0eb5014e6b492a480a3270c48e8791144900a60148936809f013c026c0510099002e417805d107a20fc4188053107612a489a800a80a7014c2d4883c80a30174028883c80bb198c02740538b3e2da441b4051905e002c7cd8830809f041441e404d8b4e20d2024c11d00622ea4275404789da48cc2bf83fe808b24c44a983a72195010e09288b08083228458084fb157d00fe009899c807b0c4c0db403b83fa25ca01cc53b0a5e079c3124035911e493c40f402f8a7214bc0364029866228aa013c79f0cf100960e981d1019e12b406c4023802625c200ec35f2421006e43f8a76802b04b40958966802308340f4400f878e199c09889de801b05b4894400b8b4220da002c5271e0d000e322821a800300145c5800b19d2000468e800308a2113c0068d2480070054693801118d200145c5803b001e000c00d8079004d006e0008d1d002231a40018d25098221f200ac0011a3a00145c5800f002231a400184d1007900060088c69000a2e2c01d800f0006000469180e9002a0004691800517163494229800f07ea0094690800300e221ea00ac4d11a4e0fec0134001800a003c0008495002a12da002c01b001633a40088c691b523cd400f8c0f000a062c7b68cda8037002c674853d001e006c6cc805300bd006e692801118d2000c68e84c1003632ac79a8c0f102e429c0c58cda8037349468e800b19d2094c681801b003a303a00dc01118d2042403180251a420fc4024800b19d2022401186950d9e006a011c0251a420fc4239801118d213040248029084204240058ce9000607d409b80230d8d00a60088c69001633a438a80238d9a006e0ae85351a4d003e0118d23001e347c00d804f015d006e0118d23004a348468f848717162ba400d40238016008a00dc00b19d20094690801118d2000c01d80e900d201d468e86ad0e7212ac23886f1181d003e00d800f004a348468f80290d9e1ca43a6802f1a4e141c66d800b19d206b40bf801f1b5100be68f80251a4232ac007802f2446002c67485350a66348c2238d24805300946908d1f1956003c1f9848700360044634810900ce0224001840b253a0334781928d032e0ce46938cdb1a36094c68180470052118c395869703b6119468b40298002023433480250b5a00a2017c01118d204240128d2107e6121c00180010e3a1c843948db908c64a740668f03251a16b419c8d2719b6346c046866900531e641138e6b070e1a0c069401b9956347c0128d21002231a40018b8b0076006c017922280372e2c68f800b19d22ba4225853d1a49003e0088c69195600946908d1f090e000c00d8d23001e34742398c0f00522e2c3ce80491e8a00be39087251b721ab4054840a8053002c674801d809a01fa007c01b1a46347c0058ce9003a303c00780251a42000c01480351a4900a6005853d19d1007600d87091a45006e0128d21001633a4238846f181e1bc468e400f9dbe2e2a005c00b0086303c0078d1d00023272007c00b0086303c69180251a42000c03480288017006c0078d1d00160094690801118d2007460784730eae1acc3588e33005e009c68f401d801e007468f80391e6a1e7200ec01b003a0094690800b0912067c044800109b2009c6558db900c61b040728f0b171500e600e800b033e009469080990cfe0d8a017c01d004a34840058489033e022403380990d79006e00e80251a42003c68e800b0912067c044801118d2349401f8b8b005e336c853801a805f042c0c3850709d2323c0bd401d81560044634800f1a3a01240128d2100060074655802f1716010426c8d1f0f3a00e2020cb8b1a3a00446348003007b3494260845110f900be00e8cab00e6000415382a30552346c68b8d29011e3b7200ec0b3004a34840078d1d07e2004463480490016067c044800302122dfc797801d171603b4607803d005e346201ec04d0496340c0ed90431a2d00be0128d21054e0a8c1548d1b1a2e01ec694401d9b721aa405b400f803a) (ReplayFast.packedGroup 6 0xde419c80790c9215242d986770cf20ab40d580670456333c89a861700ca2f1470180d680f70394029856d00da299c00980790c92167410983650cf101e607280790026267a03cc0e500f2281c4808783025601c203cc0e50672004c4cf806701ca014c56b8027007e16a4199837880a701e4072807b00a6018c0138ff303e6004c4cf80b300e101ee03c80e51202014c031807901ca07fc01b899f21b22ada03cc07b00f201b41bc85d10c92009c009897f210a19e44b1839504c20d9203dc06d01360de42e88649004e0a047f991350cf219dc0fa81ab0456185c03282b101a6035c0358e03044101e665e803e804f014c03180e500f2009c906894a804f018c03d879b00f2009c01f80cd0b520de405a85d10c2e41e431682d301960e8470180c8819b19242a180d121621e0c1ce834307ae444c08685df0bba0564066407b80c6483403cc027002603944cf892f007e16a48918378804f039401f80e9006e01e44cf864906e216a4013837880f303a401f803701b201e41bc807b0f3603944a580d38ba2192433c86150cee06ac11586170562034a03dc07b007d03a649f805300c6004c906897e81cb0ca401f40b58a8617443248573091a335a04dc05300c502662d0803e80db16a401f40538b4e00fe082803f00a623fa035d08500d5014e03680e506f2295404c801901da28140778949225a0ef432d912b047a2b54029825f156a04cc18240538b92172c34783b30a96014a04cca5501de2524072837915ba026c2e485cd074a026204dca5501de25240748a7f01362b540508ab4813703940748a7f14aa026c0318add01de03b4502831306f21f948b38e0104be0e2c1ca80b50cfa19e41eb82d3091218ac0e1877303ea0c7a04dc0ed063a156c04d40ef81d229fc072837900ba03b4502831d233a026a076c2fd0fd103a601b899d11fe2ad409980e91cda2952074c037133a09043c18a0481cf3fdc12f887f0609039655a85a50026267447f80e381aa435a040c791004100960828b090b522c1c0828b090c2201cc0828b090cb2147c772850502aa494c023804902ad001600285f7121a0092002c00507ba3dba002c0050102004c01785aa8103193c2c7869903a600ac118853301021fac4a140e194ca07dc4be400583a64aac00240df85ba0bac292894281bb06c48d040cfa16231ac248839d05fa0f541eb8fe31ba603ac0cf80ce81b705b430740d986e200ba06bc0ef09060322065c6490ba2150c7f9835b0ae902b60568105150d02b6094801310de260c476836b0f2227aa048cf6f072a02445438013136e40a458985a502ee43b45844091802626dc14080cb015a0ecc9068b0905660242065c013136e2ffc50d82fd1ede0e548cb82d88107032c3ba406b810601aa00bc083002d034e0418df8819f020c5bb40cd81061b5a065c0830d29032604186c28187020c34e40bd81061a5a05cc0831bed02de6288020816b0f5453f40b39502240409583211cda0bec0c18a56816305cc05c8380815f4a0c1d940ab87b6105413240a78ce6013204ec5a7137502262d3889e80e7193c0948f6f0a0a147c7728349008e09ca026c04d00e62b7c7cd85a115f901360268073082e004c045808902922062044c073082e432a026c0730026013427d8a9a80fb16844de405180a2008203acd3d160101ce0218329157e00645b4859b1575017e0a5866680872b0402f8b2b008619aa02fc8a30b4e2c6c00989c500860ec45814043997e2c0a01ac4092135008602f801300ea010c0398829006a21fc09e830f0036030c06280a701ea11a40108c7318ca09ec1418c6e80e7207c03e88770026013c44d887f1cda01cc14f908d10a901d603a801310fd01d60f98013064a013a02fc81f00be02ac03a405f80fa21dc044805f1152004c03080350123015c00d408980be22a403e887704822154009804f1172228444d887f075d017e447808900be22d2044c5a51152223c2cf83b31f3601c203ec07d01120274048807d011102a69398ffb1fd9024603e88b100861ed4048407d81520ecc4478237111e02bc45a807d00e6004441487bb00e102a605480af116a223c02fc05f00e102be2cf83b300fa01cc44780af002208da057c5a51052004c027888f11523d6420c889a80fb02bc009804f00fa398412381f325020ed442a8399046a22e40f58b3c815f223c134807d911e153403e81f302a210242d288b5045a2222055c013009e34f444d407d802601f2054c59b11510286839820920ed02762d288b48123166c1d94089911e22a445890db1135021e4d488cd012a24c2041c1050105021613a80868107004c0428083012202243c587b11f7a1fd2048c091010a020c3c280a10f5102260098085010602240c8809d038a1dba044c08501123e9c3c340a19f7a1f32048ccbd0121027604280831f7a064c096804e8123201c7e787f8805f3f2c29d8fcb05e600bc31240278ba2009a047c08f012203240658bfc8137019c4ce409986ee2b7204bc2f912f901f6730804e800b01f432c8943000a17fc29440159022005446b812f117d0236009800e811704bc86540878a9a17041868337078101fe00989b080fb031406585fd000901de15181db203901d642e807100ee218403a807c80ef01c442e807710d601cc2d28867095244d42cc886280fb217403b886b10ca)) (q (ReplayFast.packedGroup 6 0x1844042800d02c604fc69b804082df04fc020811b097602e401980971271017e0828042805b09d402f802d08aa14440b68fd3071e0c4c1ca86f3023900b601687dd0a9e0e5483c816282bf29ac08e415d801a1694021854502ba097c0209071027d057604d80430a8a035c01c838b05f60c4c08e864b0c66010425d811a829b004c05c41258026035a08bc0530199045602687bc822305048758142821b167c0b185a501df010c00c8f9b027d035617f82fd01c902fe3c180d2813705dc023800d0b4a010c667800d03e6004c77280410b92026c8b280bb827e07dc0a0409b9dca1724006916704be187c14c406f872a0c4c1c883d502da033c0a9819280730ba405d906d00de169401c80370846026c5c1829b0532276425a8f35013e02fc1898dc7079a390412881171ea2079c05b84d9080d02fe1c8884b214e094405b409b85d202ec03785a50086097c13a8383001a1fcc04d40bb85d2169402182f704ea0354609800c813718942e4916680730ba401c403785da00dc01c922e806f0bb405d80370182074c1f5809b05da189416485c90b4a010c12f9167001a310c13a8e56806f0bb405d86250b92169421180d5006e010c8308b8304be459c006817d03ae05340dd825b004200cc09e908f16c102ee83082ed096612d45c182c10f8a2e1c17684b5170612cc05d80370a6e096c010813d062d02ee05f87c51d3d02765b9800c81370944389400d82220494006815f02190036009809d0136045409280bb0b3a05743f780ef001a00820b5c5a522d2010a0afd08d02bd04162cd81628087041402140e3820a038a02fc10500bd009e082802681c304140704091820a0242043c105010d05a608282b2816f041405b403b820a00ea010c1050041025e082809680530414014401b820a006a022c1050089059e08283a682cb04140fe410f820a043a0b1c10507650586082821082bb0414184415b820a42020acc1051055055e082828681ab041406a4155820a17520a9c105255d053e08287b2829704144074149820a291a0a3c105152d05160828ae4828704145074141820a254209fc105135104e60828a84826f041457c4135820a1fc2098c105121104b6082892a8257041445e4125820a24a2091c10513190486082897c823b04144b9411b820a26da08ac105152904460828b10821b041451c410b820a27ca084c1051435041e0828952820704144af4101820a250207ec10512c103ee0828a9881f304145a040f7820a2bea07ac10514e103ce0828a4081e3041458b40ef820a29b2076c10514b503a6082893a81cf041453740e5820a27a206dc10514b9036608287c681af04144f040d3820a24da068c1051479033e08288f0819b041447340cb820a24b2064c105126102ee0828b3e8173041446640b5820a237a059c105122502be0828b12814f04143fb409b820a026c00981050482029a040c10501010276057919d013900f61de880307860c4c32d838d077e00f46c5828f155502be0828013014f16744948a39211a2c4204ec105013729b4009859d125234f45884099820a28e451e85cd148101b608289e100da003a03ec641144247640164073a00e0682024c4130031010e03980210026273448f812b00fa2a3c0e280430042004c4e6891f02560122039c013139a247c039802080fb247c0098021139a04ac0398013139a0904024407382564402021c04307ad01267368a64808f1414772851f1b46193c039807d008e012413f40898176006203ec15521e501ee18982be80e339dc14191ac80db17342ce4063a262158202fc5c90ba202ba028c4a900310106020805f0042022402088911032004c02790d7009b105c00c404180820062006cc4f001a317a021c00d031d01060218013008201444e14041809a004c0a4804300a201047f08b0080a3052c5dd404d8086247400984ff118a01b47e3890a8087014402688ef0b42246409485a7122e029c02185a906d6246c84288d8809b013409580130a0a04f403884fb18fa0dac2d3832105fa018a038c04d0a0a30bc3c88a10809b004c8c98969009a01440098985073a16a403889c080f303ac05c4075819a033a038d07900f90136026809c80a332f4082805080db04ac097890a80a3004c4e1891d00a201d4531405180da0144038872d008501c6036805107560984592801313862db459385cd01cd01b6028806d164e2db40368b2714c601c42d28b1880e3255400987fb138501b6036804317fe0142036c9550026270c028806d163200ac592859b0766098c1098a6280db07dc7f98e6107662d345314051802632f4082805080cf3e6c00c40639536287a01fc8b7025e2c52013ca7114de17345364019802600fc65e80990032018c0138a7b155e019c1ca839d073227fc528807111f6071406d8a6a80cf009c53d8071189e23ea00cc03f004e169c2d0801915a1018e0138099132d014e1cc83b4804f009c03180790c92014c072856d007e16a486e8a672151018e02980e50ada01b41bc8a6700c6097c8c2806700f2014c500908514f9018e01380e500a615b45338379007e169c0318ff321be185a033c07900a601b41bc807b013629f48d48a5306260394029856d14ce01e43248679072a0394029856d14ce00fc32a833900f219241b58067043a0d5a04dc07b01ca014c2b6806d14ce) (ReplayFast.packedGroup 6 0x1644316840f0166029c0208303017a1bfc13590ad01b605d416240878c021a4c3e584550a2601040528f7701b5015e09c80cf0022010c86c80ac8023010432c80b1010e004406380ef004d0046009854d0cb2085c067815302720524008805715d60402063c0870162196402080c701df00d4077810d819a04cc06d40ef8a9a01f406ad0d103d100d62a68321064a0bec0f9807d02a200d406d40c7810e02c4009854d0cb2085c02b80c7026e04b40ad8aeb0205031e009854d0cb2085c063868b072a40a4095810701d2423486780d2818f015c02085130a5a142c22a8fd10b9244840a0812b020e058451190d6810f01040098005001e048c06f80270192021c28982d10516031c28540b18026010405880050172048c06f8027052d02c607780b1019e398406a812b205244841cb83950b92200c05a40d58f4a0ed2058c04102e60e0473080b104be07cc06a802681df04b469e80ae81ab054414e829905ce3272052cf770a1e05cc05940998b36026204ecff302c5026689181628123004c091403782ba3f82017c46717f9009e25d8091020d006e8be81428033166c0aa400182f232f40008037013a03bc00d839500320fa40e0811d032900660bc836704820f8c0e08018803702940778cbd0036027401b802102f2009c120879106420c94079862b0052169404c8678804f02940778cbd003605e4013802f06ce0352052c0ef197a02940bc919717ea0352077ccbd002600ae052811e803700ac04e8037197a05e400d84a7196203bc08680d302860c9423d81f311e600a2086c03719620614077c03701dd006e01b8cbd0042029404e810d06e60704015801302f2006c09d811d8f06034c04a8142821b00ac00981790a7e13dc08f87911fc2042204eccbd002602e40bc809d019a09040be409d82f239b201bccbd021a0274015827d07560e540098005006e009e0bc8e6d064203d4013862b0cf1027665e8001021a004c002803702f21e0c190832501aa0344079862f05f618ac0f980a90139043600980e5800a05e4396919701a9029665e8013021a001465e8001014a0d9c0c2851302f214bc1f48e6d072a03946338c8d01e5043665e80a506ce047408680bf8b4a010c0bc907b017d043665e811d0026043208ec51f002632f40b78087014a0d9c08e80d70c9604f4289867702f601b20b7ccbd000202941b3818502dd05ee65e801300ae006a0b7c513016a050c06980950a3e05e40798c8d072a3eb40ca413d8a3e004c65e80a506ce144c0b78395027a05bc1ca8cbd0086144c0bc8c8d20f603f20b7c0010a5e0fa20a7c087032904f606b8ddd023902965a18001197a00bc289801307ca0e5409e814f0cd208bc00980d7005a02940438c250cf601b4325816e827b32f400083e5072a144c0bc817b027a323407e80f70196025419f417b8a5e3fc209ec5231029006673680e901da30fc0664001802632f417282f10002029400c4001997a0b9400081790f0605e473683250b36010c014907b169a03a206ac0d5064100060008cbd02f6060417282f1014a04f40098cbd05ca0bc40528bff030606160bc87828307050c04a801a8303004c0bc80b917fe05f63c180b482f700041728cbd0026032409581071a7a465c074413d85ca03be65e80130033021c00d400182fa32f40b182e105e6004c0bc817b00561534077830d027a095c6c2800104b208cc5ae8c79003215c463d82c7190105ee1798cbd02aa18140b1817b0302058c17981791cda060c0738cd701e9060e0b182f302f209043c180d119ae03ca0c0c51305e60b2c0098cbd02f2185c07c8deb027a0e5412b8c7e82f70bcc1658cbd002605ea0beccbd05ca0bcc165801302c605ec021817d241a03f20bec043241a449c081417b81ae449c0074179997a004c019417781ae04cc0654171801e014409f416f8056047209dc0050275047e002811f0277021c09f811b009204ea0afd057008104ee00d8033027a1e9c1b98c54823f001409f81c1019202e408f847b027e012408d411f894e14fc27b8041023600cc82c40df800a032406f800f2052001406480df001e0b44043828b04be0e547dd80d707320e740908ff50239037e00280870172026c06b80df03220f5c0b6839507320e740af812081bf02e40e2804e800b02e41408085005a0484002812301be047c2d680410d2605cc0b18859023a196c8668687072a17241be837f027618bc3158574823f147c01640df817204fc2ce8041010a04840b9914d02350016020802d027e021409080b902e6046c32c914d0b3a1eac0a7802d023e04740428121000a196406f858d07d10066224801882bb13ec00c403d847a00f20acc7cb040d00763d1801c81bb0f7c06e40ef8a9a44e2017c013005d00960128b0a810b04fc042800d00821174077804321863b9401640ef820a04fc016809b001e021400680978b961e240204085805a1f2c00880ef02c500b6016800f02b21724042815d00724802042c085005a003c01b812301ae04841cc81590b9202e408d8041012e12ec1bf82ab0a21021600680850086046c60d801882b300b400780370246035c0ac8121073202e433c809710f10566016800f010a010c0ae81df02c62dd40ac8543066900b606b802d001a021455c8042805b010406b811b097600b40b740858b4a003c2cd816f01ae))) (q (q (ReplayFast.packedGroup 6 0x144c052402d813600b400340278022026c01390d70195009e017803106ea0044308808b006a04cc0138032806b426c020403385fe473c73b876d235a03ac0cc82a305ae332c0e540318b4a010c00880130136435c03180cd03ee0024022402f805e05240098123015a34f4067402f8136007e00480068023004c00f8123013600bc080800900220522017c013003e048c140802b815a033c69e8007029100a604d805301e1009e04d80cb019a007417f8070803f007c0138013013603c4059811b0fde001c06d40278026026c0048005003e03c406d87ef0165007e2d280c6803b398408683248023054c736400f813600447b783950082004c007801d05b604b2008c011001a010400f8043047e004c09f80270039007e00e8013003e04fc013c1271cd9007e0068097020900460088013000a004400f82810136015a00fc01301ca004600080110026026c09180c905a205c430d4011803a004c00880431cc202ec0fb80b08023026c008401d803a001c00e804101da004c09080db021a009c02484c6803b007400f80ed001a026c073804108ba1ed40b1859b232a010a00fd1970082026c01e800d003e117477285c91c021e2402f401f813604dc0438142803b0a0404d8013003a02140308056803b03b400981210082196406d84bb021a00d4885804280130024020401b8f06042a004c0030072006c189838b04be007c0b680370086002400682810b6a03dc09c91670bb2176c0098085026a04c409381452136063c0c983250096070c0e388e28037004c00f816d006e010c004800d010a00742a2813d1fbe363400d401f800600dc0218039198a29ac042838d05f60c8400ec03b02a601d40774009800600e413a800901820ba45c14009a402450401981d6800700ac00183131fa60074112801f0226016c004401f805600744e48225049200ac00e89c904ea000c88a822504960c4c047801f016e03fc13882392411007e015801d044a000c1898fd30232082c004401d8056000c13a82610126007400f8de30052027c5c182cb00dd00a60158003003e00741898fd30012046479a86df016d00261898fd304ea4454860808f0fae00246c58072803f0c4c7e98275222a023c08980550fae002432f807c803b00ac0018275222a023c00e801f0062028c062802e803b0c4c13a8261069601f43eb809f04ae2e0a001c02b04ea01ec25091a50052000c0b181590a9e00742e2836d07fa119a014c07b234a00ac13a8b83010201ec2508395005609d40098291010a18f42e085c9005219e402c80f0810301ec0158275044a272406e91a1108606ec12582491b8e02da03dc02b041e48043ee849f243200ce13a838b06360e3c060817e805700cc0068013005500ce03d800d002600dc0218545010a00cc07880ef009a432a019c085062602a43158033064101ee01b8043002602740424037806e01a6009802c806f01a40068037010201ec06540818b4a01a40068037010202841898339026641cc83b90d7060649d4317862b03e6012c20480a9126603ec0a5816302aa1ed42ba862d07e2020a050c12d01f241dc86b821303e610244998162810300dc034800d01e201ee1098104806f01a4006831d0b4a00ae015803680d30c742d2807b0056021403480d5057d01a601b800c80b304cc09e4037815e02b40789151021100ae002802902661e0c19080d1021602e4050800c805302d40964007800e1694021809b003200ac18e80370222016401d810900521064191862f0ac1016618e82fd00b201d407e80ef0821016618e810102a6104201bc007003202fc0154007800e0064068802b02b61e0a00cc00700560c7400c816102d6043a00cc02b000e090400c81070256040c2d280e28033001c0158019025a051c1dd802080331694053400781024674015831d006600640158325006e0204189866100560c740f981f700d2010c955854d02a2085c53a840900b2432c0b48006803300dc308802b063a0034019907b0086006419291330609031e0268042810300ac04080c7023a034c07e806b02010476063802b063a0474077813c823b00ac04080c7016a04740a0810921ee010a0a0c0990215047618e806b02a61e0a05ac0cb016a01ac06740c7810218447b78395010e034c814810a8103465c08e802b006e0104063800d064a07cc0fb804302a2102484d80b301020422063c11d018d04f63c180f2827705440214127828a04cc098411d80560c7401940ef82ee03c2063c02b018e02e631782fb0c5602e2063c321005502e617e80a901e500de0158161020e00dc010402b802600ac09180b9004200cc0e2814e814f41ec02140a58b12010a043c0130082021c05c813f0246001406f80c9004e144c168850d0b4636441bd816d0242003412f838f05be0e42043c041014a021c02140a585fa029405390730261029e0528fe303ee015c86d800c814b0bf40208013016602b4053814500ba3f8c190805702ce07cc0fc8127001a4a042a2845d20e2285c12f840f08f20a72043c0870f06004400680a5028a11743da8104814b04cc0988051009211da043c0af0026003c09681370092435a02bc0570022010c043809d82b602bc0ab90ca810f021c0988145028234f405080ec810f02c404380a5013902c609590d9020d02960fa81f903e616b404381630f7a) (ReplayFast.packedGroup 5 0x1e2022c2fd073a19241a0401584b60052021c2570029010612880148033006400a403d848a0052007c00f0029003600689148077013404540398a8644d43de84a70812300421680888007011c00140018002213201bcc2f000500d600080ac806700044c0403180022a0a017c001151900b60008874805700044c340298002262a013c001131d00860008872803f00044f7401d801a244200dc00d102d00663378002802b04a4001400d8006005400680092326284a00ac00d002a00240008003015a00941ce85a120f22c1200ac0030b52000c2d38b06801b004c001812906d60004056800d002a259c1ce8c4f009d003600180471372000c0238a1d0006011c00640158002000c05685a10b5245a403a80151092285450c87b9038a150c89a81950e0e3002008c001015a01d450a80671411003e1b58002801b0bf446783208013169c00140078b42000a002c5a9000700040088005011a001c008800502b639b4073800f0005001e0088005011a056c736800701cd0016004800d00560012006c005063a00240a9800d002239b40a48003047a006a004c005001e008400c800900390066010800f003e001400c90770195006601080051cc2007c0359077064a059400c80cc8043003c00f8005001a07cc010800703e60c740138d3d21ae03a4204815101c1009e06580cd11c204aa010c00f000a0024010811701950086002800f0012003400f813320e634f4865863101da1024885813a803f003c00f8005016600440788003020e0174014401f800a0c7406d802f001e03c2002c14d0122004c00280c90eb60714010400d801e0034009812302a6007c7368148801b00440168031003e0034013801300d9009e0928027073219f4289801301bd00360068131006a173401940359a7a03d2019c133064a00cc1cc839f01b241cc86b830324ea0c14317804b0b620fc43f080c31c4e1c0c804862b1f7a1ffc33b40338cf218ac839403181e20044018402d802200b407880318062036c009802f815a02cc3f7811a805b0044006802d0b9a00bc00f80d9019a004c0909073021a41dc86b83030c620c0401983050096103405e86190dfe01da019c4c7064218bc4d940318006001a017c011005a00bc0678d3d012100be0068399076e0102016c00d01f6032c01680f5195e03f469e8068805b03ec00180fd05a202541bd825f005a03cc846902922b6035a016c31320520e546d7839321aa035a014c0990085009e0098120802300bc009809b004e046c0088107001200a406d4011804e004c08d85a50086004479c4027805e0044009809b004e035c01681210732026c06b85a5023e)) (q (ReplayFast.packedGroup 4 0x42c2006c001000a0072000c01b00220004006401b803600460068023004a00d4004800f0ada00440134025802a45ac011400d801a0024012800f0046000c015915f1459003608a800c802b001400a815d003a00a408a802b8012000c4554029802a0574000c009001e19cc08a800120f10076004800f0046214c001802d116d0056002801d002a0036001800c802b00d400a80190012003c01c8027a10a284a011c023000e009c004804f02ba26bc05587bc804f008c03f815d009d008e00280070012003c0148027004625ac0179085138d008e003800f005202ac01589d30046002c6f5402b808200f402180150012009c00c84231a8e2ef46988d1505a20a940ec8efd0dd6388c3de8222805300240278003139e26e40ae804d098626e2013c003004e00140148007005644d40288032805b229c03a802c8047008c1ce80288017003c00585d1000a002400bca2914321644506400b802e004c2e88673001600144da815d136a00bc026815e805f002400289ca802f17742e885df005e005c1ce804500ca011a00bc035002e1744026805302ba012a029c4c9025e012e002802c805f43ac00bc009002e17440174017873a0f542ee804b00ca0d0c17e8783073a0f5c0cd8e6f2472005a025c2fd1ba500be002802e808f0d0c1eb83d50336) (q (ReplayFast.packedGroup 2 0x134005808b109d002e005800500ea008a005c02300022cb401d88ae800b001c01a80190002008c01b801f22be0082000c009001e00140008017004600340008015000a00240058b0715e204bc02484c8801700040028543001600d43cb80308017008c00280010a3a0054001800b162a00fc264400b8016) (ReplayFast.packedGroup 1 0x260024003800b000600045878b05000a008c00780751429002e001800f0046000400588a522be289a005c0230002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29451 : (runProg 6 (evenMask 217) (s29451,get4 s29451 0) p29451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h100 h106 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29451 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4638 u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z891 84),(R Z5450 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),Z6934,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2868⟩,⟨⟨Z194,(R (R Z4843 u76 76) u100 100),Z194,Z194⟩,⟨Z1076,(R Z5597 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z7136 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3255⟩,⟨⟨(R u71 Z369 71),(R (R Z5001 u78 78) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1244 57),(R (R Z5766 u106 106) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2264 u43 43) u48 48),Z7469,(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,Z3522⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5341 u102 102),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6788,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2646 116),Z7814,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4750 u76 76) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z5484 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1737,(R Z6995 u28 28),Z1737,Z1737⟩,Z2914⟩,⟨⟨(R Z294 u78 78),(R (R Z4881 u76 76) u109 109),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1129,(R (R Z5658 u100 100) u102 102),Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z7195,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3327⟩,⟨⟨(R u65 Z431 65),(R Z5046 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5831 u109 109),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u112 (R u107 Z2434 107) 112),(R Z7591 u28 28),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,Z3647⟩,⟨⟨(R u7 Z716 7),(R (R Z5363 u102 102) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1563,(R Z6840 u28 28),Z1563,Z1563⟩,(R u116 (R u84 Z2701 84) 116),Z4248⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4799 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5508,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1819,(R Z7058 u28 28),Z1819,Z1819⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z320 71),(R (R Z4940 u78 78) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R Z5686 u100 100) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z7273,Z2151,Z2151⟩,Z3386⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5245,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5872,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2507,Z7697,Z2507,Z2507⟩,Z3756⟩,⟨⟨Z758,(R Z5394 u109 109),Z758,Z758⟩,⟨Z1595,Z6864,Z1595,Z1595⟩,(R (R Z2767 u118 118) u125 125),Z4354⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4820 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,(R Z5563 u109 109),Z1028,Z1028⟩,⟨Z1893,(R Z7085 u28 28),Z1893,Z1893⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z337 7),(R Z4965 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),(R (R Z5712 u102 102) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2230 107),Z7334,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3469⟩,⟨⟨Z553,Z5312,Z553,Z553⟩,⟨Z1421,Z6740,Z1421,Z1421⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7754 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z3988 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5417,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1649,Z6895,Z1649,Z1649⟩,Z2848,(R Z4500 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4644 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R (R Z5454 u102 102) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,Z6939,Z1712,Z1712⟩,Z2874⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4847 u76 76) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5616 u106 106),Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z7147,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u1 Z389 1),(R (R Z5010 u78 78) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),(R Z5777 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2313,Z7508,Z2313,Z2313⟩,Z3547⟩,⟨⟨Z654,Z5348,Z654,Z654⟩,⟨Z1490,Z6798,Z1490,Z1490⟩,Z2652,(R (R Z4084 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4782 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,Z5496,Z943,Z943⟩,⟨(R (R Z1762 u100 100) u106 106),Z7012,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z304 7),(R Z4892 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R Z5662 u100 100) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,Z7204,Z2042,Z2042⟩,Z3355⟩,⟨⟨Z447,(R Z5052 u78 78),Z447,Z447⟩,⟨Z1317,(R Z5836 u109 109),Z1317,Z1317⟩,⟨(R u107 Z2446 107),(R Z7596 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R Z5371 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1579,(R Z6845 u28 28),Z1579,Z1579⟩,(R u116 (R u84 Z2710 84) 116),Z4263⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4803 u76 76) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1007 84),(R (R Z5521 u100 100) u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1825,Z7063,Z1825,Z1825⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z325 71),(R Z4947 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5697 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7293,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3413⟩,⟨⟨Z514,(R Z5256 u100 100),Z514,Z514⟩,⟨Z1373,Z6717,Z1373,Z1373⟩,⟨(R u57 Z2518 57),Z7713,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3824⟩,⟨⟨Z779,Z5404,Z779,Z779⟩,⟨Z1602,Z6874,Z1602,Z1602⟩,Z2825,Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4824 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z5578,Z1044,Z1044⟩,⟨(R (R Z1921 u102 102) u109 109),(R Z7097 u28 28),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z341 7),(R Z4978 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),(R (R Z5728 u102 102) u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2235 107),(R Z7413 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3473⟩,⟨⟨Z561,(R Z5319 u109 109),Z561,Z561⟩,⟨Z1427,Z6745,Z1427,Z1427⟩,⟨(R u116 Z2602 116),(R Z7767 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u65 Z851 65),Z5429,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6900,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2852,(R Z4507 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4736 u76 76) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),(R (R Z5465 u106 106) u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1720,Z6965,Z1720,Z1720⟩,Z2878⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4860 u76 76) u106 106) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z5642,Z1105,Z1105⟩,⟨(R u7 Z1997 7),Z7154,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317⟩,⟨⟨(R u65 Z415 65),(R (R Z5018 u78 78) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5784 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7530 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3610⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5352 u100 100) u102 102),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6813,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2658,(R Z4108 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4788 u76 76) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),Z5500,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1788,(R Z7043 u28 28),Z1788,Z1788⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z309 7),(R Z4899 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R (R Z5668 u100 100) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u48 48),(R Z7249 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3373⟩,⟨⟨Z458,Z5206,Z458,Z458⟩,⟨(R (R Z1337 u94 94) u122 122),Z5859,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u112 Z2485 112),Z7608,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3690⟩,⟨⟨(R u71 Z739 71),(R Z5377 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1585,Z6851,Z1585,Z1585⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4283 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4809 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5527 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1833,(R Z7072 u28 28),Z1833,Z1833⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z329 71),(R Z4952 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,(R Z5701 u100 100),Z1197,Z1197⟩,⟨(R u107 Z2220 107),Z7299,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3425⟩,⟨⟨(R Z519 u43 43),(R Z5266 u102 102),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1379,Z6724,Z1379,Z1379⟩,⟨(R u121 Z2547 121),(R Z7740 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3868⟩,⟨⟨(R u112 Z794 112),Z5408,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1606,Z6887,Z1606,Z1606⟩,Z2830,Z4467⟩⟩,⟨⟨⟨Z141,(R Z4832 u76 76),Z141,Z141⟩,⟨Z1053,Z5586,Z1053,Z1053⟩,⟨Z1928,Z7119,Z1928,Z1928⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u71 Z361 71),(R Z4989 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R Z5740 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2239 107),Z7437,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3500⟩,⟨⟨Z605,Z5324,Z605,Z605⟩,⟨(R u84 Z1438 84),Z6757,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2632,Z7775,Z2632,Z2632⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨Z859,Z5439,Z859,Z859⟩,⟨(R u1 Z1666 1),Z6906,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2856,(R Z4545 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4743 u76 76) u78 78) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,(R Z5470 u106 106),Z910,Z910⟩,⟨Z1729,(R Z6982 u28 28),Z1729,Z1729⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z269,(R (R Z4865 u76 76) u106 106),Z269,Z269⟩,⟨(R (R Z1124 u94 94) u118 118),Z5652,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u71 Z2013 71),Z7176,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3322⟩,⟨⟨(R u65 Z424 65),(R (R Z5031 u78 78) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5826 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2426 u43 43) u48 48),(R Z7578 u28 28),(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,Z3641⟩,⟨⟨(R u7 Z707 7),(R Z5359 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,Z6832,Z1557,Z1557⟩,(R u116 Z2694 116),Z4196⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4795 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),Z5504,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u107 Z1802 107),Z7049,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z316 7),(R Z4903 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R (R Z5681 u100 100) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z7257,Z2083,Z2083⟩,Z3380⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z5221,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1341,Z5866,Z1341,Z1341⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z7646 u28 28),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,Z3696⟩,⟨⟨(R u71 Z746 71),(R Z5381 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1590,Z6857,Z1590,Z1590⟩,Z2758,(R Z4328 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4813 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5539 u102 102),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1876,Z7077,Z1876,Z1876⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z4958 u78 78) u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1207 u20 20),(R Z5705 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2224 107),Z7320,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3443⟩,⟨⟨Z547,Z5302,Z547,Z547⟩,⟨Z1390,Z6732,Z1390,Z1390⟩,⟨Z2556,(R Z7744 u28 28),Z2556,Z2556⟩,(R Z3927 u100 100)⟩,⟨⟨(R u1 Z814 1),Z5413,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6891 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2839,(R (R Z4476 u100 100) u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4837 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1070,(R Z5592 u100 100),Z1070,Z1070⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7130 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z365 71),(R (R Z4996 u78 78) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1232,(R Z5750 u102 102),Z1232,Z1232⟩,⟨Z2256,(R Z7449 u28 28),Z2256,Z2256⟩,Z3506⟩,⟨⟨Z620,(R Z5330 u106 106),Z620,Z620⟩,⟨Z1464,Z6772,Z1464,Z1464⟩,⟨(R u116 Z2642 116),Z7798,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4042 u76 76)⟩,⟨⟨Z884,(R (R Z5444 u100 100) u106 106),Z884,Z884⟩,⟨(R u65 Z1694 65),Z6923,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2863,(R Z4583 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4639 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),(R Z5451 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),(R Z6936 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2869⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4844 u76 76) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5605 u102 102),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z7137,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3256⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5002 u78 78) u102 102) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R (R Z5767 u106 106) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z7491 u28 28),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,Z3524⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5342 u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1484,Z6789,Z1484,Z1484⟩,⟨(R u116 Z2647 116),Z7823,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4068 u78 78)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4772 u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z5485 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6996 u28 28),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R u116 Z2923 116)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4882 u76 76) u109 109),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u7 Z1132 7),(R (R Z5659 u100 100) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z7198,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3351⟩,⟨⟨Z436,(R Z5048 u78 78),Z436,Z436⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5832 u109 109),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u112 Z2435 112),(R Z7592 u28 28),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3649⟩,⟨⟨(R u7 Z719 7),(R Z5367 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1566,(R Z6841 u28 28),Z1566,Z1566⟩,(R u116 Z2703 116),Z4252⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4800 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),(R Z5511 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1820,Z7059,Z1820,Z1820⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4941 u78 78) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5693 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7275,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3388⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R (R Z5247 u100 100) u102 102),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6713,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 Z2509 57),Z7705,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3757⟩,⟨⟨Z761,(R Z5395 u109 109),Z761,Z761⟩,⟨Z1598,Z6865,Z1598,Z1598⟩,(R (R Z2769 u118 118) u125 125),Z4356⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4821 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5564 u109 109),Z1032,Z1032⟩,⟨Z1894,Z7086,Z1894,Z1894⟩,Z3071⟩,⟨⟨(R u7 Z338 7),(R Z4966 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1217,(R (R Z5714 u102 102) u106 106),Z1217,Z1217⟩,⟨(R u107 Z2232 107),(R Z7353 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3470⟩,⟨⟨Z555,(R Z5315 u100 100),Z555,Z555⟩,⟨(R u84 Z1422 84),Z6741,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7756 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z3992 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5419 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1653 u94 94),Z6896,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2849,(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4688,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z902 84),(R Z5459 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1714,Z6950,Z1714,Z1714⟩,Z2875⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4848 u76 76) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5630 u109 109),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z7148,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5013 u78 78) u106 106) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5778 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7513,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3548⟩,⟨⟨Z657,Z5349,Z657,Z657⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6808 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2655,(R (R Z4091 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4784 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z944 84),Z5497,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),Z7037,(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z305 7),(R Z4893 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5664 u100 100) u106 106) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u48 48),(R Z7217 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3357⟩,⟨⟨Z452,(R Z5054 u78 78),Z452,Z452⟩,⟨Z1322,(R Z5837 u109 109),Z1322,Z1322⟩,⟨(R u112 (R u110 Z2481 110) 112),Z7597,(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,Z3665⟩,⟨⟨(R u7 Z725 7),(R Z5372 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1580,(R Z6847 u28 28),Z1580,Z1580⟩,(R u116 (R Z2713 u100 100) 116),(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4805 u76 76) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1008 84),(R (R Z5522 u100 100) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1827,Z7067,Z1827,Z1827⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z326 71),(R Z4948 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R Z5698 u100 100),Z1182,Z1182⟩,⟨(R u107 Z2216 107),Z7295,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3415⟩,⟨⟨(R Z515 u43 43),(R Z5257 u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1374,Z6719,Z1374,Z1374⟩,⟨(R u121 Z2535 121),Z7723,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3825⟩,⟨⟨(R Z780 u48 48),Z5405,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1603,Z6884,Z1603,Z1603⟩,Z2826,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4825 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z5581,Z1046,Z1046⟩,⟨(R (R Z1922 u102 102) u109 109),Z7107,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z342 7),(R (R Z4979 u78 78) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R (R Z5729 u102 102) u109 109),Z1222,Z1222⟩,⟨(R u107 Z2236 107),Z7416,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3488⟩,⟨⟨Z564,Z5321,Z564,Z564⟩,⟨(R u84 Z1429 84),Z6749,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7769,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R u65 Z853 65),(R Z5433 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6901,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2853,(R Z4510 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4737 u76 76) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5467 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1723,Z6971,Z1723,Z1723⟩,Z2888⟩,⟨⟨Z247,(R (R Z4862 u76 76) u106 106),Z247,Z247⟩,⟨Z1108,Z5645,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z7155,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318⟩,⟨⟨(R u65 Z418 65),(R (R Z5019 u78 78) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R Z5786 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2401,Z7531,Z2401,Z2401⟩,Z3613⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5353 u100 100) u106 106),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1499 u125 125),Z6814,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2659,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4791 u76 76) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),Z5501,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1789 u43 43),Z7044,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z312 7),(R Z4900 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1148 7),(R (R Z5669 u100 100) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u112 Z2064 112),(R Z7251 u28 28),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3375⟩,⟨⟨Z459,Z5208,Z459,Z459⟩,⟨(R Z1338 u122 122),Z5860,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u112 Z2487 112),Z7613,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3691⟩,⟨⟨(R u71 Z740 71),(R Z5378 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1586,Z6852,Z1586,Z1586⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4308⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4810 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5528 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1836,Z7073,Z1836,Z1836⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z330 71),(R Z4953 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1202,(R Z5702 u100 100),Z1202,Z1202⟩,⟨(R u107 Z2221 107),Z7300,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3427⟩,⟨⟨(R u107 Z535 107),(R Z5275 u106 106),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1386,Z6725,Z1386,Z1386⟩,⟨(R u121 Z2548 121),(R Z7741 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3898 u78 78)⟩,⟨⟨(R u112 Z804 112),Z5409,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1614,Z6888,Z1614,Z1614⟩,Z2832,(R (R Z4469 u100 100) u102 102)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4833 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1054,(R (R Z5587 u100 100) u102 102),Z1054,Z1054⟩,⟨Z1931,Z7122,Z1931,Z1931⟩,Z3211⟩,⟨⟨(R u71 Z362 71),(R Z4990 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1226 84),(R Z5741 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2240 107),(R Z7444 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3501⟩,⟨⟨Z609,Z5325,Z609,Z609⟩,⟨(R Z1443 u76 76),Z6759,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7777,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨Z864,Z5441,Z864,Z864⟩,⟨(R u1 Z1672 1),Z6918,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2859,(R Z4548 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4745 u76 76) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R Z5471 u106 106),Z915,Z915⟩,⟨Z1730,Z6983,Z1730,Z1730⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z270,(R (R Z4866 u76 76) u106 106),Z270,Z270⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5653 u100 100) u102 102) u106 106),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z7179,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3323⟩,⟨⟨(R u65 Z427 65),(R (R Z5033 u78 78) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z5827 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2427 u43 43),(R Z7588 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3642⟩,⟨⟨(R u7 Z710 7),(R Z5360 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,Z6834,Z1558,Z1558⟩,(R u116 (R u84 Z2696 84) 116),(R Z4205 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4796 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),Z5505,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u107 Z1805 107),Z7054,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z4926 u78 78) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R (R Z5682 u100 100) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z7262,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3382⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z5233,(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1352,Z5868,Z1352,Z1352⟩,⟨(R u112 (R u110 Z2495 110) 112),(R Z7647 u28 28),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,Z3729⟩,⟨⟨(R u71 Z748 71),(R Z5391 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1591,Z6858,Z1591,Z1591⟩,Z2761,(R Z4332 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4814 u76 76) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5540 u102 102),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1877,Z7078,Z1877,Z1877⟩,(R u121 Z3057 121)⟩,⟨⟨Z334,(R Z4961 u78 78),Z334,Z334⟩,⟨(R u84 Z1209 84),(R Z5706 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2225 107),(R Z7322 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3445⟩,⟨⟨Z548,Z5305,Z548,Z548⟩,⟨Z1391,Z6733,Z1391,Z1391⟩,⟨Z2560,(R Z7747 u28 28),Z2560,Z2560⟩,(R Z3931 u102 102)⟩,⟨⟨(R u1 Z817 1),Z5414,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1637,Z6892,Z1637,Z1637⟩,Z2840,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4838 u76 76) u100 100) u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1072,(R Z5593 u100 100),Z1072,Z1072⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7132 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z366 71),(R (R Z4997 u78 78) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5752 u102 102),Z1235,Z1235⟩,⟨Z2257,Z7454,Z2257,Z2257⟩,Z3517⟩,⟨⟨Z621,Z5334,Z621,Z621⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6783 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2643 116),Z7799,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4044 u76 76)⟩,⟨⟨(R Z885 u20 20),(R (R Z5446 u100 100) u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),Z6924,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2864,(R Z4584 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4640 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),(R Z5452 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),Z6937,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2872⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4845 u76 76) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5606 u102 102),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z7140,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3257⟩,⟨⟨Z386,(R (R Z5008 u78 78) u102 102),Z386,Z386⟩,⟨(R u57 Z1248 57),(R Z5774 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z7502 u28 28),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3545⟩,⟨⟨(R Z651 u109 109),(R Z5344 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1485,Z6794,Z1485,Z1485⟩,(R u116 Z2649 116),(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4773 u76 76) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R Z5486 u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z7000 u28 28),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4889 u76 76),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5660 u100 100) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z7199,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3352⟩,⟨⟨Z440,(R Z5049 u78 78),Z440,Z440⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5833 u109 109),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u112 Z2437 112),(R Z7593 u28 28),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3651⟩,⟨⟨(R u7 Z720 7),(R Z5368 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,(R Z6843 u28 28),Z1574,Z1574⟩,(R u116 (R u84 Z2705 84) 116),Z4256⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4801 u76 76) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5515,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1822,Z7060,Z1822,Z1822⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4944 u78 78) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5694 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7283,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3390⟩,⟨⟨Z493,(R (R Z5248 u100 100) u106 106),Z493,Z493⟩,⟨Z1370,Z6715,Z1370,Z1370⟩,⟨(R u57 Z2512 57),Z7707,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3822⟩,⟨⟨Z770,(R Z5396 u109 109),Z770,Z770⟩,⟨Z1600,Z6866,Z1600,Z1600⟩,(R (R Z2770 u118 118) u125 125),Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4822 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,Z5575,Z1038,Z1038⟩,⟨Z1897,Z7089,Z1897,Z1897⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z339 7),(R (R Z4969 u78 78) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),(R (R Z5715 u102 102) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2233 107),Z7367,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3471⟩,⟨⟨Z557,(R Z5316 u102 102),Z557,Z557⟩,⟨Z1424,Z6743,Z1424,Z1424⟩,⟨(R u116 Z2589 116),(R Z7759 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z3996 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5421 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6897,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2850,(R Z4505 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),(R Z5461 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1717,Z6955,Z1717,Z1717⟩,Z2876⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4849 u76 76) u102 102) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5640,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),Z7149,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u1 Z396 1),(R (R Z5015 u78 78) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),(R Z5781 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7518,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3550⟩,⟨⟨Z663,Z5350,Z663,Z663⟩,⟨(R (R Z1496 u94 94) u125 125),Z6810,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2656,(R Z4100 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4785 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z945 84),Z5498,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1765,Z7038,Z1765,Z1765⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z306 7),(R Z4896 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z5666 u100 100) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,Z7227,Z2053,Z2053⟩,Z3359⟩,⟨⟨Z453,(R Z5056 u78 78),Z453,Z453⟩,⟨Z1328,Z5856,Z1328,Z1328⟩,⟨(R u112 (R u110 Z2482 110) 112),Z7605,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,Z3670⟩,⟨⟨(R u71 Z733 71),(R (R Z5374 u106 106) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1583,Z6848,Z1583,Z1583⟩,Z2719,(R Z4272 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4807 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5524 u100 100) u109 109),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1829,Z7068,Z1829,Z1829⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z327 71),(R Z4950 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,(R Z5699 u100 100),Z1184,Z1184⟩,⟨(R u107 Z2217 107),(R Z7297 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3422⟩,⟨⟨(R Z517 u43 43),(R (R Z5258 u102 102) u106 106),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1375,Z6720,Z1375,Z1375⟩,⟨(R u121 Z2538 121),(R Z7735 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3854⟩,⟨⟨(R Z782 u48 48),Z5406,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1604,Z6885,Z1604,Z1604⟩,Z2827,(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4826 u76 76) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z5582,Z1049,Z1049⟩,⟨(R Z1923 u109 109),Z7109,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z343 7),(R (R Z4981 u78 78) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,(R (R Z5730 u102 102) u109 109),Z1223,Z1223⟩,⟨(R u107 Z2237 107),Z7418,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3489⟩,⟨⟨Z599,Z5322,Z599,Z599⟩,⟨(R u84 Z1431 84),(R Z6754 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2613,Z7771,Z2613,Z2613⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u65 Z854 65),Z5437,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z6903,Z1659,Z1659⟩,Z2854,(R Z4512 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4739 u76 76) u78 78) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,(R Z5468 u106 106),Z907,Z907⟩,⟨Z1724,(R Z6972 u28 28),Z1724,Z1724⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z267,(R (R Z4863 u76 76) u106 106),Z267,Z267⟩,⟨Z1114,Z5648,Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z7158,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3319⟩,⟨⟨(R u65 Z421 65),(R (R Z5020 u78 78) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5787 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2423 u43 43) u48 48),Z7542,(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3632⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5357 u100 100),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1553,Z6818,Z1553,Z1553⟩,Z2665,(R Z4120 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4793 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z952 84),Z5502,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1790 u43 43),Z7045,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z314 7),(R Z4901 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R Z5670 u100 100) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u112 Z2076 112),(R Z7252 u28 28),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3376⟩,⟨⟨Z462,Z5217,Z462,Z462⟩,⟨(R (R Z1339 u94 94) u122 122),Z5862,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u112 Z2489 112),Z7623,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3692⟩,⟨⟨(R u71 Z742 71),(R Z5379 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1588,Z6855,Z1588,Z1588⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4316⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4811 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),(R Z5530 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,Z7074,Z1871,Z1871⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4954 u78 78) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1203 u20 20),(R Z5703 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2222 107),Z7304,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3428⟩,⟨⟨(R u107 Z538 107),(R Z5290 u109 109),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1388,Z6726,Z1388,Z1388⟩,⟨(R u121 Z2550 121),(R Z7742 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3914⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5410,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6889,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2836,(R (R Z4471 u100 100) u102 102)⟩⟩,⟨⟨⟨Z163,(R Z4835 u76 76),Z163,Z163⟩,⟨Z1058,(R (R Z5588 u100 100) u106 106),Z1058,Z1058⟩,⟨Z1937,(R Z7128 u28 28),Z1937,Z1937⟩,Z3231⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4991 u78 78) u100 100) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),(R Z5744 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2241 107),(R Z7445 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3503⟩,⟨⟨Z615,(R Z5328 u100 100),Z615,Z615⟩,⟨Z1447,Z6760,Z1447,Z1447⟩,⟨(R (R Z2635 u52 52) u179 179),Z7778,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R Z4030 u76 76)⟩,⟨⟨Z873,Z5442,Z873,Z873⟩,⟨(R u65 Z1689 65),Z6920,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2860,(R (R Z4559 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4746 u76 76) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5472 u106 106),Z917,Z917⟩,⟨Z1732,Z6988,Z1732,Z1732⟩,(R u116 Z2910 116)⟩,⟨⟨Z271,(R (R Z4867 u76 76) u106 106),Z271,Z271⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5655 u100 100) u102 102) u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2018 71),Z7185,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3325⟩,⟨⟨(R u65 Z428 65),(R (R Z5034 u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5829 u109 109),Z1288,Z1288⟩,⟨(R u112 (R u107 Z2432 107) 112),(R Z7589 u28 28),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,Z3644⟩,⟨⟨(R u7 Z713 7),(R Z5361 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1560,Z6835,Z1560,Z1560⟩,(R u116 Z2697 116),(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4797 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5506,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u107 Z1808 107),Z7056,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z318 71),(R Z4935 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5683 u100 100) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7265,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3384⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),Z5234,(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1358,Z5869,Z1358,Z1358⟩,⟨(R u112 Z2498 112),(R Z7649 u28 28),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3750⟩,⟨⟨(R u71 Z749 71),(R Z5392 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1592,Z6859,Z1592,Z1592⟩,Z2764,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4815 u76 76) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1017 84),(R Z5549 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1879,Z7083,Z1879,Z1879⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z335 7),(R Z4962 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1210,(R Z5707 u100 100),Z1210,Z1210⟩,⟨(R u107 Z2226 107),Z7332,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3446⟩,⟨⟨Z550,Z5308,Z550,Z550⟩,⟨Z1392,(R Z6738 u28 28),Z1392,Z1392⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7749 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z3976 u76 76) u78 78)⟩,⟨⟨(R u1 Z823 1),Z5415,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1638,Z6893,Z1638,Z1638⟩,Z2842,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4839 u76 76) u100 100) u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1073,(R Z5594 u100 100),Z1073,Z1073⟩,⟨Z1977,(R Z7133 u28 28),Z1977,Z1977⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z367 71),(R (R Z4999 u78 78) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R (R Z5763 u106 106) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,Z7461,Z2258,Z2258⟩,Z3519⟩,⟨⟨Z625,Z5338,Z625,Z625⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6785,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2644 116),Z7804,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4056 u78 78)⟩,⟨⟨(R Z887 u20 20),(R Z5448 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),Z6925,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2865,(R Z4636 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4643 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,(R Z5453 u100 100),Z899,Z899⟩,⟨Z1706,Z6938,Z1706,Z1706⟩,Z2873⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4846 u76 76) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5615 u106 106),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z7145,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z387,(R (R Z5009 u78 78) u102 102),Z387,Z387⟩,⟨(R u57 Z1253 57),(R Z5776 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2310,Z7503,Z2310,Z2310⟩,Z3546⟩,⟨⟨Z653,Z5347,Z653,Z653⟩,⟨Z1487,Z6795,Z1487,Z1487⟩,Z2651,(R (R Z4083 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4774 u76 76) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),Z5494,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7001,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u57 Z2939 57)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4891 u76 76),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5661 u100 100) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z7203,Z2030,Z2030⟩,Z3353⟩,⟨⟨Z446,(R Z5051 u78 78),Z446,Z446⟩,⟨Z1316,(R Z5835 u109 109),Z1316,Z1316⟩,⟨(R u107 Z2444 107),(R Z7594 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3661⟩,⟨⟨(R u7 Z722 7),(R Z5369 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1578,(R Z6844 u28 28),Z1578,Z1578⟩,(R u116 (R u84 Z2707 84) 116),Z4260⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4802 u76 76) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5519,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1823,Z7061,Z1823,Z1823⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z324 71),(R Z4946 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5696 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7287,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3412⟩,⟨⟨Z499,(R Z5253 u100 100),Z499,Z499⟩,⟨Z1372,Z6716,Z1372,Z1372⟩,⟨(R u57 Z2515 57),Z7708,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3823⟩,⟨⟨Z772,Z5403,Z772,Z772⟩,⟨Z1601,Z6869,Z1601,Z1601⟩,(R Z2771 u125 125),Z4413⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4823 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z5576,Z1041,Z1041⟩,⟨(R (R Z1919 u102 102) u109 109),Z7095,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z340 7),(R Z4977 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),(R (R Z5716 u102 102) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2234 107),Z7404,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3472⟩,⟨⟨Z559,(R Z5317 u106 106),Z559,Z559⟩,⟨(R u84 Z1425 84),Z6744,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2596,(R Z7762 u28 28),Z2596,Z2596⟩,(R Z3997 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5425,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6898,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2851,(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4729,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R Z5462 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1718,(R Z6961 u28 28),Z1718,Z1718⟩,Z2877⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4857 u76 76) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z5641,Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z7153,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u1 Z398 1),(R (R Z5016 u78 78) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5782 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7525 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3609⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5351,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6811,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2657,(R Z4104 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4787 u76 76) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),Z5499,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1787 u43 43),Z7041,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z308 7),(R Z4897 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R (R Z5667 u100 100) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u48 48),(R Z7248 u28 28),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3372⟩,⟨⟨Z456,(R Z5196 u100 100),Z456,Z456⟩,⟨(R (R Z1336 u94 94) u122 122),Z5858,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u112 (R u110 Z2484 110) 112),Z7607,(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,Z3689⟩,⟨⟨(R u71 Z736 71),(R Z5376 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1584,Z6849,Z1584,Z1584⟩,Z2735,(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4808 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1010 84),(R Z5526 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1831,Z7070,Z1831,Z1831⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z328 71),(R Z4951 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1191,(R Z5700 u100 100),Z1191,Z1191⟩,⟨(R u107 Z2219 107),Z7298,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3424⟩,⟨⟨(R Z518 u43 43),(R (R Z5260 u102 102) u109 109),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1377,Z6723,Z1377,Z1377⟩,⟨(R u121 Z2544 121),(R Z7738 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3866⟩,⟨⟨(R Z783 u48 48),Z5407,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1605,Z6886,Z1605,Z1605⟩,Z2828,Z4464⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4828 u76 76) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z5584,Z1051,Z1051⟩,⟨Z1925,Z7112,Z1925,Z1925⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z344 7),(R (R Z4983 u78 78) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,(R (R Z5731 u102 102) u109 109),Z1224,Z1224⟩,⟨(R u107 Z2238 107),Z7427,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3498⟩,⟨⟨Z602,Z5323,Z602,Z602⟩,⟨(R u84 Z1435 84),Z6756,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2630,Z7772,Z2630,Z2630⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R u65 Z856 65),Z5438,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z6905,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2855,(R Z4542 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4741 u76 76) u78 78) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R Z5469 u106 106),Z908,Z908⟩,⟨Z1726,Z6978,Z1726,Z1726⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z268,(R (R Z4864 u76 76) u106 106),Z268,Z268⟩,⟨(R Z1123 u94 94),Z5650,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2012 71),Z7164,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3321⟩,⟨⟨(R u65 Z422 65),(R (R Z5030 u78 78) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5788 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2425 u48 48),(R Z7568 u28 28),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3633⟩,⟨⟨Z705,(R Z5358 u100 100),Z705,Z705⟩,⟨Z1554,Z6831,Z1554,Z1554⟩,(R u116 Z2693 116),Z4192⟩⟩,⟨⟨⟨Z35,(R Z4794 u76 76),Z35,Z35⟩,⟨Z969,Z5503,Z969,Z969⟩,⟨(R Z1791 u43 43),Z7046,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z315 7),(R Z4902 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R (R Z5671 u100 100) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7253 u28 28),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3378⟩,⟨⟨Z464,Z5220,Z464,Z464⟩,⟨(R (R Z1340 u94 94) u122 122),Z5864,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u112 (R u110 Z2491 110) 112),Z7639,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,Z3694⟩,⟨⟨(R u71 Z745 71),(R Z5380 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1589,Z6856,Z1589,Z1589⟩,Z2757,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4812 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5531 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1874,Z7075,Z1874,Z1874⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z4956 u78 78) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1205 u20 20),(R Z5704 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2223 107),Z7308,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3430⟩,⟨⟨(R Z540 u76 76),Z5301,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1389,Z6731,Z1389,Z1389⟩,⟨(R u121 Z2551 121),(R Z7743 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3915⟩,⟨⟨Z811,Z5412,Z811,Z811⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6890,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2838,(R (R Z4474 u100 100) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4836 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1067,(R (R Z5590 u100 100) u109 109),Z1067,Z1067⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7129 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4992 u78 78) u100 100) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1228,(R Z5745 u102 102),Z1228,Z1228⟩,⟨Z2242,(R Z7446 u28 28),Z2242,Z2242⟩,Z3505⟩,⟨⟨Z618,(R Z5329 u102 102),Z618,Z618⟩,⟨Z1461,Z6764,Z1461,Z1461⟩,⟨(R u116 Z2640 116),Z7790,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4036 u76 76)⟩,⟨⟨Z882,(R (R Z5443 u100 100) u102 102),Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z6922 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2862,(R Z4581 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4749 u76 76) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R Z5482 u109 109),Z935,Z935⟩,⟨Z1734,(R Z6993 u28 28),Z1734,Z1734⟩,(R u116 Z2911 116)⟩,⟨⟨Z285,(R (R Z4877 u76 76) u109 109),Z285,Z285⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5657 u100 100) u102 102),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),(R Z7192 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3326⟩,⟨⟨(R u65 Z430 65),(R Z5045 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5830 u109 109),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u112 (R u107 Z2433 107) 112),(R Z7590 u28 28),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,Z3645⟩,⟨⟨(R u7 Z714 7),(R Z5362 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1562,(R Z6839 u28 28),Z1562,Z1562⟩,(R u116 (R u84 Z2699 84) 116),(R Z4224 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4798 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1001 84),Z5507,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1814 u100 100),Z7057,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z319 71),(R Z4937 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R (R Z5685 u100 100) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7267,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3385⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5235 u100 100),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1359,Z5871,Z1359,Z1359⟩,⟨(R (R u112 Z2505 112) u128 128),Z7659,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,Z3754⟩,⟨⟨(R u71 Z751 71),(R Z5393 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1594,Z6862,Z1594,Z1594⟩,(R (R Z2766 u118 118) u125 125),Z4352⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4816 u76 76) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5550 u106 106),Z1023,Z1023⟩,⟨Z1885,Z7084,Z1885,Z1885⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z336 7),(R Z4964 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,(R (R (R Z5709 u102 102) u106 106) u109 109),Z1212,Z1212⟩,⟨(R u107 Z2228 107),(R Z7333 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3449⟩,⟨⟨Z551,Z5310,Z551,Z551⟩,⟨Z1393,Z6739,Z1393,Z1393⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7750 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5416,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1640,Z6894,Z1640,Z1640⟩,Z2843,(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4841 u76 76) u100 100) u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R Z5596 u100 100),Z1075,Z1075⟩,⟨(R u7 Z1981 7),(R Z7134 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3254⟩,⟨⟨(R u71 Z368 71),(R (R Z5000 u78 78) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R (R Z5765 u106 106) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2262,Z7463,Z2262,Z2262⟩,Z3521⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5340 u100 100),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6786,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2645 116),Z7808,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4060 u78 78)⟩,⟨⟨(R Z888 u20 20),(R Z5449 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1700 65),Z6932,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2866,(R Z4637 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29451 ok29451)
