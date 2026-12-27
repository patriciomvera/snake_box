import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s25749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855211858086892765208) (lf 57349) (lf 57349)) (node (lf 15369281699) (lf 963870381587398710) (lf 15369281699) (lf 15369281699)) (node (lf 62127843434569) (lf 1130488178797658132) (lf 62127843434569) (lf 62127843434569)) (lf 3187075)) (node (node (lf 42334217805837) (lf 810733700471226396) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 1080992560946430010) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1826911) (lf 1130517866820010022) (lf 1826911) (lf 1826911)) (lf 3260715)) (node (node (lf 46732801155093) (lf 8855473069064303984668) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578646) (lf 1008923970718318668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711999717) (lf 122054918258696) (lf 16711999717) (lf 16711999717)) (lf 3441003)) (node (node (lf 1946378261) (lf 98961147248692) (lf 1946378261) (lf 1946378261)) (node (lf 14161633475) (lf 1053967664244621402) (lf 14161633475) (lf 14161633475)) (node (lf 17248952529) (lf 7453250302382673575962) (lf 17248952529) (lf 17248952529)) (lf 864791188308672519))) (node (node (node (lf 1597579) (lf 8855256894083166552088) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 100064014532662) (lf 15503581351) (lf 15503581351)) (node (lf 5704933443) (lf 1130496975025029142) (lf 5704933443) (lf 5704933443)) (lf 3227913)) (node (node (lf 1433745) (lf 8855256896282189807644) (lf 1433745) (lf 1433745)) (node (lf 62126769446929) (lf 1008911876090396736) (lf 62126769446929) (lf 62126769446929)) (node (lf 14967029966) (lf 1130514568956166192) (lf 14967029966) (lf 14967029966)) (lf 3391803)) (node (node (lf 810731505810817156) (lf 94563637608492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414162721943142426) (lf 1035953265466703948) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407546245347) (lf 93467883945996) (lf 131407546245347) (lf 131407546245347)) (lf 3252619)) (node (node (lf 846764701413179532) (lf 1026919677798449204) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15503909059) (lf 8855473108646722584676) (lf 15503909059) (lf 15503909059)) (node (lf 1859763) (lf 130852622024736) (lf 1859763) (lf 1859763)) (lf 5100863499))) (node (node (node (lf 9463472261) (lf 83568924131352) (lf 9463472261) (lf 9463472261)) (node (lf 10994520700901422022666) (lf 1026926274868150330) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1761491) (lf 16845586458) (lf 1761491) (lf 1761491)) (lf 3178773)) (node (node (lf 5436219409) (lf 85770363273244) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 1053947874377547840) (lf 132504104607889) (lf 132504104607889)) (node (lf 6778806339) (lf 1130511271360757822) (lf 6778806339) (lf 6778806339)) (lf 3408201)) (node (node (lf 18143619768341) (lf 1080958476085723180) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732696719070832541726) (lf 117656200593492) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 62129856929895) (lf 7453205263087864905748) (lf 62129856929895) (lf 62129856929895)) (lf 83567984181259)) (node (node (lf 87046200935750735069642768) (lf 98964502904884) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385788735498) (lf 1130488177992351752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130743) (lf 107763280150566) (lf 16712130743) (lf 16712130743)) (lf 9328869460))) (node (node (node (lf 9740205138888510980100) (lf 8855464059666025971736) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510458380) (lf 128649974677562) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107586635) (lf 1130534359092019232) (lf 6107586635) (lf 6107586635)) (lf 3178785)) (node (node (lf 5570224147) (lf 1080949679992766492) (lf 5570224147) (lf 5570224147)) (node (lf 29140480991253) (lf 128649974726728) (lf 29140480991253) (lf 29140480991253)) (node (lf 195719848296484) (lf 81372987424776) (lf 195719848296484) (lf 195719848296484)) (lf 3195229)) (node (node (lf 32437673631771) (lf 8634103141776224976940) (lf 32437673631771) (lf 32437673631771)) (node (lf 1153027620231151792) (lf 125352782102612) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407411994799) (lf 91269531746326) (lf 131407411994799) (lf 131407411994799)) (lf 819749693805658119)) (node (node (lf 2886000675) (lf 1035927976698921014) (lf 2886000675) (lf 2886000675)) (node (lf 6375989323) (lf 1130484879725854732) (lf 6375989323) (lf 6375989323)) (node (lf 2105533) (lf 107764890763326) (lf 2105533) (lf 2105533)) (lf 1080990361923141639)))) (node (node (node (node (lf 286727) (lf 810731501447970840) (lf 286727) (lf 286727)) (node (lf 12148056197) (lf 1035927976699068470) (lf 12148056197) (lf 12148056197)) (node (lf 62128917192781) (lf 1130500273425743892) (lf 62128917192781) (lf 62128917192781)) (lf 3252619)) (node (node (lf 81000834017453136398098442) (lf 8855247889082935050268) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 105558217130048) (lf 16040468655) (lf 16040468655)) (node (lf 69825498701855) (lf 16443064362) (lf 69825498701855) (lf 69825498701855)) (lf 3211569)) (node (node (lf 83418980732527781374738436) (lf 1080949680932519964) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642742935) (lf 125351037190220) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040039) (lf 7010429357724455305228) (lf 2040039) (lf 2040039)) (lf 3309935)) (node (node (lf 88521223397525) (lf 1035926877187293236) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021443) (lf 1080990361923141722) (lf 55531042021443) (lf 55531042021443)) (node (lf 811091) (lf 114359544709146) (lf 811091) (lf 811091)) (lf 1026920777309929479))) (node (node (node (lf 873787397950750852) (lf 83568521330712) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11208532105) (lf 100064014581814) (lf 11208532105) (lf 11208532105)) (node (lf 102157552558725185994768402) (lf 1130507970141470742) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3178765)) (node (node (lf 1695919) (lf 963856087936090140) (lf 1695919) (lf 1695919)) (node (lf 1369155863667154960) (lf 1080969471202066496) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 6510223393) (lf 1130534360165761072) (lf 6510223393) (lf 6510223393)) (lf 3211583)) (node (node (lf 47832447000599) (lf 1080958476085575724) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 1053968763756265548) (lf 12685058221) (lf 12685058221)) (node (lf 9224444023324234498250) (lf 111060070252556) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3449251)) (node (node (lf 6375612447) (lf 1026919677798481972) (lf 6375612447) (lf 6375612447)) (node (lf 15436792002) (lf 1080989263351119972) (lf 15436792002) (lf 15436792002)) (node (lf 2007269) (lf 96768029491236) (lf 2007269) (lf 2007269)) (lf 9328820300))) (node (node (node (lf 10000375941) (lf 1080947480969445400) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 5637767226) (lf 129204361732267) (lf 129204361732267)) (node (lf 1761431) (lf 1130517866014703642) (lf 1761431) (lf 1761431)) (lf 3162391)) (node (node (lf 14026940557) (lf 1026906483658948636) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 6040420424) (lf 3959857203) (lf 3959857203)) (node (lf 15369789635) (lf 1130534361105285182) (lf 15369789635) (lf 15369789635)) (lf 3244363)) (node (node (lf 88520954929301) (lf 1026915279752036396) (lf 88520954929301) (lf 88520954929301)) (node (lf 12886466734) (lf 128649974726740) (lf 12886466734) (lf 12886466734)) (node (lf 62129856897103) (lf 96766955749396) (lf 62129856897103) (lf 62129856897103)) (lf 85771235573788)) (node (node (lf 123705863938201) (lf 1116991671688183860) (lf 123705863938201) (lf 123705863938201)) (node (lf 1053955576127045770) (lf 1103478674856214536) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2039929) (lf 130853024677926) (lf 2039929) (lf 2039929)) (lf 125351037141003))) (node (node (node (lf 10268778629) (lf 6715389547731715719196) (lf 10268778629) (lf 10268778629)) (node (lf 103915460059301) (lf 125351037190202) (lf 103915460059301) (lf 103915460059301)) (node (lf 50033349713947) (lf 16845668388) (lf 50033349713947) (lf 50033349713947)) (lf 3178789)) (node (node (lf 10403094675) (lf 8412679153700431380508) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 126452293746760) (lf 169328347742228) (lf 169328347742228)) (node (lf 1892455) (lf 84671522357256) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 8855491092258906521644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620096835744) (lf 1080992560946430036) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1080995317913600174) (lf 114359276273686) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 94563637493771)) (node (node (lf 11476983971) (lf 100064014319670) (lf 11476983971) (lf 11476983971)) (node (lf 1712335) (lf 1130493675819008012) (lf 1712335) (lf 1712335)) (node (lf 1153058959936815292) (lf 130854635290686) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 702645109585575960)))) (node (node (node (node (lf 548883) (lf 9150395792063801491480) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 100064014467126) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461298487312) (lf 1130514567077117972) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3350935)) (node (node (lf 702640716170477700) (lf 819740898920677404) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226791) (lf 105559156686912) (lf 12819226791) (lf 12819226791)) (node (lf 69825364418591) (lf 1130514568553513002) (lf 69825364418591) (lf 69825364418591)) (lf 3375413)) (node (node (lf 99516339626131) (lf 810742499382820908) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986125593821334) (lf 136347495645260) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136355549855972) (lf 7010456379322219577356) (lf 136355549855972) (lf 136355549855972)) (lf 3457393)) (node (node (lf 88521223348365) (lf 864790090139303988) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 128651317035098) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023669) (lf 8191264180520473935898) (lf 2023669) (lf 2023669)) (lf 9328754746))) (node (node (node (lf 2483101701) (lf 83571339903000) (lf 2483101701) (lf 2483101701)) (node (lf 1368201) (lf 8855473083357955145782) (lf 1368201) (lf 1368201)) (node (lf 5704933445) (lf 1130517865746268182) (lf 5704933445) (lf 5704933445)) (lf 3293453)) (node (node (lf 2214731789) (lf 864776895999770652) (lf 2214731789) (lf 2214731789)) (node (lf 16174686383) (lf 1053947873035239488) (lf 16174686383) (lf 16174686383)) (node (lf 17248821457) (lf 16443326538) (lf 17248821457) (lf 17248821457)) (lf 3375425)) (node (node (lf 118209782161559) (lf 864785692495446060) (lf 118209782161559) (lf 118209782161559)) (node (lf 35738356244535) (lf 1117021358502264908) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224444022773874507946) (lf 7453340366678639755276) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3219847)) (node (node (lf 4228112407) (lf 98964502839348) (lf 4228112407) (lf 4228112407)) (node (lf 180324806459400) (lf 9150666053121420951658) (lf 180324806459400) (lf 180324806459400)) (node (lf 8121147479) (lf 130852890460196) (lf 8121147479) (lf 8121147479)) (lf 125351037075463))) (node (node (node (lf 13221666949) (lf 1035911484024717336) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 128649974612026) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16711868569) (lf 1130496975696117792) (lf 16711868569) (lf 16711868569)) (lf 3293463)) (node (node (lf 11879587985) (lf 1116978477548535836) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 8456339528) (lf 3959840803) (lf 3959840803)) (node (lf 15504007331) (lf 1130525565817438282) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 10805780631) (lf 94566456393772) (lf 10805780631) (lf 10805780631)) (node (lf 35738356162593) (lf 1026943867054456916) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438291535) (lf 114359142055956) (lf 69826438291535) (lf 69826438291535)) (lf 85771235721244)) (node (node (lf 123708011454609) (lf 1035926878798266420) (lf 123708011454609) (lf 123708011454609)) (node (lf 42336231399437) (lf 1130507969201946632) (lf 42336231399437) (lf 42336231399437)) (node (lf 3080313) (lf 114360618450986) (lf 3080313) (lf 3080313)) (lf 136347495596043))) (node (node (node (lf 352267) (lf 774704903452196892) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 8456454202) (lf 130304007577741) (lf 130304007577741)) (node (lf 745501) (lf 1130525563267301412) (lf 745501) (lf 745501)) (lf 3162407)) (node (node (lf 12013723795) (lf 85770363420700) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574692) (lf 123151745450060) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 13208400242012121219110) (lf 90169080578056) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381)) (node (node (lf 10470252682) (lf 7084369478396991160372) (lf 10470252682) (lf 10470252682)) (node (lf 11880144581317376901187) (lf 1008923972731666518) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 62129856716849) (lf 7674755344256643710998) (lf 62129856716849) (lf 62129856716849)) (lf 1053936880133685292)) (node (node (lf 55528894275619) (lf 8412580088802280210486) (lf 55528894275619) (lf 55528894275619)) (node (lf 14966972619) (lf 16442818572) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563509310) (lf 130855037943876) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 8486204919017992585240)))) (node (node (node (node (lf 1204357) (lf 819738700165857304) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 1026920777310175286) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 131955422773392) (lf 1130488178931875862) (lf 131955422773392) (lf 131955422773392)) (lf 3547567)) (node (node (lf 139275) (lf 8264961085922410414108) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 1053947873035124800) (lf 1450033) (lf 1450033)) (node (lf 123710025162959) (lf 16443113520) (lf 123710025162959) (lf 123710025162959)) (lf 3522869)) (node (node (lf 99516339626117) (lf 8633895976193365557292) (lf 99516339626117) (lf 99516339626117)) (node (lf 32439015923739) (lf 1053965465221333068) (lf 32439015923739) (lf 32439015923739)) (node (lf 1630363545429098570) (lf 90169349013516) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391859)) (node (node (lf 720662262378037388) (lf 8855301945472603127860) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125357547602052) (lf 1035951068054077536) (lf 125357547602052) (lf 125357547602052)) (node (lf 2023635) (lf 104464342564896) (lf 2023635) (lf 2023635)) (lf 128652189450298))) (node (node (node (lf 4630618117) (lf 83567984574488) (lf 4630618117) (lf 4630618117)) (node (lf 1450121) (lf 1116992771602710582) (lf 1450121) (lf 1450121)) (node (lf 1761367) (lf 1130493676758532122) (lf 1761367) (lf 1761367)) (lf 3244303)) (node (node (lf 3288473609) (lf 85767007830044) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 8634103152771341254720) (lf 16174686381) (lf 16174686381)) (node (lf 1153045214564843680) (lf 16443490398) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3522881)) (node (node (lf 963870386017198226) (lf 94564040409132) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 69823350956087) (lf 136347898544204) (lf 69823350956087) (lf 69823350956087)) (node (lf 16175177901) (lf 7010456383720266088468) (lf 16175177901) (lf 16175177901)) (lf 3408255)) (node (node (lf 35736342732825) (lf 1035926877187506228) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979607107) (lf 1130480481410842632) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523800631) (lf 93469628776486) (lf 8523800631) (lf 8523800631)) (lf 136347495530507))) (node (node (node (lf 319495) (lf 8486466127796380549144) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 6040485946) (lf 26941055131661) (lf 26941055131661)) (node (lf 16644751512) (lf 1130507970812559392) (lf 16644751512) (lf 16644751512)) (lf 3244315)) (node (node (lf 1543675923) (lf 1008892084881096732) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 126450682986568) (lf 12148170899) (lf 12148170899)) (node (lf 1876069) (lf 1130534362313244752) (lf 1876069) (lf 1876069)) (lf 3539285)) (node (node (lf 10268876937) (lf 1053936877918961708) (lf 10268876937) (lf 10268876937)) (node (lf 175926222913568) (lf 1035953265466703956) (lf 175926222913568) (lf 175926222913568)) (node (lf 132507192090855) (lf 7010456384819777716246) (lf 132507192090855) (lf 132507192090855)) (lf 85771235835932)) (node (node (lf 1008911880453030032) (lf 100061195747382) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1695823) (lf 1130517864806744072) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 104465416306736) (lf 2056429) (lf 2056429)) (lf 128652189450330))) (node (node (node (lf 1400971) (lf 774704906270769180) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486564) (lf 125352782102586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 696397) (lf 16443031590) (lf 696397) (lf 696397)) (lf 3309863)) (node (node (lf 29139004465171) (lf 9150593952646429409308) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098981675319459988) (lf 131948912214092) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16040911015) (lf 104462731952136) (lf 16040911015) (lf 16040911015)) (lf 3457383)) (node (node (lf 18143888236565) (lf 8412535051706494795828) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 1026943867054456922) (lf 15235326147) (lf 15235326147)) (node (lf 16175194321) (lf 7453223280784909303834) (lf 16175194321) (lf 16175194321)) (lf 98965375254580)) (node (node (lf 10773348923200854310916) (lf 9150449851752004452406) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040845519) (lf 1130517865075179532) (lf 16040845519) (lf 16040845519)) (node (lf 17248952545) (lf 130855843250256) (lf 17248952545) (lf 17248952545)) (lf 6715389545532692463640))))) (node (node (node (node (node (lf 155653) (lf 6715425574329711493144) (lf 155653) (lf 155653)) (node (lf 12148121765) (lf 100061598548022) (lf 12148121765) (lf 12148121765)) (node (lf 62128917192783) (lf 1130491477332590612) (lf 62128917192783) (lf 62128917192783)) (lf 3195139)) (node (node (lf 80999653353768227677749252) (lf 810733700873879580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 128651317035066) (lf 11879702699) (lf 11879702699)) (node (lf 53332690034775) (lf 1130525563401519142) (lf 53332690034775) (lf 53332690034775)) (lf 3309867)) (node (node (lf 46732801187861) (lf 1035913684658733084) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512780695877238806) (lf 1035945568885194828) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1892581) (lf 7231979435594699227144) (lf 1892581) (lf 1892581)) (lf 3457387)) (node (node (lf 1946378253) (lf 98961684119604) (lf 1946378253) (lf 1946378253)) (node (lf 46734143692867) (lf 1080989262411497562) (lf 46734143692867) (lf 46734143692867)) (node (lf 16174948529) (lf 104463939911706) (lf 16174948529) (lf 16174948529)) (lf 864791188308672523))) (node (node (node (lf 1335443) (lf 819738703521300504) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 963870384271835190) (lf 15503646887) (lf 15503646887)) (node (lf 5839151171) (lf 1130500273559961622) (lf 5839151171) (lf 5839151171)) (lf 3260681)) (node (node (lf 1695889) (lf 819740902544556060) (lf 1695889) (lf 1695889)) (node (lf 1369129474381414416) (lf 1026926274868314176) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1843297) (lf 1103496269726875696) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 810733704834072708) (lf 94564040261676) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559221) (lf 1080989262411497548) (lf 12953559221) (lf 12953559221)) (node (lf 130307900137643) (lf 96766418878476) (lf 130307900137643) (lf 130307900137643)) (lf 3375481)) (node (node (lf 2214846491) (lf 98961684267060) (lf 2214846491) (lf 2214846491)) (node (lf 15503909071) (lf 1035953267077333092) (lf 15503909071) (lf 15503909071)) (node (lf 1728691) (lf 7453340377673756033056) (lf 1728691) (lf 1728691)) (lf 5637734411))) (node (node (node (lf 10000343173) (lf 1008889885857775640) (lf 10000343173) (lf 10000343173)) (node (lf 10994736873683535806474) (lf 1035933474257109050) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1827031) (lf 1130507970409906202) (lf 1827031) (lf 1827031)) (lf 3195157)) (node (node (lf 9731940489) (lf 85767544733724) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 1116998269160849472) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7181492323) (lf 1130514569895690302) (lf 7181492323) (lf 7181492323)) (lf 3457353)) (node (node (lf 13745439023113) (lf 94566456328236) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372719) (lf 123151745499220) (lf 106115691372719) (lf 106115691372719)) (node (lf 69826572574827) (lf 90169885884436) (lf 69826572574827) (lf 69826572574827)) (lf 819740897712504839)) (node (node (lf 87046201075363972919820304) (lf 1026919677798596660) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 113263322349706) (lf 1130493675550572552) (lf 113263322349706) (lf 113263322349706)) (node (lf 16577781975) (lf 111061815083046) (lf 16577781975) (lf 16577781975)) (lf 123151745449995))) (node (node (node (lf 9740205143286557491204) (lf 1026904286380720152) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 131948912214074) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586587) (lf 1130494776941264932) (lf 6107586587) (lf 6107586587)) (lf 3211553)) (node (node (lf 3422773267) (lf 1116978477548601372) (lf 3422773267) (lf 3422773267)) (node (lf 169328347856932) (lf 8456454216) (lf 169328347856932) (lf 169328347856932)) (node (lf 15369789637) (lf 7453151213295266594824) (lf 15369789637) (lf 15369789637)) (lf 3277151)) (node (node (lf 50031738724379) (lf 1026915281496997932) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231151776) (lf 1053968763756265556) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1080995317913796814) (lf 104463671476246) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 94561892663303)) (node (node (lf 3422904355) (lf 1053942375476838454) (lf 3422904355) (lf 3422904355)) (node (lf 7449731147) (lf 1130485979237498892) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 111063425695806) (lf 2007277) (lf 2007277)) (lf 1080992560946429959)))) (node (node (node (node (lf 155659) (lf 810731501850624024) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 1053942375476985910) (lf 15369412773) (lf 15369412773)) (node (lf 62128917192777) (lf 16442884116) (lf 62128917192777) (lf 62128917192777)) (lf 3260675)) (node (node (lf 95118293082253) (lf 9150395794262824747036) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 105558754000960) (lf 11745452199) (lf 11745452199)) (node (lf 69825364451415) (lf 16845717546) (lf 69825364451415) (lf 69825364451415)) (lf 3244337)) (node (node (lf 83418980840616371454885892) (lf 810742496027377708) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855784546461073558) (lf 126450683035724) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1974501) (lf 7453151215494289850380) (lf 1974501) (lf 1974501)) (lf 3375473)) (node (node (lf 88521223397517) (lf 1080962874132086836) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 126452293746778) (lf 46734412161093) (lf 46734412161093)) (node (lf 811059) (lf 130852219371546) (lf 811059) (lf 811059)) (lf 1026920777309929483))) (node (node (node (lf 1089541) (lf 963853888912834584) (lf 1089541) (lf 1089541)) (node (lf 1368229) (lf 8634085132875273601078) (lf 1368229) (lf 1368229)) (node (lf 14430134467) (lf 1103489670912180246) (lf 14430134467) (lf 14430134467)) (lf 3195149)) (node (node (lf 113261375783050) (lf 85767947239452) (lf 113261375783050) (lf 113261375783050)) (node (lf 11879702701) (lf 1116998268757901376) (lf 11879702701) (lf 11879702701)) (node (lf 15101321425) (lf 16443228222) (lf 15101321425) (lf 15101321425)) (lf 3244351)) (node (node (lf 84022336846697872777953286) (lf 94566456180780) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685058205) (lf 1080990361923141708) (lf 12685058205) (lf 12685058205)) (node (lf 9224444023324234498218) (lf 114358605185036) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3473785)) (node (node (lf 2080595991) (lf 1035926877187440692) (lf 2080595991) (lf 2080595991)) (node (lf 15436792014) (lf 9150639029324633423974) (lf 15436792014) (lf 15436792014)) (node (lf 2007221) (lf 104464611000356) (lf 2007221) (lf 2007221)) (lf 6040420359))) (node (node (node (lf 11074117765) (lf 83571340050456) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 6040420410) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14967038103) (lf 1130525562596212762) (lf 14967038103) (lf 14967038103)) (lf 3211543)) (node (node (lf 10805715081) (lf 1035913683047907356) (lf 10805715081) (lf 10805715081)) (node (lf 3557187619) (lf 123151745384520) (lf 3557187619) (lf 3557187619)) (node (lf 15369789603) (lf 1130534361507938372) (lf 15369789603) (lf 15369789603)) (lf 3342667)) (node (node (lf 84122774184073) (lf 1035922479140995116) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935550638) (lf 131948912263252) (lf 105565935550638) (lf 105565935550638)) (node (lf 69826572574799) (lf 104463537258516) (lf 69826572574799) (lf 69826572574799)) (lf 864776894657298439)) (node (node (lf 106113677893777) (lf 8855464075059188760628) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535388921925) (lf 1130500272620437512) (lf 44535388921925) (lf 44535388921925)) (node (lf 25233924214) (lf 7231979452087373643814) (lf 25233924214) (lf 25233924214)) (lf 126450682986507))) (node (node (node (lf 83572548509828) (lf 774704901707366428) (lf 83572548509828) (lf 83572548509828)) (node (lf 95119232770189) (lf 126450683035706) (lf 95119232770189) (lf 95119232770189)) (node (lf 794715) (lf 1130507971080994852) (lf 794715) (lf 794715)) (lf 3195173)) (node (node (lf 12013707411) (lf 8486466129995403804700) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995749) (lf 128651317035080) (lf 103915996995749) (lf 103915996995749)) (node (lf 61029808365607) (lf 7453178234893030866952) (lf 61029808365607) (lf 61029808365607)) (lf 3375461)) (node (node (lf 85232590831888008332066826) (lf 1053936879261270060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 128651317035092) (lf 1597507) (lf 1597507)) (node (lf 1080995317645164718) (lf 130851950936086) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 94564040146951)) (node (node (lf 12013887651) (lf 864791189114060854) (lf 12013887651) (lf 12013887651)) (node (lf 14966989007) (lf 1130494775330652172) (lf 14966989007) (lf 14966989007)) (node (lf 69826438225983) (lf 111063828348996) (lf 69826438225983) (lf 69826438225983)) (lf 702645109854011416)))) (node (node (node (node (lf 548899) (lf 810731504266543128) (lf 548899) (lf 548899)) (node (lf 1324087979878400006) (lf 963870381587464246) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 132506252353743) (lf 1130517865612050452) (lf 132506252353743) (lf 132506252353743)) (lf 3416479)) (node (node (lf 774698310208405636) (lf 819740899189112860) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452263) (lf 1008911876090331200) (lf 16040452263) (lf 16040452263)) (node (lf 105784551419033653416149022) (lf 1130517867088445482) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391797)) (node (node (lf 86321931657349) (lf 819749694074175532) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107989974220062870) (lf 8456454220) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925227) (lf 7453178237092054122508) (lf 1925227) (lf 1925227)) (lf 3482023)) (node (node (lf 103914654638229) (lf 864790090541957172) (lf 103914654638229) (lf 103914654638229)) (node (lf 97926090784102505085681668) (lf 131949851967578) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2007267) (lf 91270202834976) (lf 2007267) (lf 2007267)) (lf 5637619723))) (node (node (node (lf 4630585349) (lf 864774696976515096) (lf 4630585349) (lf 4630585349)) (node (lf 11879620745) (lf 1035927978309894198) (lf 11879620745) (lf 11879620745)) (node (lf 5704933397) (lf 1130525562327777302) (lf 5704933397) (lf 5704933397)) (lf 3326221)) (node (node (lf 3288473613) (lf 864776896402423836) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 1080969471202115648) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101206689) (lf 16845979722) (lf 15101206689) (lf 15101206689)) (lf 3408193)) (node (node (lf 118209782145171) (lf 8412580083304722071596) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244511) (lf 128651317035084) (lf 35738356244511) (lf 35738356244511)) (node (lf 16175177963) (lf 7453367388276404027404) (lf 16175177963) (lf 16175177963)) (lf 3416479)) (node (node (lf 6375596055) (lf 98962086985780) (lf 6375596055) (lf 6375596055)) (node (lf 180325276262408) (lf 1080992561886003306) (lf 180325276262408) (lf 180325276262408)) (node (lf 8121147447) (lf 7231979450987862016036) (lf 8121147447) (lf 8121147447)) (lf 125351037075467))) (node (node (node (lf 13221798021) (lf 1080947480969510936) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981793255562) (lf 131948912148538) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16711950489) (lf 1130500274231050272) (lf 16711950489) (lf 16711950489)) (lf 3326231)) (node (node (lf 14027071633) (lf 85770363306012) (lf 14027071633) (lf 14027071633)) (node (lf 3959840787) (lf 117653516222536) (lf 3959840787) (lf 3959840787)) (node (lf 15772442819) (lf 1130534361910591562) (lf 15772442819) (lf 15772442819)) (lf 3342673)) (node (node (lf 10268893321) (lf 1008900880974168108) (lf 10268893321) (lf 10268893321)) (node (lf 175926223028272) (lf 1035951066443415636) (lf 175926223028272) (lf 175926223028272)) (node (lf 13503521126143666995278) (lf 130851816718356) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 85767544340487)) (node (node (lf 864779649611399312) (lf 1080962875072053300) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 5167996941) (lf 1103492968507588616) (lf 5167996941) (lf 5167996941)) (node (lf 2040055) (lf 122057199960106) (lf 2040055) (lf 2040055)) (lf 8456405003))) (node (node (node (lf 614411) (lf 7895981168451274506268) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 1026943867054456890) (lf 103915460010125) (lf 103915460010125)) (node (lf 794709) (lf 1130534359360454692) (lf 794709) (lf 794709)) (lf 3211559)) (node (node (lf 14161207443) (lf 8412724189696705167388) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574676) (lf 125351037141068) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1612353544697692198) (lf 91268592222216) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3539301)) (node (node (lf 85772310036618) (lf 819754093328646196) (lf 85772310036618) (lf 85772310036618)) (node (lf 1614019) (lf 1035945570495938646) (lf 1614019) (lf 1614019)) (node (lf 202317723713616) (lf 87971265249306) (lf 202317723713616) (lf 202317723713616)) (lf 94566456066055)) (node (node (lf 55528894341157) (lf 8486367065097252634678) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714443) (lf 16845471756) (lf 16040714443) (lf 16040714443)) (node (lf 17249018097) (lf 114362765934666) (lf 17249018097) (lf 17249018097)) (lf 8855139800492854706200)))) (node (node (node (node (lf 1335429) (lf 819738700702728216) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 1035927976699134006) (lf 11745419427) (lf 11745419427)) (node (lf 1080987069898670224) (lf 1130491477466808342) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3383707)) (node (node (lf 253969) (lf 8412535038512355262492) (lf 253969) (lf 253969)) (node (lf 35737416605713) (lf 105561572606016) (lf 35737416605713) (lf 35737416605713)) (node (lf 15034212566) (lf 16845766704) (lf 15034212566) (lf 15034212566)) (lf 3359031)) (node (node (lf 6641530511650192507012) (lf 819749698637578284) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1414164371814629418) (lf 1080987063388209228) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1630363545429098538) (lf 7453223273088327909388) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473779)) (node (node (lf 846764701413228692) (lf 864790092957876276) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 125357547602052) (lf 1053965466563592288) (lf 125357547602052) (lf 125357547602052)) (node (lf 2023603) (lf 107762877497376) (lf 2023603) (lf 2023603)) (lf 105558217064459))) (node (node (node (lf 2483200005) (lf 83568521445400) (lf 2483200005) (lf 2483200005)) (node (lf 96768164659336) (lf 105558217064506) (lf 96768164659336) (lf 96768164659336)) (node (lf 1540295950055694418) (lf 1130494776270176282) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3260687)) (node (node (lf 5435957257) (lf 963856087936204828) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 8855464081656258527296) (lf 132503030833297) (lf 132503030833297)) (node (lf 1859683) (lf 16846143582) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 117659959230615) (lf 1008900880974053420) (lf 117659959230615) (lf 117659959230615)) (node (lf 69823350956063) (lf 1026938369496236116) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906676909) (lf 7453178241490100633620) (lf 15906676909) (lf 15906676909)) (lf 3441023)) (node (node (lf 35736342700049) (lf 1053941275965423668) (lf 35736342700049) (lf 35736342700049)) (node (lf 99739700883462732043010058) (lf 1130484879457419272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798679) (lf 7453250308979743342630) (lf 7986798679) (lf 7986798679)) (lf 136348770959436))) (node (node (node (lf 1122313) (lf 963853891597418520) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 123151745450042) (lf 24741897609229) (lf 24741897609229)) (node (lf 16644833432) (lf 1130514567882424352) (lf 16644833432) (lf 16644833432)) (lf 3277083)) (node (node (lf 1812111379) (lf 1026906483659014172) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 131948912214088) (lf 12282388643) (lf 12282388643)) (node (lf 195719848542276) (lf 1130534363252768862) (lf 195719848542276) (lf 195719848542276)) (lf 3408215)) (node (node (lf 10805780617) (lf 1080958476085837868) (lf 10805780617) (lf 10805780617)) (node (lf 106115691323553) (lf 1053967664244621396) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507192090831) (lf 8191048005539336503318) (lf 132507192090831) (lf 132507192090831)) (lf 1080949679992307723)) (node (node (lf 1335331) (lf 100061598400566) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 1103503963624030216) (lf 5436465227) (lf 5436465227)) (node (lf 2056381) (lf 107763951239216) (lf 2056381) (lf 2056381)) (lf 136348770959450))) (node (node (node (lf 1663115) (lf 6715425576528734748700) (lf 1663115) (lf 1663115)) (node (lf 8707655931444491223180) (lf 1053968763756265530) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 696349) (lf 16845684774) (lf 696349) (lf 696349)) (lf 3162411)) (node (node (lf 46732801122323) (lf 1008892086894460956) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 136347495596108) (lf 1499191) (lf 1499191)) (node (lf 2023655) (lf 107761266884616) (lf 2023655) (lf 2023655)) (lf 3539303)) (node (node (lf 18143888236557) (lf 8855256909476329340980) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663171) (lf 1053965465221333082) (lf 1663171) (lf 1663171)) (node (lf 16175194289) (lf 91269800181786) (lf 16175194289) (lf 16175194289)) (lf 98961684070411)) (node (node (lf 10773348927598900822020) (lf 864791192469504054) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1712209) (lf 1130525561656688652) (lf 1712209) (lf 1712209)) (node (lf 17248952513) (lf 130856782774366) (lf 17248952513) (lf 17248952513)) (lf 774702704428941336))))) (node (node (node (node (node (lf 286725) (lf 810731499703140376) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 1008906378532192310) (lf 11611185285) (lf 11611185285)) (node (lf 53331750395977) (lf 1130494775867523092) (lf 53331750395977) (lf 53331750395977)) (lf 3219847)) (node (node (lf 81000833945388945089052676) (lf 8264952078723155656732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 131949851967546) (lf 11879702695) (lf 11879702695)) (node (lf 69825498701915) (lf 1130534359494672422) (lf 69825498701915) (lf 69825498701915)) (lf 3391789)) (node (node (lf 46732801122309) (lf 8855491083462813499420) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642841255) (lf 117656200593484) (lf 105015642841255) (lf 105015642841255)) (node (lf 16712081639) (lf 7453367386077380771848) (lf 16712081639) (lf 16712081639)) (lf 3244399)) (node (node (lf 18143888187405) (lf 98962086772788) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530236715075) (lf 125352782102618) (lf 55530236715075) (lf 55530236715075)) (node (lf 9445818464107209818288) (lf 107762474844186) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 100064886882358))) (node (node (node (lf 1597587) (lf 864774695634288664) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 1053942375477100598) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5839151123) (lf 16442900502) (lf 5839151123) (lf 5839151123)) (lf 3293449)) (node (node (lf 1433739) (lf 85767007715356) (lf 1433739) (lf 1433739)) (node (lf 1369155863667154988) (lf 1035933474257272896) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 6510338081) (lf 1130517867491098672) (lf 6510338081) (lf 6510338081)) (lf 3473723)) (node (node (lf 810733705035423876) (lf 1035922479140782124) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12953559213) (lf 1117018059967332428) (lf 12953559213) (lf 12953559213)) (node (lf 131407411962027) (lf 104463000387596) (lf 131407411962027) (lf 131407411962027)) (lf 3408249)) (node (node (lf 2214846487) (lf 98962086920244) (lf 2214846487) (lf 2214846487)) (node (lf 14362984642) (lf 8855491123045232099428) (lf 14362984642) (lf 14362984642)) (node (lf 9224480056518695862450) (lf 91270471270436) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 5637767175))) (node (node (node (lf 11074084997) (lf 1026904284635693080) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380184383498) (lf 1053947873035026490) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14967038103) (lf 1130511268944838682) (lf 14967038103) (lf 14967038103)) (lf 3227925)) (node (node (lf 10805715085) (lf 85767947386908) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 5637767240) (lf 1466419) (lf 1466419)) (node (lf 6913024067) (lf 1130517868430622782) (lf 6913024067) (lf 6913024067)) (lf 3162443)) (node (node (lf 18143619768329) (lf 963864884029325356) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935550638) (lf 125351037190228) (lf 105565935550638) (lf 105565935550638)) (node (lf 62129856929871) (lf 91269397528596) (lf 62129856929871) (lf 62129856929871)) (lf 85765799510023)) (node (node (lf 87046201075363972919787536) (lf 1035926877187555380) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 128656686538890) (lf 1130494775062216712) (lf 128656686538890) (lf 128656686538890)) (node (lf 16577781943) (lf 114360350015526) (lf 16577781943) (lf 16577781943)) (lf 123154631229524))) (node (node (node (lf 9740205143287027277830) (lf 8855473066865280729112) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 8456405050) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107521051) (lf 1130496975964553252) (lf 6107521051) (lf 6107521051)) (lf 3244321)) (node (node (lf 5570256915) (lf 85770363371548) (lf 5570256915) (lf 5570256915)) (node (lf 169328347856916) (lf 125352782102600) (lf 169328347856916) (lf 169328347856916)) (node (lf 15369543845) (lf 82472499068936) (lf 15369543845) (lf 15369543845)) (lf 3318163)) (node (node (lf 32437673615379) (lf 8634112148975479734316) (lf 32437673615379) (lf 32437673615379)) (node (lf 9445602264933595480224) (lf 1080990361923141716) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1080995317913796782) (lf 107762206408726) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 94563100622859)) (node (node (lf 11476967587) (lf 1080963973643714614) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 1130488178260787212) (lf 7449862223) (lf 7449862223)) (node (lf 2007229) (lf 114361960628286) (lf 2007229) (lf 2007229)) (lf 6715317487938654404632)))) (node (node (node (node (lf 286731) (lf 8486313005409049673752) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 1080963973643862070) (lf 125906229502117) (lf 125906229502117)) (node (lf 101553310987325458780586000) (lf 16845537300) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293443)) (node (node (lf 95118293049477) (lf 810733703289798684) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 105558754033728) (lf 12819226795) (lf 12819226795)) (node (lf 69825364451359) (lf 1130507971483648042) (lf 69825364451359) (lf 69825364451359)) (lf 3260721)) (node (node (lf 86321931657363) (lf 810742496564248620) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974220161190) (lf 128649974726732) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2040037) (lf 7453160222693544607756) (lf 2040037) (lf 2040037)) (lf 3408241)) (node (node (lf 86322065875085) (lf 98964502691892) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 1080992560946430042) (lf 55530505183301) (lf 55530505183301)) (node (lf 679987) (lf 8191210137324945391642) (lf 679987) (lf 679987)) (lf 1053942377691824182))) (node (node (node (lf 872488965) (lf 83568923983896) (lf 872488965) (lf 872488965)) (node (lf 11879637129) (lf 8634103147273783115830) (lf 11879637129) (lf 11879637129)) (node (lf 14430134419) (lf 1130514567211335702) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 1187857) (lf 1053928081825677340) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 105561572671552) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101321377) (lf 16845881406) (lf 15101321377) (lf 15101321377)) (lf 3277119)) (node (node (lf 84023517438318590189256710) (lf 864785691555921964) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684992669) (lf 126452293746764) (lf 12684992669) (lf 12684992669)) (node (lf 9224444023324234301610) (lf 130851279847436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539321)) (node (node (lf 4228112411) (lf 1053941275965358132) (lf 4228112411) (lf 4228112411)) (node (lf 126458200178882) (lf 9150666050922397696102) (lf 126458200178882) (lf 126458200178882)) (node (lf 8523817079) (lf 111061680865316) (lf 8523817079) (lf 8523817079)) (lf 9328869452))) (node (node (node (lf 13221601413) (lf 83568924196888) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 125351037075514) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16711950551) (lf 1130534358689366042) (lf 16711950551) (lf 16711950551)) (lf 3227927)) (node (node (lf 11879456905) (lf 1053928081825824796) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 126450682921032) (lf 3557187603) (lf 3557187603)) (node (lf 15772475619) (lf 1130517869235929162) (lf 15772475619) (lf 15772475619)) (lf 3178833)) (node (node (lf 10268893333) (lf 1053936877918912556) (lf 10268893333) (lf 10268893333)) (node (lf 12819284142) (lf 136347495645268) (lf 12819284142) (lf 12819284142)) (node (lf 69826438324327) (lf 107762072190996) (lf 69826438324327) (lf 69826438324327)) (lf 864776894657298443)) (node (node (lf 123708011454621) (lf 1026919679543509044) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436448843) (lf 16442785800) (lf 5436448843) (lf 5436448843)) (node (lf 25233924214) (lf 96768432144426) (lf 25233924214) (lf 25233924214)) (lf 128649974677515))) (node (node (node (lf 106507) (lf 7084324429206577840156) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 128649974726714) (lf 97318390243469) (lf 97318390243469)) (node (lf 745557) (lf 1130514568150859812) (lf 745557) (lf 745557)) (lf 3227941)) (node (node (lf 14161191059) (lf 8855401011470265925660) (lf 14161191059) (lf 14161191059)) (node (lf 99517816152213) (lf 117653516222540) (lf 99517816152213) (lf 99517816152213)) (node (lf 65428391780391) (lf 87970057289736) (lf 65428391780391) (lf 65428391780391)) (lf 3391845)) (node (node (lf 85232590957989897477251082) (lf 1080958477025542188) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 131949851967572) (lf 5033730115) (lf 5033730115)) (node (lf 1076488969238724782) (lf 7453340372176197894166) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1035922481624170540)) (node (node (lf 15235113123) (lf 864791189650931766) (lf 15235113123) (lf 15235113123)) (node (lf 16040730831) (lf 1130496974353940492) (lf 16040730831) (lf 16040730831)) (node (lf 1720444884563640414) (lf 114362363281476) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 702645110390882328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738698957897752) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114368157466630) (lf 100061598613558) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 131956429430990) (lf 1130525562193559572) (lf 131956429430990) (lf 131956429430990)) (lf 3449251)) (node (node (lf 774704907479523466) (lf 819740899725983772) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040583343) (lf 1026926274868248640) (lf 16040583343) (lf 16040583343)) (node (lf 105785658228184424664121374) (lf 1130525563669954602) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424565)) (node (node (lf 99516339658901) (lf 7084369473998944649260) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 1026943867054456908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61030076604459) (lf 7010483400919983849484) (lf 61030076604459) (lf 61030076604459)) (lf 3539313)) (node (node (lf 103914654638221) (lf 8412580087702768582708) (lf 103914654638221) (lf 103914654638221)) (node (lf 15302435010) (lf 1026943868799320160) (lf 15302435010) (lf 15302435010)) (node (lf 2007219) (lf 7453232291282698944544) (lf 2007219) (lf 2007219)) (lf 9328869434))) (node (node (node (lf 1409392645) (lf 8412580072309605793816) (lf 1409392645) (lf 1409392645)) (node (lf 1450149) (lf 1053942376819408950) (lf 1450149) (lf 1450149)) (node (lf 5704818709) (lf 1130534358420930582) (lf 5704818709) (lf 5704818709)) (lf 3162383)) (node (node (lf 5435957261) (lf 8633941003393546321948) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 105561572720704) (lf 12953460909) (lf 12953460909)) (node (lf 17248821409) (lf 16443375696) (lf 17248821409) (lf 17248821409)) (lf 3440961)) (node (node (lf 100065759912082) (lf 864785694911365164) (lf 100065759912082) (lf 100065759912082)) (node (lf 69823350956091) (lf 1117024657037197388) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906726117) (lf 82473304375316) (lf 15906726117) (lf 15906726117)) (lf 3359103)) (node (node (lf 6375858207) (lf 1008905279020630068) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 1117021358905032810) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800679) (lf 7453340379872779288612) (lf 8523800679) (lf 8523800679)) (lf 126450682920971))) (node (node (node (lf 73735) (lf 1116976278525345816) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 8456339514) (lf 1417261) (lf 1417261)) (node (lf 16644833494) (lf 16442982432) (lf 16644833494) (lf 16644833494)) (lf 3162395)) (node (node (lf 14027202705) (lf 963856087936303132) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 6040485960) (lf 12282405043) (lf 12282405043)) (node (lf 15772442787) (lf 1103503968455868496) (lf 15772442787) (lf 15772442787)) (lf 3277139)) (node (node (lf 88520954912905) (lf 1026915279752085548) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028256) (lf 1053965465221333076) (lf 175926223028256) (lf 175926223028256)) (node (lf 13503584177088541540430) (lf 7453340371076686266388) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 85767544340491)) (node (node (lf 1008894837687255184) (lf 864791188308705334) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 44535388872717) (lf 1130514566271811592) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056427) (lf 130853293113386) (lf 2056427) (lf 2056427)) (lf 123154631229530))) (node (node (node (lf 1155211) (lf 8412490002516081475612) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 1053965465221333050) (lf 130303739076749) (lf 130303739076749)) (node (lf 794701) (lf 1130496976098770982) (lf 794701) (lf 794701)) (lf 3227943)) (node (node (lf 12013756563) (lf 8486511165991677591580) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 126450682986572) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1892579) (lf 7453232278088559411208) (lf 1892579) (lf 1892579)) (lf 3359079)) (node (node (lf 10403070090) (lf 819754093865517108) (lf 10403070090) (lf 10403070090)) (node (lf 13624713411) (lf 8855491115348650704982) (lf 13624713411) (lf 13624713411)) (node (lf 202317723713584) (lf 7010483408616565243930) (lf 202317723713584) (lf 202317723713584)) (lf 94567329153068)) (node (node (lf 55528894275589) (lf 8633941017687197483062) (lf 55528894275589) (lf 55528894275589)) (node (lf 1827023) (lf 1130507969470382092) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 122059347443786) (lf 17249018081) (lf 17249018081)) (lf 9150287705672744402968)))) (node (node (node (node (lf 1597573) (lf 7896026202248525037592) (lf 1597573) (lf 1597573)) (node (lf 12282290339) (lf 1053942375477051446) (lf 12282290339) (lf 12282290339)) (node (lf 131956429430928) (lf 1130493676490096662) (lf 131956429430928) (lf 131956429430928)) (lf 3178761)) (node (node (lf 9961593097067841011718) (lf 8486322014807327686684) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 62126769446957) (lf 963875879145603136) (lf 62126769446957) (lf 62126769446957)) (node (lf 15034212558) (lf 1130507971886301232) (lf 15034212558) (lf 15034212558)) (lf 3522871)) (node (node (lf 702645114753925252) (lf 864785690750566444) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1414164371814629402) (lf 1117015860944044108) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1630363545428901930) (lf 91268860657676) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3506547)) (node (node (lf 846764701413228684) (lf 98961147363380) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15302434948) (lf 1080987064327864416) (lf 15302434948) (lf 15302434948)) (node (lf 2056371) (lf 111061412429856) (lf 2056371) (lf 2056371)) (lf 1053947873035026439))) (node (node (node (lf 4630683653) (lf 1026904284635660312) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 105558753935418) (lf 1400875) (lf 1400875)) (node (lf 1540295949585891350) (lf 1130496975293464602) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3293455)) (node (node (lf 3288604689) (lf 85767947354140) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 1026926276613275712) (lf 12953460881) (lf 12953460881)) (node (lf 6913040483) (lf 16443621486) (lf 6913040483) (lf 6913040483)) (lf 3457347)) (node (node (lf 117659959222418) (lf 1026915279751970860) (lf 117659959222418) (lf 117659959222418)) (node (lf 69823216705591) (lf 1035945568885194836) (lf 69823216705591) (lf 69823216705591)) (node (lf 1080994218402152620) (lf 87970862596116) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3473791)) (node (node (lf 53330676293657) (lf 1080962874132299828) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291179273090748661770) (lf 1103464381204840456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798647) (lf 96768163708966) (lf 7986798647) (lf 7986798647)) (lf 8456339467))) (node (node (node (lf 9739988966106397196292) (lf 8486529178191163850776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 125351037141050) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376087627) (lf 1130517866417356832) (lf 6376087627) (lf 6376087627)) (lf 3293467)) (node (node (lf 5570207763) (lf 1035913683047972892) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 8456405064) (lf 12282388627) (lf 12282388627)) (node (lf 195719848542244) (lf 76974940848136) (lf 195719848542244) (lf 195719848542244)) (lf 3490135)) (node (node (lf 720660063086346376) (lf 94566456442924) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 141300197630113) (lf 1080989262411497556) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507192090799) (lf 87970996813846) (lf 132507192090799) (lf 132507192090799)) (lf 1116978478823964700)) (node (node (lf 2617548835) (lf 1008906378532044854) (lf 2617548835) (lf 2617548835)) (node (lf 6376005711) (lf 1130525561388253192) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 111062486171696) (lf 2105589) (lf 2105589)) (lf 9329164378))) (node (node (node (lf 1155085) (lf 810733698726395932) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1080990361923141690) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 630813) (lf 1130507971215212582) (lf 630813) (lf 630813)) (lf 3195179)) (node (node (lf 29139004497941) (lf 8634103132980131954716) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307581975) (lf 8456405068) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892519) (lf 111059801817096) (lf 1892519) (lf 1892519)) (lf 3359083)) (node (node (lf 2214830107) (lf 819754096684089396) (lf 2214830107) (lf 2214830107)) (node (lf 1728707) (lf 1080987063388209242) (lf 1728707) (lf 1728707)) (node (lf 132507191877809) (lf 7453232287984164061210) (lf 132507191877809) (lf 132507191877809)) (lf 100059450884103)) (node (node (lf 11611185315) (lf 100061195862070) (lf 11611185315) (lf 11611185315)) (node (lf 53331750412365) (lf 1130534357749841932) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248821441) (lf 7453367415764194721854) (lf 17248821441) (lf 17248821441)) (lf 7895981166252251250712))))) (node (node (node (node (node (lf 548869) (lf 810731500911099928) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 1026920777310109750) (lf 15369347237) (lf 15369347237)) (node (lf 62127843418185) (lf 1130496974890811412) (lf 62127843418185) (lf 62127843418185)) (lf 3227907)) (node (node (lf 81000834017446539126980612) (lf 8486313007608072929308) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 136347898544186) (lf 12819243183) (lf 12819243183)) (node (lf 69825498701911) (lf 1130500274902138922) (lf 69825498701911) (lf 69825498701911)) (lf 3178801)) (node (node (lf 83417800140907063963435012) (lf 1053928083168247836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642841239) (lf 123151745499212) (lf 105015642841239) (lf 105015642841239)) (node (lf 1974503) (lf 81373255860236) (lf 1974503) (lf 1974503)) (lf 3285391)) (node (node (lf 2214830101) (lf 1026919677798334516) (lf 2214830101) (lf 2214830101)) (node (lf 46734412128323) (lf 1053968763756265562) (lf 46734412128323) (lf 46734412128323)) (node (lf 974947) (lf 111061009776666) (lf 974947) (lf 974947)) (lf 100064886997046))) (node (node (node (lf 1597603) (lf 83567984459800) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 1080963973643976758) (lf 11879637157) (lf 11879637157)) (node (lf 6107586627) (lf 16845553686) (lf 6107586627) (lf 6107586627)) (lf 3326217)) (node (node (lf 1695883) (lf 85767544586268) (lf 1695883) (lf 1695883)) (node (lf 1369155862660481040) (lf 1053947873035190336) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 53332689952801) (lf 1130525564072607792) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 1237015) (lf 1053936877918699564) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 125352782102604) (lf 12953559197) (lf 12953559197)) (node (lf 131407411765419) (lf 107761535320076) (lf 131407411765419) (lf 131407411765419)) (lf 3424633)) (node (node (lf 4228128799) (lf 1008905279020564532) (lf 4228128799) (lf 4228128799)) (node (lf 15436726466) (lf 1053967665586847844) (lf 15436726466) (lf 15436726466)) (node (lf 2040053) (lf 93469494558756) (lf 2040053) (lf 2040053)) (lf 5637767179))) (node (node (node (lf 13221568645) (lf 1035911484024651800) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 1116998268757737530) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 2023639) (lf 1130514567479771162) (lf 2023639) (lf 2023639)) (lf 3277077)) (node (node (lf 11879456909) (lf 1008892084881031196) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 117653516157000) (lf 3691421747) (lf 3691421747)) (node (lf 15772459235) (lf 1130525565012131902) (lf 15772459235) (lf 15772459235)) (lf 3195211)) (node (node (lf 18143619751945) (lf 94564040474668) (lf 18143619751945) (lf 18143619751945)) (node (lf 12886466742) (lf 126450683035732) (lf 12886466742) (lf 12886466742)) (node (lf 69826572574823) (lf 7453232284685629177876) (lf 69826572574823) (lf 69826572574823)) (lf 85765799510027)) (node (node (lf 106113677893785) (lf 1080962874132348980) (lf 106113677893785) (lf 106113677893785)) (node (lf 128656485138570) (lf 1130496974085505032) (lf 128656485138570) (lf 128656485138570)) (node (lf 16577650871) (lf 122056931524646) (lf 16577650871) (lf 16577650871)) (lf 125351037140999))) (node (node (node (lf 9731907717) (lf 1035911485635477528) (lf 9731907717) (lf 9731907717)) (node (lf 130304007577771) (lf 123151745499194) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232909840411) (lf 16443015204) (lf 52232909840411) (lf 52232909840411)) (lf 3277089)) (node (node (lf 10134659219) (lf 8265105201110486532124) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 1053968763756265544) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003074083391570215076) (lf 7453160220494521352200) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342687)) (node (node (lf 50031738740763) (lf 8855473077860397006892) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231053472) (lf 126452293746772) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8855513644349823500462) (lf 111060741341206) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 94563637493767)) (node (node (lf 12013838499) (lf 1116992771199549494) (lf 12013838499) (lf 12013838499)) (node (lf 14027448523) (lf 1130491476795719692) (lf 14027448523) (lf 14027448523)) (node (lf 1941693) (lf 122058542137406) (lf 1941693) (lf 1941693)) (lf 702645108646051864)))) (node (node (node (node (lf 286739) (lf 8855247886883911794712) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 1116992771199696950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 101553901283135817486237712) (lf 1130507970007253012) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3318163)) (node (node (lf 6346382602072256233604) (lf 7084369465202851627036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 963875879145537600) (lf 16040452267) (lf 16040452267)) (node (lf 69825364418639) (lf 1130511270018580522) (lf 69825364418639) (lf 69825364418639)) (lf 3309873)) (node (node (lf 99516071190675) (lf 810742496966901804) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161174) (lf 131948912263244) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2040049) (lf 84671790792716) (lf 2040049) (lf 2040049)) (lf 3441009)) (node (node (lf 103914386186381) (lf 864790089602433076) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 1117021358502264922) (lf 55531042054213) (lf 55531042054213)) (node (lf 1666396739890462770) (lf 7674755346455666966554) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 5100748811))) (node (node (node (lf 1409359877) (lf 1026904284635545624) (lf 1409359877) (lf 1409359877)) (node (lf 1450151) (lf 1026920779055136822) (lf 1450151) (lf 1450151)) (node (lf 117661905731730) (lf 1103496267982045206) (lf 117661905731730) (lf 117661905731730)) (lf 3260685)) (node (node (lf 1140957193) (lf 1080949679992553500) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 1026926274868363328) (lf 12953460911) (lf 12953460911)) (node (lf 123710025113761) (lf 16443277380) (lf 123710025113761) (lf 123710025113761)) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 864785692092792876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 1080992560946430028) (lf 1564735) (lf 1564735)) (node (lf 9224435015574619766954) (lf 7231979437793722482700) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3187075)) (node (node (lf 6375596059) (lf 1080962874132234292) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 1117019159881777254) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147495) (lf 114360215797796) (lf 8121147495) (lf 8121147495)) (lf 123154631229516))) (node (node (node (lf 11074183301) (lf 1026904284635758616) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981860438154) (lf 126450682921018) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15101255833) (lf 1130494776672829472) (lf 15101255833) (lf 15101255833)) (lf 3277079)) (node (node (lf 14026940553) (lf 1080949679992700956) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 131948912148552) (lf 3959873587) (lf 3959873587)) (node (lf 15504007363) (lf 1103503968053215306) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 88520954929289) (lf 1080958476085788716) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581121) (lf 8456454228) (lf 1581121) (lf 1581121)) (node (lf 69826438324303) (lf 111060607123476) (lf 69826438324303) (lf 69826438324303)) (lf 85767007469579)) (node (node (lf 123708011454617) (lf 8855473082258443518004) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535388921869) (lf 16845438984) (lf 44535388921869) (lf 44535388921869)) (node (lf 25233924214) (lf 111062083518506) (lf 25233924214) (lf 25233924214)) (lf 131948912214027))) (node (node (node (lf 221195) (lf 774704902915325980) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 131948912263226) (lf 103915728511117) (lf 103915728511117)) (node (lf 745549) (lf 1130517866685792292) (lf 745549) (lf 745549)) (lf 3260709)) (node (node (lf 10403111059) (lf 1116978477548650524) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 6040485964) (lf 103915996881045) (lf 103915996881045)) (node (lf 1612353545167495266) (lf 7453205256490795139080) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3424613)) (node (node (lf 85232590957989897410068490) (lf 819754092120686644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570601027) (lf 1080981565830021206) (lf 5570601027) (lf 5570601027)) (node (lf 1974385) (lf 8191210135125922136086) (lf 1974385) (lf 1974385)) (lf 1053936877918584843)) (node (node (lf 1351717) (lf 864791190053584950) (lf 1351717) (lf 1351717)) (node (lf 1695947) (lf 1130500272888872972) (lf 1695947) (lf 1695947)) (node (lf 1720444884563640382) (lf 122058944790596) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 702645110793535512)))) (node (node (node (node (lf 1138821) (lf 7084369463003828371480) (lf 1138821) (lf 1138821)) (node (lf 1324114369164140550) (lf 1008906378532257846) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 123159329751184) (lf 1130534358286712852) (lf 123159329751184) (lf 123159329751184)) (lf 3482023)) (node (node (lf 774704907278172292) (lf 7896026204447548293148) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959783715651750) (lf 1035933474257207360) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 105785658223678075989245982) (lf 1130534359763107882) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3473717)) (node (node (lf 99516071190661) (lf 819749695819005996) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576050203) (lf 1035951066443415628) (lf 34638576050203) (lf 34638576050203)) (node (lf 58830516477995) (lf 7453205258689818394636) (lf 58830516477995) (lf 58830516477995)) (lf 3359091)) (node (node (lf 103914386137229) (lf 8486367063997741006900) (lf 103914386137229) (lf 103914386137229)) (node (lf 13222035588) (lf 8855473106447699329120) (lf 13222035588) (lf 13222035588)) (node (lf 2056439) (lf 7674593220167616217120) (lf 2056439) (lf 2056439)) (lf 123154631229498))) (node (node (node (lf 2483134469) (lf 864774699795087384) (lf 2483134469) (lf 2483134469)) (node (lf 1351817) (lf 1080963974583681078) (lf 1351817) (lf 1351817)) (node (lf 1531270608053633044) (lf 1130491477735243802) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211535)) (node (node (lf 2214731785) (lf 864776898818342940) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 8486529200181396406336) (lf 11879686289) (lf 11879686289)) (node (lf 141302345375905) (lf 16846028880) (lf 141302345375905) (lf 141302345375905)) (lf 3473729)) (node (node (lf 117657945956498) (lf 94563637755948) (lf 117657945956498) (lf 117657945956498)) (node (lf 35738356211743) (lf 131949851967564) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906726061) (lf 84672327663636) (lf 15906726061) (lf 15906726061)) (lf 3383707)) (node (node (lf 1318945) (lf 1026919677798547508) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 1117024657439916144) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523800663) (lf 7453367401470543560740) (lf 8523800663) (lf 8523800663)) (lf 128649974611979))) (node (node (node (lf 188423) (lf 83571340115992) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 117653516222522) (lf 26941055131685) (lf 26941055131685)) (node (lf 15034138776) (lf 16845635616) (lf 15034138776) (lf 15034138776)) (lf 3195163)) (node (node (lf 1204243) (lf 85767947452444) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 123151745450056) (lf 12148170915) (lf 12148170915)) (node (lf 8634112179769926238370) (lf 1130525566220091472) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473749)) (node (node (lf 10805780629) (lf 1035922479141044268) (lf 10805780629) (lf 10805780629)) (node (lf 1441187619047604256) (lf 1080987063388209236) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13503584176538450182222) (lf 8781559987581718446100) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 85771235786780)) (node (node (lf 1008911880453062800) (lf 100060658876470) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436448781) (lf 1103496267042521096) (lf 5436448781) (lf 5436448781)) (node (lf 2105595) (lf 7231979454286396899370) (lf 2105595) (lf 2105595)) (lf 128649974726663))) (node (node (node (lf 1269899) (lf 8855211860285916020764) (lf 1269899) (lf 1269899)) (node (lf 6936768500368374268044) (lf 1053967664244621370) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 794653) (lf 1130500274633703462) (lf 794653) (lf 794653)) (lf 3260711)) (node (node (lf 1220629) (lf 8855446047466539712540) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 128649974677580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1958119) (lf 96766150443016) (lf 1958119) (lf 1958119)) (lf 3408231)) (node (node (lf 1286173) (lf 819754094268170292) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 1080981566769725526) (lf 14161584323) (lf 14161584323)) (node (lf 202317723467824) (lf 7453205266386399789082) (lf 202317723467824) (lf 202317723467824)) (lf 98961147199499)) (node (node (lf 10773132750418740527108) (lf 8855301946572114755638) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1958095) (lf 1130514566540247052) (lf 1958095) (lf 1958095)) (node (lf 17249018049) (lf 122059750096976) (lf 17249018049) (lf 17249018049)) (lf 702645113209454616)))) (node (node (node (node (lf 1204363) (lf 8412535036313332006936) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 1080963973643927606) (lf 12282355879) (lf 12282355879)) (node (lf 5839167571) (lf 1130494776001740822) (lf 5839167571) (lf 5839167571)) (lf 3211529)) (node (node (lf 1187979) (lf 8633895967397272535068) (lf 1187979) (lf 1187979)) (node (lf 62125695672337) (lf 105559156752448) (lf 62125695672337) (lf 62125695672337)) (node (lf 123160269340878) (lf 1130511270421233712) (lf 123160269340878) (lf 123160269340878)) (lf 3359035)) (node (node (lf 810733705035423890) (lf 94563100737580) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1414164371814563866) (lf 123153758814284) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1630361895557480490) (lf 7453232280287582666764) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539315)) (node (node (lf 846763051944411276) (lf 98961684234292) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14430101699) (lf 8634112179761805312100) (lf 14430101699) (lf 14430101699)) (node (lf 1859795) (lf 114359947362336) (lf 1859795) (lf 1859795)) (lf 105561572507659))) (node (node (node (lf 4630814725) (lf 83568521478168) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 105559156588602) (lf 58827831877675) (lf 58827831877675)) (node (lf 1540295950055694358) (lf 1130500273828397082) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 3326223)) (node (node (lf 5436088337) (lf 1008892084880998428) (lf 5436088337) (lf 5436088337)) (node (lf 16174817457) (lf 1035933475868033088) (lf 16174817457) (lf 16174817457)) (node (lf 7181475939) (lf 16846274670) (lf 7181475939) (lf 7181475939)) (lf 3342661)) (node (node (lf 1253401) (lf 1035922479140929580) (lf 1253401) (lf 1253401)) (node (lf 11732417495893935570974) (lf 1080981565829988436) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1957999) (lf 7010483405318030360596) (lf 1957999) (lf 1957999)) (lf 3539327)) (node (node (lf 87045020344130017658339344) (lf 1116991671688134708) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 99740291233317385855918090) (lf 1130485978969063432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7986667575) (lf 104464745218086) (lf 7986667575) (lf 7986667575)) (lf 117653516222475))) (node (node (node (lf 79791760533807327459983364) (lf 8634103130781108699160) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279510458404) (lf 126450682986554) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6376087579) (lf 1130525562998865952) (lf 6376087579) (lf 6376087579)) (lf 3326235)) (node (node (lf 1812127763) (lf 1053928081825890332) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 117656200593480) (lf 1482805) (lf 1482805)) (node (lf 1603336999258325028) (lf 7453115184498247565320) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178845)) (node (node (lf 1269787) (lf 8412724198492798189612) (lf 1269787) (lf 1269787)) (node (lf 869299194305052832) (lf 1117018059967332436) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131407411994831) (lf 7453223278585886048278) (lf 131407411994831) (lf 131407411994831)) (lf 85770362912779)) (node (node (lf 2885984291) (lf 1026920777309962294) (lf 2885984291) (lf 2885984291)) (node (lf 7449747535) (lf 1130534357481406472) (lf 7449747535) (lf 7449747535)) (node (lf 2105581) (lf 114361021104176) (lf 2105581) (lf 2105581)) (lf 1053968763756265479))) (node (node (node (lf 24740152582149) (lf 810733699934355484) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709974640019669132) (lf 126452293746746) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12839366270349736509468) (lf 1130514568285077542) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3244331)) (node (node (lf 46731190542357) (lf 8855464061865049227292) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578662) (lf 117653784674380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16175128805) (lf 114358336749576) (lf 16175128805) (lf 16175128805)) (lf 3391851)) (node (node (lf 15944730714125) (lf 864790088797077556) (lf 15944730714125) (lf 15944730714125)) (node (lf 1859779) (lf 123153758814298) (lf 1859779) (lf 1859779)) (node (lf 16175177937) (lf 93468823470106) (lf 16175177937) (lf 16175177937)) (lf 100064886734902)) (node (node (lf 12148056227) (lf 100061195894838) (lf 12148056227) (lf 12148056227)) (node (lf 62127843434573) (lf 1130485979774369812) (lf 62127843434573) (lf 62127843434573)) (node (lf 3162371) (lf 7674755366246876266558) (lf 3162371) (lf 3162371)) (lf 8412490000317058220056))))))
set_option maxRecDepth 524288 in
private def p25749 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f23ebccbf0d1e326c2448e8b0a2a0f8c11e80710bb617642ea81af08ce1f5c4ac8279046e3bbc04e86390c1231ec33a8ee69ddf02e45e74e8b80e23c042ea8e491cfa311c63f8cd1035e07841f28ebb015a02f405c80b318b62f545fb8c6d829e1f7e020806a891301c478085d51c9239f412a825704b21f7c2b78571053a0a7c2448c4718fe33440d780591dce0f9474147059d1619d2244c5d50a2a31b424480591dfe1f5a244c3e30a2a31b403885db0bae175477780750912182433a8ee7190230ec63180c907d2119c025841b1562155e047848d839a0da2244c0750baa18e4382809d0aae06bc24481a9091a30e46248b7b186e2ac402580c9039a023a636cbfb18e2335c03a804b0127032404947df9e0239f463683e30a2a154c38286090cea1f7c64187e380b23b9a3efc5d50fc6141c3ef8f03170d1f8e2ea87e3171a3c0e7738eff88ce30ea636c25904ae09540388f010baa392473e8bf7188e31fc6368cd100b23b9c02583e5035e19cc33a86050c12195c31c8705013a154c060823f1dfe3332780c3f512cd3bfe03a85d51c9239f462380c907d2023c4b3817719a20f940d7809d02d202f406d8c5b1ce2304277ec4af06d13bee0258092878b01ec1e24eef80e22fac5f28bfb1dde3b9a77cc1a302f602740428ef78c6a1cbc3144eeb8baa01e4146824f1dd609f277ac0b304ba0a9a779c0750082023a778c54312053b7e2ed8edf00d6053c0a5819a9dbf176c0208043033d18fe1f38ede8c230274308863e9ddf19d40d786091ddb18e404e4eeb80ea1754146824f04d608ea774c3f109413b9e0f082149dcb11241d54ee384863b8612a80929dbf01d42ea83c49dbb176c2eb859d0b2e0c441b483469db7008c1294ed59d66314a756c1cd0939259e22584a08eeb17541f18e4919411dc625981d88edb12b424e468f997e0a44347827d1db61dc41a4834d0612088c64d85d70bb60da41a7809b00e22fcc12c876d05461a1c34486010c0a19ec3158775095e034c76580ab1d4206241f381770106001401a82430a2a30423bac5d90bae16143ba8571186206ac1158c4918de3a840bb8ed48eeb17544b38edd12d11dc665f8edb0d1e09f474082911d5a0d241a683090446326c5f9834f04b200241ec83df07ca1db405580d303a2127466b476d8baa1dd43b8854d0ed93b762a6896c9d5b0a44756400980e2096405980089db71a3c13e8e8119153b667248c469daf0174001812a9dab02cc01b808305463b4e3158ed18e621a22767c7210c993b363268e8b8e4218e2347c22b1d15183e307868e9d973b2c62581b318313b2e0d581af186500262ea82a31cf61a1c00480570c02308433d8e49048614546164ec380de01c461e4ec180ea024a745c29100ea3b042ed85d90bae09e41a4834d069e0c24761836901563acc7658c27193631040d5806f07b201d402b8e7b01723a2c5e74ecb99363b267648c689ce301d40c88e709d93095c6454ec78e5e192273ac05d013a39d430e4ec58e0e196a761c5db0bae03147354ec18baa07a41294ebf85f60d3c7584ebd856a0d2275dc059013a39ec31c834f0c120d1c33a82fb04253ae617d83469d6f01d40484eb5835604aa759c18b1d413ac61518e4504253abe39786709d5b176c2eb8e6a9d571cc432b427d8bb617642ea827d050201e414681e504a53aa632b8ea78e6218da752c28706b60d22330c66103813a8e1a480ab069e0f640df809d1cea1982750c07702e13a7e300861d00b93a7607381349d37193c38386769d3304ac02e8e978c921cbc30e4e95837e041c749c6631d231cc43214e8f808238aa746c7370e2d3a062ea80791d013a2e02080929d1319440f082131d0f183c33c4e85839a12e237fc7330dfd3a0e33c809d0c1e18f2740c28d049d39f603b8e7c9cff07841094e7d81de05d273dc2a31cf3027473bc6871ceb1cbc31a4e73846a0da2738c049011d39be2ea83e11cdb3924669471181420d3230bc6170e2139ae1b483489c1701dc0ba469d8b5a382a30cc6190d39395672a869e9cd3396430dc61b0e69399e09883109ccb16bc2e545f18b5a17c234ac6950d3d398e1648e618b9e0b9472fc7250d271ccc3494e5d8b56397230ac7270c2a1ad41a9461b8c361c8c2e7443b8b7610ea72ec2d505e5396e2d685ce8d63186c3584e598b7217c272bc35506021ac434dc7370d35395639b86909ca70b1c172495f92be11d449e46958e6e1c8a160c7290d290ace16082b301553946011802509ad393e146824a883b0a840dd8358882b1054051841c9c9b16e419c82fe9c970064012839684d30794134824a9c430dec7104e4980f60fbc1bd83c89c8f16ac19182f09c8b19c4721c72f0d0d390619285e89c7f0e9c2e183a49c7b032c0aa806a9c771c1c3274e39874e38de27a84fb0b4938d605380289c670fbc1d24e2b81a638aa718c0cb029e074a217c0ed085d38be1ed84109c5b032c715c15b00d538a6073811c9c4f17545414e2581a20b0a711c72f0d99388603d83ef078512de25b85e89c3f2f542338bdc9c3b0fa470dc373074d38661f4841a895f12bc1f5849c9c2f033c0354e15864e17a2709c1e9049538462e684dd1c1f1c94706c7330dd9382e2e685ef0e46382639b87349c0f16cc2e74e05853a15da701c2cf06620c6a700c1e90516089212fc29d04bd) (q (ReplayFast.packedGroup 6 0x175451a833513e91a7e1a986b10d3d2a0673e8a750b3a165c2ea830f15020ad44b58f1f12312a062ce8597061e29d42ea8a8113ea2b0478fc33d19592a062ce8597061e29d42ea8cad066a0cc451a4a758b3a165c2ea8e27124e0ad41558a450692310473e830f1e7528962ce85970baa28947138f1f14ea3c8c6208e7d1e620d2418882bf04462a0453d8f3d8aca3c8253acf1f144a29d46204f398672278a53ace270b3a165c2ea8e7d061e278c53a8f39148929d62ea879914da389c2ed85d706c60abc15f82bd150205c405581cd14ea121465d83eb196e10245284f1f944a3c7c79e8c409cbf397c1714f3d9cfa389c2ed859d0b2e175c2ea8361061e291479dc9e31e730ce46564f37855215bc2b14f1f988209547408f1f1935289612a859d0b2e28947408c411cfa3cc478f8311045e326a512ca2519593cd616482e29e67330c1f18cc89e5f01dc2ea8f2e9e633c8c1a64f2f84a23cb60118e0a9e57076c1284a25944a3102794c22f0619289619785d5144a0cf41988ac10baa2e4403b85db0bae0d8c0b881cd08d62e6a512ce7d065e3ca419a8a24945716b41d94a259cfa01dc2ed859d0b2e175c2ea830f144a27d41b18171039a11ac5154f298b3a165c2ea830f14693c9603b8f249e4f01dc016802f17ea303c792c0e9031a05ca791c295050e0022790c547197d3c7e73e85db0b3a165c2eb829900120a541a6834906220da4759822b0dd93c76167833d063939c60628e7097c305140a18c031d662f8278dc5d5052a0fb42bc85688e6b1cdc39a85f09e33190c398861e9e2f30f428a8c469c3f387c5e04f1585320024789c2950baa0fdc7844f118baa3c22787c009052a17541a6822307ee15b25d9c3e117653c360618ef29e1703a47054f098ada141c2b44f0798b606946164f058196074a13ec27d1832068c60d4eeb98a2068c0d28c3d1cfa30822a8c0590c7619dc04e855104313b961218edd813a3a9c33e4e3d8e5e19ea376ce3d0dda2fb275dc5d51c923242756c079051a1754127825304aa076c75d4e8f8e4219d2746cc21180e2f1c73cc143025539ae05c80b3177138f612e825918c931b639086208c0301643004be98a2a31fa5d9ce4918fd2e3e02b809d1d9a04ba5bac5d51c9100262ea8e4900112b86060809c801300246594605851a0d222abc5d507890ece72f85cc84fb06940d58c3682cf19f476882a6801309f4613868f04fa3b7427580a90b2e16741888347001206ac0d98c410aae32ea004c68f04fa3b74275828d014a165c2ce8311068e0d3c38883b3197e0f8c0398c9b191600245f98eb31882037c0b384af1976119c30280b91d1e2f3a302c1e100b23aec04e825504ae18dc63486050096195c04787d782ee05aa0b3ccbf0d1e09f4275828d191614541d983e300e6326c2ec85d70b0a32dc060857102cd1bb612b8be88c13010c71e4601805e01722abcead1d4113ae2ce859706220d3213ec68f0fae09f2244c7310c5511a673c82a687671a3c63d427d84fa17547248cb282cf078402c85d5171a2a0457081670c0202743438639055218241a78675068e0a9617d8e7e84fb31b473e8ec30912326c3478cbf0bb2175c2ea8515076630ec7808c4b04fa095412b825918722f9402582a5012616145c68bb3091611245ba409380ea024a152c07504aa176c2eb85d50ade15c42a3829d18922b0406483e90aae106a13ece7d03c201642ea82430cf619f430086050d0e19cc73f82fb068e0d3c15282a30a8e02e44b5827d17810ece65f8c6d09121a3c1d9851508d23c04641446989d217642eb85d508ce2e442a38b8d0b0a0fa477243b3997e31b428a8e7d1d86122464d832f09d60ecc234825708ca1bb2570c6350cf602740b382468ddb17545c88547171a143c2858b8f170213742f886c19c121baa276cf0119ad11a627584ed03c2016428a85db0bb21754121867b0cfa180430286870ce639fc17d8347069e0a942a3896b1722389c13c820708d20c640f78ba709ba184e2c78e8d0dd50ece2448cbf09d613b4636851507c639f47618c9b0bb2175c2ea81af08ce2e442a38b8d0b0a143c28583fb171e2e045708e6b01720ecc4ac827d179d0ece12b84dd0dda184c36083b29cd7078475d82571c2131b673e8ec3091232fc64d868f0baa31d461e80591c923c046368c91192a0f8c0d78467013a18d431b86390c02181430486870cae1b1c33a8e6b1dd6084c17d8347069e0aa4781c5470a822e42775c2550baa392464883e30bb2175c007801303ba05ac1e083bb18ca05dc2a0854d01022e4c3ee8bed0b0a3b7e0648e8b8096023a735c05907c6027431b86050d8e18d430086871d760a9c00985410781122673e8cbf19361a3c2ea8e491e0212243eb8c75192a30f464883e500e631b402c8f01192a06bc735809d1cf618e41a78609068e19d417d821698db02b405e80b9016631445e38c6d17d939ae7808c9508ce06bc03980591cfa0954735809d015a02e40598bc717da3b7c7794e6b84aa01cc02c86370c72181430486570d8e19d410b821505f6003c0098711069a05ac1dd80a502ee020404a8bec8faf175403c828d049e3bac13ec27d0bb617642eb8041018608dc0358279029e0a3473544899e0239f465f8c9b0d1e122474585151dfe30ec3eb8c829dff01c402c81e11dce090c3398eef8e62) (ReplayFast.packedGroup 6 0x27431a86370e5e1cc431486c71f32001c7fa8c8d1fff14541e683be9feb17547a8824f17ea09541e780869f330f041dd8c8d079e3d445fa4c7187b23efc03780550baa06b41fb809d0c6e18ec39887070d8e1b8c7248c711ff63e642028317078229c47f9c5eb19a110165fd85eb092a10145894bfb99a232541dd8f51079e2fea7ccc0551f7e0fdc1ec806f035a02747fd86370e62195c31d87070dc617547248ff30c721c8433a836b0022004c0b783171f3210e41d484e904293e660d683d90152029c2ea8fc1092e30cc64a825308923fd47cc4ffb8c6e1cc433e8657035a01bc7368f6b1f1e3fea7f9c1ad07b201bc6418c7f190a17ac24b84950872129c7c68c4f1fe6307a638c5d51c9218dc39886c71f7e3fe47fd8c711ffb17ac5714c71835a0f6405480a71f7e01bc6384ffb8c6e1cc43638657035a0f6405180a71f7e01bc7368f6b07760c5c1e583cf02da332c5fe8177009a0242638cc7119a20f0464a44978bd6125a7fcc6350e5e18747ea4a6787f6175c25c8fbf19b631847b584a714cd3fde5fa8f5119193fd60118151026d3fce0a8859d0b2e0c3409d4f998b3a165c7cc830d02793e660d680a9014e01bc2ea802301ae039c129816f02d60c5c7cc4ff181be3e5a77eccbf052a0d242ed85d71df93fbe250859d0b2e0a1c1a6844506213fb604e8ecd02593c2614a8f089fd733142578c589fd3057c0d1827d18b20c241a64fe7895e3a946624fe580f60f227f1cf4719153f865288a550a9a293a7efc2fd0a2a278a629cc53095e32925f3cfdd095e31447a88be69fbb2fe47a88c929fb7325c7a88bfc9fb30ebc2064fcd8baa3f322bdc2850af53f5e2768c309f5301547d44fc1835a01bc7e04fd580aa001c0304fd387d60fe466c4fbf9f7e3f461fa8fc89f9f01bc0d68c751e020fd461084a101be0bf421c8b8e893b12ac24e4f6b8c721c8433a86350e5e187464b80791c4e321402a85d51ed60a0c0ee8f6d04a6084c09f802305f60bf409a8c349f9b0a4c27c4fcb87f23f2622184a09f8f0bf474c4fc58baa0a3c7844fc387f23d3e2ea8f4e9f83037c17e8b8e9f7f117c65d4f5185063d427dec247001e05a27ddc2fb06993ee603d83e701aa02aa7dbc02d010d3ebe05b80b91f5e316a7dac0550baa01e4713825318fe009c0ed8fb39d0613a41d34fb198da19fa7cdc3f30aad39161548e451cfd31c602a85d504a607947cd8c7097df02e40578bee9f5f3a946504fad87da3c427d5c5db0bb2175403c824f04a602ac0f280c905013ea62748e829f3702740188f9a999330d466480df062e05ba7d3cc29185a3e3c1e04f658bd63d927d2cc3308ce30b27d1cebb07c6325a736c5d51cd93e862ea8cc71c92119c6614f9f9d76119c64a4f9d813a3e6e31a872f0c3a01827cccc5102f2301a7cbc055028a04b27cac6b11e2e31321e0c515078123c62f5846711e13e4e63686d09f23175427c4f8f862e0044009816f0772091a7c6c5eb01be119c0b5847709293e2e0a28bfe9f13051479f4f878c6a027273bce7701393e162ea83e11db139de73b82a894cf0c5c5334f838baa0f847c0ce4919853dfe7248cd0956b0d4455a4f7d8b06106a7bdc51514d93a0e74182148af717542bd4f5f8baa0f8c7af4f798a2a32327bbc7330e331c642c74f619ec23dd6198833914e127be4f78ab5067a28fa7b9c373072d3db602a8f6c9ee331b43454f6f816e019602a80649edb00c402e4f6b992e3d146394f6980e201cc75d4f6780aa39d274fc0551d3d3d9628a8cd09e4b00b40178beb1e4a30125d9c5d517653d8e1a882a889f313e42b64e9980aa3b5c37286790426003c0028e989daf015431286511dad39be1f28e6e8e0b1c1410b4f6194520cd44ed4f5f9c92316a356c7070d593a7e74f86349ebb0a1c1a64f5b81be06ac038831705fa05a479f8ecf0cb13a9e00a809d1d4e180a7acc6e50d053d567aa8c4c9e8b07947a24f57888a04da7aac317192d3d4e1418c749ea301d42ea8265049d3d3e144857b8af615a27a6cef701393d2e31b809c9d530c5c04e8ea902d1388e04e840d1c4618d27a4cc87062e32727a3c0791c4d3d162ea807904c609427a1c14318193d06636862c9e7f037c0954f3d862e090279dc28706913ce603882409e630cd41a94e278baa389a350c7330d412ffe02a80b7034a06fc0958ecf0cc92f86383868082e3176c03b81711c1603a40d0807d1cfa2f845ff814718353ca636986af0c653c860418f1f8d061b943184e8b80ea031c1368e8a9e1f3a9461f4e438e4e1ad2308c6110da5389e0f4828b04a515f62be85688e4f1ca43934a818c7a027253acc431cfa30a2512cc2712d339f4620496585920b92358c96512d231046568e7d0bb6175c3588a250b3a165c18746b18b3a165c187834f0baa1ac479c8e26944b0d845124a458cf6390c1514a258baa1ac4522496992ca25a478a8c3e92d316742cb8e7d1e623c3c1884965944a16742cb85d514ea3c8c5408f1f1cfa3cc41a48311056a0afc11189690aca3c844b24f1f944a2a0453a8f230baa3c7c15a82bf1d0225a461e822f0baa30ec77f84e91e793c7e5128a751d7b3c8c1a44a8194ea3c8c2ea8ebd12d529d653a859d0b2e2a046218f1f056a3ca43584f1f9502310c53a859d0b2e17544b5833d1e522462358c5d50d620cc419e8ac08d63))) (q (ReplayFast.packedGroup 6 0x175404e86370e62195c38c831714da29c40b780e501c613dc53584c30b6a13bc7bb86f68e33145c1fb8fc51d6213dc1d783a706e6323a28bc53f01023efc03780550baa32740d68e4907ee3f146508fcd190e3d2463b81e114da29c47d4809d0a2e29ac31b85b50e6213bc32b86f702de1ccc07280e30e313de62b88bf69d6301bc02a809d0c721c8433a86370e62195c31a872f0d0e18747df85d518ea3234800806109d2000c002856302de084c2b78331055132ee661851517190efe7df806f00aa0efa62ec5d51e9232a45368a7118b7150c5374bff82ee02425fbc5d517262e342a68b8896fb32747bd8ca88eb302a405385d504a6093c2bdc1db04aa3ac2040cfbf0baa0204142857b07b21d647c88cbf07c6299c06a80ab0fba153c3ec4a678aae33323acc3d907be0f6c7e68e6c8af70204142857b0eb206b47f48ea51fce0aca3acc57b01020a147a38fbf00de057c02a85db0baa299c7528349069a0d3c17d830918ba3e4465f8bff013a18e4390864d16fa03547dc80ab00ea1f640ce85150eb2316c0bd8bf697ff324c6288c2101aa051406f80ab17fe01d40bd8bec98bb01bc02a809d0c721c8432683e916fb015462e8f891861299e2bd8081050a3d1c7df8f3f1f2232ec5338b7d1ef132ee6628cbf01aa3ee465d80aa9ef3325c6468c930bd603543ee80aa9e7f0fd41fb8f3f1ef223c43eb8f7b862e17ac5384f7987ee0fa466c4f3f87d2324a5bec31714e21e542f580ab01aa33623eac3f907da335a2bdc081050a1f542bd81ad03563fa475289678566259c614457b8af60204142834d06120bec7528b7c8af71f54040857b1f9a299c7e88cc699773d946614a679e8e3efc7e887d78baa325466d8e49062e3dec668457b80de0154040809d0c6e1cc43638f471f7e17542bd8a670fad15ee3ea857b0101299e3ea8081050a3d1c7df815f14ce034405587950fba17ac7aa4a678c761c1c371848101023d1c7df8a670bd629c424a8317094e3142627c3cf0f591f5604082850faa0cbc752834d1fd20bec1848b7d80de015404e86390e4219346138f3f028a315a3eac7d507ea0aca3eac0811e8e0fdc7df806f00aa175404e86370e621b1c3ea87d7991a32fc7248fff19851f560408f4707ee01bc02a809d0c761c1c37186370e62195c0518fbf0baa3fec38287d5062e29b4538854d09fa29aa3eac3f519291c167a3806f0bd6125c538849508720c5c25184a71d763e346288c2102a204dc0ea80d70fad0efe0b7800300c10ace0d681af198d02062ce859701020a1c1a6831105660f641df8f4f050e32fc73783e309da3ee47808cd0877f0f647f78ff2856702047df8cbb05660efc65f82870baa32dc72480d5196602ac03c87d90a2a322a1dfc57d196d0ace65d8081050e0d247528fbf0bae17541fd8fef09720efc6278c83094e2dfc5bd87d5056615a45be8543197d0efe75283bf050e0d242ea8705197e0afc2b44cbb99760fa465b4cbb81023a9465d8fd1077d32ee04083f7197e31ec7e887059ea60fec143834d05f63a942eb84b90e0a32ea7a9cea518ad1c1603780551f7e17542538b7f16f61534202c70501390efe0d781a318bd02062ea8405010233141df83d90afa3cce7248f32877f10140408cc500de01541df8cc71fd60fac0d184a10872027431c8f010e4230a43268ff0877f10140408cc501aa3efc03780550baa06bc7a9857d197e027431b87310cae1b1c7248cc31eca02ac1418c8d0a2a0f041df801108fa05aa7b2c5d500f23de43ec457d8baa0a242be4f53880a0204478c3e91989020604083d91f9217544788e6f19b60f8c7bf48f187b23d3a040cfd1080a3efc7ea8f4f0102320c6408c850bd6035453887dd01560c5c7a94081835a01bc02a84051faa3d3c04e863b0e0e1b8c7df85d51c920204478831714da3d9453848f18baa39240d6806f1ed623c475d82831f693dae66b8c9501aa3eca478c1ad1f7e17ac3ee8495094623c405582831efa324a478c15f0bb6035406380d11fba31740ce817b11e102060d6806f00aa027431b87310d8e19f432b8fbf19b23dac73680d5062e07847c783bb0f2a05b4120808102ee095404a8bfc9fab06b42028fbf00de01542ea80a701520fdc04e86350e5e18a430e866907d2335c66c85eb14e20c5c6498fdd1e8a094c127802d18de006c01181db04aa3db40fb8083027e0b7c07e81770236304a7ccc7310d8d10162028f991f913ece03c828301553e661fa840498e33f541dd44059f7e01bc02a85d518e23fcc2028cc718fa06bc7248cc31e9e32fc04e86370e621b1c7d98f989fe717541ee83db1efd10160d68c711f7e01bc02a8f4f013a18ec38386e3080a320c64285eb14e21f7424a8317094e31d4627828317f7034405544058baa392403781ad00aa027431b87310d8e3efc5fd8ff9080a0c5c5388ff3035a01bc7df86370e62195c18b816f01ae299c664900382a23ff62248136880b18ec38386e30c6e1cc436381ad1f7e01bc2028f6a9ff301bc0d680551f670dac0098fb297f7175472486370e621b1c7df806f1ff22fec18b8a71197e3fce1e08ff297f7175472486370e621b1c7df806f1ed63ff45fd500180aa027431a872f0c3a01840028e829feb175403c824f057602aa638cfbf00de01542ea80a701520f646388cc7035e39241fb8cc3197e) (q (ReplayFast.packedGroup 6 0xd444f743bf8baa3dfa14bc49d19b505be00880970baa33641f18e49199905b63ba8ca8802700440098ebb07c23f2c64a401387b23f12008c0810022004c00440e580aa1d62009c011012e175414a834d002603941f6856d0446175400882950102025c1df801301ca0fb42b4856f06920d3c29f806f00aa3bf464181af1ced039638c8c8080270efc0098011052a0d3417d8349069e025c03780550baa39fc33c86710dca1cbc31e8687013a0aa40d7856f0faa15a2009c011052a0efc04b8f1b069a0bec1a4834f00aa175464980791c4e3a04129857b190100461df809701023efc03780550baa1c140728f47013a18dc39886570cfa1b1c14b840902da331465f8e4919863d9428a83c10022004c0b5824302ee095412c8bf5019202520b6cf3f0e0a01bc18b879502de05b424a800f01b6037c0bb824104aa096412b8557092e3e9c7bd8f010fad125e60b8bfd18e6013c62e449594e2175453685d70bb2161462d8cd888133f8c0724297812e1c140378055077e039404e86370e6219f432b85d50526102424a82971989125614980971f7e01bc18b879502de05b400780db02ee090412a825904ae3eb46098bf918de3f3402780a3011d10261498f470baa324c14bc3ed09f1039604b8705077e3efc03780550baa145c04e86350c6e18e439787310e42187434386570d8e19d40728297198a31f465f8e4919863b9c1e084e906da387466042979f7e025c11e8f3f0baa0c5c5368557052e2fa46424297812e1c140378fbf062e05bc00180d714e2015473f8ee700ba0bec535813f026a3322072c0970e0a01bc02a809d0c761c1c37183bf01023efc0728cc511e231f46468fab01420a5c1d584170872110c2518493198d0a5e03c85d509d23a0c0ed825104aa11a42b7841881cb025c382806f00aa145c04e863d0dca1c2431d87070dc602047df8297190a31d47e88c8107d2320c7d584970bd6125405084390946039214bc0970e0a01bc02a8517013a18d43978687077e02047df85d517ee0a5c03c840918e202a42748ab514d62e442a0846904aa0e9c013825094d717542a6854714d629b255acc6b07550a5e28b83bf012e02047df85db0bae0a5c64b8f3f1f9e1f5c2f587dd0156034c1b28ab518a12fde2eb85d90baa324c2c28cd918e213a47818bf698e301e404e86350e5e1a1c2ea84051d060bec0ed8f6104a2318e12a82a2881301e41df85d508113176064808e97d7094412a84688813094c204824e92cf015404e86390e4219d431a872f0d0e175473f8fa906723cda28bc0970a2e1c160d681a31fd60aca28bc5170e0a0efc7df806f00aa027431b87310cae19f44b38c7d062e1e540b7816d001e05dc120825504b2095c5f58edf18c5259e31c87210cea0fb402a85d51dce13a42bc85628e0b020404b8fbf0bb616742cb85d7198a0c5c18683611ec228fa28bc5d50a2e0fb42bc85690142106228bc3bf012e17546408c93198a01e41478253049e06b4204c1db04aa31721dfc081077e00241df809701023c6c65243bf812e0204652806f00aa32740d68517013a18ec31e87070dca1b8c38483e9193a32a40d68fbf1f92329c5be84970bd6321c21c84951f56128c05080e59c3215bc2aa84e90755025e04b83df07b63fcc7e58e6c81c70c5c17e89da812f0204071800907f602042eb85d901c616147df84090e0a025c7a38c7101ca259c7e487d681cb038c04b8f4700de01547df83fb0102175c2ec8585081231c40d6809d0c6e1cc4363867d0cae18d4397861d02be0efa04bc70501ca038c20483fb0102175c2ec85851f7e01bc02a85d5012e32fc63e8c710ae23de403c84e908d23a0c12a8f2a812f038c0378055013a18d4397868708120fec04085d70bb216147df80970ae22e4c5378a6b866a0aa204bca6b00f2038c0378055013a18d4397861d08121c14642809700c20ebc6658373074a31ae21c84491f8230d204bc06f00aa027431b87310cae3efc0158003000a00b40b58c5d17fa05dc12a809694d710247e88a6a8e0b10241fd80810bae176407185851f7e31ac7a38c71035a1c12638c5d5197e32342b88e4919751c160378055013a18ec38386e30c6e1cc4363867d0cae18d4397861d1e8e028c1fd80810bae176407185851f7e057c1fa87d70e0a0efa635c3f5056617547df80e307f602042eb85d90b0a102472480a9014e01bc02a8c6b197e330c2b88b8d08d2145412a824f191931ae7df80e307f602042eb85d90b0a0fd405480a70baa29ac129824f03b6095462e8c8512ce320a62ec06f00aa027431c87210cea3efc73d8f75042529ae0378055013a18dc39886c70cfa195c31a872f0c3a0fec04085d70bb2038c2c28fbf02be1f5c4b383bf9cda325c7aa8f8f077e29bc20383ba92cf15c42f58b9288130fec04085d70bb2038c2c28fbf0baa32746548c5d1c9232845358fc9194e17ac4b381ad00de015404e863d0dca1c2431d87070dc618dc39886c70c6a1cbc30e8fbf0bd612542aa840b081231c2535c08100f2389c63b81ad1f7e01bc02a85d501520fd41298ca703b617ac7418967972215045c940e39e26038c38cc3f71f99038e1fb80e301cb06b40d5896681c7145c1fb806f00aa17540718c7d1f8a32340f08fa90ada158c05280a10ade11a412a825904ae2fd477d8c6a81c714fc7df806f00aa) (ReplayFast.packedGroup 6 0x5d401180d701d218f42ce8597062a0efc10b829787c20f8c1ed829719b1085e797807300ee05d407480d70aae39f402a809d0c6a18e439787210c3a193431f856d042e3c9460f84091809085e0398055013a18e439086750c6a1cbc343862904aa004435882a71cf615047b08e83042e0ed400281dd05fa021c60e826b17c515b602a8c23181215b463b43bf80ee05d407480d71cfa1c141df46c7802231343388c3f188e30ec03983e30d8e06c40408f0118311b1e05c807900221ac402a85d5013a18d431c872f0e42187434386750d8e306417e8405042615040ed8bea8d8f02e403c80110baa1b1c01180e704a2094c60082550142180415382a3027e051c2b8834f186e1dc462446c780f2004402a86c71eda017461c802b00660794014837318891b1e09f8ffc8af715ec61a463d8baa02a4129863c855b0fdc7e683f702da1dd473e86c702da0fdc3ba80771cfa155c0ba80e91e220a3c06b80550eb2128421c871518ea307c6028c7f00e2050c09686490c9e1cbc383861d0c760ab404e471587ee05b43ba807702ea00941d383f70eb2128421c816d0eea01dc73e855702ea03a4788828f01ae015427487151dce01c40f086791f521b943128651055a30b417e812e855b16742cb831502da004435885db0bae0f6c1db82ad078212bc1b2475982da0fdc3ba80771cfa155c0ba80e91e220a3c02a875918ea3c9460f8c05190601c40a18bb31ce91d660b683f70eea01dc73e855702ea03a4788828f004a1c541d3875903c201c402a84e91f523b9c1f086791866305437282fd02863b5a38acc070e2a30823bac011188e30ec7e480111f8a30f40f086b100e630fc05c80550baa02046258f851f52259c2b1856f08d208fc22e8a708edb31fc3accc2d18221c5617e81431d311b1e00881b1034e02043b68c1a8aaf02dc05c8ed517dd0fae17e8e7e855b004c6408c311826050c3004285802231020b6c0110d62175427c8285197e05b428a8f8082db0a140b6828319190a1627c85d507d60ab47a3828506ae0f1433842ad8baa392427c83eb0b3a165c3638e7d06ae0c547e482ac877f015461a8c97190a06c417e8e890c7d0ab6141807702ea03a406b8e7d00221ac402a80810aae1c1475d83bf18fe30b460881e10bd60bf40a189e9025608fc327891b0e0e0ab433b8a370a820862382c07702ea03a406b8e7d00221ac402a807307c6145463a8c071842050c17e812b0c9e1c1c31d809d016e02bc6288eb317d9155e008808100ee05d407480d71cfa015464b8cdb0c7e01c4737864f0e0e18ec2ab809c8d8f175433880790506093c15b80aa8aaf02dc057855686af176c1ab467180223e521f5c22f07d517666108f8b18a10fae00885d907d6020405480a709f217543388e7d02ea008c06b80e904a6392431e83e9002519c61f48c4887d702a405380110d6217541f58fd307e2312466681750a2a008c1298c928bb308bc00883f5010213e405d80a9014e17542ec8e7d02ea008c06b80e904a6392431ec3d900221ac402a863d00e2027431c87210c9a18fc28a8c7f185a15b4608463f80aa30d460b856d190918f61ec80a9014e015402d816f18ea308403982fd013a3b3474645d981760f6405480a700221ac402a85d5189a392478b8c471e8a3d44127807318722f9412a809d00620f3c77b80868afb06c461a8c2d0af71454610456d85fa39e22abcc611d662ff228bc07700ea01ec5f28c4f188d0d5e03b8ea102ea03a41ab80aa89f30fdc7a74497805e10260a1805c86af031c06881a085630fb42be416d802217546218c8d00ee05b20b7c0110baa311c648816d9db605d2040c1b1036a30cc73e8c4a8023004405680b9017602040b68bef194a01d4004829507da02aa0b6c081002202dc7a94081802202ec05c80b71f7e02040b7816d18a62df4653416d845e05bc7df8011017202bc05d808102da02dc05685d508122fd465f80750c7e330c28a83e901560aac15882af12b22e3455883570d721aec38a8e04881300440568fbf02de0c5c3ca80bb010202e4057816d07d202ac2ce8597081105be7df8011017202bc05d808102da02dc2ea816f18a632746548ca70bd62e4424b8e1d1716327c2a08b930a162b8c5c284ed871e2d3a24bc0110172020405d8fbf015e05b41f480ad0a0e10620b7c011015e3fdc1178011015e02dc05d8be701023f6c7df80ad0b3a165c0b78f6b0bd61f740558409855e0c341e0416f9f7e004405c80af017602041f4816d8baa32946628cd91fba0c5c7bd8a6d19ae145466683f114cd020604083ed0afa004405c8fbf193a176c2eb840901020fb42be8011015a2fbc03a80ab0526125a040c011002702ec65b40118102004c0088008812f015472240118022004c2ea83d91e11004e00880811f7e176c2eb85d50026025c737816d02de13b418b8a6d14e2153c66d84af06ca31841a88a3e89db004404b85d51e65025e04b84ed05263eb2276c01107b213b47c18fc9198d13b67df8081093b176c2eb8409092f16742cb830c892b05dc0e9440986c20f0204bc01300220f6404b8fbf0b3a165c2ea8cc51f9a0c5c6408e49199a0f847eb84ed05fa0c544ed43c19ec227ba009c01107b202047df85db0b3a165c2eb85d5002639bc0b6816f052e0f8c7d180791c4e0efc25783651ebe392478083151986)))) (q (q (ReplayFast.packedGroup 6 0x32b4009821503b601cc0af859d0b2e39f418786b10bae176c1b083c1076e01fc7a38229042e326c62b81b100ae02f41a88ec91cf5085e0398e7d1836308c1208351042d01fe009815f0b3a165c73e830f0d62175c10a85db06c201fa13ec06d0166097401b8082848339f460d8c23183a069c05e83511cf6095412b8f2f184103960398ea1031205dc7598e7d00222f2c5df8e6b17722eec02b81b1006a0904041862b0e6218dc072809d17b20f842578bdc8483004412a82591e5e2f1a10bcf470baa1e7438c857a842b08e40ed407f87820ed4613807f05fa31ea03fc07f13d5004e009823103b700445e741759dba091a009c013188105c60238e16802732b40098cb280ff01fc19a8a108027004c232849c82df016410a416d8c760272072c3db15c1026e02080c31d81025e02c8f5a80ff17544f1816d13b5004e6208011002601bc04d807f0baa01e4141824f04aa3d447a281ad01c608e4008809717a9038e06a83e90155025e0088bdf07c62f1402c8096813701fc1fb85d505063fd42b4409780222f645e18bb9006e0f3c05a80819e9a021a03fc07f01023e540d681ab05663c046144081812e310c7e18080812f3f0c159407f9d86004404b809b1f2a038c009859d0b2e0c542ea831700fe31fc6168cd300b2078406f82fd13d2278c2f5854d19a208641fa84a10cf210e43728651025d01fe18b859d0b2e0c542ea80e5019a01fc2328a6d0af6145417e8c8480ff0c5c2ea877d0efe276c4f183b708ce15ec28a83b901be321466d83f503c2128421c8fc1025e193c32687070e42182c3408659002a09040b4802b00fe09540bb808f17f9039600885d5178a2efc7ef8bde81c7026c7ca859d0b2e025c18a8011178e323463a8c21192e016406f82fd01c60fd42508439025e193c3838677046631940ee821281c732547cf85eb1451026e2ce8597012e0c5400882890562038c3588c43188e2f0461d8c191892033417e83f70156026c28b40e3812e03941fb8fd105620a242ce8597062a038c06680ab00ea05bc6618fa1198a313c5fa416f8baa0c5c3bf87950f321e447d283b505fa31fa0b6c3b513ad038e2ce8597062a00445e28bbf17a2387c07140e5851216742cb8315002217545e38c8d192231d461080cd05fa0fdc055878d0f0e026e1da8784812f322c27c8f95047200442ea8bd117aa2f7c18b851514da3c0470f401384722f42008c16d002600441488349069a0d3c17d8309012e026c752827d03b60fc41ab409b812e00440b7816c812f05b478a801102da026c347809700ee0a4475083490bae176c1a68369039602ac1fc83090026308c0d98ca68137025c0b6801105220d3418482fb06920d3c7a38ea506ae0a940ed83f9197d025e0b6801105220d341848f4700263b2c2048670802305b42ea817100f6004473e8175004a0f2405484ea802305c403d82170026026c0b680110baa30ec61f8097187a0a341a4834d04a60d3c17d802701ca0f2204bc217002230fc61d817102da0024009809b02da175414a83f306920d342b4834f05f615bc04b417182e2085c0b6828500110ab63838646854b004c00886b11dd61454783428582da39f414a84ea83b701dc0ba80d71d4205dc73e801303b63e2c0d98c5e83b7306c0d48c3282e3085c009809b02da004402a85d5187630fc0b880791d020a34129825506920d340ed8ebe82e30044009809b02da17543388c3d052a0d241a6834f05f6025c2b783f70ad105be7cd868e80272dd40b680110d620a947a3829106920d341a782fb061205bc0098faf055a01dc75081750aae05dc06b8ea50562176428a8cbe82df05b41528291069201542ed85d7050a01dc75081751e16035c0b88369039602ac1ec83bf013a01c4039816e877f05b4148834d05f6015431c87210c9a0efc7a1812a877f0044512417180ee05d406b8ea102ee05b47858291069a0c2417d8349069e3d1c02a8ea506ae05c42ec80a307b201c4751809d180600bc74f42a582da16742cb82a5055a39f42ab83111eb90ab605c80b702da00447878c36854b05b41528f231cfa13ac0b642a5842e05b40088c3f188e30ec15283e107c60f6c6258efd18910a960088c4700e605b402a809d1d5a18e43388c3d0e420a5433a82a50699085e0b680110b3a165c143834d12d20c420b6c0110baa085c621807702ea00940b683c7198505b6008821714ea310c03b817501d2303c0a1816d0aae3c9c3588073055a31f47a38c8d0a2a32fc1df8f670366331c204c3f91f990efe1ec8fcc855b01cc008821714ea310c03b817501d2303c0a18ea102ee05b42ab8f270c02187c398862b055a06cc0d28cc718b23fac7598bf5079e0212156c16d042e004453a8c4300ee05d40748c0f0286155c300861d0e5e192431a807301ae015404e812d07b20f8421c84a1198d0a5e2b8840e842f175472480110d620ab410b8f470ce239f42be82ad042e3d1c338807702ea03a40b685571cfa015414b8c2d18223244017814300e23a7c04e83d91cde3f246684297855a085c7a3867100ee05d4074816d0aae39f402a8073077e02741ec8296877f00443588f470af6015431a872f0c3a0efc28a8497180d0efe31a872f0c3a015424b8c16842f004410b8fd10101085e0b682ad0d8e01dc0ba80e90aae39f43b682ad02da1b1c03b8e7d0aae) (q (ReplayFast.packedGroup 6 0xe2411b8dac871300ec00a81f703f2042426282e10712136c2108612830306046a746018c8e1802201c1c508060aa2353cc6d00b91a661b9839886af017430e862300fe181c1ab816a8d1f077c018868b84863ec402e468781063c7c121468580e2095c0ef82448d07034c0ea43799d2e01720c1c03703be090c7ac863103050dde1bc83770b4919f60d7865484eb09d4760467b8cae19fa189c17f0625060e0c18082876b01241da4557848e3bbc354431381b60a92185c30b0b360c4a048cdcf1b86024417d81e10a9219cc77782470aae378a33cc0591d05101602c84048cef02c477c467580e23cf2338c0bb1fb119b60d28f968cd701b47db406180aa018202ec05500b9018e02a806280bf015402f416980de05a2109c0590425021e0368086848701c4121416b80de05aa041c06d01050ef603983bc8433016410c412f80ae04ba096c057025904ae02b812a877701cc1dd408580da0212044c06d0111091e03882468ccf1ca4377465b8e661a122bec7210af9195e390866c8c8b1c8432246558e5e3e1a2b6c72f0ad9194639786c48c9f1aec35c464d8d761a9a324c6bb0d31191e37486dc86e31c4c1b846438e261c0a31fc7130df118f638986c28c771c4c37845d98e6e176231cc7370df918de39b86f48c6b1abc373462b8d5e1b4a310c6af0d7d1836372870888531c1c214460b8e0e1b8a303c7070ccd175e39885d68af71cc42bd46038e6219aa2c7c71f0b1d180638e858e8bff1c6c2c745d98e2e163a23fc6df08fd175e370847e88531b5421443718d7a0dc200ac60d0029165e30580148afb181c00a457b8c0600522b6c5ff002915a618b81ad067d152602c8e7e8a63037c02b8eb48a5f01e4727426980f209a21e1c07b07850bd62d582f485ef16ac17b43c780f60f1a295c5d50a55094e03c8252849701e4125424d80f20932127c079049d14b603c8e1284a301e412845298baa14ba047c075011d025603a809489cf16a427345178baa14b2275c5d50a6112be2ea852885e716ac17942f98b560be2178c5ab05e105ce03b8172893b0dec7194497808e38b21e4c01117a90efe0088bca876f00445e343b583220d7a048c0911bc509165228242813b02f40d180db028e05e401786010c3e188439887210c8619940848473038102461da8091013a377412283b71afa344c6c08d7700da09640f083c8876f0edc6e781e1077e125c09a43b780de36ec67a8d951a3e0c5c05c817b005a09641db42459b9e052403882451a7635f46758d1300b2078405c8259048619fc33e87210e62188433a868909f239fc151813f066e04d401284ae848b01c40a481ad062e09140f082470cfe1c8424e8135027e145a24ec071062e0784123867d0e6218dc33f87210cea01640d6802501ae0a9414280b909390a16671817f19bd09160388d1f1a8e096406d817f048a0a140b4414982923a7204ecddd013a373a204c4d30051027604883b509d602746e18d87077f15240a68d4e813b0efc2048ceb1aee027474e8d3a837f012475b409d86a2069c05c81e100b201c403a81470c021874310872f0e4218d433d86650d16027412181c5037e3d8c12a8257080605dc6bc8edf1b1d10262a48e9d0811152603881e1062e091c33e87310c6e19fc39086750c0e06b402c80db054a05e467780b9005e0274773801507b213a41b583a6881301c40f08317048e19f439886890c6e19fc3908675035a01646718d4101720d4404e8ee71ec60f64274856f0a92355c2b580a1081204d21dfccf51afa365405c81ad062e0d441df8e9d1a8d0efe0a38179077e06fa275c07101220ed46e181e109d604fc0a485170e4219fc1238557862e361a28bc62119fa353c27cc0b90c0113ae0f081350276006401280d7092a13ac0da84451b2113ae67580b903c2031403880751dc612be02c80710cfe19f439087310cea18dc24ecee7013a13a41ec83a6892b031403a8bff0549102606b8019062e01c403a8247054a19f40bb8731011e1a246314091812237720a7c14f026902461da8dc31b9e01c40f08091081212546898d7704b20f26121867d0e621a241e4449583c234a46ce80b304b205ec24a449781ae039c152849702f605e468544979a2e05fc6a0449580e20c5c12386830dca18c41528003010510266c381e100e20c5c1238409054a035c06d8d4f029604d2204c0c302ee3bcc12a867d0e621a246ce83c9817a0d44151409183c201c4065814f026a035c07380910792344c69d80b304b200d41f5c2430cfa1a0c39886e50d1218c41518083069e12521e4c1e1054a34a40bf8d4e8783096412b8d1a8123053c09a801901ae007c0f0809102ee361c152c071035a0c5c15281688123032c04843bf80e2199c33187070e621a0432b8fbc87733b4433e43b79e4209121dacde31b86373c6c381e100e2016418b82470cfe1c8433a83eb1acd0d9e02080c31d6d0d7e03a80c501210d5e23581c0868301d477042b38966106a158c4ad03a90a96123828597c2196a120c3410cea1c84355422986ce17841af42179b86085617e8d6681cb1abc36540818c5201fe3978654802732cc656821700263a840c48eb300e6057c2ce85971cfa0c3c35885d7042a176c1b080e507820edc1da807f1e8e309c02b81b1048208a43768c69181a2fcc01d80b30101090610a8c9a842f) (ReplayFast.packedGroup 6 0xfa41d3424584e23b020b0c1611b9d060e16a82f082c3370c00886c302c2361c13a81a3050e060c1228d17005a017430e8eaf1f761522122c357030709d40c181a3050e3db430e824506b6367213ac319070e09d21cdc3dd0ca909d613a86230c0e187c2448d291b3a00b40bd8690870f0c641abc28706b6091430e827486330e1c18c861d03c238f412182551b3a0e6c1ab8d4e8737031c0248ec0870f0a1c1ad83eb06333db40c1c6871b5905866c386c31b8600440b080c701a2060c6f14313805a0ebc1ea805f1e8202120c1c6b903c20c5c357824682cb0c4c69441618d86370c0f0807100b2004435d8127030606b435c83191a6200b402e861d0c3e3abc71e84891d221524123824305f605840b2825b029202142b68db51aaa0dac08483871bfa014c272839a863306b435c81e100e201643478e711aaa036c017805d0c3a187c7578e3d0ada3a442a487e3048e13142de831902c20424210858f0c320c020c1c0111b861b0c35d81e100e2016421386af048e0c5c18c8d31005a017430e861f0c463abc32a84891d22181c2a487e307b20bec2de81831aaa05246d1817b010a070425183fd1efa37fa0c1c07f03051abe03880590cfe3bbc6368e8f1e9601743f183d9006600b42748e1b1a65109e0088dc30d86109c6f1435781b600bc0bc8356884f07840388059062e1abc12381770cfe3bbc7458c6d1d1e3d2c7b6805d0fc60f6401984e91c3636da0c1c0db02fe15b40b5808502121314213838703050c4e1898d4e8d77078435d8d6d062e1abc12381770cfe31b47b6805d1abe00b436246bb8d763a6417e8de28d8b3a2c686468f84aa09b43478db48d87004411c8cfc8cc33b1c33046bf9d0e152235ec2a501b6353a35dc1ad035635b235cc1ad0346368a358c0af005a01722b4c34f0ad20bec0a482168d5f1abc30e805d0006001415246af862e01fc71e867b001e091a343c0c7009609b4760467b862e06b40b4466d83be090c33d81f88cc7047409280eb05e100460088ddc8bff04dc01283a4882f070404283718912198a008c0111b9d0d061bb839883070dc42ff4091898e14a2044c083020e0196322862c8023361c048813f1b860784032825904863d6431880b300e2016400881a302f619b45408687011200e467e8deb02e237cc1ff81668123361c6e181e100ca09641218f590c621a0430380b300e2016400881a302f6070454086870112128c1ec83fd19fa37cc067841680cb361c69480111b8602440c18cfd00ca04fc0a381451a9e359c04ec0e71ff9019604e80651ace09ee073814d1ff9019604e804904f6068c05e8dad00ca02840648df3068201740198deb0803139434c4341817a01c402c840080cb027402481a30682049c032409d813a353a0c1c183018605643ef41838186060a1e0c3c1020d1a1e01680af0d0d1a46042847503811a2e164831a8d0b0f54042466d817a05ec12c86868caf01447b9464787d20e922c0c3e9082d11162c0857f0bd1100e050834886830d0405e80c903c20164038824302ce3bbc2b78f4b07b21062200c61d0c46189432a82450c0e183c1a7840287d7091430e40658682068c05e81e100b201c41218eff00ca19fc77784e91ae23b3c7a580df0cda0f6421c83aa80cb01c412181670cfe3bbc6368f4b080201921e0cec70c810eb632a8660870704440ff80288307010400880bd036e370c0f080910c8e0d040c14285870604220c1c1e1048619fc74781828303111409d415582120ab42cb40119b8607840aa80b90022060468b8259005a090c7ac86310509060600881551b86060406980b903c237cc6948259005a090c0b3867f1eb231b43188061080e19aa142c66b08fa020a13ac05d005a34a2122c1e11d5e084c17d8344830300440aa80b91b8607840c0813f1a520964016868a8303078469480b900e2096401683ea802336740aa80b91b8607840388091018a060409f80111ce2064412a81d3069e0912008c13f018a02e400881e1065e353c06d8cb1050a36b40258273075a09d40ec43ad80960314038834f068209121c4cc6d00c109d625a82750bd10d7e1fb8e1a83030e24025827b03c2016403883b506be353c0bb8180871336b413dc0b904ae1a3a0c1ceb90425060606d84f9005e187430f8eaf1c7a15b474882130fc6091c2628107021216f418c8f3508421764348415582aa09ec67e8237078234a40c18dac82ab36740aa818119f90a160f0805900e2095c342803b1dfe090c33f86571d1e15f40fc81f70426131416385bd06aa1acc7068f7706de136a0c0c0c5027e1f7a0aac155030209ee0598d28830305546ce8cfd02b60104056806a82ab370c0aa8d9d03c20164038818119be096477f824309d219fc7ac8ecf1d1e18c410982fb04f6052467381ab01be04b4540843907b20eb41b58373002a00e4682427b99be0a1413d8ce283031824694825903c2090c7ac86311a9e34a40c0827b806a020a13bc27b0bce09da0aacdc3071236740f08071018a39c40c88255048a0d3c0e9815519f90e261c48d9c82cf059c121464780e20d3c12282551e1a0c9c0cd4389871233f2139c04b018a09cc0cac195011d0e2632383888d57031476046a9804603c4179820e8c8f010406283408713370c0f0805900e23bfc121867f1eb2191432b8e8f042616f40c08d4f01b6))) (q (q (ReplayFast.packedGroup 6 0xd625eec18f02e512c625885e897b30614058808497ab191432c4081807a020220bc185082d019601a80b100c9021e12e808697a31cac2e84635892618d432946118c2210425e7c1dd04252f2e11f8e02978f151c2774bc58a8e0ce43b6467983c219e25e1c1b11f8d1cbe3978e5a8d13180c3444bc18a7217a21d9c5b30766394a5dfc5cb0bb21c8a33bc06f0ced2eee0168e7480cb06140324bb9897e2ece26f85d0972716b42f64b9183ba19e25bec3350be12dd634982e2961f12f426d47978f2e1742032c08500ca042221dc4c308752b861d781431ac92ad629d85e88d8b1b143714a7582823392538ca71028a051c69a4a719a7a050c6ae412f84323a6c0974a6b86a6299e327873e8d873c6402e46018a76083436182f0887716ec300843a835706ac0d68e56862f11240a98136810302d40d7817f08ce1a140408316948b10341c4c3890da128a602080c300d5289671a83a693df0fdc1d34705899a13aa36cc37507850c5e06d817f02d500160598eec80070c5c12c800502d2000c0078704800b19747628f590c5e19d400280828daf015c0d98a808ad315a42e846978b1211bc2368af88b132d2c23c8b0e89bf1c9470684da886f17f472042e7871e0b9c21b85890b1a137c34b82e485cf1b5c36c863b0c920b9a4b4c38f12cf12fc26d48f1871a136a3efc541098614623eecdb91b8614546e4470f8cce1c3a3ebc4bf09ba1b1636286f28fab01d403c853b041a09fa3e5c20305f11f162a68d6a8f6b09746904757880e15ca3a8c1cf06d111463da84510ea21d5c23e87a88eaf1ed4228847b0ea31d5c23c875088a31d743e2847908a11ed6239846b0f811ebe29484eb0a6615aa3cec53f0bdd1e5e392869312c91e560808e608d2f18ec34b407780ea01dc0cf475d864e01d403b875c8aab15543068a808f230cf434e47878e4a1a4c79a475d839a0672228c7af08e61ea20ccc3290f0d049e00f813d026a049c3c8819908e21142352c6430d491146228875c8f2311443ed478d897e13723c3c20304fd1d263c88794824f1d2400f8135024e05440a681990f3a1e5a093c749024e1e1c167878d0f3316cc3cc47918f2234fc0bf8d148f2b1e546ba479d82c601d403b8d731a1e061469b47998602173c30c872c8adb07842b6479788da1d5a3c6c33d0fb9066600f819902691d2600f81350f1a1d240ccc07500ee05340a881988f1b007c09a813d089e1e323cacd39030a34423c8c17902f634223c6c4770f2d1e160f581ed0b491dfe0388a808efb024c1968eb68eeb01cc1f086548ee3045c17c4265818e0994760476d8b6a17ba3accd51075e353239bc3f707551cd62c1873387d21062131c28304c60d6e0f2824a850f0a1c1ad83448e630114035472f8e6a1c8a394c4bf1c21138627087219c1e173238fc46f15ed1c7623c8b108e3715d438cc6170e551c5e2b48e068e2b0f0c27547138a120e9a384c02d079e0212383c46707751c1612c80831e3e3ce2381c28706891bf6353862c8df301e414680aa8deb02e402e40f581ea382a378c0571fd91bbe26785c50b490ee615183b91e711bb60ef825704851ba676982a68dcf03bc09e46cb88860fd41d543ef87de1b2a35ac2d506560bca160c2c10d691b9619e8e688dc712f426e46e18c6e1baa36fc11505e51b7610182f0824b03a40b9411f824a006408f46d58a8617ba369c5330bd11b2e1bd83a6873b199c38042e785ce162c26f4395872a00741ce46c786ea0e5a362c64905c51b0e2d084e68d7b0cd418f426180da01c413046bb8bf217a235cc2d505e91abe19182f28d5b1a8c16089648d1f171c098830e8a3b150c28e4687898e12ba340c1cd06c517ee2fd82bf06d116f626584c90051163e2e785699c860d52130c29d04c1155e3da84790f9513161648320892b0794126442780e601c420444218e4e1c02204c4bf0a3d0ff6146834c87d701cc1f1865487b301d406280aa870f0dcc1d24371809a3ada19fc37103560cfa1b8c3711ab206cc6c64371836206b40da8d5a867f06bc0d68d6e854b1334257424781de05ca10ac08306e207020bac0f502e504ae0d882fd0255059e074818902e5059605a803907aa021a048c5350121058612b81df02cd00460088dce81af0134760401182c200446e180d7015a1b0c05b80bb015e36746f98d87027e05946948e7103220124137821482cb04fc7528de302ca1dc206bc0d70d86058409f8175013a091a136c4d50811091e6ce81451acd05d66a781471b39035e6c3801102c2370c1238175067e035a0bac1e106b609b206bc01102c2370c1238ea501a20e1c09f81d302ee378c0f08059035a05d415280d701be37cc6b383dd026e112c6fa438783c209b61c38de2842b09b4331416583c208540b2433f81a204fc3b842479d4a07846f18165027e378c10a81e101a2074c0bb86bc842b078418b82470d021ab40d6834f067e0bec10a8d4f026a036c00c8494870f0c5c2ab856886fb0dfc1be85a486ef01c4754435786560bc20bac071062e05d20b0cdcf02c2361a13ac2fd01b2152474d812a82c3058436180af1a52058436180b704ea0ed46ce4217842e378a13ac1610d86004413a80bb1be60a1c03a80e286330ddc1cb427582c21b0c05d80991b8637cc6a780db005e378c0f08059062e091c33f8e8f0afa1f8c1b584e904e3) (ReplayFast.packedGroup 6 0x27e2541c331150534de1b98d1a9a670c44079c0f30b4934c62e3842c8abb14a42ae824a9a3f04440144d1b85ae0b640144a4785b60b7401440979b1637546e48de9012e35aa4fcca47067a27e268bca651e6a270268ac11505f1344e19a831a90630cc44184d11947a0cf44f649e786720cd44f340eb81d603b42d24d0f814607624eec2c9058e27723c3c7871cb5343619a84e096e716bc5b94d0b8a86342619c869c99bf007c66f48f1897e23c25bbc5ad0b622dda682c5ad0b6628da67ac6e7033533be06480d68a7b14f461d434b81420d2a675cda71b6214546d64ce786e60ea228cc4bf0a31339665285ca940711b423c8a0299c707cc616cc2d0b162f42643ccd905e126ee19c8352935b26b423c89ba98ff31fc6434cdf802e048403b4c8d8a8213ba208cf2908211c7e5a4846d0e3d2d265868479169132066408c8c969b08ac1884a6799022d3a2f7ca670bdd2d0e7cc86ce942f028c250471d8e3a11b45a1471d8e3a2d32502ca1708f2281266dc47308ea27fa268c5c30b4a133c2684bd197a2137266cc1ff041200a266bc5c71ccd1bbe21586ee99a73ca42064cd18ca218a25e8c63b17a12efe10482f6973b16cc5df4b7187c60eea2dcc5b90b7e2dc2567c391071e2b3a5ccc16d0c16124a173c10105cd2e5e5cb8b9917393336163810105c9332e2398b6a9993057c0cd4cc7871e2bf2662c1ef05e1251e3598bde88d711ac239894698d712fc28d47d7858e07cc3eb42c185820b92579c47515e52d566358b548d6f185c35b4cc388561692660c543192d32ee2a18c3899670a742ba4cad88f22c6a5ccc5411731210e0808842936b11cc23a89a2934f26d423c89a69937150c64d46ab858e0c020cfc19b0d56067a654c5430ae52c1e00d8027072d2bc65838af095af2b1423a8ad6994f0b1c2d982fe901711ac5a54809901611b44044ca58b5a16cc2d78a328403132c10084e69943130c2a0851a993f042474981c0993b150c5c94a6b94d617ba64dc29d192f1c6c72d495387ee0e9249dc95308de24ea5bac1f30b5a396c70887250b162dd25bdcb7b18d711d42358b0c96f72dec2378b18961311d42358b0896ff0124063808e963f2c7c235847516252c7e58f846f16fd2de658a846f16f12c762618c6a91f32c74468847511f12c7623e84771639325605e8b90894b0ce47038c3f0e4612947048e58972b2e5423a847711912e5658a847d11e522165ca8475164d21fe43f89a708fa221243fc47508ee21fa649c46f118528564ff846f1429185630a85cc992311bc5464c8f968e11bc57a4c8d969e11bc57e4b45968a11bc5794c8b8e42259a5a1c46f15f52bc65a1846f08d62bc25a1caef08ea2d0a643c9b308de268a642c46d08f22c22641c46d08f22c3263fc46d18fd3206236847916252efe1638bbe98ff11e44d24b0788da11e42398b06902703fc4094c7d934611f44404c7788f22342466c479119924f623c893c98eb11e423d887e98e7121c2f64c7188f226a2637c479136131ae2e7872b0c7e13ba634c4bd0b5e3842632c4c30a9a13ba631c5c5062131860f98c45988a381a62fc47d15e5317623c88c898b707cc62cc2c705c5231e4638c57118611d446c4c5788ee11f457848c788f211cc23d88c698a7012c75b4c5191c611f457d4c4f87ca11a2626c29904f1312e00e8eb698930f9c1f98584988f15343b64c45858e397a3cfc3510bd61e7a621c96505ca0b1c4ef47018e4e1a8a333c7010cce259a620c3310e2d30fe19c871697ff008c0128bff04a530f6012801d024130ee2d385f50bd130e62dc83390bdd30de26185af177d30d619a8e5b0d2a1a2a515ca2b12c930ce2a3869c9863034c20d4c2d9cbe1742614c7250ba1308e2da85470bd930865b4854716c52e5e2a1854d172d307e2a1854d16c91fde08181010fed273e2a1854d139d10b621685a4873b12fc1ce8968983b0cbc3974c1b8a9a1a7260cc5f90971147e2628e551e690e761ce851e982f15045b34c158a86186a609c5430d39147628e85430c861cf42f747278e4e396a270c5470ed90a2e1c784e083d307a414582529823150c3c84c0f939e15344e94a4581762912372c5b90dc908560588214870708241c14377835a0dda354c0e70d51105e0588416978f16d45e3400580da001213ac1b104e9021e01b80868d0b02d4342473581aa1cd2189c0b506252fae1ed8bea97b300d45ec4c0981de0c5a36fc32b0dbd301e19c8e588efb03243be424581920912335c0af0cd5301603785d500e63b62343c5350d0d09a614682688fab0ca43ea4c03822a1ad2296c28b0a59300628383a697ff02a47f24bfd80de01c42624bf9851e02aa5fbc3f508860e1a5fac77708f21dea0cac0c503292fce2d18310918b11b423d847911892bae2dd85b10b6e2eba574cae908da11e44204ae9909a11c43f64ae795ce2ba42a08aea95cf151c2a18ae697df054c51448758086039c0a5811c90e321bc43a839110e1134626880288c3716b430d4bed86e6191a5f5c36d07960eea5e0c4f713dd180619486008deb0cb42fc8bc08acb00bc37a45638ac602a42b241fb83ba084c0fd86030ce52fa6023806a89bf16bc25e84df0b99186e30d85ec882f00d420b4be7834a02f4378477f9e723d643bf4be580da01cc68f4be39bf637d428a8dd297c3117c0b54bdf853a)) (q (ReplayFast.packedGroup 6 0xf9e148834487870f9c1e1470787c21c1a77dc19d0092066a77cc23f19411a9628d86a506353bde1be83a89de717e436943f38a520fcc36c4eef8a6614dc1614ddb99ee377c1d78dda9d37056474d4717866206e438b46d38baa1b4a776c39109b53b9e19182f88e2b02a438a4bb385aa045c17a468f85aa1a3a2b4c1b90ad12e16196819a89db16b47738b850b0e2b8c2768bb29dd70b5466b4ee78b5a16bc2818b8a9dc70ca4101818295ab11e456a4b0b88f22c2a770c025003a046a444cee101fe04044444ee191c203f44de4edf9dba235c07e89b29dbb03fc08088829db735a46a8814319fd3b6601283c28d0317f419386809daf01b412c84689dab14e420c4ed18a8215ca766c53b09cd3b2e29f8da69d9302f42344cf5847e3902418ccf502b9209605e8eec9027204c4188339067a20921b2c32706c9001e1ee80b5079e119c0b5865f1d8a039431783bb000e02121cdc0bf07353b0e1918e5c9d7f158c2b583f30a51018601983af00c13aee27b8736871300cc1d783889d7304fc09a4567898e139a1bfc4f71c362f042b3851106fe14d42734eb586e62f023bac1a90ee9018e71d862300c5084e17e82129d6711242ff4eb187be3bb25c7c01d00d5194e1bd8bc0877b1e141294219817636b2097c62b0ca500361ed836d0779002e0d8805705fa002c7768b8f1d1e003c10c400b8016003409740f381e203ca756c571054d018605d80609d53095c153417182a605c233cc0710cf13a8e1788e5d009e047273fc539057239fa6b3c7ed08da1fba53fcaa3066a2972521ca4314fe0cc45194a39945e2af41988a7893c327844f8833d1481278619c833513bd24d65218339066a278248ec4470882169241bc837122a247419e8934906f359c48d8331125520c64098831106d204e409882293cf279c51c4e9f9c0e28ba207c7f710ad0e2605d8389081d058605e8160911b2114443c101135119be156866e82470144091440f8796103a40ac4b308b51fc63f888dd0202221a409c815102d1fde3fb881311193a6e0678d7c9d332884532833115592b1e5698479158d1f0623d847d15e91a5670386951c05066603a807903311eb606083b88f531eb43e0846f0f511c1603d80790e093a5e6cc81451ac53a4e0a18d4a85830b2416047af814e029403d80790f5d3a361018d149d133a24238846d114d3a26455847b14b13a1e03c807b01213a1613f8e83818e3ada73fc329040609e22f7c3350bde312207cc2cd01f20b9273dc39112cd39e606587309007200c40d81030fc904b606c81b30259328e05d80b9194539de0ee82189ceb162c17146138c26136a737c5a9072a32ba736c2250475360605d8d808bf7073c2fd48e391de11b44714e6b8b520e52445c8e30202222a5a8c47515e92bce5798b509cd314dc266852a9ccf0cc47018353189b08f46264e5f853218ea72cc4430939395e05c8f6c9cab172422d4a9f953e00a25fdc3f917f51a2605c81df0062095c151868903ed070e25381c29c9f015405c816c993f03640d28c9e9c8b1c844b44e41867a0b3c18d4e338a86146a2acc4cd0ab12afe23e808694872afc521833d13e5389e05780609c3f0fa41d5469f9c060cc434f47198e3215da70ec03100bd1a36303868c9c3300b40414e17864e0672709c7850495383e3c2852e9bff00b402f4dfd859e0c721dcc1df04ae0ee26fac32d0a6e30ea077c0ef026d377602181209b4f14d46d3430380ae01641814dd9945208ea6eacecf0afa108c69f4dd381ce04e26e6c1c7064e17ea207c3db081d36ee08089368f23346c014810f05e50fc61f883c28e1f151c3c84407880e0e342b9870f09b5363e34e8d8f192d36de6c786d48a33150c6458519079615ca6c7c32f1b1d1cf631f873c9b6b0c8c0c14db1836a190a360c4e10d821b8a6c8c1c70451190e06083dd1cf518ee25f863b0c86364426e429781820a5a6d6c0551f3935de01780db02f202dc0b58d7700bd36ae06d81a302d507b6127824b03da12ba6d3c4c70a55368e164831c8e331c642e64d9d859217626cac2cf06620bfa6c8cc6b03de08f413c4d8f85320d826c3c1411b0d156629985589a2b0cac68a4d8d8bfa3a1262bc47b18ad021e05980868357068c0d54d87834a34fa6c0c3af0066017a6bec04300d51b7619486dc9417287423c8a0a9af30b641794d31859203f4730489f913e11f45054bfb85122fea160c2c1189129ae19a8a6a953f291c6984a75864e07342fd47db94ea2a4423c8a9e8f5b11b423c87ac800702cc00147bb8f7611bc3ed4d779d56187a676c327039a068240ac33510292b5e56b847308f22b2a187c349061d2b0e0288120947328e45614cc3878a004a5b9c5c719852bae5758b72992311e44e04a7588da3242538ca7119da29d467043bf9e2a0efa4fcc9f9002535d64908479123d35ce23c89809ae3095c1a94d6f932211e44c745598ab214aa6b6c2570d1510b62e1842c8f6b37343da8da69a8f01ec6a34d6786720cd44894d5f866a0c726aec47308ea2a326adc283051214aa6acc2830495355e6ec8d2504ba36aa342c0390d0935560f282509a9f03bc09a4d4786ea00a21e3c3c709920dd42734d418152092a69fc0d9025934ee146825287030e041e14d39826e0c42543c3f5074d28e654383311471312619a835493f331241e249e793ce) (ReplayFast.packedGroup 6 0x23e17982d905f239746a880990106091c6c480db05be06b43e5804b1a5600d40bf80b300063744296835b1b8a0a3c02c81351bf204fc083864107d638846f940838106023c17c82030095023e0958ddf0106023c6b4809906520c8c13981951e1a36bc35c801919fe3b6c0b98d8904ea0d1c6f242759cae187471e80b9178637142968dd103be095c33a412b810635a404c8d511d160be417a86b906520c8c16b8f0d1ab23b6c6e887031bca09d41178dc4810702646a88d2b010636bc17c82f50d720ca419182d905ae05cc6c4817f0256377c6ac8dd104b621a4435886d066209f63818de482573544695808f0132020c17a82d902e636240bf859b0b460be419183291ad20b7c13e812a8107080c6a8808f1ad2020c6ef8263044e37446e283451d4a09d46f2434584663b6a041cd511a5600d40478d6901320b7c14c808303ca14b41ad852f1b8a02846f282fd068a36240bf83c1027e09f40ea83230bfa0d821e0c0d9078214c21a2c0991d41020e6958099011e354416f8dd1010605fc7508d8884fb04fc7828eda810709640598d51006a35a406c80830c5a1914083813f1cf23b6a047cd511ad2036416f8d9f0282069404785651a5502566d782f504fa096c16b8ddf1ab23742047c56d06460ca46cf809905be3c3467f804b1b5e0bd435c82d7011e0284063824b068a377c6e88de506a21a22047c56d0652026404a404b8132012c27c808e8adb35446b48d9f01320b7c17c856d1a56012c27c8203011d15b60d2814101b2159601a81850162041c322862d0cca1a4227cc099018a367c6a880c319fe051c01780c71bbe02b416f85651ad2091c6c480db02f2068c0838e95055a0d3c1a886231bca13e41848dc48acb03140618d9f1aa2036467f8147005e031c6ef80a305be15b46c48179020e0ab431185648adb05cc01286c30c3a15b2361cec71b0e10e41d2456d805e02dc0a3805c813305dc6a882df0132367c3fb8cff005e02dc0a3805d0c3e3a4408380d901b635a473e8d8881331fdc19582f305b20be40bb8d5105be33fc02a802f0d8635a476d80d9020e1904156862300ba159404c80af1bbe34ac131822700ea37446e2856d19b11b0e35a86c302a2353a361c32b05e60b6435a8eb90d6a049c6a88d8901b601bc017805506560bcc16c82f903ce05dc16f81070c821b0c05780b91a56377c025822704c600a46e28dd10adb0dac2b646c39aa20b7c01781771b12036c36181068fef0cac11b82f8825703640598035196a32dc08386410c8a3b1c316808304b237442968e0f1b8a04ac6f240d581aa106a3facbab175d1c060438ed31de9058e0b1832d118d1a364418810881f1fdc20788e501fa2702200c8b108e211f454842a38ac20a920b1c44f02c5014e0298400840b01bc23383e1173107f60fe82050051071605e82a30d1a07122e7c8a3116e0cf444744ed89da3c7c40244ed81fa03fc4c142c189ea386a0b1c32d0652113441984ed02c622044718d671d1216b42e787250d2625943808a3908be3b7a0b1c4ed10661134194832d02c620240dc82c11ae606e42388bb713910b064df8bb71305058e0b181b901fa0b04744416390aa1fd40818f1f0e02058c426485588f62154515882889db13b4441c47b08e22d3a276c32d065213b4440c88308da2202276c329089a0cb427687ef9926235a276c46d11de1fbc45584ed1dba398a419c44d065a0c94419888b116120ce1928329065a20cc458c8b308da22c2419c47b1066264451e8d311555222e23d8aac9023239423c88d28feb1fd444580ff01fa26fa3fac8550fea040c4084f2588e62392791c47508fa23da790c3311bf9228e19a83311145241e483847b16d51c063808e429e3f3c7c45381010fcd3c7e08180fd105136666a58d990282358a78dc22f03d209da74bc1dd0ce6084a698c5ad1a61369e70082250526369a727c179189128e619a872e93c3278451c4e43866a368a713c59b0b2a16742d183bc9c3303c409e4a238b6616b45114c238b6a308a0dec1bd176d35de0d18d7698e716dc6394be180e2393a14bc3df052d0f9e0d78be0800706b4001430986120f9a6ffc1591af937d62ea8df49b5702bc6ff4d3f805a389a699c1791b552bae2e48aea9993175453642dd85ba34ca2aec5330ab91aa600c86a895d716b457546358c6a34fa5fcc4af0a520fdc5fc4371818a0dc2293c2591c311256147852709291ba605986e901052fce2cc8bf28aab06d42f58554976f31247218e5a976b0fec2bb41cb864e0af40e5836886373b9418d471b8e3617325d8c0f719912ad62d48ab4975b12f427746c583e61b125d5cbab175a15345d84bab8a86151c5d54baf975e2edc2a08bb497773a5c67c4abf80da01540578bba8ce719cc2448abf04f9308e261854d09e1069e0d481a70e5d1cf625e8c230e7a2f1a78cc529095e0a3c2b54ee580e23b920ecc0d103b13c5e6c98d61028a33ca148c23b0522089278ac547192d159e29a85669ceb07cc70686931cea13723cec4bb0b0e1e742954adb964611e45ae4acf959e2b6c1c68af89e270af41b44f11834a07026bbc1471aed3c3e2fb832306c501f603e82590f693c2e1be83a49e13006c011811c9e0f02840e94f0393423c064ce8391133d203602883408fe31fc478080ff02062032780c85101fa26e277ec54318d5))))) (q (q (q (ReplayFast.packedGroup 6 0x108468d82f28fcb206c23d87e496132c24497455587ca1552584ca3d19ea2a9a581ca3b19ea2a6217bc2d705ed2b7e56f89ff08fa225256fc47b08f2224a56ac54d1a112b36167817c9597285c25c4ab984163452499c933157233d45204a7388de270a459c8b314e504f609e88e0947311e450648cf88f611e44674963957a2e9c4b18a7913e308fc34a4795837a28623c5c5b30f291e264088aa2837b11e450341bb93e2207c3c587891432277c51c81bd176e06ec34e4ac985fe29da562c38b164d2ad650c889b88f6226a3cac2c70f292aae0ab8362953f0cb455a4a238136068249dc0a3058511ae235893a939303ac08e49bf88f22c0a481c47b11d923be23c8b3691d317f470a48e3865e1a0245bc2b506b522c645b88b09017202c2398cac841b14ec10646bb86561aea45ec8bd16cd237672d872d0c9e1c9435083350f0e35b479848d39066232e62f88da917f11ec23c88ca8f831f0446e48bd88f6240a45cc9ab08f226e245bc47316a122ce2398a5c91632c5c23c8b529157006476048a39df63b0470b41ed83da145a448c311111f0b5409b80e705e5222e6b4814519fd220e2e48458910331d463e486d98de2702404c80916c121ae2e484548fe711ec3f9480b90162d5a42ac9bd08f226ba41cc8e908f62cea419c47b18b920c623c8844902311e454a480988f22c9a402cb0916f11fde19a869c8fd32ae436a8abc8f0b0b5476187850f97039c18847ad85ba34e23ccc20917651e1666c8db489a316b41ad868105320cbc2e5872f0e56120430b8bb51b1910ae21584d08ea30744789474b8f5a15ca3a2ce5313591d0e0a08c9e837706a41f281bb08da2e62381ccc104ae3bf21b2c5fd039a0d92372c5fd0ea11b0e77f8ca68ac311ec44842ff867a0b3c2d68d091c0e310439287230e5a1b940d486a10d36193c1f28e4105fe3cc405e86788a93150c2a4455f8abe158405542518f0a09421bec37d1c7114c629888bd08de22e235bc6b708fa11dc56546b7917e11d445c46a58146074a344c6890d231a441e783cb1a4d1a466f583d51a511a266958df307a237b233ece0b1c2d19ee1f684188ceb08dc41846598b463c2a17bcf0905ed19060f786e28c5f1bfc37b45cf872220e22d7c479151115b60f7878c8acb11ec45d447f88f61fa20bec23f0d4901fe1678f2106621e640d5835501be05f40b5807f08fd152630b8e5f0ae914c623e8471159114a62948ac908da2b12294c46f15a9149e3868cb289f32f7c35b8cb2891b08f476544858a6e17a2225c18903a5108608c8d1e87d7039c09b40f381e604da1e0c4c319190e0e7ae868086d708d417c41cf9eba0c8c2fe81cf06c50836106828086b717f4193848c868b0404731408199c233a466e8cfb19fa0204680430982be3c82175c54119650ab61988d711c050a8e2d785410e350a36196853b187509f62578529051e384a13ac28d1c4d09ce054834c83c3009435a83830305075e1e7866a835b0e2c4d4419584ae34620c0c543167105ce2d88a2282d32dcc54f414f83922e1209ec47d15f104ae26382a31e31049e700852a82173a4c67c410786521f2a04ccf23119e11dc58d409580de19f2047cacd15ea0e3c5904089890a120c56f40839cca10846504005800a3142025c8890fe6040c407400588f631da001cd5105be026404182471b12036c04783290646001417d82d50d72012c695803502fe000c0838641055a01fc757809504d20c240448dd0812b05fc06d806f1bca06b433d8dd104c614b41ad828f1bbe371418680a91bf202cc02c85c702da12841f28df68007091c6c4817f027e000c6cf8147046e33fa001c2471b1238c478381d319fe0d6c05680d11ba2377c00185271bca18b41848e8f011315246e24005811e0c8c19480990106091c6c482df1aa20254011802501e20bd40258d2b000a0d1c1238d8902fe00d406d8de5035a022432c8ec50c8a18bc08581271ba2000c6ef823319fe02bc23c8084824f04fc1238d8900de098c296835b051e377c6e28df9016601640b683e5030237da044c2471b1237940d685cf02d100160bf803501b6041c320807f000a049c6ef400582fe036c01a81070c8a02cc04482591ba214b41ad852f051e37146f28df900b206b400283e507c637dc1f88df2812b023c19180990106091c6c48d51012a05e40bf8d9f1a5603140eb8135089e04f204ac08f0646020c04c8135027e025402c874b0e8a1d0c6e283310612379204ac08f06460ca46a880990106091c6c480db05be025417a804b1a5600d4095810701121904322807f027a049c6ef82591ba207941ad852f051e37946fc81ad000a0f942258df6824f098c0934095811e0c8c1948d510132020c1238d8901b60b7c17582d71b5e00ec0838641055a01fc31180951a563c3467f8e571bbe3564093cdd10cf609f204acd5105be026404182471b12036c6d7803b020e1914316808f065204ac04a8088811f354404c8083048e362416f8e5d05f20bcc09382d9011e377c7458263044e34ac6e88dc5006a05fc0f08059029e0dac66c414f81b601bc2cb82ad1d72041a095c0b1015e367c0a78cfe811f0be4101808e8113036c0bf8088811f397417982d90106023c6f28135027e166c2d182f91aa202641238d8901b60b7c65a8cb70096383c6958dd1006a05fc05982590111) (q (ReplayFast.packedGroup 6 0x2f2c52f47e98b66172c39286a11611118e1b78011112e118c3f48b5915aa2d823f4ce070e5a193c395863f0e4a1a847068203065216cc64588f115ea1fa457c85391cce0d02231cad915aa2b72214c90915aa24021b7c5b31106172c39286930d420dbc2148b3b0b66172c391869b0e4a1bfc35086931c1a10e44b3878d08c224345e5898288c3316c06e4429954624bc62d899086df220c44b8b45087216cc2e587251c1a1e344b382550e461a6c37f86a10d26219406ec03f084e12fc2d982c71ca607c45ce830306de037400a85971eb210a4230846308123c8479c48978b66172c3928e0d15462a344788a8a910b0ae429c880c90ef11e4528486991e227fa3c5c2c71ca61e2c2198c3690cb1d2c4cf47eb88f211ec3f5480f90ca203c1638c368fbf2a941e08aa88d7716ac35d43cd8a821f7c1e685728e071c0c4b0480d84f20a047008dd889e3228444b83c11139084626180830a820a8c11e84f1053209dc1088dd88fd315045d641e1865607820e1c0bf03851f661838e1881c303846ea43f387e614aa059c0b31dad0fde05c8f6686ff0fdc1bf47a985aa3a8a03ec29900f90e6e0d4839a800f06bc00347859d02383a0e1c1a903850f062dd83c08e9723c472289a28e070ab453b4385870a130426d46ef939a25e44e58d0b13291abe4d7898f12e6342c4d844bb9ba604e416c86ae84430884155823a8023141c00884bb1d1a1bbc5ad88c68ddf004477184bb1d1a10fa25dc0110b9212ec1018107056a1aa4194866306b6116a354c04900863c6c11d45d98742346a2b6c28104fe133e15582528977220c0088ee30a0e10fc3d483a1023111961c7838d107d00462818010887f303c46740118a0e00421a0c38f071a29220b9cb03125901de2d5880d177e0d02008c07702e6300c00888ce80ef05cc03b843f064615b221fc011101505ce2e4843f0b8a0b54111831102e60c8c6da86a91d46116c22ec75d175505ce21f82d50b8a088c1868311065e00442d58ebd02e6223c09b87ad0656039c25d86b903de2ddc7088abb10c215a447f4431897e322c21885d8887f004468285c900ee116c2e587250d42117423d8383087d01de0088076864311ec190833916d901de68285cd0e4a1a8422e846d00ed11765d78a1e887f22bc48288a110ee33d4484432188f615a4429429f9552287c5b4894f13e2298a03bcb8d1566289c53789f112b5004603b85c505aa088c186832f0022300c3468c13119903ce0528348802301dc16a85c504460c34188832f190203cc1918db5111e1aa46aa8c130e5e382c14f807b0fb21174008429f844617141d0878481e7320416a85c504460c34188832f0b563af40b980f301de04dc2cf84bb099e039c12883490d7202a40f78e5b18261cbc3928e0d1fca1374008845d170105ce16a85c504460c3475e8f3b08060d240b980a505170b542e28223062216ac09986ef19b105ce35c8d7d047501de274852900ee10fc0b98323037715b44354173837605cc14f832102e61fa462f838f051611ec0f78d15115a0bfc45a41bb82e6119419185cb0e4a38340dd856d839e1b920ddc885118e06ec268c56d1a2911960b9896312d628847228a34887f01dc44143b98bd610fa0ddcccb173501de03b844f03750c8644f8a1d145a34540f7828a853f396c39286ff0b5a304c2a18cc113c220dc635829f0e520a7411f83b8837701dc29484e903760c8c1908e5b09a21c9470686ff08ca227c4348ab50e061e32232c4d10bfa0d3c232874b119911966c7854311f90c8659c85b30b961c9470686a10dfe2024190890707070e0c1ad432192d229944a882cf047e10241908465169d06ee21c8a831cb61c943968e0d0c9e2b040dd8bb913c627d448c4bb992d22b266208916837727840dd4ac19506396c39287e918ba317c2368ab105fe29b23f4ce5b0e4638242d689e10fd2304c5644a8392c625ac5108a35071e2ee24b5c5b30b961c943968c5d0c9e25ac5418ac098bb1a84706896918b901de72a88c706561b7c08a8d1505b201dc1d08cd898eb082402882f893eb27d4637c29d1e612a0e14e835313762a0a62fcb6b14c20bfc5534c5d955a342c5844c51866a304a620c9ed193628823a5c5b30b961cac30b87250dfe1ca425f8c130a863304719833d0e951c362a1870d0e7236dc2ba4c3b8a8632ca45acc8b1169303e56f88cd0802342c3464869922e11ec43448b5916a11ec55347e993c21fa23c8cd1b0f212f0e0e68ced01d2385a5dac85f106a32ec431484388e611e44214aad96d629945568bcb12a127464d68997197627423c5c4790f16211a3c8c7910046321a51cca39143d2ebe5b48b6d129e33d45314bab865607341ad8119056a0af4012801d1d82382c0ce4b99981e26b2584cb0915591fbe46287ef16f311f446fc47115dd23365bc88cd11bd2de623d847d15ed1fbe46287ee919f233c09e4a7394e626a25adc325056a1b9247ecb5b08f623f25abc5431745290e6f28de31bce360c0038d24926b24d45214b45990a2d125a9ca5d16a311e45264b3b957e297245fc8bf0f812afe50c8b5b12922f2c5514a2f83660f9455f496392c628ba4dac175024a0bca4d3c9b5134d2ce6508847914412c6e74c847914222c5e54d833114a9108666d8a048233046410481ff08410466195835705f2046468d44218656) (ReplayFast.packedGroup 6 0x11cc4d3807f162903e64d3815515e5037607c80dd02e6004445f8ad50d1903e606e832b03f2069c0e4811503361b9c0d080f901360572130c32b118d07e646381f906de03720fcc0dd02e6069c0fc88c7047f0aec26841f9918e03e60d38e8d01bb03740fc843e81bb05cc06e80f90a161abc11f8d0b192108fe23c89bc81f321ac0d381770946037426c8173027e142c151829f1a1608fc07c8479128508fe2d985cd0e461a6c16383030e5a193c39586170e4a196c1308bdf19660a7470280bf0a8a08fc30a40f982ee03e214fc29f08f225044f88a52854716cc2e687250d26394c62281ef058e1cb432787231c121cac30b86a104aa14ec1968e670a060a8c6858757086611e461b8a4e85471bbc3b688ee8107140c40588b10546313404142a391620a8c40540f981f224820fcc50b01b903e662285b30b9a1c943498e5300760b1c391869b0d4227c41988f210d2a0c0406f81df03f219bc08440dd82e6069c2128461110204fc25188d300ff16cc2e687250d26394c622803b0e461a6c16383030e5a193c37f86a1097e322c21381550fae07c42188b9d08fa03e423880dd084601fc2be867f0d923ce46358b71081111862308a7308c216cc2e687251c1a322c3a58f0288c3069c21285b302e6173439286931ca603dc09f817702aa069c2d981730b9a1c943508461029e0c245a944618b6605cc2e687250d422d4c4f8893d157d1096212887f084a05cc0d3813f172a315c0aa4425900a05dc0b981a7027e269c0aac5b30e52322c01f85cd0e4a1bfc21384bf0e461a6c3508693058e394c0f88b9d08620c0c2308423084a0552268c8b313e2257a108c3290a72041c10182b90dba045c14082111d6d10a625f8e0d1eee1e341628cc482e710040d384d115720cdc0d384d10b5e16cc2e58725085217e4350847902e517e6350814f02be11e454d8f1d147510a62d985cd01ee10a22d7ca9d0b66142c2e5872b0c7e140c3ef44d1912e16cc2e587251c1a1e244b485ae88531c943498e531add0dbe55c81a6866f3574550847915250aee2d985cb0e4a3834268423f866e0eb2108c53901420aec7138278834f069c50581a715be069c1088011047e10a467287250e561c8c37f86171c120dbc2fc87e90f023be414e87b08f03246c41b8c128bf317e44f2436f922a27dc4f9836f13a910a611f82110022069c21445f9946228dc19a8c4688530954672872b0c2e1c8c70484290bf211e450689d71412343450845f9943e286c4ec8d0d144110a63c0878313ee1c7c4fd423f8a16069c108878b085200445018917143628644ec85d1047e1c9437f8c6b0a9a2882214c5f90b561bd415c8539068e27e2108c1a7042210a43cb879512fa25ec628896e8f2b174439586170fc22b243f487950ff2237441147e9922630ec4f447e1904227943ca8a1e8f2f25c440b89ed02021e5c4ea479582021e5a214c50b0f2908460d3888302c61744395863f08521e54103853b0a06203414c8a39194a08443d8ccc114651e560d385d10e4a1a4c3ca8a1912f2207c0808c428f2b17443928e0d0a5225a4434478b834e1082214c5d10e4a38340b1850b085207bc3c687948e3f150c6608c13193a36c42b9463b88e62c620d3c1a70e3d118e43b8a608853141c4424321953211e455341a78b661ec431d801108c6172c3958617034e1f841908d0b0f1622f423d82eb10f10c8619084288fc31ec420041a78f62069c44182070a06058c442843e8097012c44488528f63069c2d984630b961cac30b87db0c7600443d887e11a161e2c236895d05d62e2a3f0c1a708c61f6c31d80110f621f8456a82ff14f91f8654289f112d91ec6105832b0b66172c396864f0e46382439586170e4a1a8429d8e670f62342c3ab847914a91ec612a8a850edb301c6848ad5187e26ec2a781a90aae1f84764475796ce2b742a0875715f918ee3ed8463034e18ec28185b30b961c8c704872b0c2e1c94349876d1a161e2c3d889d105d624423d8c2c71ca633342198c3710cd1e2e4a882eb16cd1db63b68e530dde3334219880e8ddf2db456a8b648c771f6c2d984630b961cb432787231c121cac31f87250d26069c44182070a76140c0b1880d05321bbc3c585b30c761db65cc8c3913a51bbe2d989bb16ce08445b6463b84222742305c92f15522a9477c8a3c8927102c76844638a16069a1b7c23f0105069e231836f0b66069c00884930b961c94350876d12662af2249c63b06dd05ce0b98a9a834f0dbc2d988830872172c39287230e5a1a4c704864f0c761fa4239846d08f21bbc6038d090a9e30fc4dd81a7017a124c30587b10f6605b2377c9cd199a218a31dc5b30b961c9470689690a51118e37780110c76118c1b7876d88f22c9c56a8b208ddf18ec70387231c121c94349888302c60dbc3b686ef15b51db6283888503de311463846ef8dde33345da463b88c6220c1b7876d002216cc64584791c8a12fc703872b02c620d415c85390c762b442a6808e906b20d45968d0b165520d6703872b0c7e16cc56a8c8d166d1db621885b308f239144ce44319c0e1c8c2d9843088c70dbc231883500222adc2d985cb0e46382455e854d13c21db241ac5b30b961c9434987e9906a33344ca446386de16cc23c8e45151110c6163843086df0dbc00884630fd2381c39286a110ca2b5455648659296))) (q (q (ReplayFast.packedGroup 6 0xb5c6ac88c701aa114416c85a10bfa01dc22684a308720b7c1b1814902ce02ac1d180e307de0e7c0be89ef150e089451284eb067e00ac28884d9119a2f8c3ee809919d60164348815503f634846bf8dcf016a08120fdc1fb042e096c28a8d2c86d717546614337871e378211fc5ab0576013c17681ff09ea08fa15dc4fd047506ee19182ba81030e041bd80811c7e1e120becc751a6d0206724855907dd000e040817d0006376c3ac8ae1037502060408002866305246bc8134860321841c7885285ef12c420a42c589ea247214fc4c70a6a2fe211fc42d085600a20bfc3ef13de1a1a094c6d91e3101de191817f00ee04a40e782390601073e73c82c480ef05fc03b845506b608cc68a8458835736d41a6417f80ee05fc1ad81ab046a36d20d5c077070605fe03b81ab0bee05fc22b41ab80ee11542fe845902ff071c08a817e82df127419b4077864616ac03b85d502de06ac72382f90b3616840218159139106ae11b816f847e073c0b7832308b217dc0d5829f06c108fe0b7823e839f05bc03b8323056a08d417b8e4705f216846ac8663003a073a10cc2191b5a02bc695423f8a1211620e7c49d12a613aa0b7c3311b6a391c16b8323039e08fc2fb850902dd073e198836b1b6a073c22a436b86623b9c0ab8db50a120a7c78743378e6e13aa198c323046a1b9446343219d7e14aa184c52b0a2e01ec1364301864617dc1b442c58c120be2154c57f096e1a0a03bc2a900ee143c22c417f864605fc1b142bb9c8e0b5c0b742a980ee0c8c28785fb08a906ee05c82a91ee2017203bc0771199045e29d811680ef01dc2e481bb08b10a8e012801d02390a4633182f884c71c4420c424389f63c2a11fc3230dca11520ddc077064608fc0c181ba847f082c03b85c900221442106c2d503f1069e2e2830c822f0be408b85ab041a09e475b80a10779066e14a834c82ff0bcc3ec815c82fb00bc0168d0682df0a441b040ed864616ac08e866305b203b472882350b4a05461df836082530c8c11b815905f103562fe8750813337e46f985151ba1025e0ee867302dd01de04b84590a1201dc06a819b0976158c5738d6b013211fc2b081290ac9026641d89fd02522b4a03bc0d50a12158c286819b09760c8c0d3809901f201dc151883880ef143403b817f113501de20f850d025216fc6138d6b0ba615042a18077174503e607c885b04c6207419e882a81f3107c07c817f0b7e090a04cc1a70a12066c25d817d013208fc5098b4114ae0cf41678150847f04a411f40998ac6026460b8d6a82fb215c40d8829067a0b3c0be42a392d21bac31c847b11d621cc77c88a884c721643fe881d1056130c2a08acc82ff25a4375847b0c6e13c203bc4bf071e359430982c500ed03e607c87ff10ba05fc4174243897e0e3c309847b059e1f9a0a8c509034e2cf40a88944847f286c4ec8917078205fe3178ef882fb14240d388510ff60546261854102f903560cd80d51206066c06a84bb0fe6054445081290a1224242b187c5120105460cd847b01ab2cfc5b688530976287c09485090133158c60f8d6a812f025c2298004812f23e42fb8323012e36d41518ec2812f17dc191817f012e140404c80d51132236447388fb11e616e420f84290e19035635b840b1e4a150c2b9870b1c1231cc23988d4812f05fc2fb83230b56158c04b88f511b2239c47b8b9711f6130c2dd841f197e1c347bb85d3058a3bda04bc56302fe17dc09f832301aa2aac787836105f205441318227136a08fc15d809681ab158c0bf85f70646090c139823f01aa0aec6fd8df9081622ec24388c08577150477840d581aa30c41b4423f91da08fc243890882ff14242fb83230ac611dc5cb829f15560d8417c8d531d1626d4696817f1b150a8e0ab8e72853f09cc1d542438bee0c8c1218aab06d60d82121c273093d08fe45088ed120222bc47082cf083e10ea0fcc2f105e6013c71441ab8b820b546da8323045622420d3c323056a041c10186a90cc5066e1918db51d860b542e087a901ce2d320b9c49307822c020b1c8df118505564378471127103e643083c110b903862d88b1c81bb390c727896480ff01fc041ca03142901fe04180dd00fe16cc0d383210b9a1c9435088cd0392045419584630612066a041c07f135a020c26c832108c616cc2e687250d263164396864f0d420ab40aa408380fe233406e80e10b66020c2e687250d4201fc0d381c9022a0cac0cd815f1e4229dc04185b30b9a1c9435080e1034e045406e81c90656066c0af8f211c1a01fc0088d150c8229ea070c1a7027e01fc07c8083135a31142d985cd0e5a193c39286a10e0616cc2e687250d421c8c34d82c71cc2311401d830319c607c43b7892706623c847018d95060206ac1218eff0cfe12f40708d9c82ab16cc2e687250d4231141638e61007619b470140f981f201fc46640f980fe05540d380dd010616cc2e687250d2603e40a786a102be3c845284155810616cc2e68725034e037403f869301f2053c2d985cd0e4a1a840af8f2100fe11e453040f981ee04543a240dd81ba01fc31d847901bb01fc5aa4083864201fe03f80dd089e069a03fc8c701060cdc0d3807f157208fa03fc1a702ee0cdc09f807f0a16202c6858b1e8107231c0d38e8d134e03740b180f90a1631140f7853b010503e60d38177066e04fc03fc0f908f2) (ReplayFast.packedGroup 6 0x2004180828880cf04540018347023208fc01083290bb6179c2d58395098e024417a85a30b360b5c16c806681230e542638115014a008419485e10bce000c09a868701223c6407681170a5a0fb41fc823b0c1212e209ac0510d8d046600180210656089c08a81f70a21045600180210656140c1068347072a378419585030a52234c1c6838f02c5041e10b88d308ca0e341a0838f020e2a3438b88c2820f224c50788190ad227aa053c0a7067a0ce451d40a793ae0cd44f540a584c2008204cc3ab075202a40518027037501e613680a500f20c22033c5030ace369c09a81ab008e356c11d402195e2008428780030b563bcc03f871c8043019c0108119014e09f41d3402181322bc42298af1013214340108115020e0bcc2ce853c822b2bc404c85f500ce11340128139000609f40fd82111c3e06440c484ad00060d1c0bb81cf067e358c6c180df1485026613e80210ac6000c03f83470469008613e8067022a0d5c17981ff041204445128067022a2bc40108357089a09f40ff86dd09a605ba010c067022a1b7c22c8067022a0bcc0888357041207fc13e8a2500ce04541ab820905e6044401085d50416026208acaf100ce054408a815100ce09f42d082d715e209fc6fa816e8513375c6d9825b1a5d09fe0a88458840703b408b81bb052608ea0a8c06704fa16843d78119003a05440338af1089a09f42d087af023214441b9856682a30bb410182d902a109f613e806715e2142422c8115822a34540e4867484fb13dc0018af1089a019c1d081190e0a01fc3dd4249897a13bc37084dc845b37a4085c10b183e3082110c50908a90846158847908da2a445258335162507de1058566839f01ec1bd811881db0284051856a814b158c13685250a42029407641bf8136056c0d0411d89a6073a08bc2890585042e5b68c1716d5019e033827f0006047436e8203020e1684085850b0a0614ec3ea860104fa1e441ba823d022e3c6405181bf05020a642008adf0d3e3a2208bc27f040614ec13e86dd05ae166c2ce85a3099e045a085c0670216066622988c68217047436e82d70406019c08582b9042214e473f82810492141c1b38e6c821704740338003068e0e54294820d033201fc10b85110dba0b5c2cd859d0b46041c101827f027e16ac16f84e9021607dc6d9410b84420a94085422182b208820fbc25505563a0c1298d2f1bae00dc0ef81f70cd2180c757861f0fc61ac46e5822d1a050666033811d040609fc29b81990f220a4428842a586ce0aea148c53705220dec15242918a6e09f4124837e84fb3a1413c4217842e09f45af411d80ce231c2298291118e000c2d5811d00090a46033800304fe16ac148850d04160be4178810f0b4616742cd85a105ae04d4113429191a6019c463800308a60a4400288cf041a1a3461988be85633a64688833506722762148c4e9118e000c1a3806708a614a41ca8005080208343468adf05fe0d046f0427f84121dc213ec38b071e2c9210bc38d071e2bea09ac5670a6a351c13e411d9de601fa033c135023a019c11b8290833f2c145008339151d04d600188c70b5604d436e8203020e168c2ce859b0cc60074024819f1e0e12d408585e9056e3bbc03f8005089a14241d4419f820e000c1a388c7033e11346e98216833f041c10186dd0b3a000c2d5819f0bd214dc113419f8cc601241a385df04fe08f40cf820d1776001420087e50fd61a54414419f8892116209ac003026a067c19882a9868e08340408ae8833f04d40cf88c70a12113400182058d4a0eaa0cfc003026a1a940cf820b0cc6007428183a6833f231c09a85ab096a12cc00186a51ce20e5410286d3033d081600184590d4a0d1c1b58f070b56389410282ed044b1104223837c826b089417982d9026a29c4574423f8ac601fc11ac9e70fea37a2113c07f0009089674e8003068e085e1068bbb15d1083656f8b1b067a3a220cfc07f078a067a102c23b09fa14420fdce1f0d9612e20f6c0a9127507461d389ef07de02a40f641cf8a66157425741bb858639b20b7c3ab1a8205ba0d5c24b0641067e34488d108e22c420bec1ef02ab234c46788bf0d821a320a8ce0b033d05263d7816881db134c1848e350ad501de2a08b56800703b4001807706460354227811d8e6201ac02182f8821709dc1408537077903b600180ed046e36d2076c8c700060c8c07681c7022a3a3451140ed88a2046400e80030646073c03580a1057a0d3411440e38a1e116a001c00308ba2bc204cc5ab0a2210ac08c40818216358a02cc38d071e24da001c323118e17f4001815100060c8c2ce823505e1000e0018db500ee171c16a88c700b22d3419186e50419016600188c700ee113c2e382d51b6a0c8c0fc82270621000e19188c701c61b942fe836900b211442d580770132082c104800305e608fc1548323118e17f41b0834d04e60a542c285330646231c37285fd023a03b40128e3e800701dc46380e30132082410183230bfa0da40e885ab00b2314c372833108a20d842b7834f05da05d468d82730a520dcc04082a90562000a071c2bf00b30164463832308a2038c17982d900ee11341058cd907421442071c8c701c6114402c8077089a082c11f851081c708d402cc8c700ee026415a80588133114419182f90bfa08fc0dd405980b20abc0d54059855e0c8c17c8b7f1c8e)) (q (ReplayFast.packedGroup 6 0x8bc18a410d8a760f1c725844f1586382c5c284b5026a2a7a07bc02108f211b434b87db1902320c6288a4a8123159c29a84c7012102ae49f8a4f1356237454b40758226382c45581108013002415a85030fde142c07b80090532001415e82af00ea1d74055811302be043424c83e91b190436340832f0a162bac2e587250e561a8430b810d1901044e0e6832711450436397869d0902042c6c6847907f63f842bb8da3135d01d64058b7b19822c7a004c50301ee020c0a48327001214ec13c828100ea364451481e9047501d61a18114801304a407b850b00121744392872b0dfe18fc30b880b16f62b5c45883cd02e500262e48129010603dc0a4850b08b6171c19385a91b22071c098856300120da42ef815502ba08ec089810d060a0c6470584e71c2e01d42de415582b206fa0a4c8c702530d6c3f74111839a2f0c33e40f795e214d42ea85a911d217f42b38111056a0c94140837106d1020e07b8082822b094c583820081ef2bc42d481150a7603dc03f83c7086e004c0cd82b5001103de08a853b0b521fbc196850b0baa159c26383f311d22a7c11e8129076603dc25a8b851c96382a094c53b0b66172c396864f0e46382439286a1000a052428181291cce266c38789968293266434a898a82572964080882c822b04543f7838300fd045e156866c822b142c29a8567098e140c08b8e4b160e06ac0548d5b025604546a34129931a26245e2897e824f2bf47208a488233001444041178a6a131c7008da704360c8208ac047047504462858535098e159c58385030251043e1a881c4820f13dc710868681e7250c54d8b2d05d62cca03cca3b123e3f8465940218ba21c8c704872b0c2e1c9437f8117022a0462008c1b30c69001603c80050b86000c01082d504460c34079807905aa000c2e18223061a3af41458126800b01e42848021000a300c083400580f200842e282d50446004469c801f03c2001203cc02105aa01e4601832b03061ad40a48111021e05462268af08293004438e4139813e01aa087c5c1045634e203cc079020e1134463407980f20084083810f0332170428682d50b563c24151842f09ae16942ed81390305043e01080030d7207bc10581070a1e054203cc149004201e41778107027208ac2e082d5021d04e62e082d503f22d3203cc02102920b540018079176611642e08127043e0fac18740798042060c2f3814905aa3b8c00181070a1e1704093821f027201e4073830e8293008435c800300220b5472e8209000a179c2e0822b061a09a41a480a9052a0c2476c8516825306ac05481288273087410f81aa820f0014008c0111dc60082008c0110416008416a83570fdd00460088507020d04d675e8012820f041c09c81ef026a2d1209cc02105aa0d5c08380031d12100434683350d1a233460d811c821f053418841078042041c09c810f041207fc2ea82d5000616ac2e3814906220c34269813301e63362087c10f110504e61158106821f00840838c0303de1a3472d87251c1a04e446941078042055c2e3810f03060b541ab86b900223c241518107024e05542ad82a318010556299851707860552093c2d506ae049a0abc10f110505562f0822f0b09043e01086b9021e05543cc85d505aa000c2d5868f1dd603cc10e826d02d10556008802105aa1ae41ab853302aa009c26a8157078615e425741578a66058c25781570ab612820b1c3f102ad0556008802105aa1ae41ab8799021e14cc08381550611055e0ab88c682ab14fc2bc88c702ae12040aa415782ae30620aac61b0d19041e296852f1ab2041c185412785aa0c3400186b91e76049a0a8ce8908021a3419a8154824f0c44083c8750475004601082d50006041c601832b06ae049c2e2822318c60044186888f0baa03cc14541398dc60472093c02105aa041c1ab81ef024d04d609a858717a104d62e587290e4a38343718b8708da2d8a093c11d18d22d1208ecc8f08da2c2a083c02105aa000c2d5811d020e17141118011061a175426680f30f5a2dcc20183490c0a157c38a411d80420b5400185ab020e171411181a70022335c2ea84cd0b4a0d240548658820f000c083411996da042c3fb8a62822f182c5534115821632cc490894b1a1a2542083c5d10e46382439586170d1a100446788bf0a8e3434659892108f611e445240a5958a2b92048c3ef06be12ba033c181166100860018021065602440528453044e008419480670bce04541f781d1004e0472048c09100ce142c1ca409180ce142c287809081f320ec2e7883c8123000c0108115065614a404883471bc214a40838091856227841c7893513ce27845878ca50e4101e626a807880cf019c010832b0a61019e001802100ce0454195820d041605f2033c06701220266286839481230294033844d0a1a0454001802106520cac2ed85ab022e026417a85a30b3609442298119040a3c3417a82d9027208341a381350122049c6cc80f910bd02466cc8090826b08341a38337024f158c116411981320bd416c80a500ce113401084530272000c19582a8822f0294033850d022a000c01083290656179c04c82f50b420b5c0d584531ab605d408b8f0d041a0d1c05081d30e9237846ab8870822f080c093823a81330294033844d022a000c01083290bc2026474d8609008612e42298a1700d5026622680988123) (ReplayFast.packedGroup 6 0x30c67981e71b8e032c6c981a9019237141ee8051015a01b4332860718da2f846dc80850306387402f8dc11b4a00ac066408581d6000468e80c319e6031c6de80c91b8a079c6e383dd0196364c0d4806d0c0e2f846dc81eb018a03c4050813f028e07846a282d50092092c045811a80db000468e80c5018e36f406181e71b8e032c6c981a90192371425380eb015a070c0e08351027e36fc18381e08003079c6e380cb1b2603246e284a707ba0144056806d0246103436786cd0912028c04280010735028e0518d45019604946c940a3819237140f38dc70196364c25383dd00a202b401a818502f637040518cd30109028e0648dc501460f3c0fe40cb81d6028c05083d901a234746de81ad03f218b405080a307b234740658cf3019237140b281d71b8207f636c8dc283f307e46a280a101460f6468e80cb19e603ac0288c6d1b56050c0f48d6083f3079c6e381671af606bc05080a307b2347403680cb19e600b40648dc503ce371c1ee8051043107a6078900282f70f546698684818b03246e281e71b8e03146c984a7018602b46b08f171e221994636817a83cf110c50b41ad84aa097412c8da51b72079c125417b99e601447b7412381920f5c6e240eb814631e463d822504860eaa066c26b09ca06b2059cc6d1a7d01460648dc50146014475a8ebb09ee112422181e907de35846e380cd0186032c3488be500ae36f468e8d9302f60e6c31440518192371405680a3013e31e463d8dc907be07f46e381ff1b82386c1b98387058213a416284fb087211246b08057036607e467980b31b7a031c0688d1d1b263c5c03684a70402351402880eb0bb2048c0bb81ce840306143308d868167015c6e38dc90192371405680a1013e0a642b880b31a3a01340628a471b260d341148dbf0f3e1552059c0c91b8a37242b88dc70366015c1ef80ad00da1b5c2aa860d1b7e154c2898275016636e20fcc0c91b8a0f7c05680cd018636f468e806d1e9a07e20ffc1fd1b8e03246e283df015a0ebc67980cd0186032c6de8d1d1b2615c41ea817b094e10420fec0c91b8a0f7c05680a317ee39642218dc11b860e941d780730796009400e8cf31c5a033406183171b2636f468e8d6102f6015c0d28f4c83f3011c0bd83cf03ef1b1c6e1417b810e08dc6d240c98192033c68e8cf303fa07dc358412582ee05ec0928d7a83ef07dc6e481ff1b8607e47e58dc683ff07dc3298dc883f3034c6c980ad019e33cc30e80550ee907de0ff8dc703ee37040678cf300aa032468e802d01a6364c22181fd093a370c1f183d10cee35ec0fc86b083ff033c67980c91a3a00b403680d31b2602b41f281a91ece07f606780d3014604fc7598f16813b3c5c0a3809d1a8907e630e80cf19e601540648d1d00da034c6c980ad03f219540d28e7d1ac107e61f18e211b8507de0678cf301923474016806d01a6364c0568bed17ee11246e38f1707ca06a47b341e999e637141d78e1b1b8107866c98cf31e2e051c74e8d4483a31ce40db812682d316a40b441cf816e0eb20e5c005135905561b683d10e0e3344042412982520ad40aa87ee838f081c00441c5866a2edc671869d0e5e185405e81a90a8e313a0d0ce750a4d06760f780088273005c09c40e9834206740748ddc8107020c03f41bf99fa34042338ce88377142c0f281ad003a092c0548c00835b0794002820e821b162c086879c835706dc62441a783362d0c5f5419b87b60f2c33841998ca22faa0c1c03300be360405b8d9683032c9c5038339152905f61d583a901462e3a0bacee10236291c3e541738ce62f3a0afc59902bd012e025840f0a8e1fc20b7c1fd04ed05a62ea853511d1058e2a38ba682bf167c2d187ac82bb0e3c4d141578b7625a43708c6482ab17f40e58074805300a466340f789b2023c1c880f68293088c631404f809e083a09ac9cf135904ce2ea84848047008c16d821d1a7104c61a586f8824f1a4c350811481070014041411592ca2ec46d1408381062c7c0988115056a044c04187ef064e049c0e383690452177c3f78113064e0cbc34e853f1cb61c8c704872b101615242708b7b11620ff473441279cb61c8c34d87250d4209541a781331016108423a8473024e292419e8c110e1e1b0a099ce5b0e461a6c704872b0c2e1c9435086930b5a28144ee83031016394c42187c314b61c7c19e870f0d863902098c083134d045604189a719c611aa041c7ef01060ad41b28113065e1fbc08a84810e5e3202041c7ef022604cc24081310fde0d9460e8082826704543404131857a01d208ac27304c63632089c11314ea1fba089c7ef1b9a3952088cce31241020e041886c81bb1c9439686930d42193c06e410f9322338c497410d847a344a07cc47b0e9d03de1c68ad881e72114427838b1079038623280f8815706b44d040919d0e0a7a046c17709d9020e6718079928611e44a8402987220e3456e40098a060022010c5431651002657885c9005211643f781c9027e0244285800904aa158c2518697023a32042a38da10d3a186c64b81b5021d0026004850b00522bac2e687231c121cac30b863f012200140108479010603cc03c80ab1a1a151c54780e11531020e59b8b2f18ca2caa014c0830b8e142c04887ef0012001407b853b065a043476685a109961324227856d19be02340148133074e02a408a834904f2)))) (q (q (ReplayFast.packedGroup 6 0x370c00380411af6036c0bc846701160422020c0511b82021c0d48e211b86005c6a2800718f231ec02484a3013a347403280b7017a33cc6de8041048a12c4137809080cb001c00b8d451c42370c04381a900a2370402484a3013a34740328d6117de025204ec3d1082d02562518e211b86021c1f081a900e6001c6798055039e05dc12340658092128c00b8d4500a2370401e8e211b86021c1f081a900e6001c00080d90e86019437881771a3a10e462586468093012420a4091831e3c32024c049002e35140288dc1007a38846e1808707c206a4039800719e602dc7b3404980a237047108dc3000e024468e83d10092054c41f409198f231ec020877d0889022e5ea8d32810b01041198da503be0212028c0870116358402880171a8a03647108dc307c206a4039800718f231ec3788be7016202dc6de8d1d19e60104677877d048a0ae417b408b82e233cc05b80171a8a00bc7108dc3010e0f840d48073000e3d9a032c3d100c9021e0238dc6810b09946dc407b802e35140c28034808f00040238443003e1b2c284806d88861152023c3f50956106c28386ca801b056c006404599e6014c6d28007000215bc2c18dbd0172395c312860f1dea011415340359b8a02d400b8d45006a001c0238cf31c42370c37e8708808f01b46e280171a8a001c0008047092e2fa46c981531ac207dc0d283cf0952105a036cdc5002e351401a80071b820c4c3428cf30c5a19140368435021101b600b8d4501b2036c6b08c091af50186282845480bf005c6a28007087211240968d608093358402481a5002e351400380511b820f4420b84a30099014621c8bec809b00042c04049802e35146c3864b09120f4c5ec40459a3a095406b401f803e0dcc0228047072d01166e2801f06e612746e1802d19e602ec00b8d45005e128c00380451c5e1a9c3684045803e014c6e28373093a370c01689531b92339c0008395012200242808066805b0f3c1cb804d1a39007e6e084a31b8a007c0168cf302b61164021c50902f900b6003802b0059007e6e080171a8a10d46e28d93017e005c6a28dc1007a128c003801f1b8e06a40218cf3093a370c1e584171a3a28a40a98d610e8605dc1b34043817e128c0038d810c46181c0e081770fdd007e6e084a31b8a001c1fa801f1ac200e4679802b1cb2370a01cc1530bfd00ae6c08f930335007e6e28d93017e005c6a28dc1007a015c0d2874302ee061468e8e591b86007c1d7836719e5007e03983db0796388a00bc7ef15e2128c003800102ee005c68e8191031a364c6bd81a3003e37040158dc5017e07043328c6d1b0237fc679402b802e34740cb800118f231ec2228732803f005c68e8049000200e4000801f005633ca00fc0171a3a06446c9818d1af6068c57884a3000e05dc6e280bf0382181c029801e80730fa434c850b0831005e00b86571b8100b624e8dc2802f005c05a80af1b8a3a6c679401795e200040168d611bfe00e40bb84a3000e000467983131b8a12cc6c981a5042a0fa420c8735002e36f2016caf102ee128c003800118f231ec073814d1eae371c0218cf3062637142598d93035207043328c6d1b5600b41f4832b088a1062021c0e70086052c028402b82b22fa200fc623016e001c7b68da4802f095412c825d1b7206ec6d2400780da364c0038dc5027e003625980e30829001e003813f1452001c0368d93001a0ed46a2400d99e600346e0813f0286358422480ef1af60ebc24e85ff158e370c1fa8dc708ce2b8c24381a6801b001c0368d93027e31e463d83b51a8a050c6b0844903d204ec0af8e3719cd001e0068dc1002e007c0158d6100ae347405a806d1b2604fc0008c7918f62fa467981431a8a0a1c6df804503a607642258177032612b425a8d7b0bd2371c06f8006808b000409f806d1b2600346e08017003e00ac6b08be919e6050c6a28287008a1a0402f4045802e01b46c9835d003e358463c8001027e00346e0802b17d233cc0a18d45050e36fc02b8d1d016a31ec0ea8177031238546bd80df17ee371c003c3dd000e0ddc6e18db90a460a0c133824e80570c2c0368ea51b25007e0068dc1027e31e463d844908b204dc01280190276174c16e84e30731005e0068dc100da364c24b800d1b82014c11d400d9a3a02d409f800107aa00341d78cf3046e01ac11c8da5003a36f412e8087178218c46e4860f1d59003668e83d500720114006802b00c201ec6e1836d0726001400f8017027e1de409081011a89018667983d5007201b46c9808500c2291430f848908ee1a12015c04519e63474310802a801b01146798dbd1a3a02cc1ea862d0d921b443358087052e095412c8da51b9236e40f28495051e09346e185130019011668e808b003a01146d283d5047236f404386330c560a5c5e08dc8811704fc045408587be0f746e48bfb1b8d01b60428d61027e05046a2806d19e6010c045c00100d502160368cf3027e000418b801900d501b60db813f00b6027202fc005023d00b60738ac31b8200b41d78449093a371432380ef1b863b846bd817702a9014600281208057189c69f4001813e03ac2cd80cb1b26000468e80c319e600ac0bb8051027e051c0f08d4505aa01240ba4051800234740618cf300aa079c6e380cb1b2603246e283dd01d601440568f6f0c3a03d404a8d7a8057000468e80c71b7a) (q (ReplayFast.packedGroup 6 0x112428383aa8127169c2248454806700b45e68e6f0066002c65c85a7184a06cc2bc8cbd07ca024c09f881501bd024e07180a31931014e2d38458805b024c029802d08922ef2049c053005a002c07185dd0bc616142248c2f0a523ad41d78c2a80a7002c07185dd0bc63aec2c2402d8016141c2b783ef017200b40d98cd517b60e24667402d8016141c1f780b90a52015c2b780e517ae2f6c5e9805307960f7401680928173038c00585dd0bc6161475a8cae80a7038c65180c11791002e2948bcd001632d41d780530172038c11d40d381c6326205cc4fd0171002e05c800b01c60aea05cc5a90b4e1442005c00b00a7014c657400b979a00cc02a8cbd01c6326406985a90b4e08ac00083e90a22002c24e845508b232c425584b3027e0f8c65c8c550352028a005c4e9179a038c64c80b9197a165421c8443089232e40a48c2507ca06cc0058679195604c464440d381c617942ee836901a60fa415940558b52169c02a40e381c616a41ca8caf0a521cd4072c3af1969038e11c8bcc81bf30945e6814518a9035e06b854d0a822ea203bcb9f00ee2e8206bc163174900362a385b50019034614e8a6a801b0cd40068d0c819b151c0d040cb916e2bc2064cbb7036e0cd408a40c5978a0312063c1170d29017e3da805f032a348a062cc39180e0f9419c82c70c9e192430c835306aa316472680bd03520252061c9bf1679021e06083dd010d02ee25e85d10e5618fc5e340b5800a043c55140b394ba02c608889828007000c0e240af80060eb2056c0031929028e00183f68143000c412409f80063ac204ec0031d4d026e0018642812b000c5c8409380061842048c0030b2d022e001857a8113000c7a5408780062a0200ac00300290216001857c80fb000c202407b80061542039c00308d101c6780838d02b901be28589c280cf142c5a24065938e256c6718b8280c7001463f406188a62bc202fc7b500fa096c6d4405589ee1442009c271019e2e3a006c1d10bdd000e00185d10e4a0014350800d0f262ff43bd400d8d4211e43bb8bfd0f1d000e001800d08fa1ef2006c003001a1d7a001c00d0006004c006805f00aa1d1a02fc06100de01c435e864d0e7e34342ab850900bd018600680610eb611ec3e740618a1e017a02ac47d0f1d004e3a6847d0f35003600687b9001a11e43e8400d95e200346fa8065180a3cb47b48d3b04a6004c05483c4801b00142298bf500aa01bc03887690f26147c0f9850d0f91000e578805f08a6000c0308063064e073400680670ed211e43b2406780e601c46fa8065180a0edc1e48bff1c1501966fa828d00ca1e8c3e687c90f4e109c1c6866680cb01cc03884790f421ecc1ce87b680c7019423c80f880c3018403180658eaa11f43d340638006018422687bf0ef601cc03887d30b6e018c3e481690a161f343e788e30a39018e037807103e6147c3c9406180062fd4229805580aa11e43a040558202015423c878e80bf1f4423c87b880ab1ab45fe4051800a268a026c12915e101266058c0d0bd1011e4b28e53122500464018011112a040443d4045899a13dc71084ae808303b433d403d83620bf41208212807300144dc4035865a04ca017c82708f220a2016c4a315e100ae2d986aa804f1734392872b0cb6185c012c25f091a32ca00fc4791099005e004871c802303fc07e8974801b28a40744007804e00741074001801a33cc0088d931c42370c03980171a8a001c000801f1b82009421c80471b8e0f8401583af1b8a11241f484b31ac2106c06c81b30b061bc405c8dbc8057011c6e38025002e35140068cf3005e001c031805e804b00ac6e28025075600446c980010966018420d402b9c42370c00f8dc1001a33cc00383af1b0200ac30e84a30ca2126c5f580891b8d009600f8dc1001a33cc7108dc3000e0fa41fa8dc51b8e0ebc6c0802b158e18742418198803f005c6a2800d19e600bc00380351b8a02ec00f8bf71b8e0de402f401f803e0884673401f8946003467980351b8a02ec7108dc3005a0fd46e380390ade009400f8e2f025e017a012c0351b8a38840128dc2807300b401a8eb51b92007c1b9844d0746014c1ca817f00121fd2016c0351b8a3ad46e483731c42370c1d28e1b089a00b402983950012041c27f8067166900d6006800107d2011420c400d801a00446c98e21002e3514003815b092e28a468e8689000a00d44038103107d0036008800d1b2500961b9802c8023004403d8d1d004a015c02a8d6117de33ca012c0870022371425380bf1c42370c1f081a900e6005c6a28007030e0eb2008c0511b82021c0d48e211b86005c6a280070022009468e80b107a22f6404e862d0c52120c76787751b0e01546b08cf307d2017c01c4025808238846e180511b820db400b8d45007a021c1f081a900e6001c0008c7918f6009421c844900be358471d805701b205b42cb8be7016e36f40428cf2802301047108dc300a2370400b8d45010e0f840248d1d1c42370c1f080171a8a001c0008c7918f6009421c84491ac20044251858080930db41e88bd919a20eea012c647003a00941f4804d17ba0122026ced50125012625885e9083617cc22a4041808238846e180511b820db404380171a8a35ec2338d330cbe039438383d1071634746bb8cf314520d9c04d814f0099010600b8d4500a2370401e80871c42) (ReplayFast.packedGroup 6 0x15c23c89c10fb602c4637890c80af242c4c7898118de26c202ac95119c62702029c2fb014e2c5a024c72706721a8c39d8dfd0be2117c0014045871614a201fcdef1bd6119c6c2400b80161bd201ac00b0f0900ce04688a7020221f2014c0290a5100ae1aa8353017a16cc0158303034a031c53c84a51a121cbc1f280ae805b001453940259062213a00fce5b1d3d003e236800380921f6c0028c7f001e0184001400f804a003c00f81f3005a00d401982e70a5100ce0078a67169603345a3402d8006141400781f3003e00b429482e70dc62d1a016c6f30c923cd409582e8801f2bc4019802d12aa299c01a8957001e256c2948547097a101c49c40358a12000a016c0030a12000c226800b14ce009401f80030bea00b401a850f0a522e345c48b6f02ae2d2a01fc00b000617d40168035089a047429484bd0a8e101c5868aef02ae2bfa019c50d0005007e00f8840804b000c2868b44802f30f41d4400f8a1e000e533801700921c74007807f0a26000c28580531cb5000e00580170e3a0124007807f0a6617542d6802d15e21bd435d802512621dac491890f0006141c4ab4025804a00b400b871d0092003c03f85d50a662bc435d803312ee0b3c4c985130ade141c4e28e65006e31a2019cce30e39009638e8049001e01fc00b802d15e2175429986bb13b631844c2400f8e3a003c0128b7500c500960338016801f005c2b7800f0066003c0168025065a1c742e887250d421a4c024803f1e6a07bc00480c9155d00fe007800500de005a007c005005a0094196800f0e3a17443928e0d007e01144d28e7b1365011638e85d10e4a1a84349804500590096491804912621c745db85d10e5a193c79880bd0ed61c8c7048b7d0352005c2b787f7001e153c039400f8e3a1744396864f0e463824395863f0e4a1a8417d85ad002e15bc024802d02ee009402b89310ed6248c5db8f310fee2df40d480bd07ca01540448ee51d56003c0f1816b1abd015e38e85d1005a005c02b850b00a614cc2ea8af116ea1aec63f4057804a1c742e8872d0c9e1c8c704872b0c7e1c94350869305f616b400b856f009200b40bb8ab114da25645db8f310fee2df40d4829b07ca001402a89ad04ae3cd2029c7250d26005c2b78049155e001453489c31e6a0b2401b4025801600b400b802519921bd4578402580a600140124055866a344c18f858b05a60b440b5865d1d8a183403d84f30aa5014e016832d0e3a174439286a10d26011602480c90fb5009601280170a721c742e887231c121c943508e0d0092270c4c989ad13660cd40868eed134900960e3871c802f1c7401281c7008a005c00289c2802f1c7453385ad008a174439586170e4a1bfc00b8005138e14644d24017808a005c0e540458d2e005c5a480490e3a299c0228a3f19820a845a280250e3a299c2d685d10e46382436a872b0c2e32a464e81b507ba095439286ff185a07c428c8efd0f561dfa022c71d14ce16b4024802d004a0cb400b85d10e56185c39286ff0d421a4c0648aaf1562146454840258e3a012400b802500aa014c022893112b2299c2a187f71245011638e804919c62abc0228b8080a7015c5338017004a1c742e887250d26015479a8a6d19821c742e887250d26015479a82df004a248c14e805280af067438e4055804a1c740248017000a264c4d6890f008b0a746608a66804b009400289c6804b1c7416f8065033a1c742e887250d263cd45374017800a005c4e3804915661c7428985d10e4a29bc34982c905c600dc533401780921f6c38e8017008a338c5338513004a07c402a876b1246396c396864f0e46382439286a11c8630d45db8b7d1e621fdc0d780bd07ca3b9202ac71d14ce011472d87250d421a4c016832d019200fa022c01714ce015429b80050e3a02ec02289c480ab012400289930e3a396c396864f121e0a747988984802f299c00b80051386012455785130e3a29a4009c335002630d2012c71d002e30b42e887250d263cd4534401780921f6c2c4801703de1c740128a670b5a009c38e81c70f0e248a012c1c7000a243c2e887250e56196c30b819d0049014e02489931e6a28fa024c02d064e2bc445b80d500e900fe525847914b100ee1c78528806f1cb432787250d42312479881611a2500ce534850b14dd00b64628aef08fa235a009c5ad14561e1c30a803b04ae19b2005c00b0026054c22480528027004c016800b01c616a42c985910b2a17942d385e300662fdc72c84430a5212bc22c86e504620c4403f8217195d004e005806d00aa004c0058237007e00dc633403f82b2002a01bc00b02b6002c01b8e6b027e08c4294806902ee034c01685e50bba178c65e8c25197232bc024800118aa015c0d983e5007e03640ee80bd014202240458645050901a61b3800a806f16a42d380550a2215bc0698bf104ba00dc380847d0dd10156274800b00da08dc01680e3046201540348c67197a309465c8c99000238ac1f281b3015a3152036c02d0016038c2d485dd0b4e178c2c28511046208dc274802d01c6319c65e8c25197232d464c800107ca06cc060809480ab002c0718a2918ce3264000809717e100b657880550af2002c2ee84f717821b2c00e8e2d0971002e01685a70016110c25584548067169c036400b805a002c07185dd0bc63f2c2c2402d806600b400580930826))) (q (q (ReplayFast.packedGroup 6 0x1534595404d809a01dc508405380760114032404d809a014a03dc04d030101e6026819e80ef01340534075809a204a039c04d056100266fa800880df114c004406d8bea0022034c5c10011019e02687da80cb013454a4063809a0d1a030c04d1329017602681ec80b701840044025801201840048099004a0022021c0430011016604c8008804b37b401280438a1a0052012c05d093a01646cf805b00863b6c03184ad02ce0094001406380ba04fc22b405d809a002400280591b3e016c0218edb027e113461e8d0f0e25016e0048151027e03bc02c8d9f027e115c2568003093a009202cc04319fe051c445827b1aa1010e0048151001204fc021405781ce3772028c119009a00240028af108a6047c02884390fb614245748055809a06e407e82051a79014623e8af115da01262268008808f339c70f8d4d003e354201fc5b50b6e030a01bc50d001100ce6738e1f1bc2007c6f2403199f637bc6b28d27145e37c2017c5090011003e2878009801e011c004402d807e007c0df4025804a37ca00ac01501e500ae00f817d19c1009e19e8033005d00966fb84671b11007e1d78528802b13640704013871a14a2004c00915f5002e06b80768013002c0e380088017002c00a8025002a202401685ad003e0d14009401f803e002401680150fb6009c1968a5d14fe1744392872d024e193c0d54027803e001402885d0803f2bc40048015116e234a005c009038e2bc42e887250d2600b40058f35002700545a9400b806e007c00980270012076c00581c905f604fc2e483950056366c67d8511016e00c402e84e9044618740008eaf1ced00ae2e887250d2614a4004832d116e1a8401680150055009e01b80130ba21c94349852900120cb445b872b0c7a1a840168015004e00ae1c58b27152a0324526402780b60ec4294401f802600b400f8015188a06f200fc009006e0cb457881c9004e01fc2898177002604fc0168015003e1c94391872d0d261a8434d864f13c2310c093810505c2277c0158a40806f004c00a8832802700240e3801516c21f1c0138aa3002615bc53f85ad0012095434e872f0b1e18541f281a9006d009e0048b5b15e1004e00a8b5d15462d8453f85d10e46382400a8b610b5a00b436a801314b90026578800f0092001400485d10e4a1a4c0ce8d168013002409487da8013012428580090092140c08587f714c61a7419d861b1cb61cac30b863f0e4a1bfc1a7807f05f616b4659871b0ae61d9c4a5894d010e130c61186bf0a350026024850b009200240f7802d0b5a1e1c490802714c5012602a801511961744396864f0e46382439286a10d26015400a804d154600b45b08005009202ca02acaf10252016402a801516a10156016805700aa174439286930e5a193c3918e090d42012202cc0151021015e00a88d2805b0464002886d15e2001402b81c7001e2434016885500b226b42a18cc10d3a0a6414e832f06ca1f6a02cc005005a215402b81c7001e24340b487db053a3c54281803880af001400a8a72805b0054285802c80ab00544044051802a2d843ed89b711b6037452e404980923cd201bc0bd00e5005600780370ba21c8c704872b0c2e005412a804715f21e9457e85ad1492014457b8cc1182a32a42a186d50fee0152028c0510a7e015a028c047006e2be457e80bb15ea005452485d10e4a1a84734823d00b21a2c0284059802a011c5248afd066a1f6c06587ee80af0054023803715f2292457e87a50ba21c8c704872b0c2e09543fb869d172615cc64b8055836a026a023c46f000500de08985d10e4a000c23687db000a00543f7832d0d421a4c23789a315fa03245244015809a0054671803700ad0056033803700ae1744396864f0e56185c01b804712da00541508359017e15da00ac037000a174439286a10e5a193c023892b05920194349896500b238340318c2d03ea07c43b9896d010a1cac30b809d00d200542b983ff1285005601b80050fde174439286931256259402c8773185a07d40f88e0d00c600547ac80911d8a25b435081770a8a1bb4262816b08da0152034c575013e15da032c33306aa068c18e40638982136c21a805480b303ec02a4047806e30b40f881f50ba21cb432787231c121c9435086931c1a2bc425187ef02ee16b402489290ec6011c30a8359192e1c6419d854b017e0162023c0370fde011c2e887250d421c8c704872d0c9e30b402489290176249411185ad05f60a8403285f10bda0cec2a5806280cb00dc57884a30fde174439286930d421c8c704872d0c9e30b40248929054207c43b181f51c1a05dc032869d06aa152c0d48059815e016429482e5070a0b3404e4065806e1fbc02385d10e4a1a843918e090e5a193c616804912520a8405d892504461cac30b82fb067617ac2b983dd00c701f4000405982022482024c177066a2edc5158c351b462df479880bd01b60f9c32e8f590c1e1bb46288ea8808f016401b80570106144c41b8c2d03e217342c786150e4a1c8c39680bd0d261a84704804705c201e4397869d03520f9402489130ec20c6a024c0c5009224a202cc5ad0b66246a01bc0651aea30a42e88065000a1f6c706852900c601644b3803680cb30a473a8064806f1a4c2b782c91e6a00dc03c4067925a136423c80b480cb0014031c07109be141c45c40578ba21cb4327800510aa) (ReplayFast.packedGroup 5 0x47c01780491a9a012c75d8df0800700045788037005e00242b18003000e00ec005847900ca151c010400b872a37c2003caf1005e00242b18001006e0124037800500160e546f880150202005c6a940038012001409a83951be200ec0554001806e00bc0028001136e26f44e08039097a2f1c37b8e0d00e22c3a000caf100ce00dc017804900de128c000800716f2003446587c1027a1d4c3f6800311a90036578802f000e019c01b832d0012158c08583951be200445ae8b59001a2972008c067002603dc567800d1491001e5788037005e01245b080070012158c0858ce7005237c2003c05111c900065788067006e00bc024800116822db45b0895116ce16ec14e84bd1cea1b1435986db0dee163416582c906a613cc01e843c80032bc40338037005e01bc000885110a6213c06687fa80032bc45bc8067006e00bc02484a3000e00044a58949129e25143b38003897a2f1c39e86f70df61244245848f1c1a193c587841d0026175c044400195e200bc0248001005a000c023802f009201bc002811f03220062001caf1000200b4001802f0092009c0084003800601bc0248069004600dc0178005009e011a008c001047614b402f4001800a01bc5148239046e08c402f80010022015c00d400795e200bc024806f003e05f4578802f0092001c00e81b7003100b6578800700ce00bc024829d19ee009e02e83aa800f00dc0178049000a2d744a781f30752001c678401f809200bc01f8067006e051c0a1801d16ca2d744a78b3f03e639d435986db04920ee41aa401d80ce00dc017801d0a8e2d644a58e75128d0076024803f00ce13e42f789208037000c17d8d491a0e05cc6a14011800601a45f980350615000e001844900b604ec001caf1005e000c024806f02fa0eac139803319f1000e002800300de047c02480111a6a006c0238ce0803728a46838237047208c46a18d491d2e0002008c40f004e0042001c059005e0124001801980da07ea001c02f009201bc0028017000600bc024801900de00dc1d58273010200546f040038966009425680190092006c0c5849d005a000a00dc4b3004a12b400c802f009200dc24e8ebb0d1201e403d800300ee007c0238d65028600c200cc059047201bc0248019019e01ac00e8646803301bc024806d003235f43048aca803301bc514801b00fa39e400c401b80c601bc03a80431bc100660378a290272012403e8e2d0036006400e804d02de002412980a907490136012806300de28a4002804d1bc234946a58d5707aa01ce6dd890a809b01cc23c804c80fb018c024806d097236647748689009901de67d8d01091600a2032cb2f166e)) (q (ReplayFast.packedGroup 3 0x5c0034001800211e40028af100de00dc000800d005e223400188471092212c2da85470011000e0028af100de00dc000800d000600bc024810100e626c44d589af007e002a006c01500760114443400795e200dc1ca8001005e01240378d4d00760114047800700562c8c2a380250082354a005c0050a8e002403080d1130d002658784bd0dd618dc277400395e200bc00680090ac6000c0008037000e002c23c8b2d166e1504599400d80060004578803700de001408f840f072a3534003c03b0149000e001800515e201bc08f8001006e00bc0248007002a00ec0228053119201544d4400795e200dc1ca800500de) (ReplayFast.packedGroup 0 0x78af1009201bc002802f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25749 : (runProg 6 (evenMask 217) (s25749,get4 s25749 0) p25749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h64 h79 h84 h92 h93 h99 h102 h106 h108 h109 h116 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s25749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4781,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z894 84),(R Z5455 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2036,Z6108,Z2036,Z2036⟩,Z3318⟩,⟨⟨Z267,(R Z4942 u106 106),Z267,Z267⟩,⟨Z1128,(R Z5581 u93 93),Z1128,Z1128⟩,⟨Z2401,Z6432,Z2401,Z2401⟩,Z3522⟩,⟨⟨Z456,Z5048,Z456,Z456⟩,⟨(R Z1364 u28 28),(R Z5718 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u116 Z2694 116),(R (R Z6845 u28 28) u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3805⟩,⟨⟨(R u46 Z659 46),(R (R Z5329 u93 93) u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1703 65),(R Z5824 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2921 116),Z7337,(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4317⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),(R (R Z5472 u106 106) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u57 Z2091 57),Z6188,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3353⟩,⟨⟨(R u71 Z321 71),Z4963,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1202,(R Z5610 u106 106),Z1202,Z1202⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6512,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3591⟩,⟨⟨(R Z490 u106 106),(R (R Z5225 u93 93) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5738 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2746,(R (R Z6972 u28 28) u92 92),Z2746,Z2746⟩,Z3854⟩,⟨⟨(R Z704 u110 110),(R Z5357 u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u99 Z1805 99),Z5854,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u121 Z2962 121),(R (R Z7452 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4471 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4851 u102 102) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1044 u23 23),(R Z5515 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R (R Z6256 u28 28) u92 92),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,Z3412⟩,⟨⟨(R u7 Z344 7),(R (R Z5001 u100 100) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,(R Z5649 u127 127),Z1228,Z1228⟩,⟨(R u57 Z2515 57),Z6572,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3653⟩,⟨⟨Z547,(R Z5265 u102 102),Z547,Z547⟩,⟨(R Z1579 u23 23),(R (R Z5760 u106 106) u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2826,Z7076,Z2826,Z2826⟩,(R Z4007 u102 102)⟩,⟨⟨Z780,(R (R Z5381 u106 106) u127 127),Z780,Z780⟩,⟨Z1897,Z5968,Z1897,Z1897⟩,⟨(R u121 Z3048 121),(R (R Z7589 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4560 u106 106) u109 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4891,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5547 u93 93) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z2300 46),Z6348,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3469⟩,⟨⟨(R u1 Z402 1),(R Z5018 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1296,(R (R Z5683 u100 100) u109 109),Z1296,Z1296⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6738 u28 28) u92 92),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3743⟩,⟨⟨Z602,Z5299,Z602,Z602⟩,⟨(R Z1654 u92 92),(R (R Z5778 u106 106) u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2864,(R (R Z7217 u28 28) u92 92),Z2864,Z2864⟩,Z4193⟩,⟨⟨(R u1 Z823 1),(R Z5426 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1992 7),Z6032,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3203 126),(R (R Z7733 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4789 u106 106),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z904 84),(R Z5459 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2044,Z6128,Z2044,Z2044⟩,Z3322⟩,⟨⟨Z271,Z4949,Z271,Z271⟩,⟨(R u71 Z1165 71),(R (R Z5587 u100 100) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2411,(R (R Z6454 u28 28) u92 92),Z2411,Z2411⟩,Z3546⟩,⟨⟨Z462,(R Z5055 u127 127),Z462,Z462⟩,⟨Z1384,(R (R Z5726 u102 102) u109 109),Z1384,Z1384⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6892,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3824⟩,⟨⟨Z679,(R Z5335 u93 93),Z679,Z679⟩,⟨Z1720,(R Z5829 u109 109),Z1720,Z1720⟩,⟨(R u57 Z2945 57),(R (R Z7357 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4345⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4816 u93 93) u106 106),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z999 84),(R (R Z5487 u109 109) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2105,Z6200,Z2105,Z2105⟩,Z3372⟩,⟨⟨(R u71 Z332 71),(R Z4970 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z5614 u106 106),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u46 Z2469 46),Z6532,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3608⟩,⟨⟨Z503,(R Z5232 u93 93),Z503,Z503⟩,⟨(R u126 Z1544 126),(R Z5743 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2766,(R (R Z6995 u28 28) u92 92),Z2766,Z2766⟩,Z3861⟩,⟨⟨(R u7 Z714 7),(R Z5367 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R Z5861 u127 127),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7512 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4516 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4856 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,(R (R (R Z5532 u93 93) u102 102) u106 106),Z1053,Z1053⟩,⟨(R u108 (R u99 Z2224 99) 108),Z6276,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3422⟩,⟨⟨(R u71 Z364 71),(R Z5006 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5655 u100 100) u102 102) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2541 121),Z6600,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩,⟨⟨Z573,(R Z5271 u106 106),Z573,Z573⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5764 u106 106) u109 109),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2831,(R (R Z7118 u28 28) u92 92),Z2831,Z2831⟩,(R Z4068 u93 93)⟩,⟨⟨Z797,(R Z5395 u109 109),Z797,Z797⟩,⟨(R Z1923 u109 109),Z5986,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3071,(R (R Z7596 u28 28) u92 92),Z3071,Z3071⟩,(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4922,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1107,(R (R Z5560 u93 93) u109 109),Z1107,Z1107⟩,⟨Z2313,(R (R Z6364 u28 28) u92 92),Z2313,Z2313⟩,Z3488⟩,⟨⟨(R u65 Z418 65),Z5023,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5701 u100 100) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2613,(R (R Z6769 u28 28) u92 92),Z2613,Z2613⟩,Z3763⟩,⟨⟨Z620,Z5307,Z620,Z620⟩,⟨(R Z1658 u92 92),(R Z5783 u106 106),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2875 u127 127),(R (R Z7252 u28 28) u92 92),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4215 u106 106)⟩,⟨⟨(R u65 Z849 65),(R (R Z5430 u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6048,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z7740 u28 28) u92 92),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4739 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z5463 u102 102) u127 127),Z917,Z917⟩,⟨Z2054,Z6148,Z2054,Z2054⟩,Z3328⟩,⟨⟨(R Z295 u102 102),(R Z4954 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1172 71),(R (R Z5600 u102 102) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2420,Z6472,Z2420,Z2420⟩,Z3563⟩,⟨⟨Z472,(R Z5207 u127 127),Z472,Z472⟩,⟨(R Z1391 u92 92),(R (R Z5730 u102 102) u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6923,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3829⟩,⟨⟨Z689,(R Z5342 u106 106),Z689,Z689⟩,⟨Z1729,(R (R Z5834 u109 109) u127 127),Z1729,Z1729⟩,⟨(R u121 Z2949 121),Z7385,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4380 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4825 u93 93) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5500,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u46 Z2141 46),Z6216,(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3378⟩,⟨⟨(R u7 Z336 7),(R Z4981 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1215 84),(R Z5628 u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2497 108),(R (R Z6546 u28 28) u92 92),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3614⟩,⟨⟨Z529,(R Z5239 u109 109),Z529,Z529⟩,⟨Z1554,(R Z5748 u102 102),Z1554,Z1554⟩,⟨Z2771,Z7003,Z2771,Z2771⟩,Z3868⟩,⟨⟨(R u7 Z722 7),(R (R Z5372 u102 102) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),Z5869,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨(R u57 Z3021 57),(R (R Z7530 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4529 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4863 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u93 93),(R (R Z5538 u93 93) u102 102),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u108 Z2278 108),Z6304,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3428⟩,⟨⟨(R u71 Z368 71),(R Z5010 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z5662 u100 100) u102 102) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2548 121),Z6664,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨(R u108 Z579 108),(R (R Z5276 u106 106) u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1614,(R Z5768 u106 106),Z1614,Z1614⟩,⟨Z2842,(R (R Z7132 u28 28) u92 92),Z2842,Z2842⟩,(R Z4080 u102 102)⟩,⟨⟨Z804,(R Z5411 u127 127),Z804,Z804⟩,⟨Z1931,Z5996,Z1931,Z1931⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7647 u28 28) u92 92),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4927 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1118,Z1118⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6392,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3498⟩,⟨⟨(R u65 Z427 65),(R (R Z5035 u109 109) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1336 u92 92),(R (R Z5710 u102 102) u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2635 u52 52),(R (R Z6796 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z5314,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R Z1680 u35 35),(R Z5801 u127 127),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2888,Z7278,Z2888,Z2888⟩,Z4240⟩,⟨⟨Z873,Z5437,Z873,Z873⟩,⟨(R u71 Z2018 71),(R (R Z6062 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7747 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4802 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z943 u23 23),(R Z5467 u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6172,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3339⟩,⟨⟨(R u7 Z302 7),Z4959,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,(R Z5604 u102 102),Z1182,Z1182⟩,⟨Z2432,(R (R Z6494 u28 28) u92 92),Z2432,Z2432⟩,Z3570⟩,⟨⟨Z483,Z5218,Z483,Z483⟩,⟨Z1464,(R Z5734 u102 102),Z1464,Z1464⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6949 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3835⟩,⟨⟨(R Z700 u110 110),Z5349,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5846 u127 127),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u121 Z2956 121),(R (R Z7444 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4838 u100 100) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5508 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2189,Z6240,Z2189,Z2189⟩,Z3385⟩,⟨⟨(R u7 Z340 7),(R (R Z4991 u100 100) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1221 84),Z5639,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2504 u110 110),(R (R Z6558 u28 28) u92 92),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3619⟩,⟨⟨(R Z543 u67 67),(R (R Z5260 u102 102) u109 109),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1560,(R (R Z5752 u102 102) u127 127),Z1560,Z1560⟩,⟨(R u126 Z2813 126),Z7059,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3882⟩,⟨⟨Z770,(R Z5377 u106 106),Z770,Z770⟩,⟨Z1888,Z5956,Z1888,Z1888⟩,⟨(R u57 Z3031 57),(R (R Z7568 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4871,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R (R Z5543 u93 93) u106 106) u109 109),Z1079,Z1079⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z6316,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,Z3445⟩,⟨⟨(R u1 Z389 1),(R Z5014 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R (R Z5667 u100 100) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2560,Z6688,Z2560,Z2560⟩,Z3715⟩,⟨⟨(R u108 Z587 108),(R Z5288 u109 109),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5774 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2852,Z7179,Z2852,Z2852⟩,(R Z4092 u109 109)⟩,⟨⟨(R Z809 u79 79),(R (R Z5421 u93 93) u106 106),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1977,Z6012,Z1977,Z1977⟩,⟨(R u126 Z3197 126),(R (R Z7688 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4936 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R (R Z5576 u93 93) u127 127),Z1124,Z1124⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z6410 u28 28) u92 92),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3505⟩,⟨⟨Z446,Z5040,Z446,Z446⟩,⟨(R Z1340 u92 92),(R (R Z5714 u102 102) u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u116 Z2646 116),(R (R Z6839 u28 28) u92 92),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3789⟩,⟨⟨Z653,Z5321,Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z5817 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2910 116),Z7314,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4272 u102 102)⟩,⟨⟨(R Z887 u20 20),Z5441,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2023 71),Z6084,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3304 126),(R (R Z7762 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4784,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z901 84),(R (R Z5456 u102 102) u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2038,Z6112,Z2038,Z2038⟩,Z3319⟩,⟨⟨Z268,(R Z4944 u109 109),Z268,Z268⟩,⟨(R u71 Z1158 71),(R (R Z5583 u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2402,Z6440,Z2402,Z2402⟩,Z3524⟩,⟨⟨Z459,(R Z5050 u127 127),Z459,Z459⟩,⟨(R Z1365 u28 28),(R Z5720 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6848,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3806⟩,⟨⟨(R u46 Z661 46),(R (R Z5330 u93 93) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1714,(R Z5825 u109 109),Z1714,Z1714⟩,⟨(R u116 Z2923 116),(R (R Z7353 u28 28) u92 92),(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4812 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),(R Z5480 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2097 57),Z6192,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3355⟩,⟨⟨(R u71 Z322 71),(R Z4965 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z5611 u106 106),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2454,Z6514,Z2454,Z2454⟩,Z3593⟩,⟨⟨(R Z491 u106 106),(R (R Z5227 u93 93) u109 109),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u126 Z1539 126),(R Z5740 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2755,(R (R Z6982 u28 28) u92 92),Z2755,Z2755⟩,Z3858⟩,⟨⟨(R u7 Z707 7),(R (R Z5363 u102 102) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 Z1808 99),(R Z5856 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u121 Z2963 121),Z7455,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4475 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4852 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1046 u23 23),(R Z5516 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u108 (R u99 Z2220 99) 108),Z6260,(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,Z3413⟩,⟨⟨(R u71 Z361 71),(R (R Z5002 u102 102) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1232,(R Z5652 u127 127),Z1232,Z1232⟩,⟨(R u57 Z2518 57),Z6580,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3656⟩,⟨⟨Z548,(R (R Z5267 u102 102) u127 127),Z548,Z548⟩,⟨Z1584,(R (R Z5761 u106 106) u109 109),Z1584,Z1584⟩,⟨Z2827,(R (R Z7085 u28 28) u92 92),Z2827,Z2827⟩,Z4061⟩,⟨⟨Z782,(R Z5391 u109 109),Z782,Z782⟩,⟨(R (R Z1919 u102 102) u109 109),Z5976,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z3058 121),(R (R Z7591 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4893 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1103,(R (R Z5548 u93 93) u106 106),Z1103,Z1103⟩,⟨(R u46 Z2302 46),Z6352,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3470⟩,⟨⟨(R u1 Z404 1),(R Z5019 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5686 u100 100) u109 109) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u116 Z2589 116),Z6742,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3754⟩,⟨⟨Z609,(R Z5302 u127 127),Z609,Z609⟩,⟨(R Z1655 u92 92),(R Z5779 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2872 u127 127),(R (R Z7248 u28 28) u92 92),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4197 u93 93)⟩,⟨⟨(R u1 Z828 1),(R Z5427 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1993 7),Z6036,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),(R (R Z7735 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4709⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4791 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),(R Z5460 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2047,(R (R Z6130 u28 28) u92 92),Z2047,Z2047⟩,Z3323⟩,⟨⟨Z287,Z4950,Z287,Z287⟩,⟨(R u71 Z1167 71),(R (R Z5588 u100 100) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2413,(R (R Z6456 u28 28) u92 92),Z2413,Z2413⟩,Z3547⟩,⟨⟨Z465,(R Z5197 u102 102),Z465,Z465⟩,⟨(R Z1388 u92 92),(R (R Z5727 u102 102) u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6895,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3826⟩,⟨⟨Z680,(R Z5337 u93 93),Z680,Z680⟩,⟨Z1723,(R (R Z5831 u109 109) u127 127),Z1723,Z1723⟩,⟨(R u57 Z2946 57),(R (R Z7361 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4347⟩⟩,⟨⟨⟨Z35,(R Z4817 u93 93),Z35,Z35⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5490,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u121 Z2123 121),Z6202,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3373⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z4971 u93 93) u109 109),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u84 Z1209 84),(R Z5615 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2485 108),(R (R Z6534 u28 28) u92 92),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3609⟩,⟨⟨Z514,(R (R Z5234 u93 93) u127 127),Z514,Z514⟩,⟨(R u126 Z1545 126),(R Z5744 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2767,(R (R Z6996 u28 28) u92 92),Z2767,Z2767⟩,Z3862⟩,⟨⟨(R u7 Z716 7),(R Z5368 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z5864,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7522 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4521 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4858 u102 102) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z5534 u93 93) u102 102) u109 109),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u99 Z2233 99),Z6284,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3424⟩,⟨⟨(R u71 Z365 71),(R Z5007 u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),(R (R Z5656 u100 100) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2542 121),Z6628,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩,⟨⟨Z574,(R Z5272 u106 106),Z574,Z574⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5765 u106 106) u109 109),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2833,(R (R Z7128 u28 28) u92 92),Z2833,Z2833⟩,Z4069⟩,⟨⟨Z798,Z5405,Z798,Z798⟩,⟨Z1925,Z5988,Z1925,Z1925⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7597,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z4923 u93 93),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1108,(R (R Z5561 u93 93) u109 109),Z1108,Z1108⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6368,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3489⟩,⟨⟨(R u65 Z421 65),Z5024,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1319,(R (R Z5704 u100 100) u127 127),Z1319,Z1319⟩,⟨Z2626,Z6773,Z2626,Z2626⟩,Z3775⟩,⟨⟨Z621,(R Z5309 u127 127),Z621,Z621⟩,⟨Z1659,(R (R Z5785 u106 106) u127 127),Z1659,Z1659⟩,⟨(R Z2876 u127 127),(R (R Z7256 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4221 u109 109)⟩,⟨⟨(R u65 Z854 65),(R Z5432 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2012 71),Z6052,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3231,(R (R Z7742 u28 28) u92 92),Z3231,Z3231⟩,(R Z4740 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4798 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z5464 u106 106),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2064,Z6152,Z2064,Z2064⟩,Z3331⟩,⟨⟨(R Z296 u102 102),(R Z4955 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1174 71),(R Z5601 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2423,Z6476,Z2423,Z2423⟩,Z3564⟩,⟨⟨Z477,(R Z5208 u93 93),Z477,Z477⟩,⟨(R Z1392 u92 92),(R (R (R Z5731 u102 102) u109 109) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2719,Z6926,Z2719,Z2719⟩,Z3830⟩,⟨⟨Z690,(R Z5344 u109 109),Z690,Z690⟩,⟨Z1734,(R (R Z5836 u109 109) u127 127),Z1734,Z1734⟩,⟨(R u121 Z2951 121),(R (R Z7413 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4383 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4828 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),(R Z5502 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z2143 46),Z6224,(R u46 Z2143 46),(R u46 Z2143 46)⟩,Z3380⟩,⟨⟨(R u7 Z337 7),(R Z4983 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,(R Z5629 u109 109),Z1217,Z1217⟩,⟨(R u108 Z2498 108),(R (R Z6548 u28 28) u92 92),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3615⟩,⟨⟨Z535,Z5241,Z535,Z535⟩,⟨Z1556,(R (R Z5749 u102 102) u127 127),Z1556,Z1556⟩,⟨(R u126 Z2800 126),Z7010,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3875⟩,⟨⟨(R u7 Z723 7),(R (R Z5374 u106 106) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),(R Z5870 u127 127),(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,⟨(R u57 Z3022 57),Z7531,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4865 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1075 u93 93),(R (R Z5539 u93 93) u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u108 Z2287 108),Z6308,(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3430⟩,⟨⟨(R u71 Z369 71),(R (R Z5011 u102 102) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1254 57),(R (R Z5663 u100 100) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2550 121),Z6672,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3696⟩,⟨⟨(R u108 Z581 108),(R Z5285 u109 109),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5769 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2848 u23 23),(R (R Z7136 u28 28) u92 92),(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R Z4081 u106 106)⟩,⟨⟨(R Z805 u79 79),(R Z5416 u127 127),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u46 Z1933 46),Z6006,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z7649 u28 28) u92 92),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,(R (R Z4587 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4928,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R Z5566 u93 93),Z1119,Z1119⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6400,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3500⟩,⟨⟨(R u65 Z428 65),Z5036,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1337 u92 92),(R (R Z5711 u102 102) u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2637 u35 35) u52 52),(R (R Z6808 u28 28) u92 92),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3783⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5316 u102 102),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5810 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7297 u28 28) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4249 u127 127)⟩,⟨⟨Z882,Z5438,Z882,Z882⟩,⟨(R u71 Z2019 71),(R (R Z6064 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3301 126),(R (R Z7754 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4803 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z944 84),(R Z5468 u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z2081 u100 100),Z6176,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3341⟩,⟨⟨(R u7 Z304 7),Z4960,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1196,(R (R Z5607 u102 102) u127 127),Z1196,Z1196⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z6496 u28 28) u92 92),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3572⟩,⟨⟨Z487,(R Z5221 u127 127),Z487,Z487⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5735 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6953,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3839⟩,⟨⟨(R Z701 u110 110),(R Z5351 u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5849 u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u121 Z2957 121),(R (R Z7445 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4427 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4839 u100 100) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5510 u93 93) u102 102),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z2210 u35 35) u44 44),Z6244,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3386⟩,⟨⟨(R u7 Z341 7),(R Z4993 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1224,Z5640,Z1224,Z1224⟩,⟨Z2507,(R (R Z6560 u28 28) u92 92),Z2507,Z2507⟩,Z3620⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5261 u102 102),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1563,(R Z5755 u106 106),Z1563,Z1563⟩,⟨(R u126 Z2816 126),Z7062,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩,⟨⟨Z775,(R Z5378 u106 106),Z775,Z775⟩,⟨Z1893,Z5960,Z1893,Z1893⟩,⟨(R u57 Z3032 57),Z7572,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4548 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4875 u127 127),Z141,Z141⟩,⟨Z1082,(R (R Z5544 u93 93) u106 106),Z1082,Z1082⟩,⟨(R u108 (R (R Z2294 u100 100) u106 106) 108),Z6328,(R u108 (R (R Z2294 u100 100) u106 106) 108),(R u108 (R (R Z2294 u100 100) u106 106) 108)⟩,Z3446⟩,⟨⟨(R u1 Z392 1),(R Z5015 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5669 u100 100) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6708,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3718⟩,⟨⟨(R u108 Z590 108),(R Z5289 u109 109),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1640,(R Z5775 u106 106),Z1640,Z1640⟩,⟨Z2854,Z7185,Z2854,Z2854⟩,Z4111⟩,⟨⟨Z811,(R (R Z5423 u93 93) u109 109),Z811,Z811⟩,⟨(R u7 Z1981 7),Z6018,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3199 126),(R (R Z7689 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4937,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R Z5577 u93 93),Z1125,Z1125⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6412 u28 28) u92 92),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3517⟩,⟨⟨Z450,(R Z5041 u127 127),Z450,Z450⟩,⟨Z1341,(R (R Z5715 u102 102) u106 106),Z1341,Z1341⟩,⟨(R u116 (R u99 Z2647 99) 116),(R (R Z6840 u28 28) u92 92),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3792⟩,⟨⟨Z654,Z5324,Z654,Z654⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5819 u109 109),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u116 Z2911 116),(R (R Z7322 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4275 u106 106)⟩,⟨⟨(R Z888 u20 20),(R Z5442 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2030,Z6092,Z2030,Z2030⟩,⟨(R u126 Z3305 126),(R (R Z7767 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4774 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4785 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z902 84),(R Z5457 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2041,Z6120,Z2041,Z2041⟩,Z3320⟩,⟨⟨Z269,Z4945,Z269,Z269⟩,⟨(R u71 Z1161 71),(R (R Z5585 u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2404,Z6448,Z2404,Z2404⟩,Z3528⟩,⟨⟨Z460,Z5051,Z460,Z460⟩,⟨Z1378,(R (R Z5724 u102 102) u127 127),Z1378,Z1378⟩,⟨(R u116 Z2697 116),Z6857,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3821⟩,⟨⟨Z663,(R (R Z5332 u93 93) u109 109),Z663,Z663⟩,⟨Z1715,(R (R Z5827 u109 109) u127 127),Z1715,Z1715⟩,⟨Z2928,(R (R Z7354 u28 28) u92 92),Z2928,Z2928⟩,(R Z4328 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4813 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u67 67),(R Z5484 u109 109),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 Z2099 57),(R (R Z6194 u28 28) u92 92),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3357⟩,⟨⟨(R u71 Z325 71),(R (R Z4968 u93 93) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z5612 u106 106),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u46 Z2458 46),Z6516,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3594⟩,⟨⟨(R Z492 u106 106),(R Z5230 u93 93),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u126 Z1541 126),(R Z5741 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2758,(R (R Z6992 u28 28) u92 92),Z2758,Z2758⟩,Z3859⟩,⟨⟨(R u7 Z710 7),(R (R Z5365 u102 102) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z5857,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,⟨(R u121 Z2964 121),(R (R Z7491 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4513 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4853 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1047 u23 23),(R Z5517 u93 93),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u108 Z2222 108),Z6264,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3415⟩,⟨⟨(R u71 Z362 71),(R (R Z5004 u102 102) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R (R (R Z5653 u100 100) u102 102) u106 106),Z1235,Z1235⟩,⟨(R u57 Z2521 57),Z6584,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3661⟩,⟨⟨Z551,(R Z5268 u106 106),Z551,Z551⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5762 u106 106) u109 109),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2828,(R (R Z7097 u28 28) u92 92),Z2828,Z2828⟩,(R Z4065 u93 93)⟩,⟨⟨Z783,(R Z5392 u109 109),Z783,Z783⟩,⟨(R (R Z1921 u102 102) u109 109),Z5980,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u121 Z3059 121),(R (R Z7592 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4895,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1105,(R (R (R Z5550 u93 93) u106 106) u127 127),Z1105,Z1105⟩,⟨(R u46 Z2304 46),Z6356,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3471⟩,⟨⟨(R u1 Z405 1),(R (R Z5020 u106 106) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5697 u100 100) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u116 Z2602 116),(R (R Z6754 u28 28) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3756⟩,⟨⟨Z611,Z5303,Z611,Z611⟩,⟨Z1656,(R Z5780 u106 106),Z1656,Z1656⟩,⟨(R Z2873 u127 127),(R (R Z7249 u28 28) u92 92),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4211 u102 102)⟩,⟨⟨(R u65 Z843 65),(R Z5428 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),Z6040,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3206 126),(R (R Z7736 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4736⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4794,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,(R Z5461 u102 102),Z908,Z908⟩,⟨Z2052,(R (R Z6132 u28 28) u92 92),Z2052,Z2052⟩,Z3325⟩,⟨⟨Z290,(R Z4951 u127 127),Z290,Z290⟩,⟨(R u71 Z1169 71),(R (R Z5598 u102 102) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2417,Z6460,Z2417,Z2417⟩,Z3548⟩,⟨⟨Z467,(R Z5198 u106 106),Z467,Z467⟩,⟨(R Z1389 u92 92),(R (R Z5728 u102 102) u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6911,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3827⟩,⟨⟨Z683,(R (R Z5339 u93 93) u127 127),Z683,Z683⟩,⟨Z1724,(R Z5832 u109 109),Z1724,Z1724⟩,⟨(R u57 Z2947 57),Z7367,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4818 u93 93) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),Z5495,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2125 121),Z6212,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3375⟩,⟨⟨Z334,(R Z4975 u93 93),Z334,Z334⟩,⟨Z1212,(R (R Z5616 u106 106) u127 127),Z1212,Z1212⟩,⟨(R u108 Z2487 108),(R (R Z6536 u28 28) u92 92),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3610⟩,⟨⟨Z515,(R Z5236 u102 102),Z515,Z515⟩,⟨(R u126 Z1546 126),(R (R Z5746 u102 102) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2769,(R (R Z7000 u28 28) u92 92),Z2769,Z2769⟩,Z3864⟩,⟨⟨(R u7 Z719 7),(R Z5369 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5866,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u57 Z3019 57),(R (R Z7525 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4524 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4860 u106 106) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1072,(R (R Z5536 u93 93) u102 102),Z1072,Z1072⟩,⟨(R u108 Z2274 108),Z6292,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3425⟩,⟨⟨(R u71 Z366 71),(R Z5008 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),(R (R Z5658 u100 100) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2544 121),Z6656,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3689⟩,⟨⟨(R u108 Z576 108),(R Z5273 u106 106),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5766 u106 106) u109 109),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2836,(R (R Z7129 u28 28) u92 92),Z2836,Z2836⟩,Z4071⟩,⟨⟨Z800,(R Z5407 u127 127),Z800,Z800⟩,⟨(R u46 Z1926 46),(R (R Z5990 u28 28) u92 92),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7633 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4575 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4924,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R Z5562 u93 93) u109 109),Z1114,Z1114⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6380,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3491⟩,⟨⟨(R u65 Z422 65),Z5026,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1322,(R (R Z5708 u102 102) u106 106),Z1322,Z1322⟩,⟨Z2631,(R (R Z6783 u28 28) u92 92),Z2631,Z2631⟩,Z3776⟩,⟨⟨Z623,(R Z5311 u127 127),Z623,Z623⟩,⟨(R u1 Z1666 1),(R (R Z5787 u106 106) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2877 u127 127),Z7259,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4236⟩,⟨⟨(R u65 Z856 65),(R Z5433 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2013 71),Z6056,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7743 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4741 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4799 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R Z5465 u106 106) u109 109),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6160,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z3333⟩,⟨⟨(R Z297 u102 102),(R Z4956 u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5602 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2425,Z6484,Z2425,Z2425⟩,Z3566⟩,⟨⟨Z478,Z5209,Z478,Z478⟩,⟨Z1393,(R Z5732 u102 102),Z1393,Z1393⟩,⟨Z2735,Z6937,Z2735,Z2735⟩,Z3832⟩,⟨⟨Z692,Z5346,Z692,Z692⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5842 u127 127),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u121 Z2953 121),Z7417,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4832,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5505 u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u46 Z2154 46),Z6232,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3382⟩,⟨⟨(R u7 Z338 7),Z4987,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),(R (R Z5631 u109 109) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2499 108),(R (R Z6550 u28 28) u92 92),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3616⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5246 u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1557,(R Z5750 u102 102),Z1557,Z1557⟩,⟨(R u126 Z2803 126),(R (R Z7043 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3880⟩,⟨⟨(R u7 Z725 7),(R Z5375 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,(R Z5871 u127 127),Z1879,Z1879⟩,⟨(R u57 Z3029 57),Z7533,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4866 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1076,Z1076⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R (R Z6310 u28 28) u92 92),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,Z3441⟩,⟨⟨(R u71 Z370 71),(R Z5012 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5664 u100 100) u106 106) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2551 121),Z6678,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3703⟩,⟨⟨Z583,(R Z5286 u109 109),Z583,Z583⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5770 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2850 u23 23),Z7139,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R Z4083 u106 106)⟩,⟨⟨(R Z806 u79 79),(R Z5418 u93 93),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1937,Z6008,Z1937,Z1937⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7651 u28 28) u92 92),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4931,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R Z5568 u93 93),Z1121,Z1121⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6404,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3501⟩,⟨⟨(R u65 Z430 65),Z5037,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1338 u92 92),(R (R Z5712 u102 102) u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6812,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3784⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z5317 u106 106),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u65 Z1692 65),Z5811,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7298,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4252 u127 127)⟩,⟨⟨Z884,Z5439,Z884,Z884⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6068,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3302 126),(R (R Z7756 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4804,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z945 84),(R Z5469 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6180,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z3351⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4961,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1197,(R Z5608 u106 106),Z1197,Z1197⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6500,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3579⟩,⟨⟨(R Z488 u106 106),(R Z5222 u93 93),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5736 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6961 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3840⟩,⟨⟨(R Z702 u110 110),(R (R Z5352 u100 100) u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z5851 u127 127),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u121 Z2960 121),(R (R Z7447 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4453⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4843 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z5511 u93 93) u106 106),Z1023,Z1023⟩,⟨(R (R Z2213 u35 35) u44 44),Z6248,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3388⟩,⟨⟨(R u7 Z342 7),(R (R Z4994 u100 100) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),(R Z5642 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2509 57),(R (R Z6566 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3627⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5262 u102 102),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1566,(R Z5756 u106 106),Z1566,Z1566⟩,⟨(R Z2821 u102 102),(R (R Z7072 u28 28) u92 92),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3884⟩,⟨⟨Z777,(R Z5379 u106 106),Z777,Z777⟩,⟨Z1894,Z5962,Z1894,Z1894⟩,⟨(R u57 Z3033 57),(R (R Z7578 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4551 u102 102) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4889,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,(R (R Z5545 u93 93) u106 106),Z1088,Z1088⟩,⟨(R u46 Z2297 46),Z6332,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3447⟩,⟨⟨(R u1 Z396 1),(R Z5016 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5671 u100 100) u106 106) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6721 u28 28) u92 92),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R Z593 u92 92),(R (R Z5291 u109 109) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1652,(R Z5776 u106 106),Z1652,Z1652⟩,⟨Z2855,(R (R Z7192 u28 28) u92 92),Z2855,Z2855⟩,Z4116⟩,⟨⟨(R u1 Z814 1),(R Z5424 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1986 7),Z6020,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),(R (R Z7691 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z4648 u109 109) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z4938 u93 93),Z247,Z247⟩,⟨Z1126,(R Z5578 u93 93),Z1126,Z1126⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6416,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3519⟩,⟨⟨Z452,Z5043,Z452,Z452⟩,⟨Z1358,(R (R (R Z5716 u102 102) u106 106) u127 127),Z1358,Z1358⟩,⟨(R u116 (R u99 Z2649 99) 116),(R (R Z6842 u28 28) u92 92),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3801⟩,⟨⟨(R u46 Z656 46),(R Z5326 u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5820 u109 109),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2914,Z7326,Z2914,Z2914⟩,(R Z4313 u93 93)⟩,⟨⟨(R u84 Z891 84),(R (R Z5444 u100 100) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2032,Z6100,Z2032,Z2032⟩,⟨(R u126 Z3306 126),Z7770,(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4788 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z903 84),(R Z5458 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2042,Z6124,Z2042,Z2042⟩,Z3321⟩,⟨⟨Z270,Z4947,Z270,Z270⟩,⟨(R u71 Z1163 71),(R (R Z5586 u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2407,Z6452,Z2407,Z2407⟩,Z3545⟩,⟨⟨Z461,(R Z5053 u127 127),Z461,Z461⟩,⟨Z1379,(R (R Z5725 u102 102) u109 109),Z1379,Z1379⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6891 u28 28) u92 92),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3823⟩,⟨⟨(R u46 Z665 46),(R Z5334 u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1717,(R Z5828 u109 109),Z1717,Z1717⟩,⟨(R u57 Z2939 57),(R (R Z7356 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4815 u93 93) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R Z5485 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2100 57),(R (R Z6196 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3359⟩,⟨⟨(R u71 Z326 71),(R (R Z4969 u93 93) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5613 u106 106),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2463,Z6524,Z2463,Z2463⟩,Z3596⟩,⟨⟨Z493,(R Z5231 u93 93),Z493,Z493⟩,⟨(R u126 Z1542 126),(R (R Z5742 u102 102) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2761,(R (R Z6993 u28 28) u92 92),Z2761,Z2761⟩,Z3860⟩,⟨⟨(R u7 Z713 7),(R Z5366 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z5859 u127 127),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7502 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4515 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4854 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1049 u23 23),(R Z5519 u93 93),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u108 (R u99 Z2223 99) 108),Z6272,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,Z3417⟩,⟨⟨(R u71 Z363 71),(R Z5005 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5654 u100 100) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2538 121),Z6592,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩,⟨⟨Z557,(R (R Z5269 u106 106) u109 109),Z557,Z557⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5763 u106 106) u109 109),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2830,Z7101,Z2830,Z2830⟩,(R Z4067 u93 93)⟩,⟨⟨Z796,(R Z5394 u109 109),Z796,Z796⟩,⟨(R (R Z1922 u102 102) u109 109),Z5984,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u121 Z3060 121),(R (R Z7594 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4565 u106 106)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4897 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1106,(R (R Z5559 u93 93) u109 109),Z1106,Z1106⟩,⟨Z2310,(R (R Z6362 u28 28) u92 92),Z2310,Z2310⟩,Z3472⟩,⟨⟨(R u65 Z415 65),Z5022,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5698 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2611,Z6758,Z2611,Z2611⟩,Z3757⟩,⟨⟨Z615,Z5304,Z615,Z615⟩,⟨(R Z1657 u92 92),(R (R Z5782 u106 106) u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2874,(R (R Z7251 u28 28) u92 92),Z2874,Z2874⟩,(R Z4213 u106 106)⟩,⟨⟨(R u65 Z845 65),(R Z5429 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2007 71),Z6044,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3208 126),(R (R Z7738 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4737 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4796,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R Z5462 u102 102),Z915,Z915⟩,⟨Z2053,Z6136,Z2053,Z2053⟩,Z3326⟩,⟨⟨Z294,Z4953,Z294,Z294⟩,⟨(R u71 Z1171 71),(R Z5599 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2418,Z6464,Z2418,Z2418⟩,Z3550⟩,⟨⟨Z469,(R Z5200 u109 109),Z469,Z469⟩,⟨(R Z1390 u92 92),(R (R Z5729 u102 102) u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6922 u28 28) u92 92),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3828⟩,⟨⟨Z686,(R Z5341 u102 102),Z686,Z686⟩,⟨Z1726,(R Z5833 u109 109),Z1726,Z1726⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7383,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4379 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4820 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5498 u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z2131 u106 106) u109 109),Z6214,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,Z3376⟩,⟨⟨(R u7 Z335 7),(R Z4976 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),(R Z5626 u109 109),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2489,(R (R Z6538 u28 28) u92 92),Z2489,Z2489⟩,Z3613⟩,⟨⟨Z519,(R Z5237 u106 106),Z519,Z519⟩,⟨Z1553,(R Z5747 u102 102),Z1553,Z1553⟩,⟨Z2770,Z7001,Z2770,Z2770⟩,Z3866⟩,⟨⟨(R u7 Z720 7),(R Z5370 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,(R Z5868 u127 127),Z1831,Z1831⟩,⟨(R u57 Z3020 57),(R (R Z7526 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4528 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4862 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1073 u93 93),(R (R Z5537 u93 93) u102 102),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u108 Z2275 108),Z6300,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3427⟩,⟨⟨(R u71 Z367 71),(R Z5009 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R (R Z5660 u100 100) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2547 121),Z6662,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨Z577,(R Z5274 u106 106),Z577,Z577⟩,⟨Z1606,(R (R (R Z5767 u106 106) u109 109) u127 127),Z1606,Z1606⟩,⟨Z2839,(R (R Z7131 u28 28) u92 92),Z2839,Z2839⟩,(R Z4079 u102 102)⟩,⟨⟨Z803,Z5409,Z803,Z803⟩,⟨Z1928,(R (R Z5992 u28 28) u92 92),Z1928,Z1928⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7646 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4579 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4926 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R (R Z5563 u93 93) u109 109),Z1116,Z1116⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6384,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3493⟩,⟨⟨(R u65 Z424 65),(R Z5034 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1331,(R (R (R Z5709 u102 102) u106 106) u109 109),Z1331,Z1331⟩,⟨(R (R Z2634 u35 35) u52 52),Z6787,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3778⟩,⟨⟨Z625,(R Z5313 u93 93),Z625,Z625⟩,⟨(R u1 Z1668 1),(R Z5793 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2878,Z7262,Z2878,Z2878⟩,Z4239⟩,⟨⟨Z864,(R Z5435 u109 109),Z864,Z864⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6060,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7745 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4743 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5466 u106 106),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6168,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3335⟩,⟨⟨(R Z298 u102 102),Z4957,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1177,(R Z5603 u102 102),Z1177,Z1177⟩,⟨Z2427,Z6492,Z2427,Z2427⟩,Z3568⟩,⟨⟨Z480,(R Z5212 u106 106),Z480,Z480⟩,⟨Z1461,(R Z5733 u102 102),Z1461,Z1461⟩,⟨Z2738,Z6940,Z2738,Z2738⟩,Z3833⟩,⟨⟨Z695,Z5347,Z695,Z695⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5844,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u121 Z2954 121),Z7418,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4837 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5507 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6236,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3384⟩,⟨⟨(R u7 Z339 7),(R Z4990 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),Z5638,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2500,(R (R Z6552 u28 28) u92 92),Z2500,Z2500⟩,Z3617⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5258 u102 102) u106 106),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1559,(R (R Z5751 u102 102) u127 127),Z1559,Z1559⟩,⟨(R u126 Z2807 126),(R (R Z7058 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3881⟩,⟨⟨Z758,(R Z5376 u106 106),Z758,Z758⟩,⟨Z1885,(R Z5872 u127 127),Z1885,Z1885⟩,⟨(R u57 Z3030 57),Z7540,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4867 u106 106) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z5542 u93 93) u106 106),Z1077,Z1077⟩,⟨(R u108 (R (R Z2290 u100 100) u106 106) 108),(R (R Z6312 u28 28) u92 92),(R u108 (R (R Z2290 u100 100) u106 106) 108),(R u108 (R (R Z2290 u100 100) u106 106) 108)⟩,Z3443⟩,⟨⟨Z387,(R (R Z5013 u106 106) u109 109),Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R Z5665 u100 100) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2556,Z6680,Z2556,Z2556⟩,Z3712⟩,⟨⟨(R u108 Z585 108),(R Z5287 u109 109),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5771 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2851 u23 23),Z7162,(R Z2851 u23 23),(R Z2851 u23 23)⟩,(R Z4084 u106 106)⟩,⟨⟨(R Z808 u79 79),(R (R Z5420 u93 93) u102 102),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u46 Z1939 46),Z6010,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3195 126),Z7652,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4633 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4934,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R Z5573 u93 93),Z1123,Z1123⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6408,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3503⟩,⟨⟨Z440,Z5039,Z440,Z440⟩,⟨Z1339,(R (R Z5713 u102 102) u106 106),Z1339,Z1339⟩,⟨(R u116 (R u99 Z2645 99) 116),(R (R Z6829 u28 28) u92 92),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3786⟩,⟨⟨Z652,(R Z5319 u109 109),Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5815 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7301,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4271 u102 102)⟩,⟨⟨(R Z885 u20 20),Z5440,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6080,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3303 126),(R (R Z7760 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4750 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4807,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R Z5470 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 Z2086 57),Z6184,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3352⟩,⟨⟨(R u71 Z318 71),Z4962,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1198,(R (R Z5609 u106 106) u109 109),Z1198,Z1198⟩,⟨(R (R Z2452 u79 79) u127 127),Z6504,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3589⟩,⟨⟨(R Z489 u106 106),(R (R Z5224 u93 93) u102 102),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5737 u102 102) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6965,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3841⟩,⟨⟨(R Z703 u110 110),(R (R Z5353 u100 100) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u99 Z1802 99),Z5853,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u121 Z2961 121),(R (R Z7448 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4849 u102 102) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R (R Z5513 u93 93) u109 109),Z1032,Z1032⟩,⟨(R (R Z2214 u35 35) u44 44),Z6252,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,Z3390⟩,⟨⟨(R u7 Z343 7),(R Z4995 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1226 84),(R Z5646 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2512 57),(R (R Z6568 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3641⟩,⟨⟨Z546,(R Z5263 u102 102),Z546,Z546⟩,⟨(R Z1574 u23 23),(R Z5758 u106 106),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2825,Z7073,Z2825,Z2825⟩,Z3886⟩,⟨⟨Z779,(R Z5380 u106 106),Z779,Z779⟩,⟨Z1895,Z5964,Z1895,Z1895⟩,⟨(R u57 Z3034 57),(R (R Z7588 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4555 u106 106)⟩⟩,⟨⟨⟨Z163,Z4890,Z163,Z163⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5546 u93 93) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z2299 46),Z6340,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3449⟩,⟨⟨(R u1 Z398 1),(R Z5017 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R (R Z5679 u100 100) u127 127),Z1288,Z1288⟩,⟨(R (R Z2585 u54 54) u58 58),Z6725,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3742⟩,⟨⟨Z599,Z5292,Z599,Z599⟩,⟨(R Z1653 u92 92),(R Z5777 u106 106),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2863,Z7209,Z2863,Z2863⟩,(R Z4119 u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z5425 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1987 7),Z6028,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3201 126),(R (R Z7692 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4693⟩⟩,⟨⟨⟨Z259,(R Z4941 u102 102),Z259,Z259⟩,⟨Z1127,(R (R Z5580 u93 93) u127 127),Z1127,Z1127⟩,⟨(R u46 Z2370 46),Z6428,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3521⟩,⟨⟨Z453,Z5044,Z453,Z453⟩,⟨(R Z1363 u28 28),(R (R Z5717 u102 102) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u116 Z2693 116),(R (R Z6843 u28 28) u92 92),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3803⟩,⟨⟨Z657,(R Z5327 u93 93),Z657,Z657⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5822 u109 109) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u116 Z2916 116),(R (R Z7333 u28 28) u92 92),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u84 Z892 84),(R (R Z5454 u102 102) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2033,Z6104,Z2033,Z2033⟩,⟨Z3317,Z7782,Z3317,Z3317⟩,Z4778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25749 ok25749)
