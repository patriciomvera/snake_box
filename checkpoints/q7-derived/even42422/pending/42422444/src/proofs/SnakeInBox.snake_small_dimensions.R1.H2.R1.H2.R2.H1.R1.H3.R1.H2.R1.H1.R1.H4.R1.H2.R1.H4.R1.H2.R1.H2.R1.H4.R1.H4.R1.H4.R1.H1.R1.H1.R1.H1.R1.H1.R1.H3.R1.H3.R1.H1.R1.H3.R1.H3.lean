import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s23834 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136348770959456) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 981884780768084022) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426780905495) (lf 8560081958509419560968) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 8191327254005001420868) (lf 3227913) (lf 3227913))) (node (node (lf 1269899) (lf 11543150636) (lf 1269899) (lf 1269899)) (node (lf 105015642841255) (lf 9371972926716181774420) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202699612319) (lf 8191093040436098662420) (lf 140202699612319) (lf 140202699612319)) (lf 3522881)) (node (node (lf 48929945346057) (lf 786518) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926222913568) (lf 1103489670777962516) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047274569) (lf 8560172038198548529174) (lf 7047274569) (lf 7047274569)) (lf 3424627)) (node (node (lf 3557138469) (lf 94565114314796) (lf 3557138469) (lf 3557138469)) (node (lf 57730333745221) (lf 8191020976244990836744) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007253) (lf 8560262117887677497380) (lf 2007253) (lf 2007253)) (lf 15301640203))) (node (node (node (lf 1335435) (lf 14227767320) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 1026926274868215872) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332425) (lf 7969876220142187741192) (lf 53332287332425) (lf 53332287332425)) (lf 3227925)) (node (node (lf 1433759) (lf 14227767348) (lf 1433759) (lf 1433759)) (node (lf 16644513974) (lf 1144040757645852758) (lf 16644513974) (lf 16644513974)) (node (lf 7181492323) (lf 7305703368091958116372) (lf 7181492323) (lf 7181492323)) (lf 3244363)) (node (node (lf 2214846487) (lf 17046683744) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 134702523793446) (lf 1597507) (lf 1597507)) (node (lf 109412288176132714901618730) (lf 8191093047033168429088) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3473789)) (node (node (lf 3691307043) (lf 116553870278708) (lf 3691307043) (lf 3691307043)) (node (lf 1810629) (lf 8559964864919107715080) (lf 1810629) (lf 1810629)) (node (lf 17114783927) (lf 7969876236634862157862) (lf 17114783927) (lf 17114783927)) (lf 9060286516))) (node (node (node (lf 11074084997) (lf 136347495333912) (lf 11074084997) (lf 11074084997)) (node (lf 11879702701) (lf 1117009263874179144) (lf 11879702701) (lf 11879702701)) (node (lf 16644776148) (lf 8559955859918876213260) (lf 16644776148) (lf 16644776148)) (lf 3178785)) (node (node (lf 12013707411) (lf 126456051843126) (lf 12013707411) (lf 12013707411)) (node (lf 1548461) (lf 1144039658134208608) (lf 1548461) (lf 1548461)) (node (lf 128108474425509) (lf 7231817313704694988822) (lf 128108474425509) (lf 128108474425509)) (lf 3391835)) (node (node (lf 12819095703) (lf 1026915279751774252) (lf 12819095703) (lf 12819095703)) (node (lf 46734143692867) (lf 1103490773510832196) (lf 46734143692867) (lf 46734143692867)) (node (lf 1958121) (lf 7305793446681575456800) (lf 1958121) (lf 1958121)) (lf 9060286488)) (node (node (lf 3288653833) (lf 139646433148980) (lf 3288653833) (lf 3288653833)) (node (lf 14698586323) (lf 8191075019440519381000) (lf 14698586323) (lf 14698586323)) (node (lf 1040507) (lf 7969876242132420296752) (lf 1040507) (lf 1040507)) (lf 1116992772475125814))) (node (node (node (lf 1368199) (lf 1117009263874179096) (lf 1368199) (lf 1368199)) (node (lf 11363716796102272647188) (lf 139646433312840) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 990912328639266970) (lf 7231799298206673846292) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522861)) (node (node (lf 14228299908) (lf 14630469704) (lf 14228299908) (lf 14228299908)) (node (lf 140200686117047) (lf 1103475376321282056) (lf 140200686117047) (lf 140200686117047)) (node (lf 108203214755541699262988326) (lf 7969741119849947774998) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539301)) (node (node (lf 3422855203) (lf 1116987273641525292) (lf 3422855203) (lf 3422855203)) (node (lf 47833655337027) (lf 6272523563778688778248) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007251) (lf 7969786163542802956324) (lf 2007251) (lf 2007251)) (lf 12214919222)) (node (node (lf 783720904639398026) (lf 139646433312820) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726248130400518164) (lf 7305658325498614562824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544902398014) (lf 909835988728627270) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 119856096297046)))) (node (node (node (node (lf 548883) (lf 1144039658134208523) (lf 548883) (lf 548883)) (node (lf 846773498580123788) (lf 1026920777310273590) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 103367511432038389123694614) (lf 909828288926007304) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195149) (lf 8191327255104513048646) (lf 3195149) (lf 3195149))) (node (node (lf 9887652990688889487364) (lf 116559775957036) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802505322663) (lf 119853881704534) (lf 135802505322663) (lf 135802505322663)) (node (lf 17047478430) (lf 828753600833699860) (lf 17047478430) (lf 17047478430)) (lf 3260741)) (node (node (lf 48930482233353) (lf 16643981398) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691389105) (lf 1103489670912180246) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032777) (lf 8560009910810986151962) (lf 8121032777) (lf 8121032777)) (lf 3408249)) (node (node (lf 55528894341157) (lf 1026915280154820652) (lf 55528894341157) (lf 55528894341157)) (node (lf 99135754527523827993837576) (lf 5903633718300100444168) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8121147479) (lf 7305703377987562766374) (lf 8121147479) (lf 8121147479)) (lf 868359))) (node (node (node (lf 1597603) (lf 15301640216) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 8412670166292385923136) (lf 12819243183) (lf 12819243183)) (node (lf 48933972287513) (lf 7969885227341442498568) (lf 48933972287513) (lf 48933972287513)) (lf 3211543)) (node (node (lf 3288473613) (lf 15301640244) (lf 3288473613) (lf 3288473613)) (node (lf 12819341467) (lf 1035947767908532314) (lf 12819341467) (lf 12819341467)) (node (lf 15504007363) (lf 8781442893991406600212) (lf 15504007363) (lf 15504007363)) (lf 3375445)) (node (node (lf 4228112411) (lf 139653278580836) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 1103509463195516966) (lf 5570617411) (lf 5570617411)) (node (lf 1957999) (lf 828753601639006240) (lf 1957999) (lf 1957999)) (lf 3383707)) (node (node (lf 88859811120685952352403462) (lf 125351037042740) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120959836651660) (lf 6493947543058389352456) (lf 120959836651660) (lf 120959836651660)) (node (lf 1693419988264583272) (lf 8560181054193896308774) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 119855827861556))) (node (node (node (lf 13221601413) (lf 1026926274868150296) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 126450683002952) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 828753600296828940) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 14161207443) (lf 12885491776) (lf 14161207443) (lf 14161207443)) (node (lf 69823350956087) (lf 139646433312864) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099005867797004452) (lf 7231844335302459260950) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3318163)) (node (node (lf 1318945) (lf 7822239236948668891180) (lf 1318945) (lf 1318945)) (node (lf 11953868501719538221060) (lf 1103509465343000646) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15973810352) (lf 8560199065293870940192) (lf 15973810352) (lf 15973810352)) (lf 9060483096)) (node (node (lf 7046832165) (lf 1117012562409111604) (lf 7046832165) (lf 7046832165)) (node (lf 14698569875) (lf 6493992579054663139336) (lf 14698569875) (lf 14698569875)) (node (lf 1007709) (lf 8560181059691454447664) (lf 1007709) (lf 1007709)) (lf 1026926277217255488))) (node (node (node (lf 4899086345) (lf 7114244120) (lf 4899086345) (lf 4899086345)) (node (lf 34638307581975) (lf 1117009263874195540) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869909) (lf 6125012668180596998164) (lf 6241869909) (lf 6241869909)) (lf 3473717)) (node (node (lf 84023517438318590189256710) (lf 868424) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292319) (lf 1103489669972656136) (lf 12819292319) (lf 12819292319)) (node (lf 128108608413863) (lf 7305703369191469744150) (lf 128108608413863) (lf 128108608413863)) (lf 3457383)) (node (node (lf 11476967587) (lf 9371900847131911159852) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 7969624018563054534664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 891813892295540772) (lf 2023603) (lf 2023603)) (lf 1105992)) (node (node (lf 24741897609229) (lf 1026920777310076982) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237781) (lf 8560036922513145774088) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204243271870) (lf 1071965575314260038) (lf 140204243271870) (lf 140204243271870)) (lf 126452897726550)))) (node (node (node (node (lf 1204357) (lf 136348770959466) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 8486529194683838267446) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 1071957875511640072) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326221) (lf 8560262138778398425162) (lf 3326221) (lf 3326221))) (node (node (lf 253969) (lf 125355869110316) (lf 253969) (lf 253969)) (node (lf 9076653869361651925142) (lf 7114326102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348696) (lf 7969741118750436147220) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227975)) (node (node (lf 1270064574955216906) (lf 126458467762266) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 106115557171361) (lf 134702523777060) (lf 106115557171361) (lf 106115557171361)) (node (lf 16712016101) (lf 882806692369694746) (lf 16712016101) (lf 16712016101)) (lf 3506553)) (node (node (lf 94569074278532) (lf 100060390408244) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328513094792527882) (lf 6493929528659879837704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523800631) (lf 882806693175001126) (lf 8523800631) (lf 8523800631)) (lf 16643981323))) (node (node (node (lf 1409359877) (lf 17046683672) (lf 1409359877) (lf 1409359877)) (node (lf 12819226791) (lf 1144019866924875840) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769369) (lf 7969903241739952013320) (lf 66526963769369) (lf 66526963769369)) (lf 3326231)) (node (node (lf 1204243) (lf 17046683700) (lf 1204243) (lf 1204243)) (node (lf 12819194011) (lf 9150612001129799385178) (lf 12819194011) (lf 12819194011)) (node (lf 55531981545509) (lf 7969885233938512265236) (lf 55531981545509) (lf 55531981545509)) (lf 3490133)) (node (node (lf 6375858207) (lf 16643981418) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 1103509463463952426) (lf 15235326147) (lf 15235326147)) (node (lf 13503584176538449985582) (lf 8560036935707285307424) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 9059893259)) (node (node (lf 819750800901554310) (lf 981901273039798324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989319) (lf 8191047997842755108872) (lf 6375989319) (lf 6375989319)) (node (lf 136905775456441) (lf 1044936280029069354) (lf 136905775456441) (lf 136905775456441)) (lf 126452897726516))) (node (node (node (lf 7231862348606289805445) (lf 6443040792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1499315) (lf 126450683084872) (lf 1499315) (lf 1499315)) (node (lf 104576584825608357357895706) (lf 828759097855049740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522857)) (node (node (lf 46732801122323) (lf 12885688384) (lf 46732801122323) (lf 46732801122323)) (node (lf 11732696719620923834398) (lf 9371981942711529554020) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 57731273482311) (lf 6125057705276382412822) (lf 57731273482311) (lf 57731273482311)) (lf 3440993)) (node (node (lf 10625756950164884619280) (lf 8486322023603420708908) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15369543875) (lf 1103503968992739416) (lf 15369543875) (lf 15369543875)) (node (lf 974899) (lf 6494001601647080685604) (lf 974899) (lf 974899)) (lf 136348502523928)) (node (node (lf 1333122666856742920) (lf 136347495694388) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 51132995625029) (lf 7969732104954111623176) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007261) (lf 972881985465417790) (lf 2007261) (lf 2007261)) (lf 9060483144))) (node (node (node (lf 9195012228) (lf 1144034160575987736) (lf 9195012228) (lf 9195012228)) (node (lf 101717107957927) (lf 9150566961834990714964) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810645) (lf 7305631310497920057364) (lf 1810645) (lf 1810645)) (lf 3408183)) (node (node (lf 100065692762246) (lf 119860995244116) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200551833775) (lf 1103473177566429196) (lf 140200551833775) (lf 140200551833775)) (node (lf 9076843046387410583718) (lf 882806692101259286) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457387)) (node (node (lf 12013854883) (lf 94565114232876) (lf 12013854883) (lf 12013854883)) (node (lf 15436669062) (lf 5903624711100845686792) (lf 15436669062) (lf 15436669062)) (node (lf 1108019663920054450) (lf 1044936279626416164) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 14227767307)) (node (node (lf 11068532857727317475340) (lf 8412670160794827784246) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9002984002601856041108) (lf 7305676339897124077576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 1071975470918910040) (lf 3227907) (lf 3227907)) (lf 139647305891926)))) (node (node (node (node (lf 1204359) (lf 426008) (lf 1204359) (lf 1204359)) (node (lf 3154468903) (lf 1116992771199942710) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348761) (lf 7969849198544423469064) (lf 53332287348761) (lf 53332287348761)) (lf 3260687)) (node (node (lf 1302667) (lf 139649520484396) (lf 1302667) (lf 1302667)) (node (lf 136902151184567) (lf 125351439925334) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 6494019607249497178132) (lf 1859683) (lf 1859683)) (lf 3408201)) (node (node (lf 14698111123) (lf 15301640288) (lf 14698111123) (lf 14698111123)) (node (lf 869299194305118368) (lf 1103492970386636836) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61030076604459) (lf 828752502127362080) (lf 61030076604459) (lf 61030076604459)) (lf 3375485)) (node (node (lf 1026915284114751620) (lf 1026920777309929524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663173) (lf 7305586267904576503816) (lf 1663173) (lf 1663173)) (node (lf 17114800375) (lf 999900283486847014) (lf 17114800375) (lf 17114800375)) (lf 94564442800139))) (node (node (node (lf 2483200005) (lf 94565113888792) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 116554004594760) (lf 1450033) (lf 1450033)) (node (lf 1777876) (lf 8781623031379431981064) (lf 1777876) (lf 1777876)) (lf 3244315)) (node (node (lf 1812127763) (lf 12214517814) (lf 1812127763) (lf 1812127763)) (node (lf 104466222497946) (lf 1144034160576118874) (lf 104466222497946) (lf 104466222497946)) (node (lf 107598678058756990325784612) (lf 8560262109091584475156) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424599)) (node (node (lf 14966595743) (lf 954857684640104492) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 1103509463866605616) (lf 14161633475) (lf 14161633475)) (node (lf 16040911023) (lf 891813892027105312) (lf 16040911023) (lf 16040911023)) (lf 1138712)) (node (node (lf 8486322024707295297670) (lf 119852807929908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 828750301493461000) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521933496) (lf 972878686393663536) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 100064618528822))) (node (node (node (lf 319495) (lf 139646433034264) (lf 319495) (lf 319495)) (node (lf 1466515) (lf 1117018059967332424) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 8560262104693537964044) (lf 122610245001371) (lf 122610245001371)) (lf 3326251)) (node (node (lf 10000416900) (lf 136352327729216) (lf 10000416900) (lf 10000416900)) (node (lf 12953575583) (lf 1103463281693196296) (lf 12953575583) (lf 12953575583)) (node (lf 65428391780423) (lf 8560027923010472411158) (lf 65428391780423) (lf 65428391780423)) (lf 3375461)) (node (node (lf 12886220958) (lf 981879282807144492) (lf 12886220958) (lf 12886220958)) (node (lf 15369543813) (lf 5534653800828964536328) (lf 15369543813) (lf 15369543813)) (node (lf 679987) (lf 8560036937906308562980) (lf 679987) (lf 679987)) (lf 11543085067)) (node (node (lf 90068884478223274941366282) (lf 1117018059967332404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632900) (lf 6494001586253917896712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089087) (lf 972885284000301124) (lf 2089087) (lf 2089087)) (lf 116557293027412))) (node (node (node (lf 221195) (lf 1035953265466703896) (lf 221195) (lf 221195)) (node (lf 135802505339063) (lf 1144030862041153620) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701911) (lf 6125057704176870785044) (lf 69825498701911) (lf 69825498701911)) (lf 3326271)) (node (node (lf 13745439023113) (lf 14227947604) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356162593) (lf 1103472078591655956) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273498697) (lf 1044936278686892054) (lf 57731273498697) (lf 57731273498697)) (lf 3342703)) (node (node (lf 8338730055520019054755) (lf 8412697176895033917484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 828743704423596040) (lf 40136939708425) (lf 40136939708425)) (node (lf 958549) (lf 7969885242734605287460) (lf 958549) (lf 958549)) (lf 14630469643)) (node (node (lf 103915460059301) (lf 100062001283126) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232775720983) (lf 7231916385199915925512) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 7969885257028256448574) (lf 3514795) (lf 3514795)) (lf 125353386082400))))) (node (node (node (node (node (lf 286725) (lf 139646433230859) (lf 286725) (lf 286725)) (node (lf 103915728511117) (lf 8412697182392592056374) (lf 103915728511117) (lf 103915728511117)) (node (lf 103367511432038939215151174) (lf 855785093397463048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 8560262135479863541828) (lf 3260681) (lf 3260681))) (node (node (lf 1400971) (lf 100067101294636) (lf 1400971) (lf 1400971)) (node (lf 105015642841239) (lf 1144030862041235540) (lf 105015642841239) (lf 105015642841239)) (node (lf 17047478490) (lf 8560027921910960783380) (lf 17047478490) (lf 17047478490)) (lf 3547567)) (node (node (lf 18143619751945) (lf 15301640278) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691421881) (lf 1103490770289606676) (lf 106115691421881) (lf 106115691421881)) (node (lf 66527500738633) (lf 8191327228716233981974) (lf 66527500738633) (lf 66527500738633)) (lf 3506547)) (node (node (lf 6778363941) (lf 1116987273641721900) (lf 6778363941) (lf 6778363941)) (node (lf 48933166948361) (lf 8559955857719852957704) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023543) (lf 8560289139485441769508) (lf 2023543) (lf 2023543)) (lf 15301959780))) (node (node (node (lf 1597579) (lf 704536) (lf 1597579) (lf 1597579)) (node (lf 7449600047) (lf 1035933474257174592) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 8191237149027105013768) (lf 66526963769429) (lf 66526963769429)) (lf 3277077)) (node (node (lf 95668115947654) (lf 704564) (lf 95668115947654) (lf 95668115947654)) (node (lf 136352328261814) (lf 139646433312854) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 7453277320681902964756) (lf 15504023779) (lf 15504023779)) (lf 3260747)) (node (node (lf 4228128799) (lf 126459138850916) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 101166210834470) (lf 4765294659) (lf 4765294659)) (node (lf 7315742821) (lf 8560027928508030550048) (lf 7315742821) (lf 7315742821)) (lf 3506557)) (node (node (lf 3691372583) (lf 5771952180) (lf 3691372583) (lf 3691372583)) (node (lf 1613965) (lf 8781325793804024987656) (lf 1613965) (lf 1613965)) (node (lf 16577781943) (lf 8560172046994641551398) (lf 16577781943) (lf 16577781943)) (lf 116557292929076))) (node (node (node (lf 13221568645) (lf 864791188308672536) (lf 13221568645) (lf 13221568645)) (node (lf 12953460911) (lf 1144030862041055304) (lf 12953460911) (lf 12953460911)) (node (lf 1794139) (lf 7231799293808627335180) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 14161191059) (lf 12214681654) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 126450951569504) (lf 12953559213) (lf 12953559213)) (node (lf 125909316706469) (lf 8191048005539336503318) (lf 125909316706469) (lf 125909316706469)) (lf 3440987)) (node (node (lf 14966579351) (lf 94565113954348) (lf 14966579351) (lf 14966579351)) (node (lf 55530236715075) (lf 1103500669115629636) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040927409) (lf 8560172043696106668064) (lf 16040927409) (lf 16040927409)) (lf 9060401176)) (node (node (lf 7046832167) (lf 119853210615860) (lf 7046832167) (lf 7046832167)) (node (lf 14295916739) (lf 8560009900915381501960) (lf 14295916739) (lf 14295916739)) (node (lf 1007723) (lf 8560172052492199690288) (lf 1007723) (lf 1007723)) (lf 1144014369366392843))) (node (node (node (lf 1630343) (lf 119852807929880) (lf 1630343) (lf 1630343)) (node (lf 1387172460461588500) (lf 981901273039814740) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999919527894007962) (lf 7305586274501646270484) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375413)) (node (node (lf 1237015) (lf 786504) (lf 1237015) (lf 1237015)) (node (lf 140200686117039) (lf 1103478674856214536) (lf 140200686117039) (lf 140200686117039)) (node (lf 108203214782563297027211302) (lf 8191102048734865047574) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359079)) (node (node (lf 2886000675) (lf 8412670155297269645356) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 6493884492663606050824) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007219) (lf 8560081973902582349860) (lf 2007219) (lf 2007219)) (lf 12214255627)) (node (node (lf 1417261) (lf 954863182198407222) (lf 1417261) (lf 1417261)) (node (lf 121510599237843) (lf 7453232278088559411208) (lf 121510599237843) (lf 121510599237843)) (node (lf 140204310388959) (lf 972886383511928902) (lf 140204310388959) (lf 140204310388959)) (lf 9060483158)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166194790) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 1035927976699232310) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1777753) (lf 972878683709308936) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 8560262136579375169606) (lf 3244301) (lf 3244301))) (node (node (lf 1206973497100812292) (lf 11543429164) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 135802505322647) (lf 1117012562409111638) (lf 135802505322647) (lf 135802505322647)) (node (lf 139652943790238) (lf 7231871355800711905300) (lf 139652943790238) (lf 139652943790238)) (lf 3342661)) (node (node (lf 10330573015638421438472) (lf 17046683734) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691389089) (lf 1103473179177041956) (lf 106115691389089) (lf 106115691389089)) (node (lf 15638257893) (lf 828752501724708890) (lf 15638257893) (lf 15638257893)) (lf 3424633)) (node (node (lf 55528894275589) (lf 9150611975841031946284) (lf 55528894275589) (lf 55528894275589)) (node (lf 12101532535098123517960) (lf 6051207670890045292552) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8121147447) (lf 7969786164642314584102) (lf 8121147447) (lf 8121147447)) (lf 1106026))) (node (node (node (lf 7158066364012550996100) (lf 15435874328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 105559559422016) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 8191246156226359771144) (lf 66526426865689) (lf 66526426865689)) (lf 3227927)) (node (node (lf 2214731785) (lf 15435874356) (lf 2214731785) (lf 2214731785)) (node (lf 12685041835) (lf 119853881753690) (lf 12685041835) (lf 12685041835)) (node (lf 15504007331) (lf 972878684514615316) (lf 15504007331) (lf 15504007331)) (lf 3391829)) (node (node (lf 6375596059) (lf 15435907174) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 1103512761730449446) (lf 13356277955) (lf 13356277955)) (node (lf 69826438324327) (lf 7305658338692754096160) (lf 69826438324327) (lf 69826438324327)) (lf 3408255)) (node (node (lf 100617059360931) (lf 126450682888244) (lf 100617059360931) (lf 100617059360931)) (node (lf 5302214727) (lf 828747002958528520) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264583256) (lf 8191327237512327004198) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 119852807651339))) (node (node (node (lf 11074183301) (lf 105560230330392) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 136347495612488) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 7453232280287582666764) (lf 50033349713947) (lf 50033349713947)) (lf 3408169)) (node (node (lf 14161240211) (lf 116561118134336) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956079) (lf 1144050653250650208) (lf 69823350956079) (lf 69823350956079)) (node (lf 1099004218327990436) (lf 7969714098252183502870) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342687)) (node (node (lf 53330676293657) (lf 819749695953223724) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940559313576148996) (lf 1103512763877933126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1007735) (lf 8191327234213792120864) (lf 1007735) (lf 1007735)) (lf 125353386082328)) (node (node (lf 7046733833) (lf 1144034160575987764) (lf 7046733833) (lf 7046733833)) (node (lf 981901281160872082) (lf 828752500516749320) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 958557) (lf 8191327243009885143088) (lf 958557) (lf 958557)) (lf 1035933476472012864))) (node (node (node (lf 4899151881) (lf 136347495612440) (lf 4899151881) (lf 4899151881)) (node (lf 11437512784544503578662) (lf 1144030862041071700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321749) (lf 6051252713483388846100) (lf 6510321749) (lf 6510321749)) (lf 3506485)) (node (node (lf 84023517546408279848181766) (lf 16643981384) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 17114325175) (lf 1103500665089097736) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266394310) (lf 7969786155846221561878) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359083)) (node (node (lf 12013838499) (lf 94564443144236) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 8190984947447971807240) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 909828290805055524) (lf 1859795) (lf 1859795)) (lf 589835)) (node (node (lf 59926403964965) (lf 1116992771199664182) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307415701) (lf 8781397851398063046664) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204243140798) (lf 1044946176573243466) (lf 140204243140798) (lf 140204243140798)) (lf 126453166162006)))) (node (node (node (node (lf 1335429) (lf 139646433312779) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 1026920777712959542) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 7231979435594699227144) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162383) (lf 8560289168072744091736) (lf 3162383) (lf 3162383))) (node (node (lf 385041) (lf 126455380754476) (lf 385041) (lf 385041)) (node (lf 9076626847213796245654) (lf 136347495694422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12986944728738600517664) (lf 8191102047635353419796) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260743)) (node (node (lf 10404368998033136959498) (lf 14630600794) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115557105825) (lf 101166076616740) (lf 106115557105825) (lf 106115557105825)) (node (lf 136355080093924) (lf 891813891624452122) (lf 136355080093924) (lf 136355080093924)) (lf 3539321)) (node (node (lf 125355869642914) (lf 954863182198259764) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385788735498) (lf 828744803935240200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986798679) (lf 891813892429758502) (lf 7986798679) (lf 7986798679)) (lf 16644137080))) (node (node (node (lf 4630585349) (lf 94561490010136) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 8486529200181396406336) (lf 16040452263) (lf 16040452263)) (node (lf 66526426767385) (lf 8191264170624869285896) (lf 66526426767385) (lf 66526426767385)) (lf 3408153)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (node (lf 12013887643) (lf 9371972930014716657754) (lf 12013887643) (lf 12013887643)) (node (lf 57731139018789) (lf 8560181044298291658772) (lf 57731139018789) (lf 57731139018789)) (lf 3539285)) (node (node (lf 10805829787) (lf 17046683754) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 1103489672657010736) (lf 13624729795) (lf 13624729795)) (node (lf 13503584176538181550126) (lf 7305703374689027883040) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1138695)) (node (node (lf 1035923583015338118) (lf 116554675683380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 6051252706886319079432) (lf 7449731143) (lf 7449731143)) (node (lf 136905775325369) (lf 855785096081817648) (lf 136905775325369) (lf 136905775325369)) (lf 126453166161972))) (node (node (node (lf 1105927) (lf 125351037042712) (lf 1105927) (lf 1105927)) (node (lf 12282388643) (lf 136347495694408) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 1044936278015803404) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244331)) (node (node (lf 46732801155093) (lf 125357211287616) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732696719070564040734) (lf 1117018059967381604) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 61029942616135) (lf 6493992586751244533782) (lf 61029942616135) (lf 61029942616135)) (lf 3490145)) (node (node (lf 12886220958) (lf 819749697295401004) (lf 12886220958) (lf 12886220958)) (node (lf 125908377182403) (lf 1103509466550960216) (lf 125908377182403) (lf 125908377182403)) (node (lf 1007667) (lf 828753601907441700) (lf 1007667) (lf 1007667)) (lf 139647037456408)) (node (node (lf 1333122667527831560) (lf 139646433230900) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 51132995624981) (lf 8191093033839028895752) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007229) (lf 1044939579503476798) (lf 2007229) (lf 2007229)) (lf 126452897726536))) (node (node (node (lf 1122438) (lf 125351037239320) (lf 1122438) (lf 1122438)) (node (lf 101717107957911) (lf 1026937269984690260) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 7969714097152671875092) (lf 1826911) (lf 1826911)) (lf 3162431)) (node (node (lf 100066162565254) (lf 14227865684) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200551833759) (lf 1103486371706159116) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076870068535266164902) (lf 891813891356016662) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539307)) (node (node (lf 15235080355) (lf 1116987273641639980) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 6051198663690790535176) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007157) (lf 1071957877390688292) (lf 2007157) (lf 2007157)) (lf 14228217940)) (node (node (lf 11068532859376786243596) (lf 8486457137089800208438) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002017000365523092) (lf 8191120055436793167880) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 1071984267011932264) (lf 3260675) (lf 3260675)) (lf 1026940568519524363)))) (node (node (node (node (lf 1335431) (lf 12214255640) (lf 1335431) (lf 1335431)) (node (lf 4228243499) (lf 1144014369366818870) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 8191210127429340741640) (lf 66526426882121) (lf 66526426882121)) (lf 3293455)) (node (node (lf 1433739) (lf 12214255668) (lf 1433739) (lf 1433739)) (node (lf 12886417590) (lf 1117018059967332438) (lf 12886417590) (lf 12886417590)) (node (lf 6913040483) (lf 8560054943508725055508) (lf 6913040483) (lf 6913040483)) (lf 3457353)) (node (node (lf 981871590588432522) (lf 15435874400) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 869299194305052832) (lf 1103509463061299236) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 109412288176133265261609034) (lf 7305649331493499338784) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391869)) (node (node (lf 125355869642884) (lf 100062672109620) (lf 125355869642884) (lf 125355869642884)) (node (lf 1810635) (lf 7453160220494521352200) (lf 1810635) (lf 1810635)) (node (lf 16712130791) (lf 1044936279760633894) (lf 16712130791) (lf 16712130791)) (lf 1026915282369413164))) (node (node (node (lf 4630683653) (lf 1116987273641295896) (lf 4630683653) (lf 4630683653)) (node (lf 4362477615) (lf 116554675683400) (lf 4362477615) (lf 4362477615)) (node (lf 16644776148) (lf 8560289124092278980616) (lf 16644776148) (lf 16644776148)) (lf 3277083)) (node (node (lf 5570224147) (lf 119858981978166) (lf 5570224147) (lf 5570224147)) (node (lf 103366039781530) (lf 9372063002007264231514) (lf 103366039781530) (lf 103366039781530)) (node (lf 107598678076771388835266596) (lf 8560289130689348747284) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490135)) (node (node (lf 10671579287) (lf 94563771777068) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 134704671424600) (lf 15235375299) (lf 15235375299)) (node (lf 17114718383) (lf 972878685319921696) (lf 17114718383) (lf 17114718383)) (lf 9060122648)) (node (node (lf 3288653861) (lf 6443155508) (lf 3288653861) (lf 3288653861)) (node (lf 6107603027) (lf 7231844327605877866504) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 1044936280431722544) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1026920777309929483))) (node (node (node (lf 581639) (lf 116554004594712) (lf 581639) (lf 581639)) (node (lf 29140480991253) (lf 1144039658134208584) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253867210) (lf 5903633724897170210836) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375405)) (node (node (lf 14228299922) (lf 139650862661696) (lf 14228299922) (lf 14228299922)) (node (lf 17114341567) (lf 1103464381204840456) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 6494001593950499291158) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 1573025) (lf 94564443029548) (lf 1573025) (lf 1573025)) (node (lf 125908377182341) (lf 5682227753418909384712) (lf 125908377182341) (lf 125908377182341)) (node (lf 111830139851395718072385586) (lf 828755800930730020) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1105972)) (node (node (lf 11745468587) (lf 1144039658134208564) (lf 11745468587) (lf 11745468587)) (node (lf 102762974726248130400632852) (lf 828753600028393480) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438225983) (lf 999906881764573252) (lf 69826438225983) (lf 69826438225983)) (lf 1026937269984591883))) (node (node (node (lf 352267) (lf 125351439925272) (lf 352267) (lf 352267)) (node (lf 101717107859607) (lf 8486529211176512684116) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701903) (lf 6493992585651732906004) (lf 69825498701903) (lf 69825498701903)) (lf 3350935)) (node (node (lf 48929945346069) (lf 136353669906516) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926223028272) (lf 738671711003901972) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274597) (lf 8191210135125922136086) (lf 7047274597) (lf 7047274597)) (lf 3482023)) (node (node (lf 1351717) (lf 9371927868729675431980) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 7305577260705321746440) (lf 57730333745223) (lf 57730333745223)) (node (lf 958517) (lf 8191246171619522560036) (lf 958517) (lf 958517)) (lf 1106016)) (node (node (lf 95119232770189) (lf 1026920777310191670) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106488855) (lf 7305703361494888349704) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 8560262132181328658494) (lf 3383707) (lf 3383707)) (lf 125351037239307))))) (node (node (node (node (node (lf 155655) (lf 1035953267681312868) (lf 155655) (lf 155655)) (node (lf 846773498580123812) (lf 981884781439172662) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 103367511432038939215151126) (lf 882806691161735176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 8781623064364780814404) (lf 3326217) (lf 3326217))) (node (node (lf 1663115) (lf 105564659515436) (lf 1663115) (lf 1663115)) (node (lf 100617327796375) (lf 1026940568519524438) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967062686) (lf 6272640663966070390804) (lf 14967062686) (lf 14967062686)) (lf 3195205)) (node (node (lf 48930482233365) (lf 15435874390) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691421873) (lf 1103503964429336596) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121032805) (lf 8560262110191096102934) (lf 8121032805) (lf 8121032805)) (lf 3252619)) (node (node (lf 3557072901) (lf 1144008871808598060) (lf 3557072901) (lf 3557072901)) (node (lf 57729259970569) (lf 8781316786604770230280) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523817079) (lf 828755801064947750) (lf 8523817079) (lf 8523817079)) (lf 15435874315))) (node (node (node (lf 1335443) (lf 14630469656) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 105560230395968) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332377) (lf 8560172030501967134728) (lf 53332287332377) (lf 53332287332377)) (lf 3326229)) (node (node (lf 1140957193) (lf 14630469684) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 1144050653250650198) (lf 16644571321) (lf 16644571321)) (node (lf 15369789635) (lf 7969786154746709934100) (lf 15369789635) (lf 15369789635)) (lf 3293515)) (node (node (lf 6375612447) (lf 15301689444) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1103490771497566246) (lf 5033730115) (lf 5033730115)) (node (lf 7315742765) (lf 8781388857392947822624) (lf 7315742765) (lf 7315742765)) (lf 3539325)) (node (node (lf 6912663591) (lf 119852807815220) (lf 6912663591) (lf 6912663591)) (node (lf 1810573) (lf 6125012661583527231496) (lf 1810573) (lf 1810573)) (node (lf 2039929) (lf 7969885243834116915238) (lf 2039929) (lf 2039929)) (lf 116553870114827))) (node (node (node (lf 10000375941) (lf 1026920777309929496) (lf 10000375941) (lf 10000375941)) (node (lf 12953460909) (lf 6443155528) (lf 12953460909) (lf 12953460909)) (node (lf 51133398212635) (lf 828752500785184780) (lf 51133398212635) (lf 51133398212635)) (lf 3244321)) (node (node (lf 10403111059) (lf 136351656640566) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 1117019159478976608) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 6051252714582900473878) (lf 128108474179749) (lf 128108474179749)) (lf 3490139)) (node (node (lf 14966841503) (lf 1116987273641361452) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 1103509465208782916) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958065) (lf 7969885240535582031904) (lf 1958065) (lf 1958065)) (lf 5771558923)) (node (node (lf 7046750217) (lf 1026940568519524404) (lf 7046750217) (lf 7046750217)) (node (lf 14295916691) (lf 6125057697579801018376) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 7969885249331675054128) (lf 1007707) (lf 1007707)) (lf 105562176553024))) (node (node (node (lf 1122313) (lf 6443155480) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 116554675699796) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 7969669061156398088212) (lf 1810525) (lf 1810525)) (lf 3391797)) (node (node (lf 47832447000599) (lf 15301640264) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200686117023) (lf 134702523547656) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407277777095) (lf 8560036930209727168534) (lf 131407277777095) (lf 131407277777095)) (lf 3408231)) (node (node (lf 3422904355) (lf 8486457131592242069548) (lf 3422904355) (lf 3422904355)) (node (lf 56630687899719) (lf 828739306377019400) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023651) (lf 855785095276511268) (lf 2023651) (lf 2023651)) (lf 12886007872)) (node (node (lf 26941055131685) (lf 100061330079798) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 7969741112153366380552) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773386943) (lf 999907981276201030) (lf 140203773386943) (lf 140203773386943)) (lf 9328918614)))) (node (node (node (node (lf 1106053) (lf 1117019160485757030) (lf 1106053) (lf 1106053)) (node (lf 846773498580074636) (lf 100062672453686) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53332287348821) (lf 999900281473581064) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 8781623065464292442182) (lf 3260685) (lf 3260685))) (node (node (lf 11610988677) (lf 119858310889516) (lf 11610988677) (lf 11610988677)) (node (lf 7010591510958326464662) (lf 125351037239382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690051105) (lf 7305658332095684329492) (lf 53332690051105) (lf 53332690051105)) (lf 3162439)) (node (node (lf 1269787) (lf 14630518874) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 1103475378200330276) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835916005) (lf 8560027925209495666714) (lf 136904835916005) (lf 136904835916005)) (lf 3449251)) (node (node (lf 125905692565667) (lf 9371972904725949218860) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 6124994647185017716744) (lf 1663051) (lf 1663051)) (node (lf 8523800679) (lf 8560081975002093977638) (lf 8523800679) (lf 8523800679)) (lf 868363))) (node (node (node (lf 1089541) (lf 868376) (lf 1089541) (lf 1089541)) (node (lf 12819226795) (lf 1026926274868412480) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769417) (lf 8560181037701221892104) (lf 66526963769417) (lf 66526963769417)) (lf 3277079)) (node (node (lf 3288473609) (lf 868404) (lf 3288473609) (lf 3288473609)) (node (lf 12685041819) (lf 1117012562409160794) (lf 12685041819) (lf 12685041819)) (node (lf 1035953273856082082) (lf 7305793440084505690132) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424597)) (node (node (lf 4228112407) (lf 136354877866086) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 1103489672254357546) (lf 13624713411) (lf 13624713411)) (node (lf 61030076833839) (lf 7969741125347505913888) (lf 61030076833839) (lf 61030076833839)) (lf 3441023)) (node (node (lf 127005875298467) (lf 136347495497780) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 7010456377123196321800) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988130267224) (lf 8560262118987189125158) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 9060483124))) (node (node (node (lf 13221666949) (lf 116553870278680) (lf 13221666949) (lf 13221666949)) (node (lf 3557187619) (lf 139646433149000) (lf 3557187619) (lf 3557187619)) (node (lf 104576584825608357357961290) (lf 828755799320117260) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424553)) (node (node (lf 7748434236364146507923) (lf 12885606464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956063) (lf 1035953265735155812) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099005867796758692) (lf 8191075027137100775446) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3375457)) (node (node (lf 53330676293649) (lf 8043600165833586163756) (lf 53330676293649) (lf 53330676293649)) (node (lf 97926681115941660810297348) (lf 1103500669518282826) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 974947) (lf 8560262115688654241824) (lf 974947) (lf 974947)) (lf 126452897726488)) (node (node (lf 7046832137) (lf 125351037239348) (lf 7046832137) (lf 7046832137)) (node (lf 1744981) (lf 7010501413119470108680) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 882809992917844030) (lf 893021) (lf 893021)) (lf 116557292929096))) (node (node (node (lf 79791760533807327459983364) (lf 139646433148952) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11437512780695877238806) (lf 981901273442500692) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 6125039689778361270292) (lf 14832853205) (lf 14832853205)) (lf 3522869)) (node (node (lf 100615985488019) (lf 17046683720) (lf 100615985488019) (lf 100615985488019)) (node (lf 17114325167) (lf 1103509461182251016) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394278) (lf 8191147084731138834454) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391851)) (node (node (lf 15235063971) (lf 1026915279752052780) (lf 15235063971) (lf 15235063971)) (node (lf 13356253318) (lf 5534689829625983565832) (lf 13356253318) (lf 13356253318)) (node (lf 1859763) (lf 972878685588357156) (lf 1859763) (lf 1859763)) (lf 1138760)) (node (node (lf 26941055082509) (lf 1144014369366540342) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406084) (lf 6494019600652427411464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203706269886) (lf 999917876880851032) (lf 140203706269886) (lf 140203706269886)) (lf 136348502523990)))) (node (node (node (node (lf 1597573) (lf 1144050654123114616) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 1035927976967716918) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348809) (lf 7305766411889671651336) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 8781695132953935151192) (lf 3211535) (lf 3211535))) (node (node (lf 647215) (lf 11543593004) (lf 647215) (lf 647215)) (node (lf 9076653869361651826838) (lf 139646433230934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457315872) (lf 8560036929110215540756) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293511)) (node (node (lf 10671579283) (lf 136354072559706) (lf 10671579283) (lf 10671579283)) (node (lf 106115288670369) (lf 1103489671851704356) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030211084363) (lf 8191210137324945391642) (lf 61030211084363) (lf 61030211084363)) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 981884780365135924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698504387) (lf 7010438362724686807048) (lf 14698504387) (lf 14698504387)) (node (lf 7986798647) (lf 909828290939273254) (lf 7986798647) (lf 7986798647)) (lf 17046683659))) (node (node (node (lf 1409392645) (lf 94562832187416) (lf 1409392645) (lf 1409392645)) (node (lf 16040583343) (lf 9371972915721065496640) (lf 16040583343) (lf 16040583343)) (node (lf 103971162662587912732344344) (lf 8191327221019652587528) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3162395)) (node (node (lf 1812111379) (lf 12214403126) (lf 1812111379) (lf 1812111379)) (node (lf 104466222563498) (lf 9371981937213971415130) (lf 104466222563498) (lf 104466222563498)) (node (lf 107598678076773038304280644) (lf 8560199058696801173524) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359063)) (node (node (lf 10805829783) (lf 139654620758136) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 1103490772168654896) (lf 14161600707) (lf 14161600707)) (node (lf 110621361574202983892762670) (lf 8560081971703559094304) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1105944)) (node (node (lf 1035927981061849222) (lf 1035944469373550644) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 6125039683181291503624) (lf 7449862223) (lf 7449862223)) (node (lf 136904835801273) (lf 882806693846089776) (lf 136904835801273) (lf 136904835801273)) (lf 136348770959412))) (node (node (node (lf 73735) (lf 126450682888216) (lf 73735) (lf 73735)) (node (lf 12282388627) (lf 139646433230920) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 7969903243938975268876) (lf 122610245066955) (lf 122610245066955)) (lf 3260715)) (node (node (lf 46732801122309) (lf 126456722931776) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575607) (lf 1117019159479009382) (lf 12953575607) (lf 12953575607)) (node (lf 61029942616103) (lf 828752501456273430) (lf 61029942616103) (lf 61029942616103)) (lf 3514795)) (node (node (lf 1319070) (lf 864785693569187884) (lf 1319070) (lf 1319070)) (node (lf 15369674949) (lf 1103512766159634536) (lf 15369674949) (lf 15369674949)) (node (lf 811091) (lf 7305658340891777351716) (lf 811091) (lf 811091)) (lf 11543085063)) (node (node (lf 1400875) (lf 1035953265466703924) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 8560027915313891016712) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 891820490707484740) (lf 1810621) (lf 1810621)) (lf 9060565064))) (node (node (node (lf 1138699) (lf 136347495694360) (lf 1138699) (lf 1138699)) (node (lf 105015777091751) (lf 116555346870356) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034775) (lf 8191075026037589147668) (lf 53332690034775) (lf 53332690034775)) (lf 3277119)) (node (node (lf 819742003734659206) (lf 125358553464916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9371810785588483047582) (lf 1103500665357533196) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1908841) (lf 972878684648833046) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 12013887651) (lf 1144008871808516140) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 6124985639985762959368) (lf 48933166964805) (lf 48933166964805)) (node (lf 991349) (lf 8191210142822503530532) (lf 991349) (lf 991349)) (lf 704523)) (node (node (lf 97318390292645) (lf 954863183674900534) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834291348) (lf 828759097586614280) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3416479) (lf 7305793463174249873470) (lf 3416479) (lf 3416479)) (lf 119853881704459)))) (node (node (node (node (lf 1597575) (lf 12885426200) (lf 1597575) (lf 1597575)) (node (lf 7449468971) (lf 954868679756546112) (lf 7449468971) (lf 7449468971)) (node (lf 48934106505241) (lf 7305793433487435923464) (lf 48934106505241) (lf 48934106505241)) (lf 3326223)) (node (node (lf 1302663) (lf 12885426228) (lf 1302663) (lf 1302663)) (node (lf 136352328261814) (lf 1144039658134208598) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 828759098391920660) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 1302559) (lf 868448) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 1103512761596231716) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 109412288176133265261609002) (lf 7453223284083444187168) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3416479)) (node (node (lf 1368103) (lf 1116992771199516724) (lf 1368103) (lf 1368103)) (node (lf 1663117) (lf 7969669054559328321544) (lf 1663117) (lf 1663117)) (node (lf 16712130743) (lf 1071957877524906022) (lf 16712130743) (lf 16712130743)) (lf 1035922481624170540))) (node (node (node (lf 9463472261) (lf 5771788312) (lf 9463472261) (lf 9463472261)) (node (lf 4362477613) (lf 1026937269984591944) (lf 4362477613) (lf 4362477613)) (node (lf 16644776148) (lf 8781695088973470040072) (lf 16644776148) (lf 16644776148)) (lf 3293467)) (node (node (lf 10134659219) (lf 12214599734) (lf 10134659219) (lf 10134659219)) (node (lf 104465551409306) (lf 1035953265466703968) (lf 104465551409306) (lf 104465551409306)) (node (lf 107598678076773038304034852) (lf 8781695095570539806740) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3178841)) (node (node (lf 12819095707) (lf 981879282806980652) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 134705745166440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140203773452463) (lf 999900283084193824) (lf 140203773452463) (lf 140203773452463)) (lf 100064618266648)) (node (node (lf 2617548809) (lf 125351037157428) (lf 2617548809) (lf 2617548809)) (node (lf 5704933395) (lf 7305631303900850290696) (lf 5704933395) (lf 5704933395)) (node (lf 9187586568371679461560) (lf 1071957878195994672) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1035927978913873974))) (node (node (node (lf 1122439) (lf 116554675683352) (lf 1122439) (lf 1122439)) (node (lf 1387172460461703204) (lf 1117019159478976584) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999920078253867162) (lf 6124994653782087483412) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391789)) (node (node (lf 116558232961156) (lf 14227767368) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372719) (lf 1103472077786349576) (lf 106115691372719) (lf 106115691372719)) (node (lf 108203214782563847118798918) (lf 828753600967917590) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424613)) (node (node (lf 2617548835) (lf 1026915279751938092) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 6051162634893771505672) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023669) (lf 828759099465662500) (lf 2023669) (lf 2023669)) (lf 425995)) (node (node (lf 11611234467) (lf 126450951569460) (lf 11611234467) (lf 11611234467)) (node (lf 102762974708232082422267924) (lf 7010510420318724866056) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 14093884496544902529118) (lf 1044942878038360132) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1035944471588290644))) (node (node (node (lf 614411) (lf 1144039658134208536) (lf 614411) (lf 614411)) (node (lf 135802102669479) (lf 1026937270387376212) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451415) (lf 828752501322055700) (lf 69825364451415) (lf 69825364451415)) (lf 3408193)) (node (node (lf 18143619768329) (lf 139652204838996) (lf 18143619768329) (lf 18143619768329)) (node (lf 175926223028256) (lf 1103473178103300116) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500755017) (lf 7305793441184017317910) (lf 66527500755017) (lf 66527500755017)) (lf 3359091)) (node (node (lf 3557072931) (lf 1026915279752134700) (lf 3557072931) (lf 3557072931)) (node (lf 48933166964745) (lf 7453151213295266594824) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040053) (lf 8560181053094384680996) (lf 2040053) (lf 2040053)) (lf 786443)) (node (node (lf 103915460059277) (lf 1035927976699150390) (lf 103915460059277) (lf 103915460059277)) (node (lf 47834326425623) (lf 7969786148149640167432) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 7969885260326791331908) (lf 3178761) (lf 3178761)) (lf 126452897726560))))) (node (node (node (node (node (lf 286739) (lf 1035953267949748324) (lf 286739) (lf 286739)) (node (lf 792728653582860428) (lf 9150566945342316298294) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511405016791359471638) (lf 891813890416492552) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 8560289157077627813956) (lf 3178765) (lf 3178765))) (node (node (lf 1155085) (lf 11543314476) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 1035947767908483158) (lf 105015642742935) (lf 105015642742935)) (node (lf 139652943790238) (lf 6494001592850987663380) (lf 139652943790238) (lf 139652943790238)) (lf 3227973)) (node (node (lf 48929945329673) (lf 868438) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691421857) (lf 1103509461987557396) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258185) (lf 8560289131788860375062) (lf 7047258185) (lf 7047258185)) (lf 3375481)) (node (node (lf 6778429477) (lf 8486529189186280128556) (lf 6778429477) (lf 6778429477)) (node (lf 57730333745161) (lf 5682272789415183171592) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121147495) (lf 828759099599880230) (lf 8121147495) (lf 8121147495)) (lf 15436177510))) (node (node (node (lf 1597587) (lf 786456) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 954868680561950784) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 7453376393276635529224) (lf 66526426865737) (lf 66526426865737)) (lf 3162391)) (node (node (lf 2214731789) (lf 786484) (lf 2214731789) (lf 2214731789)) (node (lf 12819341483) (lf 1026940568519573594) (lf 12819341483) (lf 12819341483)) (node (lf 15369789603) (lf 8560081965106489327636) (lf 15369789603) (lf 15369789603)) (lf 3342667)) (node (node (lf 2080595991) (lf 136354743648356) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1103500667102363686) (lf 5033746499) (lf 5033746499)) (node (lf 7315693613) (lf 6494001599448057430048) (lf 7315693613) (lf 7315693613)) (lf 3359103)) (node (node (lf 30239724199971) (lf 6443040820) (lf 30239724199971) (lf 30239724199971)) (node (lf 14832672909) (lf 6272586614173472079880) (lf 14832672909) (lf 14832672909)) (node (lf 13872496543863466164312) (lf 8191246172719034187814) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 9060401204))) (node (node (node (lf 11074117765) (lf 954868679756480536) (lf 11074117765) (lf 11074117765)) (node (lf 105564995961004) (lf 125351037157448) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909905995) (lf 8560027917512914272268) (lf 52232909905995) (lf 52232909905995)) (lf 3277089)) (node (node (lf 12013723795) (lf 139650191573046) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211759) (lf 1144040757645852768) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099005867797004484) (lf 828750302432985110) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3211615)) (node (node (lf 8191210140627843104918) (lf 1144008871808237612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042054213) (lf 1103500669249847366) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908913) (lf 8560181050895361425440) (lf 1908913) (lf 1908913)) (lf 119855827861528)) (node (node (lf 3288637449) (lf 119853881704500) (lf 3288637449) (lf 3288637449)) (node (lf 14698569923) (lf 6272631650169745866760) (lf 14698569923) (lf 14698569923)) (node (lf 1007725) (lf 8191246178216592326704) (lf 1007725) (lf 1007725)) (lf 105562176667712))) (node (node (node (lf 4899020805) (lf 125351037157400) (lf 4899020805) (lf 4899020805)) (node (lf 30239992635415) (lf 1026937269984608340) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321755) (lf 8559964871516177481748) (lf 6510321755) (lf 6510321755)) (lf 3424565)) (node (node (lf 84022336846697872777953286) (lf 15435874376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292335) (lf 1103486371437723656) (lf 12819292335) (lf 12819292335)) (node (lf 131407277777063) (lf 7231916392896497319958) (lf 131407277777063) (lf 131407277777063)) (lf 3424615)) (node (node (lf 11208532131) (lf 9150539918246993887276) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 7305541231908302716936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023635) (lf 882806693040783396) (lf 2023635) (lf 2023635)) (lf 12885426187)) (node (node (lf 26941055131661) (lf 100062001168438) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237829) (lf 8191102041038283653128) (lf 121510599237829) (lf 121510599237829)) (node (lf 140204243271902) (lf 1044943977549987910) (lf 140204243271902) (lf 140204243271902)) (lf 125353386082390)))) (node (node (node (node (lf 1138821) (lf 1117019160754192486) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1116992771199860790) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 1044936277747367944) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293453) (lf 8560289158177139441734) (lf 3293453) (lf 3293453))) (node (node (lf 94567463469188) (lf 11543511084) (lf 94567463469188) (lf 94567463469188)) (node (lf 9076653869361651925158) (lf 126450683084886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018337) (lf 7453232284685629177876) (lf 53332690018337) (lf 53332690018337)) (lf 3211591)) (node (node (lf 1270031589404983306) (lf 125358956118106) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115557171377) (lf 1103478676735262756) (lf 106115557171377) (lf 106115557171377)) (node (lf 16712016103) (lf 828753601236353050) (lf 16712016103) (lf 16712016103)) (lf 3473785)) (node (node (lf 125905692565637) (lf 1116987273641803820) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175256455500754599946) (lf 6272568599774962565128) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800663) (lf 855785095410728998) (lf 8523800663) (lf 8523800663)) (lf 16644104312))) (node (node (node (lf 872488965) (lf 16643981336) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 1035933474257371200) (lf 16040452267) (lf 16040452267)) (node (lf 53332287234073) (lf 8781541966586139164680) (lf 53332287234073) (lf 53332287234073)) (lf 3293463)) (node (node (lf 3288604689) (lf 16643981364) (lf 3288604689) (lf 3288604689)) (node (lf 12684976283) (lf 1144034160576036954) (lf 12684976283) (lf 12684976283)) (node (lf 1876069) (lf 8560172037099036901396) (lf 1876069) (lf 1876069)) (lf 3473749)) (node (node (lf 6375596055) (lf 139653412798566) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1103490771766001706) (lf 14161584323) (lf 14161584323)) (node (lf 13503516619794991923246) (lf 8191102054232423186464) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506559)) (node (node (lf 127005875364007) (lf 139646433034292) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 7453178234893030866952) (lf 7449731147) (lf 7449731147)) (node (lf 136905775456473) (lf 828759099868315690) (lf 136905775456473) (lf 136905775456473)) (lf 125353654517812))) (node (node (node (lf 13221798021) (lf 5771952152) (lf 13221798021) (lf 13221798021)) (node (lf 3557187603) (lf 125351037239368) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357961242) (lf 7453250294686092181516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457321)) (node (node (lf 1220629) (lf 119859653066816) (lf 1220629) (lf 1220629)) (node (lf 11732417495893667069982) (lf 9150621013826612281444) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 8560009908611962896406) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 10625612834976808763408) (lf 8412535047308448284716) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14295802051) (lf 1103509465611436106) (lf 14295802051) (lf 14295802051)) (node (lf 974931) (lf 8560289137286418513952) (lf 974931) (lf 974931)) (lf 126453166161944)) (node (node (lf 1333122667527847972) (lf 126450683084852) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 48933972369429) (lf 7305649318299359805448) (lf 48933972369429) (lf 48933972369429)) (node (lf 1711434936395595868) (lf 891817192172601406) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 9060401224))) (node (node (node (lf 9195012228) (lf 119853210615832) (lf 9195012228) (lf 9195012228)) (node (lf 105015777091763) (lf 8412697198885266473044) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810651) (lf 828750302298767380) (lf 1810651) (lf 1810651)) (lf 3359031)) (node (node (lf 86871553228934) (lf 14227783764) (lf 86871553228934) (lf 86871553228934)) (node (lf 17114325151) (lf 1103464381473275916) (lf 17114325151) (lf 17114325151)) (node (lf 8781695141208057757862) (lf 8560081966206000955414) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3441003)) (node (node (lf 11476983971) (lf 1035922479141011500) (lf 11476983971) (lf 11476983971)) (node (lf 126457193447558) (lf 5682263782215928414216) (lf 126457193447558) (lf 126457193447558)) (node (lf 1728691) (lf 999900283352629284) (lf 1728691) (lf 1728691)) (lf 14228185172)) (node (node (lf 11068532859376786292772) (lf 954863183003811894) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 9003002018649834406036) (lf 828755799051681800) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195139) (lf 1044953873154637912) (lf 3195139) (lf 3195139)) (lf 136348770959446)))) (node (node (node (node (lf 1138823) (lf 11543085080) (lf 1138823) (lf 1138823)) (node (lf 7449485359) (lf 9371981917422762115126) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769431) (lf 7453340364479616499720) (lf 66526963769431) (lf 66526963769431)) (lf 3244303)) (node (node (lf 81605370723245044590002182) (lf 136350985551916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653868811560468630) (lf 1035953265466703958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401323098144) (lf 8781397857995132813332) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3342663)) (node (node (lf 14698143899) (lf 139652607492186) (lf 14698143899) (lf 14698143899)) (node (lf 869299194305118384) (lf 1103490771363348516) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076801099) (lf 6272631663363885400096) (lf 61030076801099) (lf 61030076801099)) (lf 3219847)) (node (node (lf 125355399856260) (lf 100062001020980) (lf 125355399856260) (lf 125355399856260)) (node (lf 119860392116362) (lf 7231799291609604079624) (lf 119860392116362) (lf 119860392116362)) (node (lf 7986667575) (lf 972878685722574886) (lf 7986667575) (lf 7986667575)) (lf 94564442800135))) (node (node (node (lf 4630618117) (lf 1026915279751708696) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651750) (lf 1116998268758081600) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16644776148) (lf 8560262102494514708488) (lf 16644776148) (lf 16644776148)) (lf 3195163)) (node (node (lf 3422724115) (lf 116560447045686) (lf 3422724115) (lf 3422724115)) (node (lf 104466222563482) (lf 1117012562409242714) (lf 104466222563482) (lf 104466222563482)) (node (lf 107598678076773038304280612) (lf 8191327227616722354196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408215)) (node (node (lf 12819112095) (lf 94562832252972) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 1103500667773452336) (lf 15235342531) (lf 15235342531)) (node (lf 17114718439) (lf 882806692772347936) (lf 17114718439) (lf 17114718439)) (lf 196619)) (node (node (lf 1035927981531652230) (lf 1117009263874179124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 6493974564656153624584) (lf 1728595) (lf 1728595)) (node (lf 1121531563521933528) (lf 909828291610361904) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 100064618414134))) (node (node (node (lf 188423) (lf 136347495497752) (lf 188423) (lf 188423)) (node (lf 1466531) (lf 1035953265466703944) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 8560199054298754662412) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 10182981044251920580612) (lf 12885770304) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953575599) (lf 1144050653250650218) (lf 12953575599) (lf 12953575599)) (node (lf 57731273252903) (lf 7969732112650693017622) (lf 57731273252903) (lf 57731273252903)) (lf 3539297)) (node (node (lf 12886220958) (lf 954857684640268332) (lf 12886220958) (lf 12886220958)) (node (lf 14295801989) (lf 5460866824533992112136) (lf 14295801989) (lf 14295801989)) (node (lf 811059) (lf 7969741127546529169444) (lf 811059) (lf 811059)) (lf 11543830572)) (node (node (lf 10994466657705893576714) (lf 125351439925300) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 51132995510293) (lf 6272640657369000624136) (lf 51132995510293) (lf 51132995510293)) (node (lf 16376365244) (lf 909834889216999492) (lf 16376365244) (lf 16376365244)) (lf 139646433034251))) (node (node (node (lf 106507) (lf 139646433230872) (lf 106507) (lf 106507)) (node (lf 105015777091735) (lf 1117009263874277460) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 8560009907512451268628) (lf 69825498701915) (lf 69825498701915)) (lf 3309887)) (node (node (lf 18143619768341) (lf 126458065109076) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581121) (lf 1103509461450686476) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 999900282413105174) (lf 66527500755045) (lf 66527500755045)) (lf 3309935)) (node (node (lf 15235113123) (lf 981879283209945132) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 6493920521460625080328) (lf 57729259987013) (lf 57729259987013)) (node (lf 958565) (lf 8191237164420267802660) (lf 958565) (lf 958565)) (lf 1138774)) (node (node (lf 97318390292621) (lf 9150539923744552026166) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 7010555456314998652936) (lf 52232775721031) (lf 52232775721031)) (node (lf 3449251) (lf 7969876249829001691198) (lf 3449251) (lf 3449251)) (lf 1117012563684425818)))) (node (node (node (node (lf 1204363) (lf 589848) (lf 1204363) (lf 1204363)) (node (lf 4228243495) (lf 105559559307328) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882073) (lf 7453367386077380771848) (lf 66526426882073) (lf 66526426882073)) (lf 3195157)) (node (node (lf 1433735) (lf 589876) (lf 1433735) (lf 1433735)) (node (lf 136352328261814) (lf 126450951569494) (lf 136352328261814) (lf 136352328261814)) (node (lf 6778806307) (lf 7231916391796985692180) (lf 6778806307) (lf 6778806307)) (lf 3195211)) (node (node (lf 2214846491) (lf 16643981408) (lf 2214846491) (lf 2214846491)) (node (lf 869298094524989600) (lf 101166210785318) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 109412288167125515646877738) (lf 7969732118148251156512) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441021)) (node (node (lf 3154436131) (lf 105559559241780) (lf 3154436131) (lf 3154436131)) (node (lf 13624713357) (lf 8191029983444245594120) (lf 13624713357) (lf 13624713357)) (node (lf 17114783975) (lf 7305793449980110340134) (lf 17114783975) (lf 17114783975)) (lf 1116987274916986924))) (node (node (node (lf 10000343173) (lf 125351036878872) (lf 10000343173) (lf 10000343173)) (node (lf 3288702993) (lf 1035944469373550664) (lf 3288702993) (lf 3288702993)) (node (lf 2031833) (lf 6124985642184786214924) (lf 2031833) (lf 2031833)) (lf 3326235)) (node (node (lf 10403094675) (lf 125356540198966) (lf 10403094675) (lf 10403094675)) (node (lf 1581245) (lf 1117018059967332448) (lf 1581245) (lf 1581245)) (node (lf 128108474425541) (lf 7010456384819777716246) (lf 128108474425541) (lf 128108474425541)) (lf 3359067)) (node (node (lf 14966579355) (lf 94564442865708) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 1103509464806129726) (lf 1613893) (lf 1613893)) (node (lf 139654017630382) (lf 1044936279357980704) (lf 139654017630382) (lf 139654017630382)) (lf 105562176487448)) (node (node (lf 7046750245) (lf 136347495612468) (lf 7046750245) (lf 7046750245)) (node (lf 6107619411) (lf 7969714090555602108424) (lf 6107619411) (lf 6107619411)) (node (lf 1121530463204868280) (lf 7305793455477668479024) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1035927979182309430))) (node (node (node (lf 1237127) (lf 116555346771992) (lf 1237127) (lf 1237127)) (node (lf 1387172460461703188) (lf 1144040757645852744) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999920078253801626) (lf 828744804740546580) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457325)) (node (node (lf 116558232961156) (lf 704584) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372703) (lf 1103473177297993736) (lf 106115691372703) (lf 106115691372703)) (node (lf 108203214782563847118798886) (lf 7231871356900223533078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457381)) (node (node (lf 2885984291) (lf 1035922479140896812) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 6124949611188743929864) (lf 1630279) (lf 1630279)) (node (lf 2007267) (lf 7305703376888051138596) (lf 2007267) (lf 2007267)) (lf 1138740)) (node (node (lf 11745452195) (lf 136347495776308) (lf 11745452195) (lf 11745452195)) (node (lf 102762974726246480931749908) (lf 7231871349203642138632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902529086) (lf 1071964475802632260) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 116555346771979))) (node (node (node (lf 1155211) (lf 1144040757645852696) (lf 1155211) (lf 1155211)) (node (lf 135802102669463) (lf 9150611997831264501844) (lf 135802102669463) (lf 135802102669463)) (node (lf 105785658223678075989245982) (lf 7969732111551181389844) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3440961)) (node (node (lf 48930482233367) (lf 14630469718) (lf 48930482233367) (lf 48930482233367)) (node (lf 1441187619047604256) (lf 1103486372243030036) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8121032807) (lf 7453367393773962166294) (lf 8121032807) (lf 8121032807)) (lf 3391859)) (node (node (lf 55528894275619) (lf 1035922479141093420) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259986953) (lf 7969660047360073564168) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007269) (lf 8191327236412815376420) (lf 2007269) (lf 2007269)) (lf 1138784)) (node (node (lf 103915728511141) (lf 1144014369366655030) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641372183) (lf 8191147077034557440008) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 8560181070686570725444) (lf 3211529) (lf 3211529)) (lf 7114326027))))))
set_option maxRecDepth 524288 in
private def p23834 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3437346b98e1a1ae2326c70d0c991b5638686dc8d3b1c7438d465d8e3a19722f8c7050be1188638286208c271c5430946838e2a1a72340c6830d0119b6341866c8cc31a0c33046518d061942369c6d50da51b1636a86c48d771b5435d46b18daa1ac2378c6fb0de11ba637d86e88d371bec34d46df8df61b7a2f9c7290be51bae39486ea8dc71ca4371467b8cf61be2365c67b0d951a2e33d868a8d931b2437b46478dea191a2f7c7170bdd1a1638b86848b9f1c942e7471f8e46173a38dc71b0b9d1c0e39085ce8dfb1c7c2e7455b8e06156a2f9c6fd0ab5002e2f9800a8be317c400545ef8bde002a767c0611d9d3b862e28ee08bc317042f04e5f8106397a72ec0831cb916f62be85bc899315fc26441b180c206c20dcc061037106d603081b4836701840d941b780c206da0f0c08303c116de2be85b687df16041f740f580be03d2077c05f01dd13362bf84cc899715fc26543f58b020fd21f8c58107e10fb62c083ec87e716041f945b98afa16e22ddc57d0b7538960408e248237020408d437180c60dc2734c59b1cd13c661998e429c33018470c465f8df6197a78bc2c304093c5609a80f286e7018c1b94f138272122233bc6c90ced1a9e33d86a68c6b1c5431a4f11816603dc0734f0f830e38b2786c13501451866117853e8897112c2228e2e812f186404b4eb9814e3ae2037c01b002601ba785c0a3003e03ba311c6f50c453ac603082331d613c2617c814e9e0f1a342fe4f058c6e1a3a274c06109d20dc2781c39d04112a2655c8aab08f22a22780c68f0d3f1c5c34f4efb844a3bea756c0971d5a03a277fc061044e028a30dc0970c363bf636486f70a653bee04180a2811f023c0444ef9810a3bde11a80a29deb020c11780a28c3b187404b4ef38bb60b4a778c3eb0881184e30980968dff1c7437f855a9ddf091418d4eed805e022233ac6f50ce918e631586389d43002c04b8ea10bdd195e364865681e3017c0784eeb80be050c0774ee980be02f477446878e0a1a1a774c13501dd1a5e33d8696811f023c04b41fb83f63b9e0b481908c2b185404b4ee5848a0822754c1671d513b8e02a80a5011201b4300860a9dc3119c1df8475089d3b7e23a8ac09d23018474841d780f6075a764c5751d913b7611e83009db718ac3224ed98b6a10fa1b6c06306560db276bc04b01b1183e32b86c90c1d3b5609c8156840308041234e9980fe080474c4ed3915a3b4641680d311f13b3e11381b09d9b16a4765c5cf0e121c7438d464f8cd21bec32745ab80be02f4078442b8aea0eec21584690b553a461138e909d9316142d446c18e3a1b02763c52909d91c2e386870a9d8b186c04b46ab8e3a1aaa761c57b01ee097a2f0c58f08f217822fac5f50b9d3b0627b8e2c8e4f1ca43938e869d7f003c038407380ba01ca75ec145014506a60b184db03513aee0a0827701e51806382860081e7017c0794e858af6097474285a8807f00fc03846098e2e1822717c55b0b9e38bc37e4e978ab63a5c36c4eb9823e025c045808f8c261c54303403d80fe00f40474eb7912622ac0c489228c2f185c04b46918e0a1a42324c6490d921a5275ac32707fe0daa759c04100e13ac604280a29d5f3ab404b4eab9d56025a315c7050c553ab631587050c2d3aae30c862d01cd3a4e03f8e928c4f1c543134e95812e3a542fe4ea984623a9e0308275036118ee37a863a9d4b061c5464ea3807a01c231bc7170c6d1a3638a868c9d431c5c30a4e9f8c82054274ec0471d3701fc0474e99808e023a30fc7170c3d3a5e39486fc8ddb1cac0cdc71d0dd9064e0c9801303353a5638a86129d2701140474e9182ce06c2747c3eb01b93a3600a80290321010e02180709d1716342fdc5df0e4e17ec38cc7190b9d17e629b85e882e305c40b985708b570f6c35885ab0bf21c42744c58709fa169a743c5851ce93a1638486658e3a1992741c23905f53a062c98365080539fe0a284889cfb16742be82990b7539a62be8e689cf705b40154e798b22178217ec14b05f919be394866e9cef0bb42444e758b821782739c7270e52198a722c25f0ccf173c72286669ce315d42d54e6f88de175a736c1a504d51c06380855a8d5b1c343564e6b8b3217a235fc7290d7d39a628785b68d6b1ca435a4e67856e0ae412b81e09ccb1c343334e638486028a730c025004e12b272fc177045e0782202c0e50809397611581e09cb71244385870d0da1131e2bf84c69cb31644164826a9caf15e420783b907b1395615b82bb010605a411681e09ca70b6c15b4397810a0ccc1cb4e5181b200940cb4e4f85820aea726c143090919ce38a86729c970b0c2eb4e498d2618b637a862c9c8f173c36e8e458e1a1c7a0b6c16b02da15c2721c06306d9390604283969c7f16642414e3d81860f2a71dc139090916f62cd85bc9c7304d40aa4e37813a055a2dfc57d0b7d38d62be85990b7538ce05081569c3704e40aa436f80c60cac1b7407180ba01c22fbc5cf05f61c6c38e867c8beb1c7c2fb86670e3617d43848e1a9c63173c35f8e2f8e521c62716c5750b5212dc715c7090db71c7436d41ef83de173c32f86fb0e4138a63838e278e521c9a712c0cb0235388e2ba8509085a16b2710c5750b1616aa70fc3c3078a00aa70ec5751c3716ac2a8825c9c3305bc11581b89c2f119c2e28475077e11322d3c5750b4d) (q (ReplayFast.packedGroup 6 0x184811c4a309e14086031805d180e407e0de8d689d03003400d81968ab7164c2ad8e80a03b14440cb501b8a8a151c7358599061216e2783c5d31e0d406600981b0a02f15ac2b78178a02b0784128901385820ada808c13b01dd403e191837506cd403600a801d004600a470f83f09a6b34d40e08d308caf02d4089460f8b4217a2297c2170152185a003c1710361000e1c8852f0d921a92000c1e70006043c00080070c1d000e31e863b0cae18340eb800301113f6e22481129de704c41118ef28c1f0844307423f802603620ecc05b09b601f428c8163047e076432c867b0a5d08fe11f8fdb0a5d402e1ad804b0995402638190078de2146a7ccc2bf1f314016454882901a623d23adc75b01a61dba785c05f1e15400e15f85d6a00314dc2cf85e69f13161c2d343dd868e3e241ee85550ab212ec7ef825e9f131abc35986df0cda3e227ffc55704c13ff61a38ffb893a12d27fcc5a105c217aa7fbc1371f513fd62c285a69efb0d1c7be4ff388ce11dc2264ddf9bbe30441bc8de89fe32f6c6c883791b253fbe6c28d950a3236727f6c66504c131362ca84a11c5d17e62cf85f88fe307b462647e5830612f23f0c7e10fca11dc3f84feb81363fa601081b09fcf12142f64fe580fe003c04180211fc7065c1054fe18a0a38b27efc6df0cd13b961618ee49fbb092c12f4fdb8d923b127ecc57f0bad1ebe0c081830f5d3f5e24e84b69fab0eec1ed4fd3810a020423683c108c13f46007802103213f3e03f808304153f3604c801f01e93c1e783820a9f971bc428e4fc9801e00840cb4f519ea21472772c07f01063b927e3c66d1f8d3e0e7c183d89f8f1c4c2d44fc5845605bc0d94fc3844e3f0a745c5c10a4a14ac745417782ea05dc2b84fc382ce06ca7e0c3af064e136c1b54fbf81723ab27dec07d075a184a7ddc58d0bbd3ee609b80a28e4f1c9c3834e2b9c5616a27dbc49d09753ed67d480a301020aea7d9c29b0b75325e1098217192d3ec6224838e8c1f079c3074faf80960372307c0890c1e075a7d6c51907213eae09380b9021d08a611482469ddb00ec7764fa9810608b40514fa7846206c2756c0571d5918e60598127021e18e40744fa5809e00aa7d1c4a91f43168c2b84f9f8422057c0f281d89f3b0ecc26983689d5f04ec06280f481d7048475780ea8da311ac24886cf0da21aac38583e107b60ddc2a785a69f37399433f4f9985aa094415a4f979c4e17727cac49b096d3e4e1dc840d07b50386369872e81b7038400880da9f2315ac2634f8f845a0bd27c6c3c107d90cce19983729f1714442db4f8984c2155c25d4f878b6e15942644f85849619b412e4f838d621c7a7c0c46d07820fba7bfc5231e953df635586db096a15541ec4f7b87820fca7bcc3c106aa0fca28fc7030de2147a32dc6eb0cb53dde1aa84ca9eeb0b1415b4f7388f23dc636784909edf0cfc1f64f6d894e00aa228c47708a13dae3588f698e2239c27b3c07900fa3d041dd86c30d5a0f6a7b2c5851ce13d8e3848e709ec3052c24b4f5f894e12940154f5d8782116a7adc24101453d6616085d69e8311a47a04f578a76028a7aac66103e13d4e15485d69ea31bc43814f4f9d96169a7a6c16903c13d2e03e807b1e853d2638586ee9e8f3b2c7384f458d861c2c7384f43893a147a7a0c3bb08a53456008819099f711bc2304cc38096065a65fccbf024e33ea65fccc3197e04bc68a4cc3825a04a40988cc299f704ac0948cfa99df33bc1bf8ce89e0f15fc0cb4dc180660de41b48f0700d936fe6e08dc5070636fa6e0c37906fa370279fc01902353cf622b8e249e7715c40b6802b094a066279cc12d04d2039a189c31302b53cde0a080ee8627011407084710b020c4a19bc337066a15c2189c3130bad3cd601280d89e670c3c2eb4f318a220a92797c01100e13cb623386fc9e1b017c78642038406175a795c2d901453af61148ebc9e53051477b4f2786460d9a792c14100be3bda791c0ef004e390a0a8c151011618243214f2186620d72141c28b050615c278fc6210c153c7623883ee9e370974332867d05f5002e316800a9e2315f42eb4edb891e0fe40a88edb01d13a7e3098e9e9ddb0f5406b4ee3828a121275ac01b032139e623885d69ca305b40cc4729806a0222392c5e509111c8e2f2823505e9156e35d855a8e430504079471d874a175a38dc4c503251c5e195835c86630cc419785708ceb19bc3314655817a03ba14ac5ff0c12022a146c28d0ad20a52324c64906d10b3e32a8675059d023e03b808e8353016c0d44715875a3ad2386c0771dc51c160258e508e03048478846fb80c6028a37cc0771dd91bde02581908deb170473c406d80aa01b2290c5c30a41147e2e1851e8a3b170c28e451b8b86146a228c5c508a111362e2844c897315dc25c44bb8aee12ea087c079021d076603d81d8822701e4089436980b60da2044c07701110e4603e839086cf016c1b3436b80b60daa088c079022103a602b80e881d7015c07540e780ae039a1c7c07d071d022e03b808a84c315ec130425f8af6097a131c57b04c50f762bc83dc87c315e41f043df8af20f7a1edc57907b509762bd825c872701f41c945a98aea16a22eec5c10bb9114e2e28452889f171422745ad8aea16b21ecc57907b1177e2e085de897b15dc25e44b58aee12d225bc577096d1b9e38687008dbb) (ReplayFast.packedGroup 6 0xeac03e80611b5a384c02f8379100a027402980fd0e9a0d9426d80eb1c2a1c946fd48059a0a3bc4680451785fe01846368c8506f20dfc1be8c95197632bc1cc8cb507560c9c6458c99197a088426d8003101a145428b86d10b5a1f7438483550db612d44024c9980c2325464bc5450382329a647c66504c5322e04e84f2990b31b40318061191a071465944f39e361222277c4f30aca13ba636cc5d00c2018c6468c698a8e07046504c5d86f230fc00e800d0b0215fc1ae8b00987f151c2a08061187e322c0e08c9e987f151c1cc83a30742175c04e806100be014c16082bf02ae32646368c8718ba323c61f80ab0242325c03e83ab005e023c75c81e718d20abc6424c99993207046544c99993207046514c9989b608841d9809f00360c9c001851903c2070464c501b85fe1fb27f6c0fd1a6d3efe7df838506f2379a7dfcdd506fe37727cbd02b20593a062628e809f1715642a884029e7f11bc39d4f1f8b0a1772075c269043e03aa3f6c42d082a1fb278dc59f204d3706780838e9b4f0c9c1c74d55824e3efa39dc09d1e7d186e030805d17ca014c61c873b0442186a69ac019001a0362697c7091a5b199412e4d278312149c25e4d0785fe10fa67bc08b1e3e035a679c221042630442a18bf499c71aac367846b092533362cc85b88fcb149c3f2431f8586091418f47d580be01743ea4c018b3a0a642dc4bf78a8639aa3fcc3b907b11f8e1258f1a8f9f0fec66847c7864637023dccd55038e36223d6c1bb037a2ff23d3cfdf04b91cee031805d1872136c61442ff8f720bfc3d3874117ee1cec2db806100ba2f94006801b0a8e333239dc73b037a07042db800d0036151c28881971ac11cee7c5873a8f4f1ee45fb82ff1f161f1c04e815905fe0174006801b032e1e9c3a087ad037a06fc0dd8c370a8e2ff23d6c05f00ba335c5e880fd1a3d1e9e006801b032e1f443e787a708321eb40c387f88fa3018402f805d17ca338407e8d2c8f8f1ee45fb8c0105fe018402f805d001a006c2db87c70e822f946708511032e1cec6ab80fd1a5a0c540e38d8a8e771cec030800d0036065c3a581871aad1f3e030805f00ba1f3a3d3c00d0036065c030805f00ba1d0c3d387e7030e1f3e5e2810119a11f1e3e387418e821f443f1842f0f9d1f4620c841d0fa11d063a48741082a1d0a5fbc09d17ed1f1e3dc82ff013a0174006801b0f8e12242cc901b0b6e33365fe81bb203a2f423e3c7b905fe15f404e800d003612143e38e6f058606423e3c09d0912406c0e081bd1ac11ee617f87c70f721f140308dab038a07047098c2b8a8e372a3e3c2ff0f721f1c6154c5f8d0a0d22615c7c500be018467181c50382341c2a38cec8f8f1ee41fd82ff0f8a01840318da7038a070470785471b8d1f16031805f00ba30d45cf83fb18551ee617f8c0100ba1f8c62f8ccd186a1ee43e38743013a01740a5815917811ee602f805d173e0a643a187b901fe1f141858bc0999b0bfc6008c5f199a0a643dc81a51cd21fa2666c7e30f8e33cc3a1809d00be052c0ac8ccc99e70bfc3e387e3013a05643a1814b0202352a62fc05f00c201746d58be719c604043a14c0185fe01746008c0d05fe300402f80631bda379467b837d07f61f3a600c09d0b762fde2cc84888f93302c07f8b9285ff027417f84890f911f563e987d516f2017c02e8bb781ee2e4a3eac05f0fa601745dc47d38fa603f40818c5e8fa731bc07c8cc68f97006400680dc8f931cd43ea85b5003200343de87cb01b21f223e5c06100be1f4c3e58ce28fab1cd402f87bd0faa33dc07e8d3c8fab017460647d381fa34ba3e4c05f00ba2e7c3e48bc08f97017c0e28d068f9303dc5c047c580be01745cf826918351ef604e81548d9b3e5c36647b78b3a16e23b2c2c108ca175a39fc1bb18011cf61aa843885ff33cc20585b505fe0a64030805f0e7a406c2a485290a6e1cfc03587b70f421f4c3ea824b034a1654250876519ca363426f80f9038e3fb43724765813a018402f81cd19b603f40aa8d268e7f406c2a485370afa018402f805d0f7a1d943db873f171a03943e747bd813a018402e800d0036300461d8be90bca06ec5ea81910586055418d476580c6018402e800d003614043de873f17b22f840e48377178a2f7c0c883a11c951cfe02f805d03862ffc5c885e504d22fda39ec73d0e82406c2a485370e9a0694814874285ff0bfc3b2873502961dea36bc1c317910bfe04e81590b32018c030805d0dae0bfc3e2873f00d62ef45da8bc309ae141c3e590250f911b5e5db874885ff125436b868105fd2ede031806100ba1f440358bbd176a2f0c26b85070ffa40943fc42ff80c201745db8bc31a6234d40e082fe976f018402e9035176a070c17f8bb6a06b073469382ff85fe15141628e6a9a6b018402e8d351785349e0e281cd1a4d34be030805d1a5e2f040e28d4ea0670b6c818c2bf063540866538b77038a321a679c4390b3216e42be850f0a2215042a384711d02400c810809d00ba0564679903520661f8c81887c6a06b01743e9902d09b640ac608503399e601741b287cb0ffa40c60a5806b177133ce031805f00ba33cc60380fd1a7140863a687410e8640b41b29020a05f1d343a083650e8540b6030805d17b6361c0e38d52a05707040de8d5ca053018c030850106ca36a2813c06300c214dc279502580c6))) (q (ReplayFast.packedGroup 6 0x1845ed8ae500a6021c04f83a90baa33cc2a38b9917ea2eac05481270c29057600c805d00be067c5c980b300c22f6c57280eb07462d9401a839907423024193809f0c523ce40d18c03024e3d4c5d5409f80ee018402e8bdb013e014c00d86090bde058c0ae8bef179607840f181f5011202a45fa41a3833e0174029801900c22f6c02f8b9315ca0e8c5b280eb073230241d5832703422ee40598f3901d2300c1fd83ff1816303417f8e3b086e0f0467d82a91cdd068601a8077016604843e880a70c16181c31585f10c26069c073419f81d6018c1bf819f014a06847df83a318a506860cf80ad014a03ac1bc85471b6a0e8c628419f81d60de40318061033e31847df419f833e151c7408f96833f03ac1bf819f073237aa0cfc0eb06fe00640308d9b038236ec0de8d7100be33e4059803100a601f41d58327033e18a479c8dd3034234fc380812116ce068c30b41a1813a30fa0cfc05f19f201846cd809f00a617bc0b181a1033e36c475581f5024204b41238d3f061a374a097c12f07fe03a2630cd910a8e07046da4c3f861a055a075c7bd01d530960ff81fa81d703ac0318c25187e34cc03180611a5607142a38d46987f3094075806300c207046954c2581d6006408187348d77162420186bb1ed1307600682c11d352e6679f85d696cf18ac0598701034217c23fec1bd1abd07ee0068eb481d70174031805f1732006407587bd177a048405980f701d218a402e8063177a07ec01a803b16ce0e8c60e41fb8c120174031805f173202cc0308be100a61f445b383a3183a0e740fd8c2717e20c940b141fb801a3a6c030806300ba2f840fd81f7179e1fa60dd8bfa83f700340fd416380f6058c2f747d1814e022a3a4c035014e33da075c0eb00311d1e26387418ad60fca1cfc5251e8d07f61aa8b8483b3151427740eb80c601743a08c29087e0bfc239843900be2e6406784710f7a2ef407b874908ea1d1c1e0845b07320fca00cc06300ba03ac636839f0fa2076461f806300c2017c02e8ed900322f7c5cb8c2507fe135c0e18bf90a8a13bc3f440199db2017400c800d06ee03645c141d98fa20e7c075806300c2017c02e805315ca301c5ed8b93180a0ec439f812f07fe0c8c2a0854719e6377c5fa84db06d61a5c6308b65074a0e742eb8c090ffa07640fe8bee98c301dc10980a90c3930fe69a8b7a8fa3018c03087d1191a30fc1c287d100c634d46348cb2988307b40444c3f8fa20e7c0318d3519592e1625184c696fb1c3c2d64b6f84263ae23e8c7d106fe0de41cf8c6d00be2dbc5be80fd1db234025beced90f7a350a5b7c05f19e21ef47f647d181d60e7c1bc87d116af0ffc3a147d180be34d463047a396ea136c5c2439f98da00640068e8f073d14be02f805d024a04bc5c4439f80ba1e8c3e5833f01d6017c1cf83ff16da0dfc61f8c66873f03ac3d187cb067e0e7c1bf8c3f073e0ec4030805f192a319c1cc83a3025e32d4620852f1f821f42297c0a500fa018464a809f00a6006c34786910c12185c37c821903c6078464d439f80ba0ec404e806100be014c00c8b6d16ea0e7c1cc83a3025e2df45ab83270a5e2e0c26b87150d1e1a7c1c784430892046c5b7452f80ba01845ba80530a82151c5c28b771f821a4429747a398da1e8c031805f18c601745bd87bd0e6a03f46384c978cda098a645cc85180e0e0c6ea4c8586fa0dd46024c6d991631b4642837d192e34d40e08ca4992f018469a8c909917018c0308c8b191b34d46464c8b98da018c6458d351941322e0e08c859a6a32121bdc37b07023072642c05d0e822dfa636c06300ba34d46368b7b16fe0dec2a38b8298db34d4636837f06fa151c65c4c6d80c632c41c385471965317662e8dfd070e37fa62ec383070a382a62cc37906fe0df470144bd8a4e06241318fdf09791c9e3938ec8901b30b41ba8c248ffb003474d47ed8b3216da3e5c01d001a16042bf835c8f5311a47ea40eb9a6a03aa3d1c3eb0f951cfe6078377180903ae39f806300ba2dec07587a28e7f03ac030873f06fe1ea464a8cbb19161ff426d87d1992e32f23d4cc5d0e7d1e8e03587488e7f017417f87410e7d0e7e03b807d16ae0e7c5be474d87f61d0a075c05d01d60bfc80d8d350e7f10fc5bf4725893a148c25b46d18946132228bc73f17d113ce03c8eb881d7341c07584f50a2e006c279837d0e4a1b442d687090e221994369849108ca119c3a6817b100a098c3d48f8d0f451d36030874c8e4b13cc1be837901d6145c17f806100361f4440687250fda1d34402c4c519851fb62a08e048fa3018400d850b19861d363a681bd038e151c6c5474d9aae07042a38d608e4b0bfc1be84db0ea21ef43e844f385fe1fb4075806300c236942a381c11b8903ae28b82ff01d61c943a688050fda13ca402c37d1916384a3a6c72500c2018c27782ff1de21d341bc8da30a8a07046e1474d80c2018c2778da90a8a07046e4472585fe0e1c1bf843f09e7027403184f31c1103ae28b806301d61c941c383850e9a20143de8d44900b0bfc0318ef10f7a35023a6c38505fe018c02f88051de233f407e874c900b0e1c0318061038a36923a6c75109fa1d32392c2ff0fda018c17f843f1c1503ae17f837906fe0df4075843f1c0503ae1be837f0a2e0bfc77880eb0f7a3532075c37d05fe145c778837f0746316405283991c22) (q (ReplayFast.packedGroup 6 0x16d45dc4b078b3613aa57cc6ef1cca098a56cc9131c2e241a547c1a504d9298e23b847914c52076069883080c710940314573991e1c2228fc3bb1fe5068623e8a8e81bf034c40e405380a606841cd8e41065a0cec0fa84cb003a02147ad8027002a037c19c82c103aa0e3478885d71942151c2b985630aba01c464c851f200a2be456c81cb160d326664c88f899430bbc6344c9f8a0a3c3a64dc39b1e21068602981dd05820e741068c9b0afe068264dcc8d1c8132662b88437120e2474206893316a211dc4894c8d802a065a634c5eb0aba175a029c05318d1321628884c898e31284295852098db0d1c72b4c6988de11742b08f5898c71c2424e86fe98c3105c63046b38d6619b47ee4c618bc238a47104c5d86b22c160c784ca9607399412f4b018dce1bba57fc5750af226da57ec13301452bce34e87091d912bc627e8abc95df034c4134ae7834a34c23d0c5c10d3a1c247fa401980321e8256fc421084629623b4c0190ed11f3600c87cc95b715dc28f484f94ce105451e4761829620623adc22f0a911c362cc85ea85671084211840d1495018e210840d109d017e099815680a70e74237808503c60b0408c82b30562175c62c855d001a017c03080df052e0e64031806100ba014c3b08adb0eb600643864adb960a2bfc5808afd16062b640988037043e0ec4052808e8ec3018402f8af315de2bc413487608e1b018402f805d0e1a1d845738adf04d22b6a62cc1db022e028a28fc5c30a46127428f4c539d9616b2621c29d167527862e085c313c1210621184251081000e1d78002800308540004c41824a3b6a0a8c0a702a11f162b687c48e9b01fc3a64c3f98b23172618c12b1fb530962918ffc88a3119c22841a9843a06a238ac05b0e291c36017870c8fa300d43e84c1d8a463eda5ccc0c520211bd616486f48e4705143914b9388d63e4a5b4c4691ecd1be605286f88f330afc7294781827e3cf20f8cb6900ee01ec3cc87fb03e21ffa32dc07700f61e343ac865b0f012dbe19683f296d31e640c487fa96cf11742b782ba96cb15a415a4b5982ce06c232dcf4b03123d5437941f183e2196c7a54b5784a20a3a584cf451c2d1ff6170860e8fcf13ec0c185271f291f7611381b683a307447ca87d58db6192a3e5c0250022065a3e2c2b7057a0b0472f47bd82ce06d23dcc56d09e11ec62b782928ea7387445847518b46128c275474d80ba3bda3a5c16903291d0e1e0845c8e7f15c4198873b895600aa39ac2f5057e0aea297c4e506e50bfe0b78e5c84271ee40e087fc83f707ec4408187112107ee0c08183115103ae2098419083e29da04ec24b1c5d006602f805d013a03ac0fd801904261ef45c4421386f20bfc02f87bd0742332200cc1fb013a03ac00c821300620de41bf87350a5e175c02f806100a611bc39d83a10736337c6808c43198233fc2a3807707562dbc673452f874a0bfe1bc87350bad084e00c809d00be01741098b59006a07ec3e886070c6a0bfc237874285ff017402f8adb0bad084e04e81fb00ba017c56d871c83f70274075801900be01743de873f067e0de401d8377174215045d183b3183a017402f8061171a151c5c88213171202bc17f85d500a62d641d48eb903f62e1c297873b08b22e7a39fc7bd00be017404e80eb00321cfc5c48b9707460e645ac8b9b006a0eac19387d10c0e18d4341838f08861d0e39d8b87016a047c087473f86fe1cfc02f837f00c601843a18ce5037a070466c8c2519dd1d0e02f80610a8e3a043a181bd038e336a3a1c06100be33440e08cd28e7f017c0308cdf1a02151c0e08ce68e6b017c3e58b0883f7017402f8061171a014c2a38b91042618543048c4101122e2c0f181fa85ff017c02e807b00f22e3c1578b86813b006404e80f90e69027e23883f2813b0bfc04e8019013e03ac39a80f7087e01742da87bd0e860ddc5dd4735813a03ac39a843e85ff027404f8ed905fd1cc623483bb07b10bfe04e809f01d6006439f873101f21d2c17f843e8e970074006835d0e9640942d9843c8e97018402e87430e96135c3de8bb48e971f7406987b085ff0bfc1ff83550fce141c3a1c05d0f7a2f0a398c0eb0e6a1cc239fc09d087e006407b80eb0e6b2d5c17f4731813a1d4421e809d081603ac03180610e860d5481783ff08021d2c27785030a52169c3838e270bba3c6c3a947018bba38a47384151806a054230dc121015e3ab2186c1910995069e2c081a38afa10da0d0c39b0bad067e237811a82c70f2c2b8409d8032027407c8734813b006404e80eb01f61d3204ec0eb02c602741b18742813b058c02e80190f7a1cc45df806117ca03ac029809d186e0ddc6108399074630c45b4832703410276090806100ba2f94059809d0a8e2ff410980af1d5a0ffc3e285410912176430d416380ba006407b87bd177d05762b3856f052d027e00c80cf013e1ef43ea409f833e057404f862f0c621b2434b80eb00ba3014191873f00be2e4c0308bdb013a018c2a08cf31bbe0ecc26d853306d617641ff84891819027e02e819f034601845ed805f172600640598f3918062b9404e816316ca027c1cd85d7060e055a0b1c3a502c5068e02e819f01d605746428c0b0032017c5c980b31772048407483ff1a0d058e2eb83071c6d027e075805d033e30241d5807d00320574602803b06461cfc02f8b930166) (ReplayFast.packedGroup 6 0x11bc2bf90030af20e7c46888d711b62214464846b0b861494210871f1b6a23321cfc39f0b920f443a9877b0e5e102c1ee85cd08d624742888579071a3a3c48088bd0772163c12583990b822e14263891b09322c0453a472f8a2216dc2b286f58732131a1eec5c9071a17042bc8e8f0dea223c48e8901117a14941dc824b07ba313419f8b8512351bd63978c63120e1bd44614c638b8215e429285cf0e3e1c0c33686f114ea36d445c890518c634c2397c88b11061bd623c86f50e5e36d63698db48ef715e444c89211266149423585c30b9e1c7c33686b1124211ac476851112163a3c72b88c7067e394c6984753873e17241e8808508de37f41ca838d0ea63cf42e6846b0ef6238c48f891d084e161473887090cca066c53a891b0946142c6ff84c702f60d64698825d005622f42ab81ad1d8f168c763851a9e7b3d0c79e8f3e9e8717042bc838d126223ac44b85250e3e1c0c35886f114ea24b4251850b098e0cfc72b89089e7f161473887110da617046e28f3f0a4a24746da89069e7f161473887110da6223c4458db588f212423a9c579113224844768935126611ac21085c30a4a173c37e8db50cda1c2c6ff817b0ea50e7e1e889e11162172444088ad0a4a15e41c688a708d60e7c38186f114ea22ac1cc8b84873f172445388af0af2108c2c28881073e22b2741c5a3052532d63408edc8b2316441648fdd196a1994294867d1d061522747c5110b3a153e21c85b687bb15e47c143d7915e318444e43d187ae17241e88925115a24744998895126211ac2e081890a4e3a3c1a388e887a30f5c2e4854f071a3bdc61281891e7211ac48f89211e7e0f4445e859d07ba102c2db43d1893a170c2bc824b0b2234c433486630dbe17cc1e88c1c87bb06242918aef07ba238a79fc49d0a4613d428784b712361b643758a749e73062429185c30af2173c381866d0dbe30741a382631df3034c40f4c258a46170c2bc888f08d61c0c36f8c25110d3bde29185c30af2229c23587030dbe227c612c5071849153e2bc8919112211ac29288a903f6064c8028ef887af172477b83d70a9e2492697cd2f1c41153e48e8933112a11ac21185c10a4e153a1ebcef70b920f5a657c7090db63ce21ebccaf07ae3cf6208842312010f5e29185c30a9e11ac490888f0b0a062473887090db6199460e83d704c532be2e18579123224a4448846b195d3bde77b88ac9e7307ec25b4ef79152148c45888a708d63bdc44f4f0388d6229a77cc2630cda173c06d8afa8d5b148c37e8e650e161ab4131825f0ab215441ef84b30b513bde2bc84270a061e82778c56f05793b6e2138e20995f16142928cae9d9716642f34da38b8615ec69586fd0a5239942f3859913ee368c4b34eb98b2a15dc27b8ecc9d6b401c3344e978b8627544ec84a10e06166437885e70a52146a6efc5871bbd3a3e2bc871f0dfa1ac436a84bb0aaa126c1ec892b081639a26dac579125e24842c38cae9b470624698c24b04b9325e64b85ce98c705ec6ff4c61857e3c425b3c41108462a32186c029002a0c3253ac4a10a56146a4f7c5610bad1f667c285ce8b970afc12882d5056d0c3619d832d06191726160805308ca17246348ca11eb215842ae857f08ba179c1588da31df117260298465058202142e48b67022e172c3b78d308b9711ac16080850ef634c22e4c05308ca0b04788808503b6318c2e488fd11f61dbc0518c591b6a0b1417488ef18c222da2e4cc6300a611942e485cb0fb20b047888a768fb307740ed81d5072a37f4042838d14f21f644d98a750b0a028c0158c591b6a117417483b70ad627bc62e824b14e612745808cde98c7014c232846b18c60b04788891e98c7014c235808508ca0e542e485cb03ba076c6fe88a70ef6247449080a3005631642c28db508ba0ba41db856b120222f462e8411049624646318e709c23092c7084e819fbe098272ec4f71f11394e0bd84cc8a9f15e42e7871f0d3a3d1c33686b10e12153c2c285ad1c3a0f6425989289c6f14ac6954e15867612b2708c17b04b9380e2c28cae9bff128c28584c89bfb0f2408c845c9bf7061c7ca4deb8ad21e626efc4f70b51374e17585a10bd52c1e2878b069b8b15ec7a34ce388f2338c5c94cd199a22afa6e1c2511f4536d622e856f2025014e1cd805296cb2d942f54db188222402699c5291a55014e69982c100a636c409e8db49b630b046d882b49a670b040298d331b6b0aec6d8c5631eb134ce699811b004e3902699c46f1a6615fc7ac408d9eb602340c682049a67014c1608d331b470e74006801b1fc534fe2e1849d0a4634d672384b69a5f092c6974d3380a60b04042846f16ce045c698cf5b1e0502367ad802b011a0822695c5c3093a148c8044d0788e20e641f683c3078239025b7c085005603645b74a8588f22a12680c2c31e2133fe2058f6e99fb0fcc67cc0bf01b133ce2ba857713b133c623885811eb133be3608f7099cf033c12f4ce58496098200ec01d1c81299e20b8a668857034c2154cdf8a463d0a668c40d153533261528b109987164416485de9983009c00a80dc997b3a5c25c4cbb8b0a108c7a2851e996b0b247ee8e730bbd32ce1488cb18276031408d4caf88463d1a656cd2f0b592bce2e08af295b324c42118e710e121b0456c4ca98a1a128c5834ca788fa2a425c2c50d1709328e718851e9933)))) (q (q (ReplayFast.packedGroup 6 0x148c2338da287a7374c80083d3071a162c5848529080e14941ee884f933623c21eec57b0b863714695884f14e5014e05b80530afe0e6c7208f590619014e04e864d016e0f74029471f9cb63fd21eec5230af6170c1c683dd14e229dc233871f0d8a385c534498184a20af21eec49d0a460e34478898114f20f742c28f0e9303148c2bd85c308ce1c7c37e86c50e16260470b8ec90a0628e24cdc46711e51f8e16487e2930315ec38f86c51c2e29aa4a4c5231c563fea029c0b7013a19342e18a6f150229fc5398467129214940298962929316145338dc492870efc534464d813a228212dca750dda18f204ec0b704b61a5412d80b7003a021404e8adb0e19027605b825b2002374c32689f71292250c2bc892513022b5450c8ab7131e126c2ca85c50776149c04e4981816e096c32689f7200226042c38589153d26064928dd320020e344a48ad912262b0c4c08b671419250e4e389d71286277c4ee899b16cf17142938eb887730ee4545464d84b602dc326869593ee1d5a326c25b1ba6400405b838d13ee1a542cc85e70a521934729857916cd19362cc85e70a52394c2d290010af20e3432646958d2a02dc12d89f71ba640042bc838d161214a47298b679a562e124fbc0b7003a021416089f718d2328417680a28d2b02dc12d869519ee15e41c68d33016e096c584c01d010a17b456dc2ed05de028a34ad001071a27344ec89c513aa108c2c38b091379147e7238ffa88d31b2434a425b84b602dc4a4846900a61d5a234c0b704b60e3423489330b8225242bc891d12262254492851f0a4e38c21edc0d307b511a605b825b122611a40294aab8cda395a4a4c46908d62aaa12dc0b704b61d5c1c689491dee30947298f389293170c2bc89191252243c448846b1291096e12d8aaf8afa3d644fbc46500a525e636a867e8dcf013c1ae425b816e096c71b87568d5b149438f463d8a5616342ee45f584961bfc7b1444d88fa2a321e7c1831c59096e71b80b7071a11342fa83cf08d2170c2bc825b13ee148c38c86bf0a3e247a12dc3bb08d2170c2bc8585197618f4291849d0d5a1bf41e88e2f07aa1b5412d463d92fa14945b383d0879f0f3c2e6846b155a25dc5538585031212747f043cf922a170c2bc85850c7a148c24e86ad0dfa0f441e786d50dce0f5412dc25b183918f64bc8aa70a4a108c1e845f599ee17d41cf85c30af218f465189d08c7b32ec45345f599ee0e7c2e185791386380c4e4444d871a22c42fa8935077632b42e185791252148c6958adb0d5a1bf438c821d01a21c2c35f844d1e820ed4095810f0c7a1b246ef85328beb32b42e18579155e2aec559897b0846148c0c485f49caf154412e4e5388d211ac4864e37816e38dc0298469121938de235805299ef11a423589c2995b11a42358aae93ef170c2bc8abf13162ac44a4c525194525060c48d3e8d5b170c2bc86ac8f9b15742af84ea8eaf0c3472046f59b6a1c7a2e4c4790bb9099e1b284fd08361d5a05bc0b704ce11bc27b86f30a7602143e680a289ef045c177845d0ace17aa203c96312ce2594291849d1bbe3d2428d43d393ee25244f889f309ee149424e81890b0e38b2133c0b708de374c8008dfd072a1724042894104ce22b4483878b112a24ac46188e90b2e092c20783d3126214443868753058a05ec69886630cde39b21e9c24b09fa0604656426784ce11bc2bf85d70de614a46e990011bfa0e54042838d080e0f4c288870d055211742b586f4989b11ac45e43d38a4a31341258cf7125a12842ca83d299ef092c29285c30b160f4c25088e7120a103c6e28c6388d6246a1e9c5c30af20f4a626c8c51172230445a8587084e13f425083650eaf313473844078b8615e43ab88931106221c44584a10b2a0d9412583b918c617cc44b86630a2234c40bd875284cf170c23785790de614a46e99001071a2204455889b113e228c29284a10b2a0ee41b2840f0a361bbc35c86dd0dce101c13384e298c7165476d84fd189b1c3c37484dc928302dc6e990010b9225044568895124a24ac46185270312126c69886690dbe12dc27c88e8928311bc37985291ba60e344a09001170a148c24e851b0dde39942bc8d2b08d6223c0c48d3111792e162e185791122248c45f85250942165412583d38a361bbc3788e650dce1c0c1e9825e928340041c688a9110222ac1cf849d0a361bbc36a87e691df161c760477b849616542f9476f9d6a3f72379c5ed0bce159c2ae8f5308b919361cf8d2b1d2d0e7e2918525128102de2378dfd072a17241cf877b0afe400c46e88fd111223e445088cb0a4a02dc47d88ef11e502de47e88f911121494450876f0afe0e54042838d0a221d4c0bd8399098e2e142b5856d0aca23dc79d8a75005a1bbc3798e650c9a1a04330823d0a0207cc131825d03a60c0405b80ab00d633da477c76f010a0e342c2842d1ce21c24332819b14ea23dc251850b1bfe131c0bd83591a62097401588b70aae059c763477b873e1724450877b11fa222447c88f50a4a062446e838d093a23cc4778479082a31343778e650daa1ae412e84b7183a0ddc7c54c4d94ea23dc580c4391cd11dee1cf88f90b920e7c45088890a4a23f447a88fb031212742c28e2d0a0623723a9c4cd09920d647b6472f92c638dc4b244999fbe098a1eeca730a0628ea1e8c5c10b0a37121cfc5c907a2) (q (ReplayFast.packedGroup 6 0x28ac50f81f1146116464908591141627e40f889e68de3143c29c84ef0d7f089c2a44695871a38541ee85710b5e1a5449189031252096e23c825a8d2b2b04516859114110e7e23683c10a220d54266839719f9099e7328ffe84c311dc31e408d80a611c42c08f59073e09844e8808d0b86251429289c908ce0e343ab8cf30e321afc70b89be84c302341cf805304c216042388f590eae0e3437689270af6099a1e8c5a3095615c2130c053073e02341e882610dda15ec2e185230e321afc37e8e650d3a1b3c34a83990dda11c41c683ed07e6033c37887551c2e102c248847715491d567ee8a0e8de33f7450346958af6148c12886ed0b861c6435f87030de216041c68e411f461a5448a8e1712110f460298cf107a11bce23e847715251bb648f846712290f462bd839f011a170c1c6875715622afc4c584670a4a1c6435f8e1715350e7e1e88575011a170c0298581071a11c43798f590eae13741cf87190d7e099c37646f380a633c4379472f85760adc11681e08de70f4404685c30eae0e7c397838d00a61d5c379857509ba1bf438584dd0aea341c20588b10f42140c71089908e5f0e3402983d1011a13742e18757073e1bcc2ba86fd0e1616046838e4108160ce46e18e5d11551bce2ba84dd0e321afc376c9c5139a385c4de44dd914e119c452448d8b0211c480143d1811a014c2c0847109ba148c24e83d120023d6424686f308ce223437689108de7223c48d86ed831223ba1e8c4dd011a014c67886ed0b86148c2ba86fd0e163994257805311e20f42376c49d0a46196c2c28c9e8cb72484233891689bb014c04684710aea170c2c08f590eae2244487891908ce1bf4732870b109d12d64878467123112662ba8f4e891b15d41c682679a5614a4584426187863902046c0530b0211b4801808c8493399436a82610e5e12ea0f8c58f093a14ac53a836509f21bbc36e84dc811b09244578053078211b422e8395049207c46fe8085011a099c2bd8355068611b42e1838d112e24b429284a10e321bac53a851b093224d2133c3c108da11741ca8dfd010a099c046c78f0119099e46c83c108da0d541f980cf071a099c1a1892d0942173424686f31ba614a43b788c4891b0d0c49688970b9a24d43aa825b0cfa123476e426788da0d541e083f30b9a033c1a1838d1306060457c8ac50942146c24c8694849307c402983c108da11746fe8085071a099c1ca865b0dda11b41aa83c107e6033c1f6840b0686173422e8581096a15cc3aa87091ce216141244755868619940cd82630eaa29d40c088928eab060444c46ed8ed2023232dc3c108da0d541f6840b068617341c6889f11563a242508709033629d44e388b0893314a4379426783e2170c1338498811b045c1608c590119126602983c108da0d541f980cf07da102c2ba84991b8a1bf42a88b028933014c1aa8343078211b41f6840b0aea1bf4385889f1d1222aa133c52500a60f04236845d03e20d541a183f3019e0fb4205858109321bb425a85731126221c44c84a10b0e14ac133888a8ae73d4c2f544b58aca160c7bb8e7102f615ca24cc5250dda22021a1c4a30a16131a124c587125d07c602983c108da1bb40f888af124e225c0c4843f07da3e0419f80cf093107c637687d912c61734029865b071a09241a1870903e212d4326c42d0862207a25acddf0b5a39c4281858511ce40044764343893a11b41e086db0cca066c3cb8cdf0a3605fc0c4818b043a1d5444381d70a06194c7fd833f06860fcc2f880cf049e097a124c91911ca10b41248e711d1216144919001125109263b485cd0e1207ec0cd866508da37f41e08581010a0e341318d3104ba033c45f855704920fcc28d83570a521bcc4948a750c9a248a0f8cd07081607c425a81890f2e1c242d68e711cba16142818a51200229523cbc46d0782266a25ac49d08da0f043cb895b0a0616b438486db0cca066c25b84b519be146c0bf818b067e0d0c10e83f303ae033c329825f049e17c224cc4991839266e36d8665183a1cbc131496380a6258c236889f115212744e388b10a06102c4cd49c7a0021bcc45585290b0e099c451499b915212742e68caf1fe9258e68380528fb31bb43ec805311220f0423685750b861bf4732870b0daa213c1e8840b07da0cfc0fd8c1c909f213c478c40b1a0d2246291852511210f466ef83d11c3a062475b90011131213e1e88dc51c3a24a42c390011d6d1f662ba86ed00a60f0423685c3071a0e7c454849d0dfa1c2c36a87d9115640044588585113e140c2d38cff09691f662e185750e321bac53a8eb91162374c44d472f867e033c1f9472d84a20b9c15a46ed99e2014a34acacb14ea2b12326c5a30e7d0e5e23683c10677013c02583f2821b11dc361872d08a20276743810d1ee9014e04e805311f102de2bd87d880a702dc34a875700a60cec15f8c9a8677193434a8053013a02dc1cb8e4100520ce419d83dd0dda143c2cd8b0709e214e40d846ed909e390419c833b07ba15ec1c686ed0a521cbc38682c50af6170c6958a2912c6149411e85f68e5f34ac5408a2914f627c44b182c91d151bb6584857b0b860e3447e884f0e5e149438c86eb14ea23da34acaaf00a5101e2958a750dda3eea1eec57d04a216742b843d38a4a1a72029c053016e1a543268053013a02dc4fb8dd3071a0f4c5388a7f14ee) (ReplayFast.packedGroup 6 0x60548000944b288c2958a2498cb18dc2ff4c59894e06342644bb79b0230dc0de8dac938f04dc4e34a4989fe29223e9c7d317722edc5bc4c5386a60f0c1f94c2586aa0d0a5fac5db1ac92e16040808305752d9e5b38df68fe336bc3f88d5a96fb051415b449788d6125a5b7c09b048d2d9e70085db1c092c26244845e960f013c2634af9847a074a4e8c0a1048d05ae2b6816b13a11e860128d148cf715d43d0467995f231cc5bf80fd18c914c6298867b0cf12c0e05980e895ff09141064af9955a2e740818cca955b03dc07c8bbe95170a4c79b828e8de71bcc545847915592b9e6058db90382365a56dc57b15fd2b6611881b295af08d429f4ad581421222538c3771851250e6e88ded0bb637c21dcc943077229c2562c5a304aa15c24f6c9af1a5e27b252fc03100d9000e28c8002945313fc52f48638302218a326ca29179640ac6a9441f8c9a107a55fc181039d2ac61498985819215c212ac25304a925ee4c2897b08ea25d2514ca291561095612a802a94db08cc0d945df8b0a177a531c0a10a7d1c062c2870090df298c4374a29838e06ec5ed4a1f981e36ec0e08d9a92b7256c2138423143d0be66e88db905f234ea437ca6508fa29b2426ca2910de11f4432406380c62132438c871156f11d44364ab19b0e40ac5fa40dd809a0372060c0c1018615c2557c0c9052d0e36069838c95370954147497392e6361c0e28bf4945728ac6614a85834a3962483c2a5120d25ce0e181cd17b5259e16b8f2a90b7109c219885a9077259c4b98413107502360c4808c9507356c6b985191ad5146e24e851a880b11f42024a8194e617e253cc5c10b862a0a17dc2c905f510161df840494ef0a6c2dc46618cc207ca53ac2ed0a7617a24a1c3bb12851cfe176873f0569006600c84b68e7712a439d496b88fa25aa04ec47d01390f3e2c583ce889f0d3c1f9409d8e121c1c3608e27013a113a1e7c49d0a460f3a534ca69096d12ee36a8e6504c60974067855709760fca431c06b179510c620b843110c50f3e28283ce931f149c291898e94e714dc8008a6f9d7a1522535c6830c0d29a636f8b7c8beb162c2fa4a678b36143c2dc4a55890a1c32522c4390fd928e614d8ccc9463061c4a34a2f81f233aa25dc33f09751b363668492945739cc6984a2988ee11e44314a27893a1472507c187141d147e2e1851e8cc319843704a0f9a623f7c7eb4a0d83121e9c7eb4a078e0612747e544df834a137a4a0c577128127de19b837293e315dc69f49e78466001a4e8c4c7009e0642426c9d11472106442649d793ae291420988508d5b170c35645df9ce238a42ef49df819203c24eec14b196a173a4ebc40f085221924e8c415085e216a4e7c4390b7d272e17f82750569271e15d8f8f056d177634e872b0bb91d5616d8754938317042e18ad69373057c2f8865303ad26ce0b4875688e711cc2f5499f9cb639c24cdc57f09463e82201c5c30805260e27f8509147d256e4ad8a26908308f417d4421908226b44e88421136d21064c18841085a26824c1c9a7084e26ca4adc42d143921860c884c885671f6415a401b803605e40ef80a281d7256c159864d10c203ac534495b930636c44ad498394ca29dc20d8a3a92c7390c27748f188ce23c24adca53081e2a4a497c0d3195524ae2c2858b0b0e285a483c0ef051923c6770847519dd23be47789cb08ea2702477c47908ee26e241ec431082e20f2463c57518a5222e15b82b901061f62427c08101060ae220fc84f083e10cc522484f90a2106c43247d984ae09640154797894e05e23aac2b9056e020c2b487548f1f15ec722478b9bd61ae23b7ce4107511d5e11281e08eab0b6c73382b90e7f08bc2f446c3856a397c2b846b985b617aa2a8c3b70ab2154234ac56707ca16da2c8c18104b915ce72184f08aa3339c1f9440782da0642201c5c10b8a2ae21ebc25105d60ada1cfc25105d60ad21cbc1811a610e362068ce284b700ac12b873e8493100c35c86c2811b3b24029ce2d0e12155c69640198aa21e9a006c05300320034456808d00a611b41e0845d1e220aa438682ad001a12342c08f59073e37f4042878b123a24cc492889511ae062412d8249120e056c41680cf08f2052c1f98d211a7a0d5c2d98f3a84b723a473483331256241c0c9841506ca35e2124c8d7123a241c0ad882d08f2052c63a8d21072e03620f8c9250a4e2252046c053087e341a006c053001a006200ec4771509006600e84711c8200a4013801506722dba006c08d00a616041e0846d08ba00342cc8572801b014c236808d078211742c08f59073e224402983c108da11742c0808d0bae0ab408b8dfd010a07c4124859b1e321bc4006835700321cfa124c39900a602341e0848d03e211b422e839f0b02175c1548f590b4a0e3467e8013072e38541ee824911620f5c20382c904b509264e9899f132e09244e7400d99fa003405141f180a602341e0846d08ba0e640f84407880e241475b84791ae90926164840683e30e7c2c0846d0bae0ab47ac848d0782045c042838d19fa0fcc1f68013001a033c78c80a30de2385434a83dd0ae212742d781f10a9214a42c8851b0dde07ec124824b04b6231a0f8c15b010a0e3411c8eff0b2207ec3aa88d5119223340f888da8eab1d543f1825b9182096c45c4755906224bc463814b09f62b9a2c8c591145e))) (q (ReplayFast.packedGroup 6 0x84054811109ae1efc3a780f5032e044c07281bf1715044604d853f013600840dc808517c6020c08840a9813600840dc8085010602a40ec8be3022304445f584d3101507662ec8099010a007c04184d7100e1efc08980f50a0e1d3c0728b8f17362e8c10c83ab064e146429a84691f39044e26b87ea815302a426b87eb09ae1efc04c801f01ea1d3c07281c30a8a2e42054c01f0132026c01081b9015203d45c640a9813600840dc808517c60eac03f8b5f01022e940418bd70bb2016c04c80750172049c0ec8be70bca2f7410d84850886044c31d8097015215145ec41d981022e94093808517c60c9c1d583ff089211fc6f586c68257026c01081b90132007c0958599101e03d43f784d709a62e345f583ff0bc62f9a095c5690136026404180810e6a0af2088cbd70a322faa070c09b0132020c0408811022203842b485a30e6903861b481d90256044416288110ebe026c04c800f0106008404084f5050215b439a80e1180216e40cb87831c9e091c22283ff0eed11165e98be703762ffa070c085010220543fb87ef07f610041ff8c331762111407088008503044404d802109ea13c414084f509e2044440887830b7220441b481d9102a1fdc400847718190da60888811010a020427a836908c6159c2b5856f09e21e0c2dc879286d3204472b412b90220264244812a83b32044245412b8256026400f80ee8257133c3af80850046003c0408b87173e2e6c22483b102560c9c1c786a10d461a4431d836b06d2195c1fb837716da2e745cb83eb06b90446408875f010a02047298fcd1cae32fc0ec8b87173e2e6c22483b1064e0e3c22486a30c7604420ecc4f51ca63f345ca84cf010602040ec8bb117e6086c31b808518660c9c1d58081176201fc5b5805b0132008c00784f506d60da41fd83771592308c1ae83eb1702391c01a815909e62f020ecc4cf010a008c00783b107fe076438a836b0646307c1ae8fd30fc11c560408085175e18de34786371f550766267807f01021c543478637174e07645ad80b918612e9e0418081174e02e45f641d9899e1c5434883b1025a016c03a80810436370430b80a917523fac0ec4b95899e02140408c17175a395c5ca8dc11835395e04c84889b830c9c1d584491b821c52729c081010626025e6c1871799391e0418081178d204640885f89953020c04082c105712f1e15f82b8902313d45e38ccd102202140418bef181214dc28c8c1097db020c0408ba7171e2fcc38a8f0518612f1e27a85370136008475384ee96c32d845e381ed17d9122e04c848a8f07026c04c8083010209d439a475f801e00840cb8bcf0ebe061c3c14c27985e13545f04bf181062fc40428c27185e14644088ca91015391621f8cac8e8311c41aa8740941f148c5074e3791f611ac48f4e318b9a358e2828d629c5f11ac47a4b0586b62c12715c4a7031a3dda696cd2d0aae12e2587c547161d38762be858101d5317e62f85fe9c2b061c49449cd8b163f1c698493f939a060c49f4e05830e06044be4cd18aae097235ec68d0d790066293801894ff18243e8483b825a2c0a28fc5230a3d10862be8581084215fc41d818919a229fa56fca4f15be28f2701c57f0b021c5a700c8fb01a622ba6f8c5390a9137ae34f838e90e3213443888769bbf168c14b44df8b2a137a55fc5111bbe1522558c0530f171f742a4464f8c9e2afa22ac13902661e2a19cc33908aa39020a0c28f0526050455880ee8033062400c4281850206c26c6c23104ea001a540c50f1501358e0c380189ab311c41aa83ec96fb04fc5be45179ab2145c5ea4d599ab207040de8d629ab335640e38d8c811b1614293808c9bbf3b2c75e8e6a9b8711dc78f4dbb809a0fb26d8c0bf018611726d6c47107e9368e721801500e135d60c0818313b1101e02084069aab3fa405147c98f92042407e8cf499af35540848cd69aab2f4407f8b8a84fb06dc0d9827d02e134fe5ea837d1af903a605c80e8805f00bc0364d27828603ca48dce811a4d1846345861091ab246c415814b11a934f647688e308ee2382115c4a30a1a13220b7c16f045606c2699ccf3036e032405080f49a4306dc05080f295fb3cbc07848db919a052c411483191b624840a5883080b3015c02c826c801709b457e80570015014e11981b68033014c2a6801880a7014c2d445f58af617d268ac53709d519d633a8d309a0f06b40c84afd84d609b409680e8859f0afc15c8afd063505960b282cf03ad33fe1618eee940f15dc5034cfd89b613546f34cf7826602040514cf382e206d2632c031016a02ac0898c6500d933be1d8900e99d70eac193836699cf02d408f8112860f0c1c2eb44e389c6339c136474388da1d0a66bc0fd19ad09a66cb82691ba111ce162847299cf0ff42f94ce381f203dc5e14ccb97b6136c6034cbb8a461b6c0cd8f95144e05ec0ea8204996b09142a447418e82132a64dc0f71935146e291851a944f148c5134caf8a463fea3a6c1450e991ca60538728995b11b47c64ca38af633ca650c0571d55326e0908b0298eb01e46aa4491808239ea070c49101c239d2254c4a91c8514f62cf853d0bd129be80085370bf2142c53742e585ca0b8c0514c7380fe02141d44c21810202142304a71987e30845388c369593384c704837f18692ae613c857095472a8c5648475157131a62528353098d) (q (ReplayFast.packedGroup 6 0x10162c78404941b14945064a739e3629ca556c0fb15592bfe1618afe8eab0afc3aa44f7890213da1e8c25307a12cae195833507e52ca62ba857b13912c960258e7a824f036406d804d195903a609380e8963b03fc62047b18ace1ec24fbc5650ada27da58cc231036d2c36416814b11ad2c2e2388f588b2f141c2cb8365093606942704af383663f0c25384c895d31524748836d09dd2b9629b87fc959711ac6da4ac98fce25e476e4179835a05e2554c57515e52a1e24d84de94cb14040d28da88eef0b0c3bb4a3d88de0e541a883a89477148c293895493af15dc2bc8a3c90bb0b04106485b8836216a031c06313ae28ec42e841d14c928e623883ec8d7b0fac35e4a1f87d2036a503c291052608c435149859a52337407e8bda92e7162c430c5751d9918460c384b6806f00dc1a48611011512de2bd87030b9e1b7c33684b6903b149c0c486db0cca12de66884b6902b041477648118206319238fc0d3119508fe3c984ad1cc208fa23dc42d08f61c7a273c4e700a51c561d787148d7b0134660835c83cf021c0f387f0886b0094014875306b901060fa804086cf0ec424783f706ce1af421a480f875a3ec2405c61915ae0ad2403c0bf0266046a3fbc50514b51b3623b86cc8fdf1bcc565479d830e1e7413147eb8b3e166428947e188461262330c661096d1f2624187bf828a17e23dcc4711e211ece2918a068f5f0d5c04f479d9fbe12e23cdc2ff1bbd1e4e013801501b11e1e06988a68f072a1c23c8aa88eff159c2b782908eef091418b4773986a30e42ed8c188ebf2e6414846fb82660552030c0610df508063e48200813b0efc04e46678cce0e5a3a7c56d0aca0a3a39ac2351f711c561928fac8df7059c27546a382e206ca020c0411dcd14be195852e8ceb04947de465788b23902324d01303c118de80982ff05790a16055810900d9032603082850ae20cc40648e1f0795178e06389848b2b0cdc72144eb86623e92105c8411f361642100cd3b1772040466341f78202041c0848c5a83970b042ca41a9902e22240698880800701cc001411d80520dca001c003048a1a8a016c5471661000e0e5811d0a8e15142af855d005a133c27585d10afe390c78c8029002a065c58a800303ee0ea2001cb1d0ba6082c586821d073a2c641928002805b151c01685450afe15f412081a91f8606cc58d8b1d00520dcc58b84d30df506a608e8547005a151412082450c6e08040fa865706e6178c5a2867516aa2ca45988b4904ca0c8c1d981a909b619222f1c57f0afa178c37dca5d0a0a295a31bcb1b038a2c2a08ec547048a0e8c31b81f5023a2c6a0e5c2450afa0a942a381cb16791b5e2be8c428d8f04f406645e38bc6135426b8b4a8bc72cac2698b24823b15f40e58cc8805b1b1c016811d168a2d041bf807315d1047601680430afa160421b85e3023918de2bf85d30b02082c32b86e68bc715f42c080eb168e0dfc575411d95da2d241be8b52805b01cc363802d06da2ba2016c02d070e091431b402d80e61b1c120824503c62d1457686751c06178c2a280550732003c0168af716aa2d3c37d80a5075e047404782e904462cfa363c57d048a0a94363838516791b1e12280730d4715f41528ae48ceb15f414e8b3c8caf00a400a8f068c6f15f42c082a508822cea2f1c0491c0500260048366837f06fc6b88d9b037a303a0dfc5e3038a06fc5e545e39aa6072c5ed45959c9e04f415a4535905623dc06988aa8a2f25cc50f448b903a22c2234c16b03250a06039810e84d7121c14080a283930c4476a412ba04204ac5c181c1192904ae13581c316e9043e28b81c90256043c28b81c902562f220e4c5170392072c0df8bd8821f070c5e240b98172181c31a810e860b003c010830488c715ac2b38d14888b1dcc235877e802f1db4284801686d311c41aa8c72860b06446ff4281813202140408b0884d707140e68c86802f008c7218016843315dc69541d98ad215b42754017802e1ce4035876c837302647e98484825707140e681cb1aa1044626b8c2e802f005c10c40a9810602041288e4e802f02a400b811109ea15143a841119bfe07647e84017815213d40dc81110136026400b812b195235541b4412b96de00847238ecf06d104460dc80a909ea044404d800f0106008404082471c8e0c1415d81910ada1322088c1b91d7e020c04084f5025632a416d8e4f061204442b485b9101d04ae0548ebf013609ac1408599025614fc0888bf0850313d453b426b80fe020c3e0880f0f6a16540d2824b19520b04162820b04d605ec33a41b99d7e06e40ec844505b60a020ecc07f01060762140c00f004213d40c8828114721e7a222c44502221e1a222c1b90152026c01084f503620da604d80990106020481181130b3e1cd2140c07f01062d841408b5d03ca2d8a140c1e703d22f220dcc793015206e427a8e6b001e00840408ca90f8a21820dcc0a9013613d4140853f0a91044604d853f004206e40888c268503026c140411189ae0442140c4a30b3613c45ac86d084331e1c280876c83b30b0410441138ad21ee2054cebf01510386041808105d62602054c0a901c21d7c04d800f0106008404082511c9e066408984d709f61e6c3d781b31789044e0078021010602041288e4f03323e6404d88070f661e740c481b3048e1b5c5e240a981c21d7c04c801f001e) (ReplayFast.packedGroup 6 0x3b9c7cc4cc982ce29b465a819084fb15fc00b84f5099210d42b58565052e09f4121ca6d04861522662c4cd098e15b42b28cc3894e2a9c14b47018e6a005c27a8cc306a20d6412a8a7b0aca13240c881670e020a32661c4cd098e05ac2b28a7a9967036c65584ff0a6932a600b870185ba1c0260fc01709ea2d5626683510ea52cf60b584c88e6b0c7c00b84f5196a1cd43bb4a7b852629ec1484af188de003422d4aa794da3f0c2a44a298a1228a253dc16715b103262d284ef14f60d0c6ff804f0946168c2bf801709ea0d541a8843701d615cc12a81ad1d660f24241899b0192056c5aa8d4b0a122cf253dc3431bfe013c25185a309ea0d442b981ad03221fde16183a11fb1140e2818af089df13bc17e4195805200540ca4319862e0c6414682431e191dfe54b8abd172629ea2efc77f0d4511362268aa685fb141428482fc89df13bc2ef87f70b96045c3cd47f7802e13d460f8df10145177e6548adf09de2b943fb801709ea32d429485390bbe028c1628cff0266172a654c48d09dd1e6e12882d50f35329e2d2843e8f37172c7cc8cb10f35328e2c083c10ae12a266538a88992b16045298ac496af08e42a44b559c7a19e4438485385ce0ba4051475f891204fc23044ef8b4a0a9421f841f10a513b61288b570ebe18da254c4ef095213b2429c15b1a762d54282850910a6293a3fbc5090fed2ffe6dd83ee95bf1694284850515bd267e2c2846708ee267a52acb2507e5269e0a280a292b3094416a8cb30b95255e5cc82968bf717042fd470185be028a20bc479082e1c0241ace2f123110ae2c28937106a255c21589588ffb2ffc46e429f826e05520dcc29f14aa06e43dcc7fd0a8230020dcc29f11ca06e46518ccc8373269c14f81b914aa239464a87b903260c3c1818e6b00a601cc0878ca389ea32a252ac29f0b32269c53a8ca305d6374c2fc8cc104a20bac2cc858114aa0f041ee8e6101de0a5c13e8290998309440a1813f0c6e0a5a65fccb1052d32a645a889f141e23a2651cc9503262394443815b0536060c59e8d18992b33c44d34a578b2a13ba0dcd00103722a0214fc29f057e295a643c2c3174d295e5d389a68f931f24242429f853e207a17ec4ff14ad0a7e14f88eb13ae239214fcca311ca2324525815b167a238c17e85a1053e289e21f8d3a85fb2fc460b82fc93af38c444f46eb8db21bac51349d388ce2382361cdb1024d033606687af005517d666b85f51a3e040466245f599ae2eca2a8c5510be90bf634e82fc84b31e0408d82590d85269e46e89a713ae239460b8bff17e21bf436a889f0eda2a040c388e709f63e523b4c76913a509ae3b4826a87931da41e44b258ed22c9255cc769157110d63b484348e771da439d4a818ed22a02275c76909d51cd63b48734958b1da45624c7b8ed23d7a537c76914dd2afe3b48abe98cb1da477a42b38ed20aca172c76905c9316e3b48cf698871da47ab42cf8ed20b3a4b3c76912cd09563b482548fb31da43ec488b8ed2222a12dc76904b51d4e3b4875298831da47fb4c398ed23bea619c7691f5130c63b48fb4985f1da47ad4c278ed23ca2611c7691d79307e3b48e6281471da4051402b8ed200aa529c7691c3d269e4728c1f08d6269c5294c1f91be03ac4758589182e2fc46e2889e98371b9426f4c178a4623a25ffc46b11c5214e0a58852934f38c44d34a7389ea29ca5f9c46f1eb12fc62e188e897db227c0c488e4971f11b47bc4a4b971e292a5f3c34f1471178e2f180ee97c70c8c1a44bdd9afe30d40de8daa96ef321c5bb81bd18f52f66170829697af11b47bd4a2f945e32925e4c1bd19b52f0624d879c812302440364bb1887634ea134c26919e903761f580dc94bb29746b44acf8b3616ea52ec4db1ae529660e38be493cf0f0471244f189e22b3c2838a5c89e3140427d8a5883b315b42b4856f09e2279c0ec4baf9aba16d46b0474786aa11c43a34a2b8a5228aa1c4c49b0a0e0e220b3c4a702ce132249fce05127d2eb64868901138711f449049bb8a3236da477c8ef1376270a5d4c58101d62d4a0f2c1e518891b46368835c95830b0415a49ff8b1227fa4e9ce1f07e51a6e1fd83f91b8d0d361ea803b06990f262b883c9078e00aa25ccfaf01ba132a1c4c6df0d361ba425c8389037a13824ddc9d308fa26ea226c44d15812e9e2c08e78974b0b6c5d1c2bf05692e7e7108e2919852e6e7758296972f003412b4a31830628c255cc25515712e5672480e8971f107c529841910ad2e1e4fb8f0119d5292e20f886b149610bc5494ad38ad215b4276498f931e262c2928ad296df12844984b6d9ab215ac7bb4b6b91b2247c0a5882e8a3f15dc28f4b6389fe14244d544738b0e13fc2d442fd8d9e19f40a5847305f92d866b68db90376365a249c4ff11cd11ce239849296bf03fc5b64b5d80fe081a245c48b11f92d6e00f80d896b300543b74b558a0a142451047b18efe08c43d84717809e131438b4b4f9c0220ba5a5cc7719c6333a468c8cb08d6234210fc21f0436361259fc2a5140d2c36586891c967b207c464814b11c527fe2c5858513fd2aee3798aba9597213c7334811881e2b2a2e4c11f1021163e2c785c894e729cc2fc4001825200024fbc3ab1b4d157e2af89f6889f11c4227402f814a00ba59dc2451e2d12461fb8cee84af11b47ae405d80ba124200dc2570035))))) (q (q (q (ReplayFast.packedGroup 6 0x3a8c5ed451b8a4a231a26fc4a10a56137a270c35106b200aa194cf7f0a36337c10e89b885473024608851917dd02ee25080ba82fb170c29189728017107c0054173831a132a005c00b1186002c0b5858b0b4e1c2433288ad1a623f740bd8187019e3b443a08924818f061c698400b80161694151815b0aa2289a005c0c702d6002a06fc0df0e3e211a05dc36509c1002e2d282a302b605cc0be80bb02b6162c2d387130d021c2433285a5054634c40bd8dff00160c040dd81c71a522ee4136c06f0369061669888491fb905f62c585a70e12199444e8397110905ce0ad85a5054605cc0bd817d139a02ea0bec17302f6162c2d387090cca34c444e41738b4a0a8c6ff88a301b611046558535034a365c0da8e190fba05cc10383a3099502ee3b08a268017162c2d387090cca34c40be818504961c1c337870f0dd2170c46a88f7094206943bd84e104da02ec19483fd0e8a002a47bc24b11aa3b0c54748a38b4a12c621f8b6c818f169415180c70b4a056c4458a26818f05ac47b80c70b4a0a8c0b5858b0b4e1c2436d8725030e056c3b08bb0818f162c2d387090db632bc39285230cca170c25885a50546056c40c81fb0ec2228c0728cc701e23abc39080c7202523de469816b0b16169c38486db0e4a061c44e48b386f2303a448cef9113d12c64b98465096121260bd80cf0e81154642488b2896334bc19f84b10aa1213e19a83ec8633007c18c44f185d2330217ec2fd09e110ae252842a889f0f0c22747e18b863d42167ce47059d198629386608d9b119c366412988d61f8205cc1290171006e010801a8f67089c57942398b861eca0f3c23903cd1dee2bd877a82cb086c0b242b3909e0aca445c8d31052052c48c4849917a052c40d47618ec2229a3f1c0f91a091e0e17782ed186114f6176853c8d7f265c211899289fb318c47b44ef90fa21141648848889b15bc2b4800715a5007600e844c8927162c2c38a10882f045c208845f0ade2df2208c11708c1072e61781f503950c66160802700220acc44581db022a028a17dc00d08bd07662b181d883431e0c23b81a085c3282c21189f285bf313445b428f851e253c2918952851f14942938a1283e322440f8427f8b8209fa145c5c10b86286a13fc5c3126509662e185250df905ae284849309ea05ac0fe85090a0a23920d6c13f04b105ae0d680c9002e29bc6ff817b02d60a2c2848a1d1486278c4d0827f04960a3c3f1428b835a13d40b58dff02f60d0c00b8a6f01920a2c213841115d2256c4f28a4d1456268a147c1c30cc619bc72c428b835a37fc0bd8343067e005c53780c90a121ff44f685851eca0a3c38485590cca097444f419f88d624820b5c19f02d509fe4f18d31134109ce2329002833f06b43fb834282d706b46ff8343009e13d42bf9003057e1e84773816b1caa2e8c16c819e835b09cc56f80c913fe13d413f85050a12296c52389e90516288473887130d0206b2145c4f5196a14a420b8a4e84ff0324282850913d225744d48bed1a5d09ce00b8a72835b2e7c2948b5705f5032616f80c90b4213bc2bf85a5002e13d427e827f18b2063c63481ad04aa00ac529857105ba130c35f80bd17ae09ca0d6c4a3002e13d463484c70ae606b41a9427f89fa032427782df0b4213d43d0816b063209ce00b80c909de29bc13982df09ea31a475985a10b4a10fc20f828b054a056c13f8a7a8517005c53785a105c23fe4726828a90ab0d54266431988da328c261831889fb0b7c277835509f910ae1a884c687973f14215435b8946408c195857285bf0b7c00b80c909de29bc17885a10afe0d6c261804f06a209542b882f305e2168427a85eb10aa0f2c01282dd155d215600b87538902028a1adc2f1002e0d6c179c2f301450d6e178801714de16842f584f5198a050c1ad42df802e03242778a6f16c6169421b84ef01921d4c00b8a6f09ea0b7c4c184c9183e215405e8273054a24ba42ac5a5002e03242778a6f09ea129c16e856d0ad615fc35f475389ea005c53784c9094e0b742b682f10b420b847fc8297173603b405147359e06228235fc5a117b22cfa1adc01701450bc6178853b0c1d0d4e1a9835a89ff0d5426344fd89ea133221ac0a11e9910ae0d9822704090d6e251835b19290c6627a8c690afe005c263856b0aca2952149c0ed05250b7e4c185090822292216ec1b314da1afa147cf6b07b109fe13e80bd01b2012c13f428b802e13d414584c7009e09546648296851715b4661427f802e13d426684c906b631ea121c56d1679032620f8ca70192169412182a509ea13bc3808cb284fb302c65581031a7509ce27f850910a9090e0648a2909ea13bc65387010afe09f41218ca904f609cc02187f707423ccc2a4853f014203bc3d0810e84e71c0420f84cd098e3acc2b584a70abe29c43fe8273032238e467f42739eca1c2413f827b04e617042ba8011031e2e6c578869d08561494474424389ea13bc0648ca70e0209f439a82df0486130c20f801706a20d6412a8b990afe036c66487a1028203bc2b3828b02860c646f685d508ba32ac69e84fd0a69090e00b84ef09ea1cd416f835106b2095438084c90ea610d42b280ed04860b740514243851e090c0d942df899a131c2538aa70e9e0b7c3d080ee8e030d547c88d5884fb0324277801709ea1c046548cc506a20d6412a827d0fee) (q (ReplayFast.packedGroup 6 0x23ee0f189590e6a173441a8d63160223ea46ec59b0b6d224644888dc950f076c10443df8d620f7a53dc0ab1d3d084e10987ac94e7004c79a49438886120a298c0db1286122c65543b584460ed477985db0a6129b60c98b1b1317262c6ba81871289262e6ba898a8e2b009c01489b28da31a9c38a45cf8b9e2aac430438d82960e32327c397047a193a12fc6650d56097a1edc47101b5097e12f855907b515ce1288ac0811b032404641fd8b46128c21581fd098e0d642b98d070da129960b58aa8935311bc78847ef8aee15ec4d4418f831e063401547e98536167415247cf8fb20af2234c46905791a6e34d87cf185a070c5f047cf839a07046d4469b9b922fec0e28d888d1b3acc02184ca8c2f016c03e83ab0c2d04066048c0d08922eaa00ec69b003a2a7207fc0ff02022f0a1bdc37306f5189e5368377070a2ef2270c57b192d0146270805089cb13941b840098c4e1a341ff83b1001204ba34dc01d0fdd19e66e5869b19da0fdc674421394ca084c33c81bb0fd20fec5c64679979e0fec5c542138426071c0e087ce826f04dc09c870c83ef19e40fb8a73155a04145c44a7383ee2d7c5b84a719afe372c0dd8daa94cb29941fd8cd317922e42536cd4106fe2eea415c82b10351b1e09586c714da03ec0838b9103862e32536c8f717ca070c5fe46c78d8e03ec0838ba094d305bc3ee8206938f271c80949b39366046c3974a658fd2357a525cb1900a639aa4ddc05500b6301a46cc85910fe0d94436485792e610fc0ad885704fa20ba42bc973087e215c3c983731bc5215e4b9843f02b634ec46c89091376215c52541418ace050211fc23f0ae10776162877682f307740bc4a539f8a2b6415a405180a2132a47fc47711fd291e62c802b031e2d520b9c4a702e528de2b58b0514a528663c9900c92bb11bc68049598b460d0c2858dff06b6013c68349498abe0dbc263405180a231ea45ec48908b50ef62d183bc90870b5451b85a312b1075e29381d69067061c4f844238846223a2efc18711590a362ce857d0bbe0a323a2c183030e20ca37fc7931655178e2f18e6101dd1bd63c9844e828315ac2b781408ca7149c32946bf8b821bd2329c18905f1147678c836d075113b674d895c83af17040c481d6884711ac44441d78aee075a1e7c5a105d613b21dece83017a2a2a1ddc7cb1f5d0d164f888ac8653210c413426781062d720ebc6fd04ce0be20c5ca47168d05fe0148c8c82fb149c50c405980b2002a04ac5a50a2501660b5848d14da0f3c0be8059093a148c45b858b193d01660f1849d0a46170c2bb84230b16092c2d48e2d12921c24383818b02fe0d140cd86ff0cde3dfc1dd83bd00b217c419486530d420e3c04a83af03ae1472211c49d0a4622f4211818714d105f61e78a6d0e6a05f424e85230d7e29a40bd8a64879f29b43a28a6d11360f3c44047458a46170c3a2858b049628344478129111129b645688c3030e2732532c2c31dca2cec57f81db074a175c4b3856319fe316c15b4a5b85421dda45dc8bb117929664468467111d22ee23388ba94ab07ec4e648ff88f223fa527c347144112ae27d8a8682f312ac0bc4a4d87862f9a066c44f0199292e17b88d4949315f45d446c388da1b0c7c04a4786f22d0a521c081010a117a51bcf990b963f1451b40c1818212e251bccb1051905e61298178945f2a6c775828c945735b460581c71b7128a609f80a2944f32fc8094a21884e1cc250ec071037d286e2a0837a8fd3084c3f48be08dd71bac39242e1918e0b844304a1983060be2509c4fb093a32ec60d49ff8e4203cc09a8cfe808f2e3c02349f386ca299242bc36510ad27b60b184ca93d33b2c7718e6a93cb349c2f5476f9d261dba0b1c33102c5278e007802380460d7463945878296223a0cfc19f11f90b862c3858b05c126ee0a5891e936702840f082b5027a0aea4c9ca370592286207ec0fd13262e0a406c90306ca248a3f1c9b30fc620324dcc41d1bc526ce6fa8c1306fa37da3f1c38306ea3052134c20104d10cf62b7833c8bbb17042ee41a183421f8a421c46b10410be62bb8d3484d30be41348842901b30641bc8df88fdf3b7c55941a183422ad423a8aa08fc7068456346f38de61fbc55d847515490a8e1518fee8933149424c46c799721f8c61b4227844e001a07ecb4b020603f463342358a9208d479286c701450dee5388c3f06f62032415c1a51055268e5b981bb16e9268668180f9196d265e283898a9327338c5d04983894e132a4b9c97314950c76435831c92e7107c3bd495d88e20ea24a7c483129d256e6cb810119b91b8e64586e292a72f841ba8bde89ab254c26a84d71bd1254e6c984d31b3904460888be109a62faa4a7cd3d1bd924be6a68c3701fa34123d6c92f0f5a2f440e08d60925f362c52c8d56809b01341ae48f791ee070451748f7992203e4670411189aa0442151c8f703820a8a47bcdaf137636f243ac87517c9228e6df81c110eb36841bc8da490d702840aa484983ea26ca406cc3f10191dee3bd842f082a21aa3bdc875083a2a4a19ec56d06791b8e3bd8dd88d531b8c35448479bd2367426b8df28ef7302c1bc8de28ed3192c0e94433978632645df40478e820da41aa847118a61dbc02387691c563a6a20dc4330836219a39dcfa30e762b123a2c01911051c7e47c846b12390f7e2aa83de8aa3) (ReplayFast.packedGroup 6 0x2e46c780571b2e366414a8d9501f232240578005006a085410f8d8718ca010409f8d531a1e02d42a380431b3636442598325102a0d343458624800b015c6cb80f91912001402d8d9306da36441ea82de815f02bc09a40358066367405c8d8f02460a546ca807d0c26190401a41ed824600d601b83f9026900ce05c8d8f0246015c6cb82951b2a01f407c8c89044600cc6c8821d189200d405381ed07ee01541fd41ed8066364402b8d9703da07e45ed41ed843a312407c8c89014e00cc6c880b91b1e088c09182951b2a01f41b68d9300b618543048eb303da1ca21fdce950509087601983a31b2100ce05c8d8f0446048c02b8d97052a365403e80f9191200dc1ea803317b6087400282c78e920b1a16fc2951b2a0c9407c8c89007600dc1a486890c46035a10ec2951b2a01f402b8d970172363c091822300662f6c07c8c891d4631240538a7f0c2900ce02a838301563a5401940b980ae365c14a8d9501f2322405c8d9100760f54192821d17b60e0c62f8032843b03e464480571b2e02e46c883d51b3200dc10e8d9d0e9a309c62480810e9202d4687421d81f2322405c8d91007636640a28c331b0a087416f8c23010201fc6878c490e6613ca16fc2951b2a361428c8d911b0e3acc6a98f9f0da2196205cc3f700ae365c05c81f986fa036205cc3a30172312202bc0571b320a546ca84911b260eac02d807d01f232240fc8d911fe20ddc16f8d9b0a8e15046c38d9d015e085c30a86090fa20b1e7518c4883f3366402b82951b2a12446c98327075603e464483a1074631243e886070d060e44021829516422f6c1bf8d9b0a8e15042eb864d1fde013c26281f90e95015e6cc80f9191200dc02b82c717b600c4055806d0bfe18241d183fa858f010c02bc05701cf029c05585511891015e14a8d950922364c1d583271b2218c4321862901f2322402d807d006e0b7c30a820f0c9e337405980e700ae01fc4d38d8f058e053a02bc03701f232246c8803b052a36542488d9307560c9c31885ff00da2f6c02d807d05be1854107864f19ba3124243876d00ad193e0a18f0a8c631a1434f80f9191200ec14a8d95071e0d2c22184af0372120a248c0f9092118863af84828923390c1b8849108de2cac5338436852b3c641ce8c4901f232241cc8d91007600dc0398bdb1fe20a52297c4431c8113f609783ff0c621a5c79341ed8172354c0f68d8703c6151c6cd804317b60dfc6c9836f1bfe07ea05cc4fd07ed015e02b80f9191200d404584f30172083c4d38d8e89fb03e46448035006e0a52248c7c906e1121e07c8c89006a00dc66e80b30242121c248862101ae1f440a88607081a1a0c47889f71b46364a248c0f91912182c3e8448781f23224235cc9b14fe18a21fdc7d118910fe60578f08806700cc14243bd808636421b3cd9d042e361a14ac02f014a0a52189c3a3189106fe74c81be81f3036c07c83131b260db45908a390ace15bc2ca43218de6016400e431381f229346cb83131b2232b41904313862634a407c8d97079a00dc1cc83551b2a0c9c1de804317b60df40dc836703a636621dec3991b2a0d541898d2901f2365c1e68cdd077a0df41fbc04317b50ef61fd8327006e06e41b38ceb170e36643498443090e18b409f80e91a1d0c4e07c831306aa365c01b804317b60df40aa81b9026604e442c8743109a3662189cd97006e36446568e3b100e3ba46cc8d0f19ba0fe45ca849081f30f3401b803f07d62f6c6c8803301f20ef46c98ff117c61a2c302802f00da312405683131b0d0ef637a8e4281f3364401f8bdb1a5203e41c28ff11b3610fc28783708643390c6c9837511be0fec1fb8cdd1c9a366207cc0ab006600dc03685ff0d0a2f8c1a48d930642390a01bc0371a5201cc5ed80f9077904d62a28d8681f301cc5ed80371a52055409a8cdd01f232240ad8b21143e400a222c5411b3903661b68d928187036c06c80c307d902f605e80dc877b365c4ad81071dd23222191c633021500de01b804580e62f6a01bc14900ca040c4c28c89017a111401b80f1077a0dc201bc065029204246cb81031912261405e80ab1b26036c1e683eb1b223fc419180d9008a00dc624444584a201940a48103191216ac4c2442387060e1c1be8d911b3614bc6c943299dfa1a9216fc11f0242343c5cc8cdc849f25e43f3420b819200620acc0c90e4d04de09b815883a7050c244419f8e6a074c0cf88350ffa0b7c2838a0f0e3d067e0cf84650afe400a0cfc1d3033e002c71b419f849e067c0e982df11a20b2439a824b0652082c47d432988ca3c42127c465049e20d47ec844514de13f439a87fd03a60b7c0d2850105820afc211864f11a1093e39a81d300b238dc2328f1111f6074c16f824b088a016471b8a8109fa1c7c27d8a0c83a7093c41a846503a63c4471b8e310e69093e2328fd903a71cd447d8a8f104e13f411e818103a620d424d84fb0fce1984370866d0b22098c127846a83a7209c27e8a8f030208f43fe85010ca2192c0e9806b0651194641384fd151e1ff42808181047a173432e866503e61644131824f08d61c4c2398e8f1c6d11ae11e86810ca2210476e81d30206048c3a4846b02a1209e4138a8f857e2342413c82711f70b042114827951e20d447d846b104e141c471482788d61cd40c0823d103a192c0e9882700d6238a547c1e312b1))) (q (ReplayFast.packedGroup 6 0x33ec1e083c7015e0ea4056835c815f11bc04b80a50bae0abc15382ab1d3602b600980ad045e0782056ccfb0ace11bc22f85e915aa1922052c56108de116c208855d0ac6174c04180a30e7e122204bc0a508de0b042eb8fd91fca105c04b80ad03b6028a056c56305822b043c1848881570a2435140a5812e0b0423784590bae0b042b18b7d202630cc15d4097801a11bc16089ef08b5024e39089e48123053424b408985e20bcc307406d85ca39aa032c1a50009017e484836511d5016e6408c93037a2e0202bc9d1187101562b584c307e501163f1877316ce0de470485db1c1901066658c10807338643ee8204806f166c2878a76806b159453b40338af6199a018ceaf1a4e277c22e402f906e060441f4027896e0d1200acc7d193a071c5bc400999fa211a002c0051a52002400a802680130024721833506e200cc6c8807317b603e41c283831b36365c04f8040802b0024721801501f232240398bdb006e2c840188a5f005e02b46248d87074a080c74d403191be0a546ca83ad0066364419280f9191201cc5ed8031006e17f42ff86830d0a0d2c1c784af08fa06e442c403386da00260028d291c72364c0028d2919ba00241ff80279c363662004c009052a36546c980330c521a7c4fb8443004e36642248d0f000a34a40998f2f0235009e6c982951b2a0c9c1d58cdd006a0dac01986290d3e27dc22184cf000a34a409c803918ca015402280571a1e046c0088027057e0aca02bc0f9191200dc31c40458bca2b5a01ccd93052a365419383ab19ba00d41b580330c521a7c1c884a113ee18bc33b800901f23224059805b00fa2c7c5918d9d1fde14b426c85150a563acc6a980390bde0584022844b1a1d01560028ed51a5101160028d2902720ac46c7812d02ae0bdc1684033852a36546c98cdd064e0eac00480f9191202cc02d80051a5201f401b812f01d220ec6cc8d0f1b1e3acc6a9803900660e4435085f102be31046c240338102309c14a8032806b03e464480b3052a365419383ab006e1a3c349869f0c5a0e4409780e9107636646878d8f0102309c019c2b11fdd002666e8d93052a365407c8c89006e2f6c0188045006600246754033808a00cc5ed8cdd052a36546c983ab06fe366c07c8c890166001469482951b2a01f401b8b2107460e8401a8c49014a3ab463a812d1a1e363c183805e808b00cc5ed8cdd052a36546c983ab000a34a41ff8d99027201141b2837f1c7612246cd84430bb2150401a89f706523672022cd93000a34a414a8d95006e38ec22183a313ee31243508601005d00ce07c8c8917b600c466e80b3052a36546c983270756001469480371b223fc427e8d99027238ec244844313ee1a84343834b095e06e2004c6930d2e18b4302809116050016002812501f2322401b805700da002462487d102a2182c30484750c56019464d8d9319ba04ec7914009806601546c980091d463fc2004c00901f232240198d910076001409282951b2a00dc07386170c020112036c2951b2a00cc6c8832501f2322400283ad0112312402a8d931bd60192022c06d00890156590805481130c943e88a6b071d01567218015074a0152032c009052a365400283ad024a01f402d80e70c29015e14a8d9500663644192800501f23224687844919ce18fc353880e80ab3d6474d40418a1e10da004c04500663644004838500810026019806500ae03e46c880050012364c721844f0871002601b80f9191200ec049806d0bfa0a546ca83ad06be1f1c0048cdd00aa361c2a284d50081015e5ed8d91000a00dc6cb848f0706214202ac2150422085c6c78d851b3a020c79240419b3600d62a3854106cd00ce002812501f2322401b803319ba02cc01a8c9b0c5218ac30f86450082024c58e814f1b2e010c5ed803101ae08ec1e68d870882151c4e74041800a00cc66e803501f2322405982951b2a0eb4092807d006e3ab405583f6806b0ffc06c4033808600d46878033088632c2019c03300862f6c02b8d9b006a343c0558055052a365400283ad024a01f401b836d1b2602241b2804114f63b1423c86c90a8214cc6ce4089808600d46878041052a3654193803300862f6c02b8d9b0156015400283ad024a01f430b86150c3a1a4434f86cb06d60e4c23f852b0889010609d80810081015e1bf80d8806b2f6c05580f9191200c402a82951b2a00141d6812500fa00dc2248ce70c7618d430680970c82083c0a782f70476361c2a38247037e078c0448c48806700cc6878081006a04ec1fb82951b2a001407c8c89006e015401880ab00da17f433a8041841e028a01ac00501f2322401b8cdd006a2f6c01880ab00da17f400480d8806b00cc14a8d95090e0c4a019c005052a365407c8c89089217241fb4005852a365400283ab1b2600cc1b68d908067015c14a8d95000a0eac6c983af1b3a00cc6cb80f9191200d45ed8031050a17fc34283d5064a0d2201acd9900ae0a546ca80050756364c1d78d9d0066365c07c8c8906da36441ea803502860dc472184e50b7a009c8068d9b1482032407a403581f232246cb83d5006e337405982c68067365c1b68d91070200d2002c0331b3a015c6cb800508462f6c1de80331b3a015c6cb800506ea0e046c9803589ca366a002c0331b3a02e46c780571b2e03e4644800517b600c414286030c8e07b2002c0331b3a) (q (ReplayFast.packedGroup 6 0x16a2086c515021907b6000847103bf1bd402383550edd076e1278840837f061c131879d07be19aa0d7c6db030e34b20c8c42f085223ca06bc62701ad05de2b284fe826b144409a41758a2210e409ac8550e8e04d43d08ed682c31ef4534415f8afe27b20aec01f046905461b88de2829f13341aa8e8e829b15d42e7414581923b2209dcac1027307d430c854880bf0b044058b8500bd04d61228ee5058610ac5d38a470fee036c263856b0ada08d418c412f8f0e23ca096c19f0df9049e162857282330b041208a8681d3061c11e881d0ed1039e1a3838881bf0de45a240d981be227206bcd471a860de45e140c38002390205cc5c5118d02be71a830b0e1902b63808b6d06aa13041fa900b018502960ff85488137143446e4097854a0f3a042cf150e420c6a037cdd3001640cc16d85430bd90186448853506ca208a02fc1cb0a91014658384c880831494532401b84a2289a00acbf51add002604d853e800f15040204001812e11bc00081930f4215fc7ec90030012290c0068b9705f6116c0038117055a0aa42b384c500c2010c00a85451732057400d840b0b6e03aa00dc4390b6e0a7457340158ace00547478906802b17ac2a7843701d60a7429840098002025c23781930012001c262857f2006013c0c880211dce010c00a8a6f09ee310c0518abf05e2002c14e8856802b188422b8e7f08d100262378001012e064c2bf90031d1a021432b8339001213042858511002a09442b885a1091210d407a401580161ef414e892d0036069414a4009801211a473f82eb01cd00260b480ac800f3a741d4400188de00042bf9003000e002408c8dff001602045aa8511125a0a7400d81a5000a06d403780148037002c4624015853a1f740da84a71eee12e45a78014801311bc000857f2006001c0058dff05f6006c14e892d001201442b58565094a017c6798373014a0012028cdff08de15fc801800b003624b414e84c909960d441ac837300a202940028e19036e2c6404d87ce814b06f452e405189ce150c815800480130004003846f0afe400c17d801b053a00246ff846f0afe400c005801b125a0f041aa8f7700e633ec78c898300be06d4020401b8a223214266856b073233ea004c46f05f600042bf9003000e002c6ff829d125a01441b8801b000211bc2bf9003000e0a743468dff08de28f41b9857f2006002c496856b0aca017c67980050012151c075843716c101460008dff08de15fc801800b00a224b202fc7230f89014604b8001007a37fc1b8801b80be301a003c00708de00042bf9003003631cc26584cd10a63cc43a7401b84a211bc0008fd907320d441ac801b184233ec15781190f2e00aa00dc46f00023f641cc835106b2014404b85670ad6115c278801b0912029417881e080a3290c6fe845f08b600ac1579016800f11bc0008dff012e3f1400380a50102045c08c80af08b6095c2b584b90996028c1d1804303560142057c08108de1e0405182f10c410296237845f13020bac0a282e704d5001e7e2857f061a003432b833913020b9c055400188de029406c80b9072a003432b80af2006000407480f5001a0ce400380d71dfe3ac42a440d789ea035a003c0af000e15a42cd8b190579001e003822719e608cc287854881f328c44c6818113b503a605280b9001a0e5432b80d901d203d6429898081d3000423780a5017200341ca8657015e400c06c80a301d215042a38e77046d035e00580d681d3039c15e856914ea1222073c7231846152206bc8af1262249c50788c48003029405c846f001a0e5432b80af028a260404b900313a20e7414d81fb1a1635946ad8d5d0002311205cc0a501b211bc06b80a1022e02e44d3845e81b311bc01140d7814a025c23780a301b2035c29e82bf0ba614e458482ad0552039c0d785a3046e151c52b40e78a72039c378859b0b29039e005829d1316359454189931269035e052846f012e3c442eb872d01ae0b5c14e800b13162c4206cc0a3014a11bc04b80d91612039c2b182ad0bad039e2378097014a028c06c80e7161203d407485410a8e144c2be8f11055208dc07c81b519e6004c1e08e9b1e420ea207cc46f16123c44154854109ea025c0528157023203e414885b500e6049c0fb8f81033e00bc0968b0d13e2222a017c745005d04b668e8c6b1a2e349428c8ed281f309ec24481fb04ca35cc6b28a83076a35ba074c097014a03d423780a301b2039c58480e910a6255c0d582dc81eb259c5d140e9814a11bc04b80a301b2039c00580e914ee0bf2074c0e9053635c2074ca771315039e2b388bc81b30bc453a85690fd616645d2829d05fa002c4c58d7081af175c2b182b48047003c7e980228173045c7788410815f174c2b182ba814b02e415585d3014a003405780d706720e6423783ed17ae391428785af047d035e05c82bf054e174c052800d067202bc04b82ff01ae02840a1813913a207840bb801300e2039c28983d101b1039e2ce85af0b62018c13440d7814a003405780d709121fac53a40d9853a193205cc46f014a025c05c85d70ac61cbc0ef800d16fa035e04180a28173116400640af812e029405681df010600343a98097014a0e5400680ad03be0bfc04180a3015e258c2a28280815f02b40ef81750c3215245be82bf048d02b60f087570eb5029604b846f014a175c15582a7055e) (ReplayFast.packedGroup 6 0xf6c01c88191cfa004c00a80310326349c70d8060806302b406d401380b611bc73e80310072229c36180db1e2203ec009881908320c0c188870d010a11e4458405b81f6004c01c8819114e106400a8e7d00b616ac06d8a730dee2db401f8061062a21ac0d887ac80c307ec2fa405b81f600e440c88a7083239f402d8afd00c2021423a88a4810b32dc68180f71a95018607d80131032229c20c8e7d062a21ac0578eb300e223bc80c8a7080b703ec00980391032229c20c80151cfa018402d81f7149a36b418a80af1c860d544778679032630d4036c1c71afd018675d80f101e61c3401287a1014223bc0d88bdc802b00e473e895d1a0211c400a807313fe016e06d80fb1032229c20c8e7d03ee02bc47789a1012500560098d0108e2036c4ae82c30072206473e8d270906386c0fb80150612016a01cc03903ba123407d8e7d00c601840368e69010a31fc29a889106ca0dc46bc4085830206a465281c703762dfc1368c9080db39a40ee8039091a018c030806d1cfa004c3ee807306120c3c788854308de39ac24181a080db004c0398315061e39f42db87ed0aca166c3ee8bb700da07dc69389a9034101b640f85070a02321443c4061802639f42be8e8d03261e84759809b01e2018418a8f3303ee207c28883a106f50186746819301360dcc73e87bd1d661e84078851100c100e60ee848d1cfa0b0c01c8eb300da16dc108859b06e61ef4122808500c31a6c09586c700c101b62888039091a0774759817f1c8639a40364093890630d45bf8b9d10e203940c8406d81f639f43e580f102fe1b9c7e4806312ba04143de806d090608dc40f889111ee2dfa036c1b9143601b201cc0391d462bfa02dcbf70fd900e61618fcf12ba077424680390906386c12282e5063500e616180131cfa016c04d8f870b62018c0498039034303ec5ee8871034234f41b2806b03af0dc4614409381f6004c73e80930e1a0dc452583090425016e73e821f0b36016c802820509f614d202dc59b0b320b0c73e820d03ae061c3ee801d00b5087e0098e7d0b6e13d411d870d1d960c242738205043d08ee27a8e7d040a08340c3801d00c632da106c0fb190231fc4388413083223ca102d0050322283c76941dd891a036a084cba10212333a024c35d0092083207dce6901f5074627d81d083af087c70c82048323206c45b80d311350416122819281f7208c46f89051cfa01ac0eb88b9034a01cc0678e7d01f606d40db802501e2064207dcbe5020a03ec5da8f151719075e46f806b120a14040098e7d00e607743c9837314e606d40eb81a51171075e53980db11be075c5f48be5100a10bc5e288a716da3a920eec06b0a0215f45bf8b83085e16c44fc81a516ea06dc699819190d607da0a8c043007e0fd2032c19114a2109451f40338f5a041410f40159d463acc1064013959e39f40198013002a39f4032889a80672c640db87dd0639004e0ee85bb0ace2b3c2df8e7d0a22004c03183f107da00cc38285d5047e039e2a3864c8027004c2df851103ba039c5678e35030e05444a78cab1ada32b41dd4151995600fc1b886e2802716fc28888e5002a2b3c73e801313f621141b2841d02a1004e0ee80150b76159c5678e7d034a004c0028063047e17541f641dd8b7e14440ee88e5159e0dbc021801504761ddc14f831e8477064c11d886710c625b211dc19306ca26e40178d6883bb005424d833f01ce16fc27a879c83af21d44a9838306fa367a019c03f07e100562df85110b76159c12781dd0476039c56785bf1c6a39f400a81e3032600cc50b8ad101f2092c2938b130f1d00ce2e084f503ae284401985251599077623283ed033d005611d85bf09ea2b3c71a8e7d002a27f450b8a11141625440c38a150e4a1b6471381dd0bc1005611d80e70b7e13d4567826b030e339433486df0e4a2b0c11d826b0b7e13d40c380e719ca19a436f8725159e38d41398281083221fc11d826b030e16fc27a80e7191e1cac672866b0d6219a436f872505022e4c1278acf0b7617842c782c50eee064c4b2826900290a065678a9e84e735b43e580e71dae32aa135c23b049e039c2dd8acf1c6a2af454b8ad108f209ac6f68e3f195a1acc3bf426b952e2af420a88e484d332b471f424f8476039c2df84f5159e39f419f824f0a2209a40c9826b130e25bc4af8187082a35b2135c23b049e16fc28881931cfa2b3c27a80e7067e09a40c084bd11ca35b420a8a9684d3282c55e897f0496062448d424f85860e84788423b959e22aa073c23b01ce2b3c29a423b8b76033c11d40e781ce16ec2b48acf1cfa019470c8b19174508fe58c87dd062d004e5678e7d034a00143de81b50fba004c0388a2a81cf033c2dd85671e3a039a11dc5671e39039e73e88b70b7e14442dd8583159e39f42be88c1117222fc45a8365081e0d1c07386af04e61fe211bc7bd06e609144518b9d186a0ffc61442338dfe390a113c41b0371077e2d082c107ae0bac1cf8dd3027e31942f4408d844e11940cf865b14b208cc477808d03be007211ac6f50edd08ce0cf858108ca400c005422782d6089c47f82330cf61494544423392d625da113c40302d625ec28d8aa2844711d448b421f96ee268c0e381c118f108763678f60820f347c5d9810718d5085640b858711090846215817e8407126c32941f98b6e1fa42df41f58192)))) (q (q (ReplayFast.packedGroup 6 0x11600d82c118b201140da825114a5011600d8051098e0b0462c80451f4e05bc15a82b306560762022c01b0992131c62c80af0afe02a412885a3008a266c1a984eb019618dc7548a6700e90696251806d058215b44058b85003615fc7ac854903960e84266406d8582006c08d81a503be15b42b28b8500da17ac100c2ef014501b6160806c83bf006c263857f07423d620e2c5490bd2308c2f341a58afe2fca0c6c5410111030651b80c0803706940c680fb0e12199400d817b0a2202bc160800103be094420f8eb3040e08040e284368403120c10088ef04c6033c152827d10e108061528dec831b069400d818d0a22142c160800103be09440e28a5301d610dc24186f31d6630d46d581c11855069600d850b0f7a1444057817f853a002c0bf4173834a26720abceb302ae0802036cb7d0909006e057850b0a22006c00582c100da05cc1e5829d02ff05fc002401b858201b426585650a1605cc1e58fcf0002214c00d4207858238cc62d8157138e0ba415b406d80da08bc288850b0a8e010c103843f01d63f143d6422f8a2212c2036c5110a160e8c265856b0abe01b4060c43f1ab101b61d180c1074a0e74265856b1d4614440578547087e188422d806d054a1b8a036c0eb1a7a30d40368dca818308bc28880c116da02bc0058076845f151c2a08267011105fe49681a5118902be0bf823b047e32d411780af05863b942bf85d70742028c1a18a62847f144452d823b045a3b9416c80a284770b0c12282090afe1c72057c57f015e02741228ee50256028a0a6c0c9029908de2e28f2c82f30a6c4e7416389f620ca0afc511007307b452281ed15b608ec0bc816302be059c4a488df01d610dc01c8237054237ba11bcbf102d624b44d6896113d6135c26884d3030208da11dc15f02ce07b452280eb086e0a846f7816b0a0224b211bc593049634c433486630dd219bc27141798086131c2b2857f099a131c2b5840682cf16840708dd305d613c4621860e82c7059c16e815f860a29ba060c511087d027605082e30a763f9a022c57f0946168c1288571008a256405480c1146d01164ac841f0afe128c2d182510ae20edc07d87090d5603242d28c5d058202a406083c90a160d0c0ef819f086e0cfc241809d008a0f64709886f121503060c68178808b120c06080450062122c65b4045890600c42c4857f04a215c41db80fb0e0e389c35d8e751e3e0d7c16285292026032c0af81631d66011204ec19f11be23b404e88e0844703ec38480c90aea1a7455485c5122d03ee06480fa829b05342a585531d0903062bf80c0843f061c4c8406380c63a82109c0630c3508360318ca08417018c30a420580c6184a100c7d3105d07d67ac888683cf37744598de683bb080441780c9083e37ba0e2c57f1cf106ee2cb86a918d9016e01f805a83631efc800413d827a04fc38641a18b3214dc28784a88337004c7d94197985216d4616414580d6141c1c581af0d3104ae22a9032823714ec12085488213034c12f41059f5e160459240f78fe2079c0f48d5c81272fa461684db187901f608d82bf0aba39ba03dc14b11e501e627d8dfa80ef0a9403ac0db02b62dac049406380c603dc0b5878d00f63dfa031c07700f201d4409806301ee0bdc00581450e121b0403e80010ffe11443fa407781ee05ac03b807b8dde1c2c07d407781ee018c17b800b00ea01dc3c2807900fa01ec2a685550aae07d438486650d8204146128dff033e05ec229825d00021eaa082c07900fa0424404407b81ee018c17b800b00ea01dc3c2807d00f614842948105101204ac3848144825701e403e86c1021300043f984510ff5041607b806305ee002c285834306da1d4203bc07d00f631c43ca407581ee018c17b800b05d601d43c281050e12066c07b806305ee002c30785290f1a01f403d812a80eb03dc03182f700160bac2fc406380c603dc03a814500ee1f5c711880280eb03dc084858b0b0a01d2084c06301ee05ac2d4407781ee0324031876715ca107c7c4878480eb018c07b807500b21f0c3dd8a6f08e61e12031c76700c60004384819b0d8201e403e82bf00ee3dfc3fa8f41174e1f7a03bc2bf00f201f43f98f41174e1f6a031c06300020afc5d3870900ee1b0433281090ec638442bf9003074a2bfa03bc57f200603dc0c8819705fe05ac03e8077074a315c625850b0f0a06943b1419780fa01dc03d83a5189d064618680c280c70b542e58f9904a20afc2bf80f70b4a01f403b900302fe0bfc0798001174e32c438a829701861594031844109960e9c62a40f39f3221240798f4c82ff172c16a86fb19fd04ae2508520821301e403e87a51e821eaa082c0f701ff05ac07dc41f0b5903de3ae80f700021de207bc77d0af603dc3ac807900fa119c07d879508a21b14356878c81f71e4403a807d15021e143b5877508ea385c1df859306ca105412440f799e203dc3bc875d0ee21cdc0698b6908261dd207bc7910afa2fca05cc40d1ee5006605c8505003102e628280f70a4e000426e80b9114903de41e80590416229a079c2d710d640c2072c00f16b502be2378e4a815b0cec0cb409b8ec22272049cb4f18dd021649780ff0211018624d84fb02f9016e0218dac8073382c6d281c5185100c65d68479044500563c08bff19f20fba009c0731cfa004c69380391032005470d81f6802b) (q (ReplayFast.packedGroup 6 0xb419f83990746116c0758b47169a2bd41d8837f064e29242a085e701820074379801901f61be438486070db61a0c6578390805b062c1c1837d1681000e00181a700c2031c1b6802d1c3a13a40e08b26805b021c03c4003834e018406380030afe174c2c08b3706fa0e1c04a8b3516720cac38b8b0f009200b2065c57d0b02069c0758b50818f15f42c08e1d08762baa04ac00315c60e0c599402d80c2160442d84208007025401680610afe15f4001816b132d00b62bf81e3032600b2043c38707062d1203ccb43070a2d4a032c43d168d00b601681e300c215fc2be8547018e01942a2816b0f9a262c1b68da300f101960f180870a8e15fc2c08b31163601940f580a901f2067c55440c78a8e01842bf857d06e20bf45a48af71d460e8c06f8aec810f15fc2be8086805b078c2bf857d005a021e2a380870a8a1f3417e8094810f0894721802903c100b604380610ba2031c28e80cb005a0dfc0218ae103d22b7204ac57d0b02151c04a40c7810e01842e880c70a3a032c1bb802d819e07a401640cf8a8e2c6a065cb1703d22cba063cb1503d22cb2060c57f0afa0c8203ccadd070a2c52032c57f0afa29b2030c89f00c2239c03280790182031c60088c8818f143c06040658182046403088e7018200240638065018215f44728e69103e102c06580cf16160442067c8e311be15ec35f88ec8197238c0a580650b9a119406584bb0cfe3b7407b40cb80ca0f0408140c7818205ec11580c680cb019458080c080cb030403c80cb103e0a640cf806114a226ac51f8a2300ca034c0a581090c6619f40858301039a04d2065c0c100c2299c4734079818201e40098439091a01e2063c18711c901e6060803711ce01860608bf1019e01840f180790b1a031c17b82c311d2128429580cb12ba269409588e50fde148c11c82190e3217742fd84470be604c41228a1302c9032e47480cf0256058c47240c78196031c45640cb8182002447280cb09f61b9408d8079019e27c426f821e8197030400488e50aee031c0678bf10d3a148c45640c7823601e426780c1116a092c06386710dca2a1451284ab0195031e08d88b50182199406380ca823701e42c68061019e030400488e50fde126c27d811b026a22b429187e10bf60754093413581820024472883311d1046e03c852b11d101e606080cb023626bc2bd8a61019e2fc429187030dbe01e2030c12b11ca04d449b80cf17e2018209ac0c10012033c5f888e509f6080c443412b8012030208dc0c1023300240dc41058b9a01e40c387a68207274c47140cf819e03de23280c10afa07d2067c89f0182002447287e70dc219b40c1826309f6119463088c901d22b24081881e8197002447240c18196239407b819f019e0da471580c0819f032c47280f7033e23ac08280fb0e12199444f8887008e033c0c08262820b032c47280f711d605ac45a858b0b521c24332819f030a227a07bc8eb01ee15d45f8810501f61c2434e811191d21494443410591d605ac5f888b50b1621842d487090cca221c2928397115903de065801b11c9032e475857517e2016407d870b0196305c37e40cb93ae23aa062c8f9095e06e40cf8507068e22b476881be8153059c05440bf8b8e170c0a688ac8177016445f409d8b420274054c06f001502760cf859915b602744db80a90176006c4ec40bb8b3216842cf892d137e26740dd89ac815316644a285a10b3e24b40b989bf0b0602a436a86dd0fce276401c88ad09ea02ec4d640a98b32251412c88ac813b16842cc88c50b32167c496809d15b600041dc891f1212092c48a88eb0b8a11d45b7855a813b166407540758fe203dc0f28c5080df01d4057806e812714942c888ac80fb11c43a08355046901be03a806f0afe000415f82db0d721d540d685e880df000404e856900ea0afc3aa8ba500720784012807d08aa2df403740498dce012203ac0750126091465a811b05b60b3c0958c6480eb00040dc80750152016404980bf1332275404e81b706e227cc4de40bf80ea02a402c8227092606e405f8e710e16142452a800100b215d4501828f046d02fe02c8493114e140c4be8a090b4e1c2433283968153024c2d280c9194e25cc0c981fb1b01025621b8a488127025403ac2db0bf1017e17285e880ab22b4292888080a305ac0cf81a90a363b4a004c051026a0022028c0090872004a01ac1110125002601a80090036144402889590f65014628880350b3a006c121800913a201443d080ef04520a5a028c511029e00d62888051006a131a028c51106aa05e2018c031175a23fc48540098a22002400981f880130024022c47108710026288801b0856057c2a480450b66014402f80090e7a133426387a10ad6041402a843880bf006c28881fc80a301140ba829a808b14442dc8177139d006e00d80af034a1324263804500a20d6c2b4859b0b460a741608b850396010c28b4051834a006c264806d00be0844160801b00a2132409c82b280bf02bc03a801b034a014426384c900da084402f82f50746046202fc0990fb2017a03ac01b034a131c03680af0afe094403a80a918d20cbc19883dd050609e421b868d027502a617482510152006c02884c9015e15fc0c7816f1c9e032c06280bf07ba2ae40ab816b083e10fc6f7416f803604e4264413b82b6077203ac25100360694264806d0275) (ReplayFast.packedGroup 6 0x2c4c740a980162d3a04bc00b1381024e00586ec8123002c3da406580161f02031c00b10010156005889680a3002c3cf4041801622ba01dc4f900c100b6005893080330f04018400b807600b40058019015e025c01d800b003209447cc82bf0b960b5442189cb19620a5c2b280651eed00ee04b800b003203ec3848665033e00ec0208181017e098c057806110b60142020c0190152002c05780fb0e0e389c07980011bfe03fc018403b8016006405780fb0e121c440cf80a90aea22b401d80411272229c0308811127500ee45689e107a6251a005c0c9003202a406e801b0b9a002c07d87130d021c4436987071c4e1c24355866502d600040308031084e28843d4833f00760d041a1805501a203fc292809311ae1e24499891d049a0244420847b05960b3403140ff912a226444782611125037600c801b0192012c444852511f10326054800b0192000411140c98032012c0cf402d80320f046538d58803302a40b58019005a24a40f880c8805b02a400c89290032249400c8919003200b40b58ec90e0e389c38580dd058209440008031021a370a06ec16b019300645548001096901665eb8030803315d402c80c901f61c24355806101ba0064054800110b600c452780ff0a4623e207fcf7d14f21a7200cccf10031037604380198032225402c80c901f61c2436d8725095e07ea05ec45b006102d63a1803081633854458408f86ee0dfc5ef81c317f101a62cc850f14ce06842fc8537046209d408c812b0236118a033c2db178d013607f80610a0e0cfc0d7864b016a010c0c38067009a051406e40678242047c66a404d830e12bc0308507067e010c5e5836d1ad20df46b680b1074631140348067137603fc05a80bd19aa11ac25e8c7d011e0fac02683ab065a35aa05ec18700862f2c1b68d6906fa35b403489bb017a31f43e88607040a0ecc06ec5411ae502c60c3806100862f2c1b68d6906fa35b4034806700d626ec07f850706c60d840588cd5017a31f406e811f824a048c08f8d6f1aca342c0408eaf050e308c32640dd841618243e883a3188902c6021836d1376061c6b48b13067e048420083fd029202c405980dd18f905262bb820d00c6092c24f8cbc828b085c11081ce81ff0184283833f035e1c2407f8043030e05240a2806b08162ecc0a6877a82930db40308507067e06bc38480ff016a010c0c3882f02922ecc68c8d1b0b6a0df468f4149816a05240308507067e06bc38480ff105e0536009815a8293010c21f843907ca055409bc5af0b6a02842a38a67026a193205ac187008601842838d7117aa01ac0a48d81016a348c21f843907322e9c0e483111b06095c09b8870816b061c0308507029236040218bd500d612bc1d18c470d7a10e464183cd0e9202cc05a8cd9173234320a4c04300c2141c0c3836d1a7d05066ed8dd708923442055c7a316f5000e00180aa8277000c0a041398006178a09ac0030d4504c6001873a8257000c2264129800606b2093c003140d046e00185948233000c6c6405d80060172089c00304b5044600183d08217000c0b8410380060cda07cc003066103de001816c81bf000c2eb40cf800615c2065c2710225031e32a80ef078a0fca060c0610466079a05dc46f0061025e04b801b02d602ec030885b018e0d0c19f8001018216b2063c097003605ac05d80a900c2216c49585a70e1e1ba406388ad115622c426f889a818f216c0b580a91256169c38786e9018e216c0b580a91256169c3848665033e0e5c14582e10a4a230a063c8951132224c26f888281831c2435586650e16216c2ba80310e6223cc11b80c10a4a024c456824b13e90306054899f12d102ee04b81ed0036025e02c802c80df000c19d8e50805b01bc01688be80df0164030841b012e01640378928812f000402c8f6501761c1c35a80311206101441440958006400a046c37306de213a03ec42f00c101261a38060808f000c7ac4031921a0124412814b008e0024487803102b60184217850700d601cc21940498062233a023c91500622ca400580fb0e12012400d819102ce100c023869d12261494446404b803607b2023c19f06aa011c276804b00f9012601888a5009202342e68094811b100c018800b01f61c24594869d121e148c489408780061d92018c031121901960b487a1136500c6018891500de245c032808d010e00c448a80fb0e221b4c037891702b20b1467f814908621252046c0870062245407d87071c4e01bc48b841f011a1e6c489863d122102566b1890e80632294043829900121ee4241806100622094487806b030e30347598d6e810f01e448a808700b2243a043c079122a01bc48b85850b82021c057806102d602540b588bb14022534502842d093102564e681811119021e03c89c900b22714057893d132a12344d888a700de245c2e0858b02d604a429288ac80f3004c246843880cb1764018405f83062be2024c5a5012e02ec016c2650015000e0398002803b23cc57788a68007387400181a715d5000e0168003034e0db45a14003805a01841c281a716a6150400181a70b0215fc2e889e30aba158478c801d0c4100b60248061034e00b2024c57d0b0201942c0857f0ba2278c030837f0346000c2e8856116a60e6431085410aba007602f818d0dad000e2e8857f0aba15f42c08561018e018406581a70006))) (q (ReplayFast.packedGroup 6 0x2af40708ad110f2052c23c806b002201cc7898c0c802301cc5dc4007800e2bf4054800901e234843e580e70012001c07887cb002202a46908a1c800f01cc054800300aa0314004802114e61e4c1f583e90e0a06d41b98039015e0014040813f037a001c0604021815203143e980b7000603143e988190012003c054840b00da2c643ee81b700a61ef4047820f15aa04f43c581870041015621c8003821e01cc08e800b06e2015406e8567023e0e841cc8621017a000c06c8c0d00e23792001c00b023a0dc402a83a101ba159c1d181010012000c02381928007032c08f864d1f8a000c0b08075013a252c1648974823b002c08e810f8a8e043a08ec0dd020201cc57387bd145501b608e81b480ab0154603806d1ba9015602a8071180900de2bc857b114100be0048193001e012c017803681b311d44e140a78016023203cc079014d01ee03c807a812701e406c400181260002010c021000104de09b8000828b10cc0004141832e000204dc0790135015e03c8056827f01e446a413d80f213ba098c7b7000104ae1468000825301e4445412580f228ea091c0791061048603c88da823f38d4000411b80f2274208cc6950001045e378800082230f74000410f8b7e0002086c5b7000104262d880008203167400040ff8b36000207dc079119503e603c88d281ef01e451640f380f2054a076c079109503ae03c88d681c301e451940dd8b76000206bc07912a9035603c8a3481a32a7423b8a8c819b01e414d40cb80f22332062c07902b502c603c889c80b3017403e88f2808301e400080230032002402c83ed00fe0db4064870502b620c402080b10189016603c815b1062032406580590f26390c01cc0010816006c27a85b5007210cc0308d368197000403c80c91062056c205801900460db4062859b00ee02c628780130162348a062c0c500262f0c0658d46818b031400040cb80d62362062c03909ea031446c408d88e20232020c0cb10da010443b40cb80a201f454a40c9808600fc02c40c580d610ca05fc19b000102de4158004815f0dc405740b3809206fa057cd691ace01845e540ad80ce1f9203cc079000102a6533800081030204000408981120502053c2c10429028e06981090645012e0258ab710ed012e23e804a813b300c6e8807100da373c1b78dcc812f143c000409580d6301a047cc031aca071c6d9407b919601ec410408982020184047404b88ee219201bcd7b1afe01c40398bd2804f00dc2fa400b9cd20002004c0090003000402580a88003003c04b808901ba000400580af017e009a048c0190121022e2bd80b702461c0c32f84e103de07cc06a821b014e022c16986730c0d023e6f28d1308923782041c0670c2100de03e893e802f03e450c4013811e005c00983e70129005e04784f501060db434a8357002e02740498037069e044408a802a806f020c01b808e813b023c04184f50b3616dc1b68a6707d61a541ab809d0536005c27a80cb022204c407680cc813b023c041836d002e024e37880a28123008c05e408f86aa0226033800a810702041aa82fc810301a40338009124501fe00c802307dd01861bc806080e30df4030406d87060182035c06b00c101a6280806080cf141c0304063870a018202ec42900c101561ba806080a31074030404f86ca0182020c41500c100c62308030807b045c018402d872a00c2011c46d0061000e58c823100050006000809280432ebc6b48c7d19aa34646b783b101660ffc109400f800200f44f4800f0046059c0278b1902fd003e010800f09ea010404e859903da00b2020c03d0bd100b601680930081013e010875505b60afc0008ba7013a03ac35c404180a2002a010c0210b320372010ca75004200f410085e8807b150400740399a7216d46a2401b81ae0182007c167001e008c558400f80720b045d3800f05de00e4023839b0632006c16080a10132008c04e85e90bd614a42a28a2916fa0ae42b781d5074a0e8442e806106e20cf40bd805d00d2018c06240398072003c02082ef007a01542ea806701320284514810f1e9a3a740ca80c30f9e013c1d440678bd602740f68193021d015605080671e9a043a020c00f05de15142f68099038a15a40508a29057a1e6402b403d801e0bbc050803d00821c3409e8481159601c402185d516b1010601180c9005a000403080930072002c27c804112820152033c2ef01422b2c09f8b64801f003c29d82ed0bda01960008484801f003c051406380c61baa028c0bf13e1003e0108ebf001d008603682c11fc9003e041808100ce0384123800f0042043c0bd8199001207b40168051012201940cf85c30a4a02da03bc0f7015901a6406869a80c7023c34d402380c606c4800806900fe03440118ba700ed008e2ea81ff1bfe30bc011848480ff17e416d85f90452018e03f85f9036214dc2a484f50a1e142c619800b005a170c291849d00c62e9c104819f017e0be2031c5370a92143c285800b036200b424e85c309ea175429e80a300c6278c7e48fd304ce00c4028846702f901fe2fc81b10a6e01fc5408ea301e60224051839d05c608c4116829d054600b2079c07f0bf2308c80040eb825217a206eccf100ee034664380a980c2034422080eb00e602a406d806b16fd002e005892680ef002c03b40d1801620ba064c00b125902fe005898a815f) (q (ReplayFast.packedGroup 6 0x4c0cf800511f229e42918082800b004c000819f00ce00144198ed0800f0004009857b01f603e40c3800f009209fc0758523183a1b540964003800e000c00840078002001c004800f0026000c48c88f512520e344814007801220a4001c017001a000c2c680070002208402380bb11e601ec02c86cc800f005c003400d802e003c00640178002004c00b818709f6067c4f88ed0802f004c27d849b00921e7200ac3e10d560872009c013001222a2009c00100ce004c058881900d6005400c8939136a005c3f34019802a206403580b10092220403380ad002f1f5402f40158002019c04388a10092147c4564013800210e4005400d800223f2003c001000e2222002c06701650006002800108e2011c08d4005800202640028015001a03fc00b86f50f5e027c08987d90a920454067815d0f8900062388017000a0fcc00680ff002a010c0868233018a000408b8f0b008a1ce2002c03f002a003407f810d07d6004c1a180c507d208cc00d812900f2026c0c48005002e0b040378793001e030c0918621012211f40284013802a003407f810d07d2037a006c00d002e00fc021809e801b0dc400f800d001e250c06280151732006400e80131a9e012c0228084803f0dc4006800f1286031400a8019003a0e640098d4f1a921124684401d801a003c4a18009002a001409f812901b2013c01d8e0e8033003c004800d018a005401b801b027e00ec094400d801a005c0118019006200b40614019807a019200bc0c5002a159c08683e30032046400780730466002401a8036802b005401480a6802b031400a8a73003a094400b80251732195415e80a12029005e00f8015001e122400b83c513ce3b5c00e80210a8e0944026802908e20024023802f004e1eb401c8636802f0074539802b04a200a400b847102220fb425f800b0959007e00a8a73003a0944015802901420ba414b800b03650056026802908e201fc02a801f02662e6400a81f700a5007e062802908e20fd400e825100aa0ba4809871b003e03d402b807f009a016c0208143001200bc0fd8033020d016e00e82e9005613c40a34055805211c41f783c500fe003c02680ef01e607dc4a18053808e00ba00fc04d0052007c04c80ef01ca03cc0fb873880a335dc5e980611af50136014805a801b0034048404580520fac00980fc806f250c00d800501b2383c7038061187500d603980130036019c0944021804600640148bff00fe33e405a40038042000c0158029017d0086010852b000600d401b804500e600240c988ad00d62f3402840458012176c01b852b115a00d40108003005613d42c685c100d601440c38045024a035c0e8861104a220740ce84db020a1adc14b855901c60132028c06b032622b4014898900a606042388151153201445e8404580d622b40748894806f14ac41640358a5620b4267802100e601ac01a80371f8a2b0201ac003005214ac01a84db009e2f9403e8a90806b000c01484cf03ae14ac03e805115210086001852b0a5200e4010804508e2011c00180290a5214ac1628039004201142388151099e023400488ad032600d403580550bbe06044c44055978a136c5e74045805613d4022405380d600a453e898900ba034c0c08c7f007e2f4201ac0ed006a21ea022c009115a011443d885f00923b4c5e0404580d601cc45684cf01b63b44055810306e500d60ed883880070074080810d001214ac2678529115a01a4001806b10f6061c1b88869009e35f40228052800714a42958003003a133c0398069115a00241b88c2d006a013c01b80391f8a2a640748ac112e1014e0048193014a037a001c52b01da032c0278069099e01ac028837100e6000a026c4090195000e0a08002808309ec001403984ea000a01bc271000500ae084800280533b64001402584ee000a010c26f000500760668002800f001c06d819f018a002401081e3013607ec00e402183c6064c0fd8c6a803b03140f1819315f631ac094852709c1004600480f8800f024c01b823d1da6170c2928007103206040cf801d0bee1a7433e8edd00f6022c05c8120800f3b4c29285c3006e067c4ee812e8007003c0548002800b04844804003800e04040018439002200841f280050132028409a834f06ae00ac12a8292800b00140038021000610e41f2810100e612bc1f3807700521af407980250fa500a60268818804b001c08081388043000c1b88073087200945cc81d3016a0224010839b018d0086003807300060dc401281d3173210e405a8089004204c400284af02020e6c03b8136804b001c080802104a2049a010c011000e000c1b8807308720f0c00c813b128606cc01087b08023001c001837100e610e408080250052094c545810b03560f8c1f2801901be250c010812b05520042010cb99002314bc044400580120084008886710fa21cc0278479000a0dc46f24005800610e4003810112862b541b880190046032409a8077180e407c002401180a62a7406a89210296000c21c806b002200e406c804080233c4c0084053800610e40108055019603dc035804f08f2014c4a183710192301a02ac0030872001c080805512862b5400c81351cfe28ba02ac00308720084205803900aa2a34068806900d6052c06480c50289015602780d901220324199809480a701cc606403980e601ac6064021920a) (ReplayFast.packedGroup 1 0x1200040028919033e000c4918097018a001c00988f50016401441480db0252028c63b80630029002e205805d001621e2002c001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23834 : (runProg 6 (evenMask 217) (s23834,get4 s23834 0) p23834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h64 h76 h78 h84 h90 h93 h102 h104 h107 h117 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23834 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4668 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R Z5481 u112 112),Z1114,Z1114⟩,⟨Z2209,Z6837,Z2209,Z2209⟩,⟨Z3353,Z7812,Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1378,Z5778,Z1378,Z1378⟩,⟨Z2443,Z7092,Z2443,Z2443⟩,Z3619⟩,⟨⟨Z555,(R (R (R (R Z5022 u14 14) u78 78) u107 107) u112 112),Z555,Z555⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6138,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2676 20),Z7270,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3837⟩,⟨⟨(R u20 Z875 20),(R (R Z5294 u112 112) u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1832,Z6745,Z1832,Z1832⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7562,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4099 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4741 u14 14) u76 76) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1148 7),(R Z5592 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2253,Z6859,Z2253,Z2253⟩,Z3415⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5810 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2518 57),Z7121,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3665⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5041 u14 14) u78 78) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z6410 u28 28),Z1659,Z1659⟩,⟨Z2745,Z7408,Z2745,Z2745⟩,Z3877⟩,⟨⟨(R u20 Z919 20),(R (R Z5353 u90 90) u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6762,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u121 Z3057 121),Z7608,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4797 u76 76) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 Z1212 120),(R Z5670 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6899,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3469⟩,⟨⟨(R u65 Z421 65),(R (R Z4961 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5842 u112 112),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2590,Z7180,Z2590,Z2590⟩,Z3735⟩,⟨⟨(R u71 Z748 71),(R Z5202 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1714,Z6602,Z1714,Z1714⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7461,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u20 Z976 20),(R (R Z5389 u90 90) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2115 121),Z6790,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7708,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1312 u28 28),(R (R Z5704 u100 100) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2346 u125 125),Z7045,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3534⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z4994 u14 14) u78 78) u100 100),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1586,Z5982,Z1586,Z1586⟩,⟨Z2637,Z7223,Z2637,Z2637⟩,Z3783⟩,⟨⟨(R u1 Z819 1),(R Z5256 u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1767,Z6719,Z1767,Z1767⟩,⟨(R u121 Z2952 121),Z7518,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4062 u14 14) u78 78)⟩,⟨⟨(R Z1072 u117 117),(R (R Z5414 u90 90) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2162,Z6811,Z2162,Z2162⟩,⟨(R Z3234 u64 64),(R Z7748 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4592 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1126 u118 118),(R Z5488 u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2215,(R Z6842 u28 28),Z2215,Z2215⟩,⟨Z3373,Z7827,Z3373,Z3373⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4927 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1385,(R (R Z5792 u107 107) u117 117),Z1385,Z1385⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),(R Z7097 u28 28),(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,Z3637⟩,⟨⟨Z564,(R (R (R Z5027 u14 14) u78 78) u107 107),Z564,Z564⟩,⟨Z1637,Z6202,Z1637,Z1637⟩,⟨(R u20 Z2686 20),Z7305,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3859⟩,⟨⟨Z882,(R Z5299 u117 117),Z882,Z882⟩,⟨Z1842,Z6749,Z1842,Z1842⟩,⟨(R u57 Z3021 57),Z7581,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4105 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4745 u14 14) u76 76) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),Z5611,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2257,Z6865,Z2257,Z2257⟩,Z3424⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4946 u14 14) u78 78) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1476 93),(R Z5818 u112 112),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u121 Z2547 121),Z7127,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩,⟨⟨(R u7 Z719 7),(R (R Z5046 u14 14) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),Z6442,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2825,(R Z7413 u28 28),Z2825,Z2825⟩,Z3881⟩,⟨⟨Z943,(R (R Z5357 u90 90) u100 100),Z943,Z943⟩,⟨(R (R u102 Z1975 102) u118 118),Z6768,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7616,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4832 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R (R Z5675 u100 100) u107 107),Z1235,Z1235⟩,⟨Z2310,(R Z6961 u28 28),Z2310,Z2310⟩,Z3505⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4979 u14 14) u78 78) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1560,(R (R Z5849 u112 112) u117 117),Z1560,Z1560⟩,⟨(R Z2608 u118 118),Z7194,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3756⟩,⟨⟨Z758,Z5212,Z758,Z758⟩,⟨(R Z1734 u38 38),Z6646,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7477,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u20 Z983 20),(R Z5395 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 Z2128 121),Z6795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3182 62),Z7716,(R u62 Z3182 62),(R u62 Z3182 62)⟩,Z4446⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1358,(R Z5759 u107 107),Z1358,Z1358⟩,⟨(R u62 Z2354 62),Z7055,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3568⟩,⟨⟨Z515,(R (R (R (R Z4998 u14 14) u78 78) u100 100) u117 117),Z515,Z515⟩,⟨(R u93 Z1591 93),Z5998,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2649,Z7241,Z2649,Z2649⟩,Z3789⟩,⟨⟨(R u65 Z843 65),Z5276,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z6727,Z1788,Z1788⟩,⟨(R u121 Z2957 121),(R Z7524 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4074 u14 14) u78 78) u100 100)⟩,⟨⟨Z1082,(R Z5448 u100 100),Z1082,Z1082⟩,⟨Z2175,Z6816,Z2175,Z2175⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7753 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4716 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),Z5494,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,(R Z6847 u28 28),Z2245,Z2245⟩,⟨Z3380,Z7838,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4931 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1390,(R (R (R Z5798 u107 107) u112 112) u117 117),Z1390,Z1390⟩,⟨(R (R Z2475 u40 40) u64 64),Z7103,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3645⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z5031 u14 14) u78 78),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1644,(R Z6362 u28 28),Z1644,Z1644⟩,⟨(R u120 Z2703 120),(R Z7354 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3863⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5315 u90 90) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),Z6753,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3031 57),(R Z7589 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4750 u14 14) u76 76) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),(R Z5637 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2261,Z6870,Z2261,Z2261⟩,Z3430⟩,⟨⟨Z387,(R (R (R Z4951 u14 14) u78 78) u90 90),Z387,Z387⟩,⟨(R u93 Z1487 93),Z5826,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2570,Z7154,Z2570,Z2570⟩,Z3713⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z6486,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2849 u56 56),Z7421,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z5374 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1995 7),Z6776,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3106,(R Z7650 u28 28),Z3106,Z3106⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4842 u76 76) u100 100) u112 112),Z87,Z87⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5688 u100 100) u112 112),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2319,(R Z6982 u28 28),Z2319,Z2319⟩,Z3515⟩,⟨⟨Z450,(R (R (R Z4984 u14 14) u78 78) u112 112),Z450,Z450⟩,⟨(R Z1577 u29 29),Z5856,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2616,Z7202,Z2616,Z2616⟩,Z3760⟩,⟨⟨(R Z780 u14 14),Z5217,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u102 Z1744 102),Z6690,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2941 57),Z7490,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4042 u76 76)⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R (R Z5401 u90 90) u112 112),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2141,Z6802,Z2141,Z2141⟩,⟨(R u126 Z3205 126),(R Z7737 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4882 u76 76),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1369,Z5766,Z1369,Z1369⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7075,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3574⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5013 u14 14) u78 78),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1597,Z6050,Z1597,Z1597⟩,⟨Z2663,(R Z7249 u28 28),Z2663,Z2663⟩,Z3806⟩,⟨⟨(R u65 Z851 65),(R (R Z5281 u107 107) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6733,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7529 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨(R Z1101 u30 30),Z5467,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2186,Z6822,Z2186,Z2186⟩,⟨Z3321,(R Z7765 u28 28),Z3321,Z3321⟩,(R Z4620 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1141 7),(R Z5504 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2249,Z6852,Z2249,Z2249⟩,Z3386⟩,⟨⟨(R u71 Z324 71),(R (R Z4936 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1427,(R (R Z5803 u107 107) u117 117),Z1427,Z1427⟩,⟨Z2507,Z7107,Z2507,Z2507⟩,Z3653⟩,⟨⟨(R u93 Z644 93),(R (R (R Z5036 u14 14) u78 78) u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1655 u128 128),Z6378,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2735,(R Z7401 u28 28),Z2735,Z2735⟩,Z3873⟩,⟨⟨(R Z915 u90 90),(R Z5321 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6757,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z3045 121),(R Z7594 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4780 u76 76) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,(R (R Z5663 u100 100) u107 107),Z1182,Z1182⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z6880,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,Z3445⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4957 u14 14) u78 78) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5834 u117 117),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2584,Z7168,Z2584,Z2584⟩,Z3719⟩,⟨⟨(R u71 Z740 71),(R Z5198 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z6526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2858 120),(R Z7446 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R (R Z3976 u14 14) u76 76) u78 78)⟩,⟨⟨Z969,(R (R Z5382 u90 90) u107 107),Z969,Z969⟩,⟨(R u57 Z2086 57),(R Z6783 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3119 u128 128),(R Z7693 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4848 u76 76) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5696 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2336,Z7032,Z2336,Z2336⟩,Z3525⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4989 u14 14) u78 78),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1582 93),Z5958,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2630,Z7213,Z2630,Z2630⟩,Z3775⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z5250 u100 100),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨(R u102 Z1757 102),Z6714,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u57 Z2947 57),Z7499,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨Z1046,(R Z5406 u90 90),Z1046,Z1046⟩,⟨Z2157,Z6807,Z2157,Z2157⟩,⟨Z3211,(R Z7744 u28 28),Z3211,Z3211⟩,(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1374,(R Z5773 u112 112),Z1374,Z1374⟩,⟨Z2407,Z7082,Z2407,Z2407⟩,Z3612⟩,⟨⟨Z548,(R (R (R Z5017 u14 14) u78 78) u117 117),Z548,Z548⟩,⟨Z1614,Z6114,Z1614,Z1614⟩,⟨Z2669,(R Z7255 u28 28),Z2669,Z2669⟩,Z3825⟩,⟨⟨Z859,Z5286,Z859,Z859⟩,⟨Z1822,(R Z6738 u28 28),Z1822,Z1822⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7548,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4091 u14 14) u78 78)⟩,⟨⟨Z1107,(R (R Z5474 u107 107) u112 112),Z1107,Z1107⟩,⟨Z2196,Z6831,Z2196,Z2196⟩,⟨Z3337,Z7778,Z3337,Z3337⟩,(R Z4650 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4671 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1116,Z5482,Z1116,Z1116⟩,⟨Z2210,(R Z6839 u28 28),Z2210,Z2210⟩,⟨Z3355,Z7813,Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4922 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1379,(R Z5785 u117 117),Z1379,Z1379⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),Z7093,(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z3620⟩,⟨⟨Z557,(R (R (R Z5023 u14 14) u78 78) u107 107),Z557,Z557⟩,⟨Z1633,Z6142,Z1633,Z1633⟩,⟨Z2680,Z7287,Z2680,Z2680⟩,Z3840⟩,⟨⟨(R u20 Z877 20),(R Z5296 u112 112),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1833,Z6746,Z1833,Z1833⟩,⟨Z3018,Z7564,Z3018,Z3018⟩,(R (R Z4100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1149 7),(R Z5593 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,Z6860,Z2254,Z2254⟩,Z3417⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R (R Z4943 u14 14) u78 78) u90 90) u107 107),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5813 u107 107) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2535 121),Z7122,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3666⟩,⟨⟨(R u7 Z713 7),(R (R Z5042 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z6411 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2777 62),Z7409,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3878⟩,⟨⟨(R u20 Z922 20),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6763,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z3059 121),Z7610,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4800 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 Z1217 120),(R Z5671 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2295,Z6909,Z2295,Z2295⟩,Z3470⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R (R Z5843 u112 112) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2596,Z7185,Z2596,Z2596⟩,Z3737⟩,⟨⟨(R u71 Z749 71),(R (R Z5204 u90 90) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1715,Z6614,Z1715,Z1715⟩,⟨(R u120 Z2911 120),Z7466,(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u20 Z977 20),(R (R Z5390 u90 90) u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 Z2117 121),Z6791,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7710,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4367⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4868 u76 76) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5753 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),Z7046,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3563⟩,⟨⟨Z493,(R (R (R (R Z4995 u14 14) u78 78) u100 100) u112 112),Z493,Z493⟩,⟨Z1588,Z5986,Z1588,Z1588⟩,⟨Z2639,Z7224,Z2639,Z2639⟩,Z3784⟩,⟨⟨(R u1 Z823 1),Z5271,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,Z6720,Z1770,Z1770⟩,⟨(R u121 Z2953 121),Z7520,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4063 u14 14) u78 78)⟩,⟨⟨Z1076,(R Z5444 u100 100),Z1076,Z1076⟩,⟨Z2163,Z6812,Z2163,Z2163⟩,⟨Z3254,(R Z7750 u28 28),Z3254,Z3254⟩,(R (R Z4594 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4696 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1127 u118 118),(R Z5489 u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2242,(R Z6844 u28 28),Z2242,Z2242⟩,⟨Z3375,Z7828,Z3375,Z3375⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z4928 u14 14) u78 78) u107 107),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1386,(R Z5794 u107 107),Z1386,Z1386⟩,⟨(R (R Z2453 u103 103) u107 107),Z7099,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,Z3641⟩,⟨⟨(R Z572 u28 28),(R (R (R Z5028 u14 14) u78 78) u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1638,Z6350,Z1638,Z1638⟩,⟨(R u120 Z2693 120),(R Z7310 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3860⟩,⟨⟨Z884,Z5301,Z884,Z884⟩,⟨(R Z1844 u40 40),Z6750,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z3022 57),Z7584,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4106 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4746 u14 14) u76 76) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1167 71),(R (R Z5618 u107 107) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,Z6866,Z2258,Z2258⟩,Z3425⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1478 93),(R (R Z5819 u112 112) u117 117),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u121 Z2548 121),(R Z7133 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z6446,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2836,Z7416,Z2836,Z2836⟩,Z3882⟩,⟨⟨Z954,(R (R Z5358 u90 90) u100 100),Z954,Z954⟩,⟨(R u7 Z1990 7),(R Z6769 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7627,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4834 u76 76) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1239 57),(R (R Z5678 u100 100) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,Z6965,Z2313,Z2313⟩,Z3509⟩,⟨⟨(R u65 Z431 65),(R (R Z4981 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1562,(R Z5852 u112 112),Z1562,Z1562⟩,⟨(R Z2611 u118 118),Z7198,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3757⟩,⟨⟨Z777,(R Z5213 u107 107),Z777,Z777⟩,⟨(R Z1735 u38 38),Z6650,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2938 57),Z7483,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u20 Z986 20),(R Z5396 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2131 u107 107),(R Z6796 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3189 62),Z7727,(R u62 Z3189 62),(R u62 Z3189 62)⟩,Z4450⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4874 u76 76) u107 107),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1363 u28 28),(R Z5760 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2360 62),Z7068,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3569⟩,⟨⟨Z518,(R (R (R Z5000 u14 14) u78 78) u100 100),Z518,Z518⟩,⟨(R u93 Z1592 93),Z6014,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2660,Z7244,Z2660,Z2660⟩,Z3801⟩,⟨⟨(R u65 Z845 65),(R (R Z5278 u107 107) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,Z6728,Z1791,Z1791⟩,⟨(R u121 Z2961 121),(R Z7525 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4075 u14 14) u78 78) u100 100)⟩,⟨⟨Z1083,(R Z5452 u100 100),Z1083,Z1083⟩,⟨Z2177,Z6817,Z2177,Z2177⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7757 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R Z4604 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4719 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R Z5495 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,Z6848,Z2246,Z2246⟩,⟨Z3382,Z7849,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4932 u14 14) u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1391,(R (R Z5800 u107 107) u112 112),Z1391,Z1391⟩,⟨(R Z2477 u64 64),Z7104,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3647⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5032 u14 14) u78 78) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1646,(R Z6363 u28 28),Z1646,Z1646⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7355 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3864⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5317 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1897,(R Z6754 u28 28),Z1897,Z1897⟩,⟨(R u57 Z3032 57),(R Z7590 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4768 u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1174 71),Z5638,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2262,Z6871,Z2262,Z2262⟩,Z3433⟩,⟨⟨(R u1 Z389 1),(R (R Z4953 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1490 93),Z5827,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2576,Z7156,Z2576,Z2576⟩,Z3715⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z6502,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2850 u56 56),Z7437,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z3898 u14 14) u78 78)⟩,⟨⟨(R Z966 u84 84),(R (R Z5375 u90 90) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),Z6779,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3107,(R Z7688 u28 28),Z3107,Z3107⟩,(R Z4296 u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z4843 u76 76) u100 100),Z88,Z88⟩,⟨(R u121 Z1276 121),(R (R Z5691 u100 100) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,(R Z6999 u28 28),Z2320,Z2320⟩,Z3521⟩,⟨⟨Z456,(R (R Z4985 u14 14) u78 78),Z456,Z456⟩,⟨(R Z1579 u29 29),(R Z5858 u117 117),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2619,Z7204,Z2619,Z2619⟩,Z3762⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),(R Z5218 u117 117),(R (R (R Z805 u72 72) u76 76) u78 78),(R (R (R Z805 u72 72) u76 76) u78 78)⟩,⟨Z1746,Z6694,Z1746,Z1746⟩,⟨(R u57 Z2944 57),(R Z7491 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4046 u76 76)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z5402 u90 90) u112 112),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2143,Z6803,Z2143,Z2143⟩,⟨(R u126 Z3206 126),(R Z7739 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z4883 u76 76) u112 112),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1370,(R Z5768 u112 112),Z1370,Z1370⟩,⟨Z2401,Z7078,Z2401,Z2401⟩,Z3606⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z5014 u14 14) u78 78) u112 112),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1598,Z6066,Z1598,Z1598⟩,⟨Z2664,(R Z7250 u28 28),Z2664,Z2664⟩,Z3809⟩,⟨⟨(R u65 Z853 65),(R Z5283 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6734,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2965,(R Z7530 u28 28),Z2965,Z2965⟩,(R (R Z4084 u14 14) u78 78)⟩,⟨⟨(R Z1102 u30 30),Z5468,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2187,Z6826,Z2187,Z2187⟩,⟨Z3323,(R Z7768 u28 28),Z3323,Z3323⟩,Z4627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4736 u14 14) u76 76) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1143 7),(R Z5505 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,Z6853,Z2250,Z2250⟩,Z3388⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5805 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z7116,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3656⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5037 u14 14) u78 78) u112 112),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1656 u128 128),Z6394,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2740,Z7404,Z2740,Z2740⟩,Z3874⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6758,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u121 Z3046 121),(R Z7595 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4782 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1187 20),(R (R Z5665 u100 100) u112 112),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6881,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3446⟩,⟨⟨(R u1 Z402 1),(R (R Z4958 u14 14) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5837,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2585,Z7170,Z2585,Z2585⟩,Z3722⟩,⟨⟨(R u71 Z742 71),(R (R Z5199 u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R Z6554 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2860 120),(R Z7449 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u20 Z971 20),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2089 57),Z6785,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3120 u128 128),(R Z7695 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4859 u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1296,(R Z5697 u100 100),Z1296,Z1296⟩,⟨(R Z2342 u125 125),Z7038,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3527⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4990 u14 14) u78 78),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1583 93),Z5962,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2632,Z7216,Z2632,Z2632⟩,Z3776⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R Z5251 u100 100) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨Z1758,Z6715,Z1758,Z1758⟩,⟨(R u57 Z2948 57),(R Z7502 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨(R u93 Z1051 93),(R Z5407 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2159,(R Z6808 u28 28),Z2159,Z2159⟩,⟨Z3231,(R Z7745 u28 28),Z3231,Z3231⟩,Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4890 u76 76) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1375,Z5774,Z1375,Z1375⟩,⟨Z2409,Z7084,Z2409,Z2409⟩,Z3613⟩,⟨⟨Z550,(R (R Z5019 u14 14) u78 78),Z550,Z550⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6115,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2670 20),Z7262,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3830⟩,⟨⟨Z864,Z5291,Z864,Z864⟩,⟨Z1826,Z6741,Z1826,Z1826⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7549,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4094 u14 14) u78 78) u112 112)⟩,⟨⟨Z1108,(R Z5475 u107 107),Z1108,Z1108⟩,⟨Z2198,Z6832,Z2198,Z2198⟩,⟨Z3341,Z7792,Z3341,Z3341⟩,(R Z4651 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4674,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1124 u118 118),(R Z5484 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2212,(R Z6840 u28 28),Z2212,Z2212⟩,⟨Z3359,Z7814,Z3359,Z3359⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4924 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1381,(R Z5790 u107 107),Z1381,Z1381⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z7095,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3633⟩,⟨⟨Z559,(R (R (R Z5024 u14 14) u78 78) u107 107),Z559,Z559⟩,⟨Z1634,Z6158,Z1634,Z1634⟩,⟨(R u20 Z2681 20),Z7288,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3854⟩,⟨⟨(R u20 Z878 20),(R Z5297 u112 112),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1834,Z6747,Z1834,Z1834⟩,⟨(R u57 Z3019 57),(R Z7568 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4103 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4743 u14 14) u76 76) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),(R (R Z5594 u100 100) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2255,Z6861,Z2255,Z2255⟩,Z3420⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5816 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2541 121),Z7124,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3668⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5043 u14 14) u78 78) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z6422,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2781 62),Z7410,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3879⟩,⟨⟨(R u20 Z926 20),(R (R Z5355 u90 90) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6766,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3071,Z7614,Z3071,Z3071⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4807 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1223 120),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2304,(R Z6949 u28 28),Z2304,Z2304⟩,Z3471⟩,⟨⟨(R u65 Z424 65),(R (R Z4964 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z5845 u112 112),Z1553,Z1553⟩,⟨Z2602,Z7188,Z2602,Z2602⟩,Z3739⟩,⟨⟨(R u71 Z751 71),(R Z5206 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,Z6622,Z1720,Z1720⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7470,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨(R u20 Z980 20),(R Z5391 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2119 121),Z6793,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7714,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4869 u76 76) u107 107) u112 112),Z141,Z141⟩,⟨Z1341,(R (R Z5754 u107 107) u112 112),Z1341,Z1341⟩,⟨Z2348,Z7049,Z2348,Z2348⟩,Z3564⟩,⟨⟨Z503,(R (R (R Z4996 u14 14) u78 78) u100 100),Z503,Z503⟩,⟨Z1589,(R Z5990 u28 28),Z1589,Z1589⟩,⟨Z2645,Z7225,Z2645,Z2645⟩,Z3786⟩,⟨⟨(R u1 Z828 1),Z5272,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1773,(R Z6721 u28 28),Z1773,Z1773⟩,⟨(R u121 Z2955 121),(R Z7522 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4070 u14 14) u78 78)⟩,⟨⟨Z1077,(R (R Z5445 u100 100) u107 107),Z1077,Z1077⟩,⟨Z2164,Z6814,Z2164,Z2164⟩,⟨Z3257,(R Z7751 u28 28),Z3257,Z3257⟩,(R (R Z4596 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4702,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1128 u118 118),(R (R Z5490 u112 112) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2243,(R Z6845 u28 28),Z2243,Z2243⟩,⟨Z3376,Z7829,Z3376,Z3376⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4929 u14 14) u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1388,(R (R Z5796 u107 107) u112 112),Z1388,Z1388⟩,⟨Z2458,Z7100,Z2458,Z2458⟩,Z3642⟩,⟨⟨Z599,(R (R (R Z5029 u14 14) u78 78) u112 112),Z599,Z599⟩,⟨Z1640,Z6354,Z1640,Z1640⟩,⟨Z2694,Z7318,Z2694,Z2694⟩,Z3861⟩,⟨⟨Z897,Z5302,Z897,Z897⟩,⟨Z1871,Z6751,Z1871,Z1871⟩,⟨(R u57 Z3029 57),Z7586,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4107 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4747 u14 14) u76 76) u78 78) u117 117),Z35,Z35⟩,⟨(R u71 Z1169 71),(R Z5632 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2259,Z6867,Z2259,Z2259⟩,Z3427⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1479 93),(R Z5821 u112 112),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R Z2556 u117 117),Z7145,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3710⟩,⟨⟨(R u7 Z722 7),(R (R Z5049 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z6462,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2838,Z7419,Z2838,Z2838⟩,Z3883⟩,⟨⟨Z958,(R (R Z5361 u90 90) u100 100),Z958,Z958⟩,⟨(R u7 Z1992 7),Z6770,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7628,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4286 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4839 u76 76) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1244 57),(R (R Z5679 u100 100) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2316,(R Z6972 u28 28),Z2316,Z2316⟩,Z3510⟩,⟨⟨Z436,(R (R (R Z4982 u14 14) u78 78) u107 107),Z436,Z436⟩,⟨Z1563,(R Z5853 u117 117),Z1563,Z1563⟩,⟨(R Z2612 u118 118),Z7199,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3758⟩,⟨⟨Z778,Z5214,Z778,Z778⟩,⟨Z1736,Z6658,Z1736,Z1736⟩,⟨(R u57 Z2939 57),Z7484,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u20 Z989 20),(R (R Z5397 u90 90) u112 112),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2136,Z6797,Z2136,Z2136⟩,⟨(R u62 Z3191 62),(R Z7733 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨Z163,(R (R Z4875 u76 76) u107 107),Z163,Z163⟩,⟨(R Z1365 u28 28),(R Z5761 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),Z7069,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3570⟩,⟨⟨Z531,(R (R (R Z5001 u14 14) u78 78) u100 100),Z531,Z531⟩,⟨(R u93 Z1594 93),Z6022,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2661,Z7245,Z2661,Z2661⟩,Z3803⟩,⟨⟨(R u65 Z847 65),(R Z5279 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6731,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2962 121),(R Z7527 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4076 u14 14) u78 78) u100 100)⟩,⟨⟨Z1088,(R Z5453 u100 100),Z1088,Z1088⟩,⟨Z2183,Z6818,Z2183,Z2183⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7763 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R Z5499 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2247,Z6849,Z2247,Z2247⟩,⟨Z3384,Z7851,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1392,(R (R Z5801 u107 107) u112 112),Z1392,Z1392⟩,⟨(R (R Z2479 u40 40) u64 64),Z7105,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3649⟩,⟨⟨(R u93 Z637 93),(R (R Z5034 u14 14) u78 78),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1649,Z6370,Z1649,Z1649⟩,⟨Z2722,Z7367,Z2722,Z2722⟩,Z3866⟩,⟨⟨(R Z913 u84 84),(R Z5319 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1902 102),Z6755,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3033 57),(R Z7591 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4119 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4772 u76 76) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1175 71),Z5642,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2264,Z6878,Z2264,Z2264⟩,Z3441⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4954 u14 14) u78 78) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5831,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2581,Z7161,Z2581,Z2581⟩,Z3716⟩,⟨⟨(R u71 Z736 71),(R (R Z5056 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z6506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2851,Z7442,Z2851,Z2851⟩,(R (R (R Z3974 u14 14) u76 76) u78 78)⟩,⟨⟨(R Z967 u84 84),(R Z5377 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1997 7),Z6780,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3117,(R Z7689 u28 28),Z3117,Z3117⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4844 u76 76) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5692 u100 100) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,Z7023,Z2332,Z2332⟩,Z3522⟩,⟨⟨Z460,(R (R Z4986 u14 14) u78 78),Z460,Z460⟩,⟨(R u93 Z1580 93),(R Z5864 u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2620,(R Z7205 u28 28),Z2620,Z2620⟩,Z3763⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R Z5243 u117 117),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R u102 Z1755 102),Z6710,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u57 Z2945 57),Z7494,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4053 u14 14) u78 78)⟩,⟨⟨Z1023,(R Z5403 u90 90),Z1023,Z1023⟩,⟨Z2151,Z6804,Z2151,Z2151⟩,⟨(R u126 Z3209 126),(R Z7741 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z4887 u76 76) u112 112),Z194,Z194⟩,⟨Z1372,(R (R Z5770 u112 112) u117 117),Z1372,Z1372⟩,⟨Z2402,Z7079,Z2402,Z2402⟩,Z3610⟩,⟨⟨(R Z545 u107 107),(R (R Z5015 u14 14) u78 78),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1604,Z6086,Z1604,Z1604⟩,⟨Z2666,(R Z7253 u28 28),Z2666,Z2666⟩,Z3823⟩,⟨⟨(R u65 Z854 65),(R Z5284 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z6735,Z1820,Z1820⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7536,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4087 u14 14) u78 78) u107 107)⟩,⟨⟨Z1103,(R Z5469 u117 117),Z1103,Z1103⟩,⟨Z2188,(R Z6829 u28 28),Z2188,Z2188⟩,⟨Z3331,Z7769,Z3331,Z3331⟩,(R Z4635 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4738 u14 14) u76 76) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1145 7),(R Z5588 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2251,Z6856,Z2251,Z2251⟩,Z3390⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5806 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z7118 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨Z705,(R (R (R (R Z5038 u14 14) u78 78) u112 112) u117 117),Z705,Z705⟩,⟨(R Z1657 u128 128),Z6398,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2741,Z7405,Z2741,Z2741⟩,Z3875⟩,⟨⟨Z917,(R Z5325 u90 90),Z917,Z917⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6760,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z3048 121),(R Z7596 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1193 20),(R Z5666 u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6883,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3447⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4959 u14 14) u78 78) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5838 u112 112),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2586,Z7172,Z2586,Z2586⟩,Z3725⟩,⟨⟨(R u71 Z745 71),(R Z5200 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R Z6562 u28 28),Z1706,Z1706⟩,⟨Z2869,(R Z7450 u28 28),Z2869,Z2869⟩,(R Z3990 u76 76)⟩,⟨⟨(R u20 Z973 20),(R (R Z5384 u90 90) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u57 Z2093 57),Z6786,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3121,(R Z7696 u28 28),Z3121,Z3121⟩,Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4861 u76 76) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5700 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2344 u125 125),Z7040,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3528⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4992 u14 14) u78 78) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1584,Z5974,Z1584,Z1584⟩,⟨Z2634,(R Z7217 u28 28),Z2634,Z2634⟩,Z3778⟩,⟨⟨(R u1 Z814 1),(R Z5252 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u100 100),Z6717,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2949 121),(R Z7512 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨(R u93 Z1054 93),(R (R Z5408 u90 90) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2160,Z6809,Z2160,Z2160⟩,⟨(R Z3232 u64 64),(R Z7746 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4893 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1376,(R Z5775 u117 117),Z1376,Z1376⟩,⟨Z2413,(R Z7085 u28 28),Z2413,Z2413⟩,Z3615⟩,⟨⟨Z551,(R (R Z5020 u14 14) u78 78),Z551,Z551⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6118,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2674,Z7265,Z2674,Z2674⟩,Z3833⟩,⟨⟨(R u20 Z866 20),(R Z5292 u112 112),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1827,Z6742,Z1827,Z1827⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7550,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4095 u14 14) u78 78) u112 112)⟩,⟨⟨Z1110,(R Z5476 u107 107),Z1110,Z1110⟩,⟨Z2204,Z6835,Z2204,Z2204⟩,⟨Z3351,Z7799,Z3351,Z3351⟩,(R Z4654 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4676,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1125 u118 118),Z5486,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2213,(R Z6841 u28 28),Z2213,Z2213⟩,⟨Z3372,Z7815,Z3372,Z3372⟩⟩,⟨⟨Z247,(R (R (R Z4925 u14 14) u78 78) u100 100),Z247,Z247⟩,⟨Z1384,(R Z5791 u107 107),Z1384,Z1384⟩,⟨(R (R Z2451 u103 103) u112 112),Z7096,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3635⟩,⟨⟨Z561,(R (R (R (R Z5025 u14 14) u78 78) u107 107) u117 117),Z561,Z561⟩,⟨Z1635,Z6162,Z1635,Z1635⟩,⟨(R u20 Z2682 20),Z7290,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3858⟩,⟨⟨(R u20 Z879 20),Z5298,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1838,Z6748,Z1838,Z1838⟩,⟨(R u57 Z3020 57),(R Z7578 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4744 u14 14) u76 76) u78 78) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),(R Z5610 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,Z6863,Z2256,Z2256⟩,Z3422⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4945 u14 14) u78 78) u90 90) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1475 93),(R Z5817 u112 112),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u121 Z2542 121),Z7126,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩,⟨⟨(R u7 Z716 7),(R (R Z5045 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z6434,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2790 62),Z7412,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3880⟩,⟨⟨Z928,(R (R (R Z5356 u90 90) u100 100) u112 112),Z928,Z928⟩,⟨(R u102 Z1968 102),Z6767,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3092 u64 64),Z7615,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4828 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5674 u100 100) u107 107),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2306,Z6957,Z2306,Z2306⟩,Z3472⟩,⟨⟨(R u65 Z427 65),(R (R Z4965 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1558,(R Z5846 u112 112),Z1558,Z1558⟩,⟨(R Z2607 u118 118),(R Z7192 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3752⟩,⟨⟨Z754,(R Z5207 u90 90),Z754,Z754⟩,⟨Z1726,Z6638,Z1726,Z1726⟩,⟨(R u120 (R u104 Z2923 104) 120),Z7472,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,(R Z4018 u76 76)⟩,⟨⟨(R u20 Z982 20),(R (R Z5393 u90 90) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2126 121),Z6794,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3181 62),Z7715,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4870 u76 76) u107 107),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1355,(R Z5755 u107 107),Z1355,Z1355⟩,⟨(R u62 Z2351 62),Z7051,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3566⟩,⟨⟨Z514,(R (R (R Z4997 u14 14) u78 78) u100 100),Z514,Z514⟩,⟨(R u93 Z1590 93),Z5994,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2646,Z7240,Z2646,Z2646⟩,Z3787⟩,⟨⟨(R u65 Z840 65),Z5275,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,Z6724,Z1787,Z1787⟩,⟨(R u121 Z2956 121),(R Z7523 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4071 u14 14) u78 78)⟩,⟨⟨Z1079,(R (R Z5447 u100 100) u112 112),Z1079,Z1079⟩,⟨Z2173,Z6815,Z2173,Z2173⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7752 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R Z4598 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4704,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R Z5492 u112 112),Z1129,Z1129⟩,⟨Z2244,(R Z6846 u28 28),Z2244,Z2244⟩,⟨Z3378,Z7830,Z3378,Z3378⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (R Z4930 u14 14) u78 78) u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1389,(R (R Z5797 u107 107) u112 112),Z1389,Z1389⟩,⟨Z2461,Z7101,Z2461,Z2461⟩,Z3644⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5030 u14 14) u78 78),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1643,Z6358,Z1643,Z1643⟩,⟨(R u120 Z2697 120),(R Z7322 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3862⟩,⟨⟨Z909,(R Z5308 u117 117),Z909,Z909⟩,⟨(R Z1893 u38 38),Z6752,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3030 57),(R Z7588 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4114 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4749 u14 14) u76 76) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),(R Z5633 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2260,Z6868,Z2260,Z2260⟩,Z3428⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1481 93),(R Z5822 u112 112),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2560,Z7150,Z2560,Z2560⟩,Z3712⟩,⟨⟨(R u7 Z723 7),(R (R Z5050 u14 14) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z6466,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2848 u56 56),Z7420,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3885⟩,⟨⟨Z961,(R (R Z5362 u90 90) u100 100),Z961,Z961⟩,⟨(R u7 Z1993 7),Z6773,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3105,(R Z7633 u28 28),Z3105,Z3105⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1245 57),(R (R Z5687 u100 100) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2318,Z6976,Z2318,Z2318⟩,Z3512⟩,⟨⟨Z440,(R (R Z4983 u14 14) u78 78),Z440,Z440⟩,⟨(R Z1574 u29 29),Z5855,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2613,Z7200,Z2613,Z2613⟩,Z3759⟩,⟨⟨(R Z779 u14 14),Z5216,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u102 Z1743 102),Z6666,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2940 57),Z7486,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4032 u76 76)⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5398 u90 90) u112 112),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2140,Z6799,Z2140,Z2140⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7734 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4876 u76 76) u112 112),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1368,Z5762,Z1368,Z1368⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z7072 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3572⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5012 u14 14) u78 78) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1595 93),Z6034,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2662,Z7246,Z2662,Z2662⟩,Z3805⟩,⟨⟨(R u65 Z849 65),(R Z5280 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6732,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2963 121),(R Z7528 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨(R Z1098 u30 30),(R Z5466 u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2185,(R Z6819 u28 28),Z2185,Z2185⟩,⟨Z3319,(R Z7764 u28 28),Z3319,Z3319⟩,(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4734 u14 14) u76 76) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1139 7),Z5502,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2248,Z6850,Z2248,Z2248⟩,Z3385⟩,⟨⟨(R u7 Z317 7),(R (R Z4935 u14 14) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1393,(R Z5802 u107 107),Z1393,Z1393⟩,⟨(R (R Z2480 u40 40) u64 64),Z7106,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3651⟩,⟨⟨(R u93 Z641 93),(R (R Z5035 u14 14) u78 78),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1654 u128 128),Z6374,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2731,Z7399,Z2731,Z2731⟩,Z3868⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5320 u90 90) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6756,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u57 Z3034 57),(R Z7593 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4225 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4778 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1177,(R Z5648 u117 117),Z1177,Z1177⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6879,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3443⟩,⟨⟨(R u1 Z395 1),(R (R Z4956 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5833 u117 117),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2582,Z7167,Z2582,Z2582⟩,Z3718⟩,⟨⟨(R u71 Z739 71),(R (R Z5196 u90 90) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z6518,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2856 120),(R Z7445 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R (R Z3975 u14 14) u76 76) u78 78)⟩,⟨⟨(R Z968 u84 84),(R Z5380 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2083,Z6782,Z2083,Z2083⟩,⟨(R Z3118 u128 128),(R Z7691 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4847 u76 76) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5693 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2334,Z7025,Z2334,Z2334⟩,Z3524⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4987 u14 14) u78 78) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u93 Z1581 93),(R Z5871 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2623,Z7211,Z2623,Z2623⟩,Z3764⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R Z5248 u100 100),(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112)⟩,⟨(R u102 Z1756 102),Z6713,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u57 Z2946 57),Z7497,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4054 u14 14) u78 78)⟩,⟨⟨(R Z1044 u29 29),(R (R Z5404 u90 90) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2154,Z6806,Z2154,Z2154⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7742 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,(R Z4511 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4888 u76 76) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1373,(R Z5772 u112 112),Z1373,Z1373⟩,⟨Z2404,Z7080,Z2404,Z2404⟩,Z3611⟩,⟨⟨Z547,(R (R Z5016 u14 14) u78 78),Z547,Z547⟩,⟨Z1606,Z6094,Z1606,Z1606⟩,⟨Z2668,(R Z7254 u28 28),Z2668,Z2668⟩,Z3824⟩,⟨⟨(R u65 Z856 65),(R Z5285 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,Z6737,Z1821,Z1821⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7543,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4088 u14 14) u78 78) u107 107)⟩,⟨⟨Z1105,Z5471,Z1105,Z1105⟩,⟨Z2194,Z6830,Z2194,Z2194⟩,⟨Z3333,Z7772,Z3333,Z3333⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4739 u14 14) u76 76) u78 78) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1146 7),(R (R Z5591 u100 100) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2252,Z6857,Z2252,Z2252⟩,Z3413⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5807 u107 107) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u57 Z2516 57),Z7120,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3663⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5040 u14 14) u78 78) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1658 u128 128),(R Z6409 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2744,Z7407,Z2744,Z2744⟩,Z3876⟩,⟨⟨(R u20 Z918 20),(R (R Z5345 u90 90) u112 112),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u102 Z1957 102),Z6761,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3055 121),Z7605,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4793 u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1194 20),(R Z5667 u100 100),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z6888,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,Z3449⟩,⟨⟨(R u65 Z418 65),(R (R Z4960 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5841 u112 112),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2589,Z7179,Z2589,Z2589⟩,Z3733⟩,⟨⟨(R u71 Z746 71),(R (R Z5201 u90 90) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z6594,Z1712,Z1712⟩,⟨(R (R Z2877 u103 103) u117 117),(R Z7451 u28 28),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,(R Z3998 u76 76)⟩,⟨⟨(R u20 Z974 20),(R (R Z5388 u90 90) u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u57 Z2095 57),Z6789,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3123 u128 128),Z7705,(R Z3123 u128 128),(R Z3123 u128 128)⟩,Z4352⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4864 u76 76) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5701 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),(R Z7043 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3531⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R (R Z4993 u14 14) u78 78) u100 100) u107 107),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1585,Z5978,Z1585,Z1585⟩,⟨Z2635,Z7219,Z2635,Z2635⟩,Z3780⟩,⟨⟨(R u1 Z817 1),(R Z5253 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z6718,Z1765,Z1765⟩,⟨(R u121 Z2951 121),Z7515,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R u93 Z1060 93),(R (R Z5413 u90 90) u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2161,Z6810,Z2161,Z2161⟩,⟨(R Z3233 u64 64),(R Z7747 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4897 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1377,Z5777,Z1377,Z1377⟩,⟨Z2427,Z7091,Z2427,Z2427⟩,Z3616⟩,⟨⟨Z553,(R (R (R Z5021 u14 14) u78 78) u107 107),Z553,Z553⟩,⟨(R (R Z1631 u28 28) u64 64),Z6134,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u20 Z2675 20),Z7266,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3835⟩,⟨⟨Z873,(R Z5293 u112 112),Z873,Z873⟩,⟨Z1828,Z6744,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7561,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4096 u14 14) u78 78) u112 112)⟩,⟨⟨Z1113,(R Z5480 u107 107),Z1113,Z1113⟩,⟨Z2207,Z6836,Z2207,Z2207⟩,⟨Z3352,Z7801,Z3352,Z3352⟩,(R (R Z4659 u112 112) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23834 ok23834)
