import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s17160 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130500274902138922) (lf 155653) (lf 155653)) (lf 95119232770189) (lf 61030076604459) (lf 1144019870549000256)) (node (node (lf 3288604689) (lf 972878683709308936) (lf 3288604689) (lf 3288604689)) (lf 35738356244535) (lf 17249067249) (lf 1144040757645852726)) (node (node (lf 101715631349897) (lf 972865487422292000) (lf 101715631349897) (lf 101715631349897)) (lf 48933166948361) (lf 3547567) (lf 125358957035610)) (node (lf 15235063971) (lf 123709622493385) (lf 136354743910424) (lf 1130507969470382092))) (node (node (node (lf 2483101701) (lf 138001461477438) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 62129856913457) (lf 126458065748070)) (node (node (lf 99516071190675) (lf 765688909446594572) (lf 99516071190675) (lf 99516071190675)) (lf 175926222913568) (lf 3514795) (lf 1008908578226700346)) (node (node (lf 981886983818403986) (lf 855785096081817648) (lf 981886983818403986) (lf 981886983818403986)) (lf 130305886822541) (lf 3391851) (lf 1080983764853407834)) (node (lf 12148056197) (lf 15101305051) (lf 1117002669220233244) (lf 1130494776001740822))) (node (node (node (lf 188423) (lf 14496235594) (lf 188423) (lf 188423)) (lf 12550824083) (lf 1728691) (lf 131956697628784)) (node (node (lf 7822230220957885309074) (lf 6493974571253223391252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 124258908405955) (lf 3277079) (lf 9371927879724791709760)) (node (node (lf 990878240020267148) (lf 7382581318) (lf 990878240020267148) (lf 990878240020267148)) (lf 1728659) (lf 3506559) (lf 136355548889194)) (node (lf 12416508069) (lf 193520556818464) (lf 94565113970732) (lf 137999044657178))) (node (node (node (lf 81000834017453136196747268) (lf 828743704423596040) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 12416622745) (lf 2105595) (lf 136351924568118)) (node (node (lf 18143619751945) (lf 7969849206241004863510) (lf 18143619751945) (lf 18143619751945)) (lf 125908377182341) (lf 3244331) (lf 136353670561864)) (node (lf 87046201075363972919820304) (lf 135254427451542) (lf 837753097467379736) (lf 1130500272620437512)) (node (lf 90067113590792198824411146) (lf 129757741858980) (lf 14228553782) (lf 137999447605280)))) (node (node (node (node (lf 548883) (lf 138000118366250) (lf 548883) (lf 548883)) (lf 1062946280693907596) (lf 16175177957) (lf 1035937877538422856)) (node (node (lf 1812127763) (lf 882780298453483528) (lf 1812127763) (lf 1812127763)) (lf 140200686117051) (lf 17249018081) (lf 139654620758070)) (node (node (lf 1269787) (lf 765702103586127908) (lf 1269787) (lf 1269787)) (lf 119310502109321) (lf 3293511) (lf 15302557802)) (node (lf 15235113123) (lf 119311307448473) (lf 1144050654995529752) (lf 1130485979774369812))) (node (node (node (lf 2483200005) (lf 1507438) (lf 2483200005) (lf 2483200005)) (lf 11215908654132681342992) (lf 16175177905) (lf 139652205281406)) (node (node (lf 117110136283283) (lf 972878683977744396) (lf 117110136283283) (lf 117110136283283)) (lf 106115288670369) (lf 3293449) (lf 1035930175990972474)) (node (node (lf 18143888236557) (lf 104465953570878) (lf 18143888236557) (lf 18143888236557)) (lf 1974477) (lf 3408241) (lf 136354744500320)) (node (lf 125906229502117) (lf 15101305045) (lf 9371954881531346681884) (lf 1130507970141470742))) (node (node (node (lf 9739988966106397196292) (lf 901194) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 101716973625493) (lf 2040055) (lf 136354878357606)) (node (node (lf 84022336846697872777953286) (lf 720657311219318804) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 125907571876035) (lf 3244315) (lf 136354744238144)) (node (lf 4228128799) (lf 117112149942421) (lf 810733705034432536) (lf 16845766704)) (node (lf 12416508041) (lf 15101272225) (lf 1116998272247398444) (lf 1130493677161185312))) (node (node (node (lf 112711552966797) (lf 6493929528659879837704) (lf 112711552966797) (lf 112711552966797)) (lf 16711622809) (lf 2105565) (lf 105560230330422)) (node (node (lf 10330573015638421438472) (lf 84669375234074) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 8412670170696942895236) (lf 3359031) (lf 1035937872572366920)) (node (lf 123708011454617) (lf 1777753) (lf 7084387477402337886232) (lf 137997836697608)) (node (lf 11544125602) (lf 1892455) (lf 16644472886) (lf 138001058660388)))) (node (node (node (node (lf 1335429) (lf 138000118693930) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 15906676909) (lf 1144024268595511368)) (node (node (lf 14161191059) (lf 74773770584072) (lf 14161191059) (lf 14161191059)) (lf 17047224511) (lf 17248821441) (lf 1116998273186922554)) (node (node (lf 85232590957989897410068490) (lf 972878685722574886) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 58829979607107) (lf 3473755) (lf 136354878619750)) (node (lf 11611185315) (lf 52232909840411) (lf 116560313417756) (lf 1130496974890811412))) (node (node (node (lf 13221568645) (lf 138001460740158) (lf 13221568645) (lf 13221568645)) (lf 16174686381) (lf 2023651) (lf 125359359426656)) (node (node (lf 117108257235077) (lf 76972793839628) (lf 117108257235077) (lf 117108257235077)) (lf 869299194036617376) (lf 3293453) (lf 136351924961338)) (node (node (lf 88521223397525) (lf 118759604682840) (lf 88521223397525) (lf 88521223397525)) (lf 16175079625) (lf 3449251) (lf 16644866154)) (node (lf 1368103) (lf 14832803997) (lf 1144050655263965212) (lf 137998776516630))) (node (node (node (lf 109961364447364) (lf 16845226078) (lf 109961364447364) (lf 109961364447364)) (lf 99517749035156) (lf 140754200477912) (lf 136355549446256)) (node (node (lf 10201784466) (lf 7010483406417541988374) (lf 10201784466) (lf 10201784466)) (lf 117111747322053) (lf 3178789) (lf 1080969471202246720)) (node (lf 4228112407) (lf 121510330671253) (lf 9371648634557661675544) (lf 2056302)) (node (lf 12416589961) (lf 15369789635) (lf 1117012565898772524) (lf 12349341728))) (node (node (node (lf 112161730035853) (lf 675614717875765256) (lf 112161730035853) (lf 112161730035853)) (lf 172627486793754) (lf 69826438225983) (lf 15302557750)) (node (node (lf 119307280507029) (lf 101165807747104) (lf 119307280507029) (lf 119307280507029)) (lf 1646665) (lf 3440955) (lf 136352864485448)) (node (lf 1008911880453062808) (lf 16711885013) (lf 1116998270905221144) (lf 137997836992520)) (node (lf 1417261) (lf 61029808136231) (lf 116561118920768) (lf 1130496976098770982)))) (node (node (node (node (lf 1597603) (lf 138000521052208) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 69826572574827) (lf 136353133527116)) (node (node (lf 14161240211) (lf 7010483400919983849484) (lf 14161240211) (lf 14161240211)) (lf 175926223028272) (lf 3252619) (lf 1026940574290886714)) (node (node (lf 120409073868947) (lf 828759099868315690) (lf 120409073868947) (lf 120409073868947)) (lf 14832738501) (lf 3408225) (lf 136354744451162)) (node (lf 125906229436579) (lf 137453719216338) (lf 1116994972638724124) (lf 137998642003988))) (node (node (node (lf 11074183301) (lf 138001863524420) (lf 11074183301) (lf 11074183301)) (lf 12550840499) (lf 2056403) (lf 136354475704416)) (node (node (lf 117110136348821) (lf 828744804740546580) (lf 117110136348821) (lf 117110136348821)) (lf 1153027619828400288) (lf 3260687) (lf 1117002671636152384)) (node (node (lf 88521223348365) (lf 104460987465790) (lf 88521223348365) (lf 88521223348365)) (lf 14295916739) (lf 3359103) (lf 136354877751398)) (node (lf 88859811120685952352403462) (lf 1576329145188302878) (lf 125356406571052) (lf 1130500273828397082))) (node (node (node (lf 614411) (lf 630578721601978376) (lf 614411) (lf 614411)) (lf 170428463505430) (lf 140754200232120) (lf 918836583665713206)) (node (node (lf 48929945346069) (lf 882806692101259286) (lf 48929945346069) (lf 48929945346069)) (lf 125907571875973) (lf 3260711) (lf 9372026958916594040896)) (node (lf 53328528777241) (lf 990909030104334484) (lf 125356406407192) (lf 1130488177992351752)) (node (lf 101166882275464) (lf 1035953273856082082) (lf 1144008871808679980) (lf 10738024480))) (node (node (node (lf 2214731789) (lf 7010483398720960593928) (lf 2214731789) (lf 2214731789)) (lf 1126004372998078634) (lf 140754603163894) (lf 16644866102)) (node (node (lf 119307817394325) (lf 7969849211738563002400) (lf 119307817394325) (lf 119307817394325)) (lf 57730333745223) (lf 3440961) (lf 125358554316876)) (node (lf 2886000675) (lf 15101272217) (lf 136353670168600) (lf 1130493675819008012)) (node (lf 26941055082509) (lf 135255434215590) (lf 1035933479491911744) (lf 1130507971215212582))))) (node (node (node (node (node (lf 286725) (lf 138001058709546) (lf 286725) (lf 286725)) (lf 97318390243469) (lf 199018987479114) (lf 116561655791688)) (node (node (lf 1204243) (lf 101164197412872) (lf 1204243) (lf 1204243)) (lf 69823350956091) (lf 17249067233) (lf 16643866678)) (node (node (lf 119307817394313) (lf 972865487824945184) (lf 119307817394313) (lf 119307817394313)) (lf 57729259970569) (lf 3162439) (lf 136354073313370)) (node (lf 11476983971) (lf 136904298930389) (lf 1117019161626460184) (lf 137998105133068))) (node (node (node (lf 4630585349) (lf 16845832266) (lf 4630585349) (lf 4630585349)) (lf 35737416622125) (lf 202317723713640) (lf 14228553834)) (node (node (lf 117108257235091) (lf 792710507210866700) (lf 117108257235091) (lf 117108257235091)) (lf 106115691389089) (lf 3383707) (lf 125356808683578)) (node (node (lf 119859250946194) (lf 104465953243198) (lf 119859250946194) (lf 119859250946194)) (lf 1062970472097415308) (lf 3457387) (lf 136354072445018)) (node (lf 15369412773) (lf 14832853205) (lf 136353670201372) (lf 1130496975025029142))) (node (node (node (lf 319495) (lf 138003205521482) (lf 319495) (lf 319495)) (lf 837768498751226002) (lf 1126035161941164210) (lf 16644866228)) (node (node (lf 7822230218758660702340) (lf 828750302298767380) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1613893) (lf 3293463) (lf 1026943873228472384)) (node (node (lf 990879889489035404) (lf 118754235842630) (lf 990879889489035404) (lf 990879889489035404)) (lf 14698569923) (lf 3539327) (lf 139654620758122)) (node (lf 11208532105) (lf 193520556769312) (lf 136350985011244) (lf 137999044821018))) (node (node (node (lf 95118293049477) (lf 7969660047360073564168) (lf 95118293049477) (lf 95118293049477)) (lf 16711622837) (lf 2056429) (lf 918839882200645686)) (node (node (lf 48930482233365) (lf 972859990266806294) (lf 48930482233365) (lf 48930482233365)) (lf 8412670172896167502018) (lf 3375405) (lf 8486484168583169130568)) (node (lf 106113677893785) (lf 135254427451542) (lf 864774695634255896) (lf 138001058430984)) (node (lf 90068884478223274941366282) (lf 125909249589412) (lf 119858847760438) (lf 1130494776941264932)))) (node (node (node (node (lf 548899) (lf 138000118399018) (lf 548899) (lf 548899)) (lf 1062944631225090188) (lf 16175177933) (lf 109963243241544)) (node (node (lf 10134659219) (lf 7969876220142187741192) (lf 10134659219) (lf 10134659219)) (lf 12886466746) (lf 17249018049) (lf 8043645209526441345082)) (node (node (lf 50031738724379) (lf 792723701350400036) (lf 50031738724379) (lf 50031738724379)) (lf 14564270217) (lf 3195211) (lf 131956697890928)) (node (lf 8338730055520019054755) (lf 136904298930377) (lf 1116987276057215004) (lf 1130491477332590612))) (node (node (node (lf 9463472261) (lf 138001460543550) (lf 9463472261) (lf 9463472261)) (lf 11216124826914795126800) (lf 17248952497) (lf 125358956773466)) (node (node (lf 99516339658901) (lf 101164465848332) (lf 99516339658901) (lf 99516339658901)) (lf 141300197695665) (lf 3178765) (lf 8855473085556978401338)) (node (node (lf 15944730714125) (lf 118759604551750) (lf 15944730714125) (lf 15944730714125)) (lf 1974473) (lf 3457393) (lf 136354475098208)) (node (lf 125905692565637) (lf 15101305037) (lf 136354743943196) (lf 137998776188950))) (node (node (node (lf 9740205138888510980100) (lf 16845226058) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 101167217918116) (lf 17114783975) (lf 131953475846250)) (node (node (lf 10256524826167014998022) (lf 101165002719252) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 117111747289283) (lf 3375389) (lf 1144039662563606592)) (node (lf 2080595991) (lf 121510599237829) (lf 954848893110288408) (lf 16845881406)) (node (lf 12416589989) (lf 17248821409) (lf 1117004869317263404) (lf 1130494776672829472))) (node (node (node (lf 94568470126724) (lf 828744803935240200) (lf 94568470126724) (lf 94568470126724)) (lf 1116998273120764056) (lf 1941725) (lf 136352327270454)) (node (node (lf 88520954929301) (lf 7010528447911373914144) (lf 88520954929301) (lf 88520954929301)) (lf 8412670172896167501956) (lf 3424567) (lf 8855473093253559795784)) (node (lf 123156108116120) (lf 53332287234073) (lf 1116994972370288664) (lf 1130522262853320712)) (node (lf 12483657899) (lf 61029942616135) (lf 1008908583192756282) (lf 1130507971080994852)))) (node (node (node (node (lf 1597573) (lf 138001058758704) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 15906480301) (lf 116561924227148)) (node (node (lf 10403111059) (lf 972852293282758664) (lf 10403111059) (lf 10403111059)) (lf 17047216314) (lf 9482770504547611443392) (lf 9371810782835944980538)) (node (node (lf 102814874558611) (lf 101166210678822) (lf 102814874558611) (lf 102814874558611)) (lf 12175328519691862294538) (lf 3277151) (lf 16644735082)) (node (lf 12148056227) (lf 190221820584010) (lf 1008905283047260188) (lf 1130500273425743892))) (node (node (node (lf 10000375941) (lf 138001460822078) (lf 10000375941) (lf 10000375941)) (lf 132504104607917) (lf 2023635) (lf 1035951071677956192)) (node (node (lf 117110136316053) (lf 972854491232157708) (lf 117110136316053) (lf 117110136316053)) (lf 1153027620231119024) (lf 3162383) (lf 1144016568390074426)) (node (node (lf 88521223397517) (lf 12348932200) (lf 88521223397517) (lf 88521223397517)) (lf 131956429390024) (lf 3187075) (lf 136355549839472)) (node (lf 10846928735012479320070) (lf 14832738461) (lf 900818893063913516) (lf 1130493676758532122))) (node (node (node (lf 106507) (lf 901224) (lf 106507) (lf 106507)) (lf 101167217803412) (lf 140754200477880) (lf 1144046258828066928)) (node (node (lf 1253401) (lf 7969714098252183502870) (lf 1253401) (lf 1253401)) (lf 125907840344261) (lf 3227941) (lf 136352327614528)) (node (lf 6375596055) (lf 990910679573217476) (lf 1116987275788779544) (lf 1130480481410842632)) (node (lf 101166882275492) (lf 15369789603) (lf 136354744074284) (lf 138001058627616))) (node (node (node (lf 918828892453707908) (lf 693629116385280008) (lf 918828892453707908) (lf 918828892453707908)) (lf 105015911276699) (lf 210015244632158) (lf 16644735030)) (node (node (lf 119307817394327) (lf 972878685319921696) (lf 119307817394327) (lf 119307817394327)) (lf 48933166964805) (lf 3473723) (lf 1144024264971468872)) (node (lf 1335331) (lf 14564368537) (lf 9371810764144247308312) (lf 1130485979237498892)) (node (lf 26941055131685) (lf 16510673122) (lf 981890283963367488) (lf 1130500274633703462)))) (node (node (node (node (lf 106663500726404) (lf 138000521216048) (lf 106663500726404) (lf 106663500726404)) (lf 4228243495) (lf 69826572574823) (lf 119860995981402)) (node (node (lf 7748434236364146507923) (lf 738667311682322444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 175926223028256) (lf 3293443) (lf 8486484160886587736122)) (node (node (lf 102265051635858) (lf 792726999885283370) (lf 102265051635858) (lf 102265051635858)) (lf 15906480325) (lf 3490145) (lf 1035947768177016922)) (node (lf 12148121765) (lf 137453719216282) (lf 1026926278626246684) (lf 137998642298900))) (node (node (node (lf 13221666949) (lf 16844931142) (lf 13221666949) (lf 13221666949)) (lf 12148170915) (lf 2056371) (lf 1144037462735044704)) (node (node (lf 117110136283269) (lf 7969669061156398088212) (lf 117110136283269) (lf 117110136283269)) (lf 5033746499) (lf 3293455) (lf 1117004870659440704)) (node (node (lf 720662262378037388) (lf 972885277557702724) (lf 720662262378037388) (lf 720662262378037388)) (lf 14295916691) (lf 3383707) (lf 1117024664419172454)) (node (lf 15503515811) (lf 53332690018337) (lf 136351522848812) (lf 138001058578458))) (node (node (node (lf 42334217805837) (lf 5534689829625983565832) (lf 42334217805837) (lf 42334217805837)) (lf 12953526453) (lf 2089211) (lf 981886979388424246)) (node (node (lf 18143619768329) (lf 972878684648833046) (lf 18143619768329) (lf 18143619768329)) (lf 125908377247941) (lf 3309863) (lf 1144050657679884352)) (node (lf 53330676293661) (lf 16577667223) (lf 1035926880543096856) (lf 1130493675550572552)) (node (lf 101166882259080) (lf 125909316706469) (lf 1117024660526858284) (lf 137999447310368))) (node (node (node (lf 3288473613) (lf 7969714090555602108424) (lf 3288473613) (lf 3288473613)) (lf 1126004372998078618) (lf 1153061709118619838) (lf 139653278580790)) (node (node (lf 101715094446217) (lf 855771897110446112) (lf 101715094446217) (lf 101715094446217)) (lf 48933166964745) (lf 3473729) (lf 136353670594636)) (node (lf 11208532131) (lf 16711885001) (lf 1026943870544117784) (lf 1130494775330652172)) (node (lf 1351106279510458404) (lf 16510673062) (lf 105565196730432) (lf 137999849963558))))) (node (node (node (node (node (lf 548869) (lf 104465013653546) (lf 548869) (lf 548869)) (lf 792728653582860428) (lf 199018987479082) (lf 1008916279774150728)) (node (node (lf 1543675923) (lf 7969849198544423469064) (lf 1543675923) (lf 1543675923)) (lf 69823350956087) (lf 17249067201) (lf 139646433312822)) (node (node (lf 6789122479188201341064) (lf 87968313049120) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 57730333745161) (lf 3211591) (lf 125359359688800)) (node (lf 12013854883) (lf 123709622493337) (lf 136349643259928) (lf 9396142092))) (node (node (node (lf 1409392645) (lf 16845832286) (lf 1409392645) (lf 1409392645)) (lf 35737416605713) (lf 1657386792662138928) (lf 131955623886960)) (node (node (lf 99516339626131) (lf 855785093665898508) (lf 99516339626131) (lf 99516339626131)) (lf 106115691323553) (lf 3178761) (lf 136354744188986)) (node (node (lf 1286173) (lf 972881985465417790) (lf 1286173) (lf 1286173)) (lf 1679561) (lf 3285391) (lf 1144034160576118874)) (node (lf 15369281669) (lf 14832853197) (lf 1026943870812553244) (lf 1130500273559961622))) (node (node (node (lf 581639) (lf 16845094986) (lf 581639) (lf 581639)) (lf 101716973740181) (lf 17114800375) (lf 139653279023230)) (node (node (lf 7822230220957885309060) (lf 7010483405318030360596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 112713432342723) (lf 3522841) (lf 1117015865775882304)) (node (lf 2214846491) (lf 14698569875) (lf 102261695397895) (lf 1144050660901109872)) (node (lf 12416589991) (lf 15101305049) (lf 8043618180232095678508) (lf 137999044902938))) (node (node (node (lf 112710479093893) (lf 666607518621007880) (lf 112710479093893) (lf 112710479093893)) (lf 136901614280857) (lf 2056413) (lf 981890277923356726)) (node (node (lf 48929945329673) (lf 7010483408616565243930) (lf 48929945329673) (lf 48929945329673)) (lf 7822338331541218279556) (lf 3178801) (lf 1117012567777820744)) (node (lf 123705863938201) (lf 16510550166) (lf 136349642833944) (lf 1130507969201946632)) (node (lf 90068884532267569981440010) (lf 1062975421309026468) (lf 123157382692918) (lf 1130496975964553252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138000118562858) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1062946280693858444) (lf 16175177901) (lf 1080973873812209736)) (node (node (lf 10403094675) (lf 882780300735184904) (lf 10403094675) (lf 10403094675)) (lf 139650863194298) (lf 17248952545) (lf 1026926280639512634)) (node (node (lf 85232590831888008332066826) (lf 101166076461092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 118760746287240) (lf 3391821) (lf 16644866260)) (node (lf 1351717) (lf 136904298930329) (lf 864790094971142172) (lf 1130493676355878932))) (node (node (node (lf 10000343173) (lf 138001460576318) (lf 10000343173) (lf 10000343173)) (lf 11216124835161333678096) (lf 140753663525040) (lf 136354073051226)) (node (node (lf 117108525703317) (lf 882782499758440460) (lf 117108525703317) (lf 117108525703317)) (lf 141300197695649) (lf 3195149) (lf 1117019163908161594)) (node (node (lf 18143888187405) (lf 12348883014) (lf 18143888187405) (lf 18143888187405)) (lf 1974497) (lf 3482023) (lf 1144050659827368032)) (node (lf 125906229436549) (lf 15101304989) (lf 1117019161894895644) (lf 137998776221718))) (node (node (node (lf 13490004101) (lf 14496415832) (lf 13490004101) (lf 13490004101)) (lf 101167217918100) (lf 2089207) (lf 16644472938)) (node (node (lf 10256632915856673923078) (lf 6493974572352735019030) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 125907840311491) (lf 3178785) (lf 8855473088855513284672)) (node (lf 4228112411) (lf 121510599237781) (lf 1026906487148216344) (lf 2056266)) (node (lf 11879620745) (lf 1153045214430691488) (lf 125358554054700) (lf 1130496975696117792))) (node (node (node (lf 112160656171140) (lf 7010438362724686807048) (lf 112160656171140) (lf 112160656171140)) (lf 34638576050203) (lf 140754267504860) (lf 136352864206902)) (node (node (lf 84122774184073) (lf 855785095008075808) (lf 84122774184073) (lf 84122774184073)) (lf 12027736542807803314182) (lf 3359035) (lf 9371981927318366765128)) (node (lf 123158188531868) (lf 15101272277) (lf 9371783742546483036184) (lf 137997836861448)) (node (lf 102266125508770) (lf 61029942616103) (lf 136351925567546) (lf 137999715745828)))) (node (node (node (node (lf 1335443) (lf 1130507971886301232) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 1080994217999302828) (lf 1008918478797406284)) (node (node (lf 12013723795) (lf 7010429357724455305228) (lf 12013723795) (lf 12013723795)) (lf 1581121) (lf 3187075) (lf 125358554169402)) (node (node (lf 120407060603027) (lf 91264431734822) (lf 120407060603027) (lf 120407060603027)) (lf 1679437) (lf 3318163) (lf 136355549708400)) (node (lf 15369281699) (lf 190221820583962) (lf 136351522717724) (lf 104463537258516))) (node (node (node (lf 11074117765) (lf 12751585342) (lf 11074117765) (lf 11074117765)) (lf 16174817457) (lf 2023603) (lf 123157382774880)) (node (node (lf 99516339626117) (lf 5903633724897170210836) (lf 99516339626117) (lf 99516339626117)) (lf 1153027620231119008) (lf 3211535) (lf 1117024661466382394)) (node (node (lf 86322065875085) (lf 104460987187262) (lf 86322065875085) (lf 86322065875085)) (lf 1745107) (lf 3219847) (lf 1144046262049292400)) (node (lf 10847144907794593103878) (lf 8265136760400524181660) (lf 116560313548844) (lf 1130494776270176282))) (node (node (node (lf 221195) (lf 16845226088) (lf 221195) (lf 221195)) (lf 34638307581975) (lf 1153058410315055288) (lf 139654621200510)) (node (node (lf 18143619768341) (lf 720658410730946582) (lf 18143619768341) (lf 18143619768341)) (lf 125908377215173) (lf 3162407) (lf 1144019866924957760)) (node (lf 6375858207) (lf 990910679573217428) (lf 116560313384984) (lf 1130484879457419272)) (node (lf 96768164659336) (lf 15504007363) (lf 1117019162968637484) (lf 104464342564896))) (node (node (node (lf 9961448981879765155846) (lf 6493974564656153624584) (lf 9961448981879765155846) (lf 9961448981879765155846)) (lf 105015911211163) (lf 210015244632126) (lf 1144034160575987766)) (node (node (lf 119307280507017) (lf 101165808025632) (lf 119307280507017) (lf 119307280507017)) (lf 57729259987013) (lf 3375425) (lf 9372026963314640552008)) (node (lf 2617548835) (lf 15101272265) (lf 1117002668951797784) (lf 1130488178260787212)) (node (lf 26941055131661) (lf 135255434215590) (lf 1008911881727639616) (lf 12349390886)))) (node (node (node (node (lf 872488965) (lf 138000521297968) (lf 872488965) (lf 872488965)) (lf 7449468967) (lf 69826438324327) (lf 123159530864736)) (node (node (lf 1220629) (lf 828755799320117260) (lf 1220629) (lf 1220629)) (lf 1441187619047604256) (lf 3318163) (lf 981886980462428218)) (node (node (lf 119857237680274) (lf 972878685991010346) (lf 119857237680274) (lf 119857237680274)) (lf 13758931085) (lf 3514795) (lf 8855473103149164445786)) (node (lf 11611185285) (lf 1126020867820241050) (lf 1116998271173656604) (lf 1130491477466808342))) (node (node (node (lf 13221798021) (lf 16845094982) (lf 13221798021) (lf 13221798021)) (lf 12148170899) (lf 1859795) (lf 126459139489894)) (node (node (lf 6641530511650192507012) (lf 675621314945531924) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 14161584323) (lf 3162391) (lf 125358554218560)) (node (node (lf 990879889489084564) (lf 107759119417412) (lf 990879889489084564) (lf 990879889489084564)) (lf 1794259) (lf 3408255) (lf 9372026979807314968678)) (node (lf 15436406946) (lf 193520556818520) (lf 981879282806997036) (lf 1130507970409906202))) (node (node (node (lf 80999653353768227677749252) (lf 5903624711100845686792) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 106115288703129) (lf 2056411) (lf 125356808290358)) (node (node (lf 48930482233367) (lf 101165136936982) (lf 48930482233367) (lf 48930482233367)) (lf 117111747289221) (lf 3162411) (lf 1117004871196311624)) (node (lf 53330676293657) (lf 16510550226) (lf 98966247915544) (lf 1130494775062216712)) (node (lf 1400875) (lf 130307497435301) (lf 1144050656337707052) (lf 118757993938976))) (node (node (node (lf 2214731785) (lf 720650714149552136) (lf 2214731785) (lf 2214731785)) (lf 1126002723126591642) (lf 1153061709118619838) (lf 1080990361923141686)) (node (node (lf 119307280490633) (lf 882793494874718240) (lf 119307280490633) (lf 119307280490633)) (lf 57729259986953) (lf 3506497) (lf 136354744336460)) (node (lf 11476967587) (lf 14564270233) (lf 1117015863091527704) (lf 1130496974353940492)) (node (lf 97318390292645) (lf 135255434215590) (lf 1080969475765698624) (lf 137999850127398))))) (node (node (node (node (node (lf 286739) (lf 1130507971483648042) (lf 286739) (lf 286739)) (lf 1062946280693907620) (lf 199018785882154) (lf 125357748813896)) (node (node (lf 1812111379) (lf 855758703373565960) (lf 1812111379) (lf 1812111379)) (lf 69823216705591) (lf 17249018097) (lf 136355548889142)) (node (node (lf 7969822190145161560200) (lf 828755800930730020) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 13490495625) (lf 3227975) (lf 136354475966560)) (node (lf 12013887651) (lf 136903762026697) (lf 1117024659184680984) (lf 137998105427980))) (node (node (node (lf 2483134469) (lf 16845832296) (lf 2483134469) (lf 2483134469)) (lf 62126769446957) (lf 202317723713584) (lf 16644735156)) (node (node (lf 117108525670547) (lf 101164465602572) (lf 117108525670547) (lf 117108525670547)) (lf 141300197744817) (lf 3227913) (lf 1144039662160953402)) (node (node (lf 18143888236565) (lf 104465953521726) (lf 18143888236565) (lf 18143888236565)) (lf 1843405) (lf 3375473) (lf 9372026973210245202010)) (node (lf 99517413499013) (lf 14832853149) (lf 1117015863359963164) (lf 138001058545686))) (node (node (node (lf 1122313) (lf 16845176906) (lf 1122313) (lf 1122313)) (lf 99517816152213) (lf 16712130791) (lf 126455917658214)) (node (node (lf 30238247673875) (lf 7969714097152671875092) (lf 30238247673875) (lf 30238247673875)) (lf 117111478853827) (lf 3195163) (lf 9371954901322555981888)) (node (lf 2214846487) (lf 119311307530437) (lf 102261695397899) (lf 16845438984)) (node (lf 11879637129) (lf 17248821465) (lf 837764095804915756) (lf 137999044952090))) (node (node (node (lf 112711552835717) (lf 5903633718300100444168) (lf 112711552835717) (lf 112711552835717)) (lf 16711688377) (lf 2105581) (lf 125357210992694)) (node (node (lf 48930482233353) (lf 882790196339834906) (lf 48930482233353) (lf 48930482233353)) (lf 8412634141899923931268) (lf 3211569) (lf 136354744303688)) (node (lf 123708011454621) (lf 16510501014) (lf 1143997876691976216) (lf 137997836664840)) (node (lf 102815948431523) (lf 129757741613220) (lf 12080463926) (lf 1130500274499485732)))) (node (node (node (node (lf 1204357) (lf 138000118644778) (lf 1204357) (lf 1204357)) (lf 3288719403) (lf 15906676941) (lf 136352865091656)) (node (node (lf 12013707411) (lf 972852292208869384) (lf 12013707411) (lf 12013707411)) (lf 139650863194298) (lf 17248952513) (lf 864793390150582330)) (node (node (lf 85232590957989897477251082) (lf 855785095410728998) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 58829979623499) (lf 3391835) (lf 139653279285374)) (node (lf 1315075282931302404) (lf 9150593986187708924056) (lf 900818891990171676) (lf 1130494775867523092))) (node (node (node (lf 11074084997) (lf 118760007204926) (lf 11074084997) (lf 11074084997)) (lf 12953460909) (lf 2056439) (lf 1144034164200161370)) (node (node (lf 99516071190661) (lf 76970780573708) (lf 99516071190661) (lf 99516071190661)) (lf 141300197630113) (lf 3244301) (lf 9371981919621785370682)) (node (node (lf 1279039888305635348) (lf 12348883018) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 16175079629) (lf 3252619) (lf 136354878750822)) (node (lf 8412526040113556504708) (lf 14832804045) (lf 136349911695388) (lf 137998776385558))) (node (node (node (lf 13490135177) (lf 16845176926) (lf 13490135177) (lf 13490135177)) (lf 828761849185206420) (lf 2023655) (lf 139650057355370)) (node (node (lf 10268893331) (lf 828750302432985110) (lf 10268893331) (lf 10268893331)) (lf 125908377182403) (lf 3244321) (lf 1117019164310814784)) (node (lf 6375596059) (lf 119311307415701) (lf 1116978479695626264) (lf 2056286)) (node (lf 12416491657) (lf 15504023779) (lf 136353670332460) (lf 1130500274231050272))) (node (node (node (lf 112161729912964) (lf 7969669054559328321544) (lf 112161729912964) (lf 112161729912964)) (lf 172627486793770) (lf 2089087) (lf 1144026463994478646)) (node (node (lf 101715094462613) (lf 882806692772347936) (lf 101715094462613) (lf 101715094462613)) (lf 1468229558381068294) (lf 3391803) (lf 1080973869248757832)) (node (lf 123158188531864) (lf 14564368585) (lf 1026926278357811224) (lf 137997836943368)) (node (lf 12483649698) (lf 57731273252903) (lf 900825490670551104) (lf 137999716040740)))) (node (node (node (node (lf 1597587) (lf 11811766320) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 62129856929895) (lf 125358017249356)) (node (node (lf 12013756563) (lf 7010456379322219577356) (lf 12013756563) (lf 12013756563)) (lf 35738356162593) (lf 3195139) (lf 136353670447162)) (node (node (lf 120409073885339) (lf 91266847686694) (lf 120409073885339) (lf 120409073885339)) (lf 182524098199620) (lf 3375457) (lf 139654621462654)) (node (lf 125905692565667) (lf 190221619118106) (lf 136349911269404) (lf 1130507970007253012))) (node (node (node (lf 13221601413) (lf 138001460871230) (lf 13221601413) (lf 13221601413)) (lf 131954281685164) (lf 2056419) (lf 1080987067951743072)) (node (node (lf 117108525670533) (lf 6493929535256949604372) (lf 117108525670533) (lf 117108525670533)) (lf 1153027620231053472) (lf 3244303) (lf 1144050657277231162)) (node (node (lf 121506572230805) (lf 972881980499361854) (lf 121506572230805) (lf 121506572230805)) (lf 14698586323) (lf 3416479) (lf 139654621593726)) (node (lf 10847144912193109417990) (lf 69825498701915) (lf 1008905284121002028) (lf 1130496975293464602))) (node (node (node (lf 352267) (lf 630578719588712456) (lf 352267) (lf 352267)) (lf 170428463505446) (lf 136905708208312) (lf 864793387331960886)) (node (node (lf 13745439023113) (lf 855785094336987158) (lf 13745439023113) (lf 13745439023113)) (lf 117111478853765) (lf 3227943) (lf 1117024661869035584)) (node (lf 35736342732825) (lf 972894631594852500) (lf 1008905282778824728) (lf 1130485978969063432)) (node (lf 101166211170440) (lf 15504007331) (lf 136350985437228) (lf 1130507970812559392))) (node (node (node (lf 1140957193) (lf 828750301493461000) (lf 1140957193) (lf 1140957193)) (lf 102816351084699) (lf 210015244501054) (lf 136354475016246)) (node (node (lf 101715631349909) (lf 101165808074784) (lf 101715631349909) (lf 101715631349909)) (lf 40136939708425) (lf 3408193) (lf 1144050658216755272)) (node (lf 2885984291) (lf 16711950553) (lf 125358553890840) (lf 87970325725196)) (node (lf 24741897609229) (lf 15503999142) (lf 125357211942976) (lf 138001058676774)))) (node (node (node (node (lf 1409359877) (lf 138000521347120) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 1974385) (lf 15302557876)) (node (node (lf 86321931657363) (lf 7010528436916257636364) (lf 86321931657363) (lf 86321931657363)) (lf 1441187619047604256) (lf 3482023) (lf 9371927876426256826426)) (node (node (lf 119859250954395) (lf 101166479114282) (lf 119859250954395) (lf 119859250954395)) (lf 121509793800333) (lf 3539297) (lf 9371981937213971415130)) (node (lf 15369347237) (lf 137453652033690) (lf 9371810766343270563868) (lf 1130493676490096662))) (node (node (node (lf 73735) (lf 16845226054) (lf 73735) (lf 73735)) (lf 12550824099) (lf 1859763) (lf 15302295658)) (node (node (lf 7822122132367603810436) (lf 7010456383720266088468) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 15235326147) (lf 3227927) (lf 136353670496320)) (node (node (lf 990879889489084556) (lf 972885278631592004) (lf 990879889489084556) (lf 990879889489084556)) (lf 1728707) (lf 3473791) (lf 1144050660230021222)) (node (lf 11879637157) (lf 1585320401457315872) (lf 125355868733484) (lf 137999044624410))) (node (node (node (lf 81000834017446539126980612) (lf 6493920521460625080328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 136902151184565) (lf 2056379) (lf 102261695397942)) (node (node (lf 48929945346057) (lf 101165136986134) (lf 48929945346057) (lf 48929945346057)) (lf 125907840311429) (lf 3195179) (lf 125358554284104)) (node (lf 87045020344130017658339344) (lf 14497235094) (lf 136351522684952) (lf 1130496974085505032)) (node (lf 58827831877675) (lf 129757741859012) (lf 109963242962998) (lf 10738270240))) (node (node (node (lf 3288473609) (lf 855785093397463048) (lf 3288473609) (lf 3288473609)) (lf 1564735) (lf 17249067257) (lf 136354877718582)) (node (node (lf 119309428007061) (lf 87967910117408) (lf 119309428007061) (lf 119309428007061)) (lf 57730333745221) (lf 3522881) (lf 1144050658485190732)) (node (lf 12013838499) (lf 16711884953) (lf 9371954879332323426328) (lf 1130500272888872972)) (node (lf 97318390292621) (lf 62129454243913) (lf 136352328220736) (lf 137999850258470))))))
set_option maxRecDepth 524288 in
private def p17160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc24c4685859a0f9233ec20f0426201a10fc23103d5087633e821d043e1fe233ec7ff043620da010c021031d19d622e845b100e202c23883910e3d19a61f889c68ccb0e443a644bb897606d22a3c45d08b6117c2a38281050a1a7a2ecc45d08b6117c33286c1050e1a2a2e3c03f004201222e0c81109ce1fba107c217041e2052261c01d003e1dec4f3878e8953087c4084001807e000428a84db0366001c00189b0800300fc25484c30001151e22e845b08be19d4141865a8a8b205412a87a489cf05f4273450f82fa08220ffc45f03fe07aa277c9cb00e913b6164895489cf117c0fe81ec899f133c0af44e18cfa0a1c39e44dd8a7a126e29b84ee806b080c01a42a98a2a126a112c36701e60d72111c00f0056050c09041e58a6e143a0f1c98709d905de3de89a50f51047e0f28225135e0aa44d282230f52047c3eb81470082205422e845f024600540bc8807106e083c02b808102ed05e622f81ee82ef14ac2108832823f088c40a845d08be048c08f89bd002a023409287810f2e014c03d802500ba12ac29984dd03de1e040298815100e083c0f1817902ee1fe43f581c1104112b640a845d08c2117c14a82b70246047c4de8015011a04943c0879700a601ec012805d095a14d42738229041e07bc403422388b6118411185450566099c12d864f0a8e0a1c3414223852a117c27082230d65151622f8544855308944d7846105520acc13389af0f7a116c2e086850f8e11c43e145c18a8e26bc3de845b050e1d0a2a3c45f0d610aa64d787bd08be151c15486b28a8f26bc27087bc8a8b1384347422583ca26bc112845b0e96138411785d9050e1702270c45b09c20a0414386d489c3116c34282830cd1129e14c84a3894613b2112c45f0d66171c117868f134e129c4f641e5935e07944f2843708c6117c27082250f751386359845f094e197c27087b70d1d138622f845d0d3a1acc23082b5023e059c35083b71049129e21b846308be08960e583e10d4507964f286b308be26bc3d981e5102a0894154c2230d1d08960f889a3100226943d2881513e2118422f82b70cbe0aa412a81c10fe507964f8845f03ca1a3c13386b083cb27c4359845f03ca088e142865e83cb089411181f11346269422f85470a8a1ea440389ef03e607d43fc87eb0f0205e40e789e703ca1d943cb84e113d2035c29784a7009127c6359846108be0acc34789ed8cbe1ede14288208f671eec3dc89af0f7a084c22f89e50a8e15140f881eb0f6e07cc3d981c10f6a1f140bc81e509c214bc26b89c707da1f1a4f2c9e513d927be0e081c50fd607cc40a49ed935e1d2a4f5c17d03d9279622d89e5050e0a044f586d48553077415489bd0ef21dfc0fb87e693d7116c217846113d6114c3a149eb88b6099c3a149e593d60a0c4f689e50cd127b6217846108a61a0a4f5c45b0d09279e22e845f13cd27a622e845f003a007c3c0879713cf023409a812093cb096c2f349cd939a1eda4edc95b0eb11e363c680d50f3d1de64ed87790ef9278e29784d693c31e8c3c8875f13bf035c06449dd80fe01ec3a949db83f207d43f244cf899e14bc25349d38086274a29dc53b09d927664d1880a93af0f240b749d592da0d823bcc1f30ef1274e00f804893a31fec1f8883a8a5714ac1154035806a01aa4e7c043138d273620087c0939712cc29984aa8a130c7401b806e893b117c22d86af08321aa224ac465005600b40a0400589aa136c24a849d094a1424002449980ea12cc25b8495093212942838005800a012a4e4c17303dd271e0bc81b4932f0aec177481d932e1f3e00a81ee8db326f43e746d187da2072000c04900020322366c45b0db21b4420e86cc938b12fc29784b6800b001417649c38fd207cc40149c188be26fe0c181ee937b04cc4dc49bb841a05f40f745038a66140a147c45f08b60a9414749b988be117408f49b780ea12dc24c84bf019526d604580d0936706cc260852509b126c60648049097a14cc25249af88be26b622d82929357130c0bc81b3093a136a4d4c53d0a4314dc29044bb89b601d424e84ba934f117c22d828c934b117c22e899e9347117c0f549a182f206ca4cfc09302452676114852b80ea139429984b2893f127c295499b88ca10e416a83529333068c4ba499788be11740914995886e10bc1fa447b890211ea168c2d113270ebc1a9445586e21152097c10b025d26462438452931f121c228498d8302006a251c4a309e9128628d84a109fa0a6a4c5c33506e22622132c0ab04c9262605c8354930f128c27a829a89d30a6c12c84f50a7613a2132c23904ca0932056c33506e60ec40568354930b08e4059824c8133026404b844287b3005400b83d88a7311cc21185390a76149a4c1c3df130311ac1a9497f88fe114a4bec28504ad25ee007801705c925e613e897782fa07a24bac25b049525ce244845884fb117c13e49718472092a0c0c17f0302110a4b7c44908a125b6081896b861601424b4c431087a0d824b3c48b08b12596223845687830edc1e0496381f20e3a4b0c08b017d257e1c5845892bb104c23646b388b6117c359436586ca10cc1af495b8ed20e443b6495983460f9a183c30700a1255e19f83410882092c4aac1ad12a7066400d4951876611b24a7c3ab08d925361878396929714ec29c494986720cec00d4947850209ba4a2c1830379) (ReplayFast.packedGroup 6 0x8b420086a10f3508b601f86a10f2101fe11687b080af00fc40587ad0f32015c06b89b6808f001c0108087043a01fc22e845f024602340418015134a083c22f81ef008d01fe00387c70f821ed401083f100b2001c3dc807f09321f12000c7fb0f5a1e6412a80d70001083e03e807f0db21a8a0f0c20f0cfa2002043c007023e07843598087080220b2043c1e1010d086e01f87b110221ffc0a882551356044210cc45d08be048c0468083134a001c08f803f00b210043f887910f46035c12a80c90982149425c807500fa01dc3e689bd0ef907860f089c103fe117422f8123002a06f421b842f07e507fe003868e83c3001c08f845d08be078441f87bf024600540f78809080220ea0f0c0070042087408f845d08be07fc4d28123002a020c04681ef008e01f403b81e1043610043ed89bd0f050786217843707fa203410c81e083ff001c08f845f0f8e1ed43e089cd00b207fc0f7877502e601dc2e34047800e047c01f804700ae01d425b852f097e044420087fb0f5a087c3cc4111807e1ec43cd821f0ffd011e01f804702221fc43d1805904aa01d44e289e085df05443d887ad045b10043d1421f84aa277a10dc7e1137a1e1a10cc81107e21fc20f0c45b10221fc43d1847104aa1a020dcc21b0fe1007e00f815581ae01220a7c5030949021e003845d08be1ef404388068223001c22e845f0f82202c043c7cf024500860a881550f5e26943e14007935e001c03f86650042021c10c881a810f0084332845d086e10bc04386b3105a20ac200883307e60fac38d4087804209b4332808708be117421b8463037e0f8434c40878042199404386b3105a1004087c7f90d66117421b842f07fa20ac1f8871a810f117c22e8665004209b422d869f0d3a10dc21783fd0d3610743ff86d5107d008e36a87fe80431994003807f08ba116c0108815103e200440d89c108e21fcc01186d10e3d008e003807f004220044e08994804319940038077086e10bc268874d004227044068839101e0fcc1f586748043001c03b878109a2199422e8437085e116c1fe821f07e21c7c010847105fa213a010c45d08b61c6c38f86e308320cac14740098a8e1762003c9af0cca00844e088390046053c02a803f0e4206e401089c10cfa01d425a85350a1619941898023029e015401f8721037200844e0867d00ea12dc2978507096a14d426f84c70cca117422d845f04da1a7434f8111021e00240038087024a07840f881f503e608b420e82ee845b1e6c3c387ef007201aa011c14f00aa00fc39081b90042270433e80750972149428988070046204433283b91079008e01089c1100e20440a78055007e1c840dc867d00ea12e42928513096a14d42858665077220da010c021004619943a84023804220ac0a78055007e087403a84b90a4a144c33287e30042053c02a803f043a01d4259853309ca1c840dc866508ba116c23084630cd2008c41f822d0e4a105c2168726845b117422f841d083608b434e466980422022011c075096614cc272845f097605cc2a381ed03e208a2010c14f00aa00fc10e8075096e14bc26b84b50a6a137c26384b30a6612943908021004609b43fc86690d65008e217843707fa199402a845d08b6117c34e869f0222043c34d8007010e049420e81e10f36008c0f881f5007601ac3c34021885e10dc1fe821d029e1c843328055007e117422d845f00421fe440386b307e21c6c25d871f02e610640f681f10a5500860a78055007e087403a871d00421fc238ec42f086e0ff40a78055007e087403a84b50a6a142c390845f10aa1c740f54855902220dc1f886748e3b07c438e474987ea1c7a390c1b90e9108b6141822c8e3b015401f86650a8e2672355c47107e21c7a147c45d08b61c9c390841d0e39086640a85c1103d06e60dc814d0d560a3c0a741b988b6117c149821903722704332883990121d4641f882b107a170622e845b08be09b4238869e8433116c22f82930372270402a803f0b82086403a84b50a6a142c0dc89c1106d17060dc89c10cca015401f821900ea12d429a850b0b82201c189c6b3062620b22e0c055007e01d4332845d08b6117c2e0826d0d3e11c43a848378cca0154428880d108a0c4e15d83128b8312e429285130cca0ee42e0414f829a053c41841b988b6117c149874b043a087c0a68055007e01d425c85250a26199421b842f07fa1f8c0a68055007e01d425b852f09ae199422e845b08be1d441f8869b0e3e09b41438471101a27240dc47e38ffa0ee43ff47b7806e01b210fc66508ba10dc217845b08be20f441f83fd08e21a7c392871f04da105c404821f0e4d1e063f881ff0ef51d363c081ff100d1aae22d845f028a0a4c3eb449d88be127435544d1902207fc3c34021896614cc268845f03d607bc0f8817302fa00843f145c7807e1d322e0c4b70a5e135c2598533094a20444e087ff04fe087401f845f0b8205d42e381ef0366034c00a825501a21ec23d9c21304361fca3a6c3f109751aa63fe8851086e10bc22f883d07fa0fc435446658cca1d3a36ac3ef10a91ace4d78836804700fc41f802310711abe4258437085e116c22f83fd13a21aba351c07f00ee1dfa10cc4a9100e086441b43b988e20ee2350c0d701951a3e08f89cd0f8d0c4e20083128953085c254468b885e10e41b3402380460bdc025449985fa)) (q (ReplayFast.packedGroup 6 0x3600f8007134a00040068769105a20643d681c9039e1ecc02087fb0fda09540ba81b309b614542588023137a26e43c1812500a601ec0fc802700b9008e003801f001a00043b481c90ff6073c3f68175105a1ecc4d287ad008209540d984d50a66139440c8109023e118422f82b70fb6020414b86570452077c0f889d8801b042408f89a508ba10ec231845f00b2017c0e481cf019600344de81011372048c10681250262003c4d1825100a2011c01180250ef200a414a84ad00b205444ce843708c60f8403d877b04aa16fa014c42f08c205bc135838b08a100960238463041a032c02c845d0fe61e4c3bf87e71002151401481f702ea06cc2de84db061e1454258806080471e843d2879f0ee61e243bc817500f6009402e84af0a5e134c0c7400d934a032c084800902ee1fe43eb881510661fac0a3808102ea084402c84bb07de20aa004c461056e0164084811f00120c444d280cb0f66032422e845f0246020c04680230f961f243c5825502ea00a40d9800d0552136a011c45d08be048c04689b9024a05443d989a50196008c040829700ea267425981f10a66268c266815f01aa1e340f987908047032c3f987930fce15140ba89b3004503264d2879d0f4a1e7c0a48081052e26740f881f313461e8a042c059137204c409289bd134a00043b0875713ba1d4c3aa821300820544012808509de0172042c00103e207d44d1875e80ff01143d54023810a0354064401f8002007c0e281c70ec5007e003801f08ba117c091801502f2003c084811f134a10bc21c802313aa015a011c1d10045015e0008762804700043b4875f08021dc200fc0010046001c22f881d003d00860108008803f001c00f81d1039a087408880d3104626940658109023e01fc0a880f50fee0334260852509b2268402b4111821e2694217843900a20c2c1b1410f805a119422e845f0445008618787a7004203d612a87f68043008433140cb8082010c3d0401f8212047c000845f0ed21dc4200881d0ebd001e0008007003e1d640e487ba803f001c000801f000e270423180cb021e03d40e481c3040e208c136845d08be204c41283910b8a07cc3f440f5821e09b406580071382000408880f503821d8a07ac0010ec21174231845f0eb6081c07a41118002256a087c007138200043af81c91005032e00381c7000207143b1401f8eca07244104007800e007c3de87c30f8e11c43dd87c70f7200043ac843708b6118423181cf085a1f141f084210e6902260188306800f001c3a5402188b60084141866e800f007c003884b108a11c442588190ff610dc217845b08c2118c06540078112007c003810f02221ff421b842f08b61184231842d07ea213c21083ed0d9a1274141873c822310dc217846108c60442003c00710a1022600f8437085e116c230846301121fec40c884b108a11c4065c42d07ea211c21083ed0e790226230801f0566022421b842f08c6032c0a987fd022310b41fa811082a7032c0878437085e116c2308463085a0fd4088884f08420fb4270849c8223117422d839108e20a3c39284170e3d032e08782950f66053402a80010ee2073c0658787005600043b8842f087225b41ae40cb8fde01ec0fc80ca821f207c40d839108e2207c3f9845d086e10bc22d86d10e9103d60f985c481971ffc021899c8113118400f82b70f6602243fd88190fb6010c14b8081108a00043b487db1096053402a845d08b6117c23880750d821a4c259810b0a66167c266849502c2057c1dd80d312d6210a044c01f08c20adc003874e810f010c0da402188ba117c32f865b061e196200fc0210002007a010c02103ba032c3a684e70fd6009c3fc80430d6620b402a845f03de05cc41582bb07e2021c3d48089001a125c29a8505132d021e00087650042117c04381ee81971a2c22f802103de021c217843707fa000422e845b0eba1dc43b389db0d561db2043c015085e10e406880f506b9008e011876480af1f940ba81b28047074441040218d1e015c010882d108a212c13684710d5d0086010883110a209b420086a8804310bc21b83fd072220e40118021021d008e22e845f04da1704011869a80bf00043a3405780021d7c0e88802808f011c10b82150ff1011e0dc8806803f1d640e887ba800f0e44004400188be26b4000882d000e000408f801f0ff22704403802188021aca00fc007000205dc00f81531061007e0438001000e05dc3de845d08be048c046879701ae083c4e984a50a6612f4041803f01950006003811f000227040ff89a505de011c41d8001138207fc22e845f02460234043820f134a12a401f805900ea001c08f89c100fe00fc2598533094a0084200801f0f2100862598533094a00fc00f879a8003001c0108087008e087402b845d08be048c046820f134a000410e8087008e015c10c89a300b2117422f8123011a020c10789a5007e01d425984b70a6614bc25284bf0222086c02f84c30f4205543c7405f80b200fc03a84b70a5e135c259853309ca12ac0f88007023e08ac4ce84170a8e12ec0db830f000605d412a805f0f3e08043b9421b807e1e943c9821f0fe5086622e845f0246023404189a50432086a02bc0070f7d011e0438007023e011c4e081ff134a083c17784a903fe117422f8123011a020c4d28007023e00fc02b805900ea12dc29784bf00fe) (ReplayFast.packedGroup 6 0x8661d782dd043108a60f282288913122423646d1867e006a366c23104191aae32886ab0c711b06242808489af113c1ae440788920d721cbc40709ae0e5a359c18902fa0f8233ec43d08620d7203ec07d04fe19f2357c2850bcd1aae31683f10ca91a8e31186a30c511aa6169856e8d47186c31283f10c391a864a281d28d3f111c1f9469d8bde0a142ef469b88321074375469981a20d9a349c01b04820d04221468f8e560edc391468b845e08322a2c5450ddd1a0603e867d8a7e11d233ac2df0cdf06ac1f24669883611d2332c49b128d15be0cf83e68a9305642b7451382ba152226ec4dd08e90c0628983008cc70ea425445c78746171a32fc28508ed084e1d382128cb7096c14746598912257a32bc23900e9135623f84d486ef12241bb44d1890213422ecc36f0365171e08b83368b8b0f34012835e8b83111c2664005887e0fe2001c0030009100649789330802247a2dfc3a906a916f61ff872e8a8f151437684170de5151620d84190dd115061e783f28a6f09f40fe89788a6b0f5c00d453384fa0a4a0c1c18303d114c604980d08a5f113c1f9417b82f606f2296c3b3028514961d783588757103c1d5802988b600a221cc43906c513f6240846c878f0a841e180f581ea13f21e2c3c7078a11b2291c227054114760e583e08a1710f41ac44798a160e3a151c2a308f1146e20484ca85570aac2364515883614361428474860b110417fc43506cd0be617c82ff11110c06180893b060a24f2180c3010a19144e17b82fd05f624fa288c215139d0bce44882f311190bd6447888b05ea224a286c3031285142e1d7833506b1134e1e783e087f7123c26943f787f610c41fb42bb91b2036c47740ff86060bdc496403f866a0ebc15d400b81fe0d3c1c740038016000c01f450788120f7a282c41108d9140e22484cc8a03220406e886a89ff035443544f389e6036c07088b889e7230c06b88ce821b11dc086854089df0a1423b84eb853213a6087854289cf0e9c08b813c89cb11144bf414d882206a4043c3070495001600280868297052c0a684e889c30e9c0a144df8056014226dc481010913661d281e08963120c1b684a5079a009425844d780fa144226ac44508a1134e22f846c89a3112c04244cf892211b21f8c3f10725133613384b289970f3c1ef44c7847a02a41284393876e0e4a262c41300d20822261c2c905b2006a260c285053512fe01b8072897b066c12940cb8896032a25dc1f9113912e624584b78892114a00ec145003912d622384528967122c229437786ee1162258c335089a0d82257c169057112b64a584748957102423644a987020d4a252c3a906da09e219bc33700fd1276235813e89330dfc23f826908b104b603e84f282570f3c2214127825a049c462812b113104b647288bf025a225a093c127025222520c3c1870312110a24bc443031209f224ac25d08fb02bc129447b83fa27aa017c02f00a111e60b78153052111c60d1870c88cb0eb41b68455866a262221cc43d07f110a62248428885700e4061442986ee12242284103820601421fec27505150fc6288807d0832100a1dfc3b300d2050a1dec94b08e50e361c6897287770efc07a85408773098c126439f84ce259a1cec0ab04990e6e0cd824a873302cc12e824c87230ea41a940c5811a046a060c0c5001e03021c5c41908e90c4e1a9843d07bd0bae243846c85c70b8c00982ea8623114421883e0860f10fc1f242ef87460cdc1aa42ed8352094215dc2db06b10abe247823508590aa616a8297866a0d5a147c1a304a509ee246846c820f013c0834279866a0d52136c2db07c908b62488167056908ae1e883de845314641de422385aa260a10fc3d30035087624782350571086e0ae83c2843302dc1ac404587a6011210bc33700f5084e08b8080841f02e412842018346092a0a7c53b0995052613a8292807f05240a7803e83ff00ac03641e1867a01ea0e8c0930235071e20983228097110c0c0804a83870cf41d0807a83730ec423641b782aa0b920dac2af08d906ce19a8352835f1134241808281df00e4045824901de02f20c7c42b085211b20bcc485010505de1d7846c82eb102c4a84173817e0314047824a804f0dbc19a82d0803b0074094802682c30064173415f821e0a6a0aac2bf057a110a0a9c483089a02120a8c48708b1043607a83bc809706bc022c3d1003500160228004807f00fc025405580aa04320a4c04505d9047e29884ea822314dc286410f8a0213fa080c501098903d628e851a80fb14b4291402780fa00fc01340eb8762262a066c44908a9032e22d847a8193117c13d408588b611e2041c45b08f9020622e839a80ff11741ce407b88ba0e6203ac45f04f1018622e839e80bf03bc4da405d888e263a02cc0010ee10126000876a808f00043b2404180021dba014c48308d9009e2678048804b03ac4da40238922253a010c413040d007e1bd896e801b12241ba896e801326bc003c00d1046001c0068820800f001c21789a5003e0024042845d08be048c007843913a900260068821000e007c006805700b200244e081c303c200840f088130fa605440208081052e270c4ce402180b2269403f80c88013001c0068461003e0acc02b8009134a042408f8021021e119422e843b086e118c22f89b9024600540468143049a01a40d7831d07bd))) (q (q (ReplayFast.packedGroup 6 0xf5434042a182fa0194386417d82fa019438282a10c6111ce2568526878f0a1420c87228783089c27543bb802a1de20bec50302f90e4e1b8827884cb0eec23b417d82fa019410983c709de099432286170c7e0edc187876b08e618f430f805d0c81099627684ef04ca03ac37c870f0e1215dc187815d0726079428c83c089df18ac075870089db17dc07586bc893311241b88450892f02e412643c780ca117c1d98755078e1904075870a878f01941e38497015a187a24bc3c700ca0ecc224861f066a0dc413c80a701a20d821e3c06502fa084c07586bd0e0217343878227076e13bc33843b986f6115a1cbc37f089209a422b428988be125c3a6417d80ca0a240be861f08fe099c066428989320c5c1cb847f0e7a102c03282890c8217dc30385b90ab2089c1b5815d078d0406080851e85130a24150c23901720ee2144c0650586187a12fc011002a030a0bec2890472097c32b82a102fa092a1cbc065058618fc161831700ca181c30f8397042618aa1cbc617061e0e5c0568558872f0dac1b88840862f11fc00f42c384c61392088c13d027e00cc061406584260194088876308fe1a8c390418186d61b8209bc49f09f5044603281110e4211143b781110302187408881810c460444390806509aa060430d85f10c260c3c1bf855502ba275c3ec411188be019408884fd04721e4c09b878685430a240f486568223060408887210a06188c30d85f10b6a184c3128227061e08dc40b4111822208e40c0875b0e0d0446088818109da1c0a088c111030213b438941118472266411c818102221d6c2e741118ed208e40c0811109da1afc2bc86fb044e02ac187825112f204241cb81dd0cae09fc14c84f703ca2532088c76904721d1c0c0875b0d7e1bec113815d061e1d4c0d183e305860a8408883168ed308e40c0875b0e291d9e19f86e2847f09841ce406580ca08fc0c08712847f13b40c0862280cb01940c08703030213b430d406580ca08fc0c08706847f0604276861c845708e44cc422984ba0e72032c06504520b4c1154229830208a438b818109da18a2114c065030208a439086fb061e0fc411f8714845301940c084ed0452121c00f44ed84721d6a11fc2390e8e1d4c204823f0a0e13b41f0475b84c60802276c11309d90ef60d183e280cb019439083bd0d4708e4207878d02261d1c3a983df07c20b344aa43bd80ca0604383818100ca1c8411c87470ed2044c38b87030e2608e422f86fb076e0c3c2398711079e113c221833f0f5908a6309861b0c460c3c3514065830208a4032822b059a1d6c30e8503045201941d9845f0ece08ac166875b030216d431186250c52186c2f88419044e0edc1de84268eb7103c3ad823904fa044c4a9821e84530604114878b0c2508a60c0831504521e2e11c874703021da4089878b0f561eb6172895507c51eae19f845f08921e2c2214747816a06b4128471b84c6114a114c61d0c36188c314830f0d461d1c38d82288f2f1e5c3d4c03702811e9e13484528f4b1064286422b80ca103c11547a3844e10923d0c2d907c50ef61de85268f3f077420247218302189a120c3cf0a5d08fe204878d0e4208fc12084c287f306ec1fc479d8812134a3cdc40907cd1e66226876e84530edc11483928ed31da44bc874d0022006417283e28f2f01bc0a0479388121e323c8c01100320b923c7c30f072d1e363b4897907c11dee0d283e68ea71e2c3b4422b8ea608ac3bd40658766103c03282df06451e2e08980448ed310fc1e9874c8eb71acc3bd46ab8eea01d22e3c11312f106063ad8181059e0b8419a84490d5506063ad82e1059e060411c80b904a206643bd41818eb6171c17082cf03020cd422686ab8eda1dea0c0c75b05b61aac3ad82e1059e0b6c19a81810ed218e20c0c40908be134c22781810ef51da630c864d0caa18b432483b70ed11e1e0d182508eb7117c1d8875b09fa1e1c19a835306de0cca3c4c41708091e1e3ad803f014e02b422683350d311d6e2e3875a8f070ffc3244539883214e23adc75b07620cd41ac80b90f061aac20787658eca0f7a3c1c5070ecb0ec419a8359016e1d92355c64d0c5a186418786aa8f030dc426a477f8eea03223bec3350dc51dee3ba801b0ef3044c3a64775847e090400d477382de04f23b8c22705311dbe2428289010513f620484fc8edb117c11f83d308851dae18783f08ed30c3c239476788120baa3b2c3b1087a0f4c36cc3d10db20d62390c3df0e420f9a3adc3b1066a1d6a3b1c40f0e791d861bf89648ebf0a440644111822213da3aec3cf07c51d6e1b883528e3b11fc38e4751866a1d423acc2db0eaf103c1ef475588160baa3a9c3d307bd01761b8805c8ea30dc4203474f87ae110a3a6c1e904f91d2e1e9819507c11d261e9819707c11a062278442807b00f401c83588807107434084028e8f186c314861d0c420edc239c403135211ca39ec45f12a111ce20e84728e6b07a403a472b886a10fc1f9472786d2135210fc3e707c20b7c10f4725846a0aca391c4eb0a191c8621f89788e3f11244c7455782b6055c2ab471d888a021238dc36900b904ae227812a8807107420146ef8442081a376c2310dd507fe0ff820c8d5f1abc327415f82be150a375c19f040d1ba614880748dc7116c22684428af7056c0ab857a8db3029c00d46d5822605022a4c5490b35) (ReplayFast.packedGroup 6 0xb742924725879e1e821f9c3d507e507d6209820c834f069c34641f383ea228c44d81f31141140628087248d970cd43ed427986e609e2353c2cf05c20d4435842ed847a0294176456d882e0ffc2114569886210cc11141f983be1f4a0fbc01b12920b2c3dc407780ee15b414282870ad107d60fa891b03ee242a0fac1f903ea2422346c23904a119ee0c381ee8ccf1da4386465d881a08c43db45738cf61b2c14086a685070a0c33382870d190a0e14282830cb915b603b856d0ae5159e0bd81da80ef01dc2b3472591e621dc06f88ce8ac7195c39240e581be039407388b480ef01dc2b1480b812e046a404c4870931201e0ab817c825f056c0974803866a1a02387c40903461c3a400c3b3027d1e760ef84a7844e129a363c1a30f3900a61d6802887030e042df465f8d8e197a3ffc2d50bb11ff6118842c8ff7104c4a847f9890e12da3fbc8ed01b6235a002c43500091fce19e80608fe3112422b421f881e087a3f7c019002e090a3f6c19b0ce1142e1d782db0a1609b23a7c45b08961d3a337c41105c219ba3f5c06d04151fa61e9819704d91ede0cd820685430a0c15080f2820f0df4083416782ce0f3218ec31d0f6d1f9e48988dd04aa249a332c66509ed1bbe14089470532077437747e583ce09f20b0c01102c11f8e01980728fc3067c20883e08fb70ebc16d83528fb3074c0ea804f04d51aae00c80110d551f5e22e83a308d900ae015806e8fa70a1c13747cf883210123bcc4110ef11f3620783e68f730ec41ac43ef92460fbc48744a7928e0a0425346c789d213021f5c6c7122a0fac48b46c787de0fb44a045018a02039c06d88da8b53005405e459f801e167a0dfc7b9037e217a2cfc01705cd055600c8017048605522bfc41107bd030e01680c28aa31544363857302b2167a2a8c5510b52055c2bf455182ba056c2a847cb88120aba3e4c0b304a50ee622483b88f8f098c0d1824b086a10fc229846707c11f0613087c08f8b1c0c00d80a104991f0e059838906ad1f0620481a30e9625641f0824f057e00ec050801a8f7f14c41b347bd888210d41b047bb86820d8a350c5c104ce1a823bfc40d07f5024e3bf809300351ee607080db116d0cde1d183368f6b035c06a887c80f70e8c03d42578502095a119c40d091e08cc21647b385aa132a322c0690c891d26204877a89fb116c27e4675882619d22b7c4110add09b6207826c87430e840404115874e04520a5c4110e9105160a2814a8f6308c40cd81da8f5b00ec4bd80be8ef3067c2694701805a0142359c3df0e96130a351c03b05c912c611e824c88ef0e142df427b875212c210ac3b708ed000e204800312b2068c38783e1087a10dc21f843104f60944005835c8007000c04d83b308121d2c31382db04290bd618082f48137102416f877a800710243a58003033e08c437683e707c2083421b843f08620f4401b87ad04f606dc04d86b282870f4416783de8207040c0a1404b87ce0f841e882e48007000c2048701009506fe07080d510d1012e204874b0812189c1d88003085a11840df89490d460f9c1ef8359087e10c4053804a8d47189c0df82cf0d46189c20483b1055e06fc1a780ad00de1b660b78142837f1024170877a8007102400184d3037e15861e7861280071ec40e681cb00ae102413d87b1032a069431383b10812000c10ac3df087a1b62001c7b1046a072c0df81cd032a06943bc81eb0c4e0b3c2b0800306d21a8a001c06f042a0d3c001421580de05bc10a47b1846a189c20483e707c20b841e981bd0ac209ac3d7c05103ad15860568626842b04ec29884f30abd01de1418560800724c4495891d1152220448882fd07de01dc10a80028f5b123c216477988121de4032409b8eea026a37cc2e10df1026e1d889490136006a3d5c091028110ae0a1813f011a10aa3c9c03b01851c9639286da8f1b006c089877e8f170cfc16046e1835a1b820fdc1df03f513fe48688ab03ee247a279c4f310ee13fc430477988be09ea3b7c2cf06720d623b4c40907c112ee48c84bb120d185e055816e822b045430b4763847209323adc75b118e218c06d88ba8eb71d5443780e111a51d5606a80d710f51d4e14286728e431c842ee47258d6e0a043444723824604f2079c2830535026e35180a70226026c09e80f30ee51b864aa87030e45195e32b86e08e47029412647218e86077c35b470f87c210fc125470b87c210fc1e883d304a21c16052801a8e0708ec11e801a8df30b3c37c463d867a18f2380c48d08591be605c86b08d671acc0f746e18d220a1c33541818af2060438346b1898e094411d801a8d5b1ac420e86ac8d7b02e412946a38762252400d80a706a909ee1d6827a8ce302ac129456d850215b232bc28505061982244c3ad0911023e0478091088519161d981c68c8311a409e463d874e01ea30bc34500fd184e22783f489df096c10e43bb89da092a0b2c16505450a86274847482fb0a140af850c80cb0194150817d0e510a86032817d0c8605f40328239054202e41288979022e1c64084824d07761cdc277825b0d9113be33c8395876e197c0f2c53d03ca0e521ddc239054202e412883bb076213ba2dcc44f088614d61ea853487f30f5c1fc457785960d62277c45f09dd149e24787248a330dbc13c44ef8342064c276894906b211340aa44ed8326068400d44ad867e)) (q (ReplayFast.packedGroup 6 0xe0619c83ba85af0b5c163885512920e02340c1bb119d15861d887fe89a7228c12d8975049a068445441a591a6068c269825108c606941e7856103761a0246cc7c5002a0eea46ac1a311a6098412548d3887e08ec11e84c30779080e101806e904b0b54444472586de20920e3c261038e1d8a0d6c1ad0e4912560d08494919f079c0c541a5834a1c9226bc44f0fe6135c1b3837d0a61232616a856e918f0b543cd48c3858e176245fc81b0d011b3603186cc83ff08c4206865d128a066c0ff48bb8e8e068c38548b984b622da139c2350ab9031613980c5049922de05c8693049a22d616b82c70e05227645081a10326227208ac33d022a1a62455c33f06b9041e130810691531b441ae48a388820d72450c24b04a602d4381489d84ba1c0c126489b83be23aa44cc291047225c44bb8074907708ec41d4439889e10e244bc40d0cba066c1188945041a07540e9826109bd012e208804a8ec310343b0404b83ea0834031804a912b104c0bb489385c20b3c35888550376184a3acc3cf0eb11be60d186f9111120460d1881091230b3c11d88549063068c41843db89da1a321a3c3db068d07fe0ff81d4911f0b343ab488b811e02fa10fc40f043d22260d1887e910b06940ca801a9073104441c488187c60f9c21e898090ff0f8c3d0887b87a20f4c42a481790aa205a437c04507bd0d1e1a3844290d70f9c1f082e10089087e1f382cd043d21a61ec808e90c70cd41b348619292110a42ac0bb10a9217e235846908592156054801a8b8b096c3b1823912ea064c0d085c508be1b4434085b9103602a405088548d031b44340485b867e16e242ac23912ea096c428c1a112f21d8c427c08d017d213603182e68b8b08e412d839a87230db41c8445587520cd4252836d0b890e9e1d8845481030e9c040480180d22002257c491095d212e12d8635097a066c11780b500a2076a423c8e1110a036c47c47ab85021eaa422c72700c91e5e0918796853b089c14e484382460502420c0b90ec505560aa82e6907f075c0188050907b14c43b9483b903a09423fec23904c20e6a3d5c1df02591e36209806904151c1624187548c1710343fe44a180e612fc019835885df09844b842d186e60bba0e3c0a1077504de29181370f4504e625083c2817b079c1d98069017a0af40e340bd8f1a006c13a87aa8123182c09c80bd01820244168425d816a1c120b4c25d092205a415a48398352083241bc40b02ed1db63b68250906702e4107844106a91f0e1da846c8b7f11042df47a981721ee23b6c44106b11bbe20881b8853f104437741f580d207d207ac0f5053d1a4e05c87b908ef1104126445188122562219c41708450e6601d87a8870f0dcc1c343898e7224e21c3c0b3073211041aa83af04ba261423b8387071210d412e8333105a149a1c4c3890f8a0b1c3e1438784760e62189c2d5070e114423384690625088e2188433070e088a265c45f0eda1a4a1a4c08f0692132a174c9bf04090b9617482e51063103c269482d85161b04149482b92920d621f8c7290e6e1ccc39883f10e31208622e88208f8725243e1482188860d0e1a28343003509ce139880a902716f449844e1827613844cf47398e7220820cec411033a052c261480f88820ce419d84ed041d057e0af86688fdb042c3eb4271821609c23ebc28103c609c23b0c19f04621e6c18e820c8eab113440c473d81ba216a0cec3df008a06ac1f341918322067400d4391866a0e421afc33506bd09c6140827081e7056c079471f91921ed446a42a1883a0a820e8c33d010211340e883608ddb167c1ac46a9833e1e6a2b9c1d101010a0e14185728c9f10fc21a89bf07e9046e08d807e8c9b028c058801a87130e2441641678922059a325c4130d51191e24787d68c7f09a43b043f3889e0fca2bbc3af0aed18d613087ec85530dbc15442178746085a305c1390aa10c2e18588128bf7113426d45e781b21d522b3c4110dd915762b381d880f70cd4056807b0239132e01c898c81f703ec38042a7854e11b213cc0b304f10bc6326863f0e3e11fc243864b105617ec178860b0aba0ee2178c71f08fe193c243864b0c6a0bc4323841b0bce2132178c71f08ce132c311871f090e0b6c40782f106651c9e20681b88d5f1abc032471f8892179c228463586d21c7c31a46af88261cf231ac64b08920da43938457105615742fd45e786e2188a086c3b7021915762f3864f101e18d435788310aba057414d84f909ea18fc08f894b0a2a191c1e7897d036306c4309483184d21932416c0b105ae0d5a415c5030c9920962278823866a0d720b3c3ad02cd203e214864c8e77065440746eb882208bc37547398e721cec20e87408e73106420d873890431cfc3a284170e851fde3fb887e88e711cc211481f822e1d32083c0ab020d1ff624387fc85a70b4c3e6481d8022005405f4791802a00643c8821f05d1206e05a80a50a69206614580828da30244368412d880a04b413740cd890e03323ebc40d0fad205e0d486b08d4f023408e4551806601b2183c46b0d4e0c1c12844a38aa205c4479429d8502251c251829c8b7b1b9c2de8732902b00640f6481381fa1c02408c2610ce1203e02283e2901b102c246894e834f02d40d346cd881a0674366477b816a1a32359c6b30e960114261877a8f6f1c0c12847a187c6149621f825085bb) (ReplayFast.packedGroup 6 0x22e4386403584b60024024804d0069012612d824b086a12cc12d876d0496002446987250e1900d612582530012223c1b78172804700bc028802d04a5002612d8008803b20443864009803a00244cc865b12ae10d438080fd01da0d8a00ec01d0972008c1c3870c804700bc004401d84960024129802d00a203f407687bc8013002412d801d02ce0de444e8023002e0cfc4cc80d105fd008e004825b003a059c1bc8465113a005c19f80d106ce0c9c21882e30f15007612d8009003a10ec114824d017212e41c78048803b00744258008803b0074115801d0f8e008c004825b003a24540b1838f06021ef44cc402384b600d4004825b003a166c009801712ae246c01180ab0ce2041410184e08047002412d89150046068c3b64023889e245a00ec00904b60074011848f0bf60acc032829280470024032800904b6008c12680b9003a12e41d3803480470074004825b0472008c0b18035856211e415c4023886a110412d80230972245a011c00904b61a4c1dd8332803b08d40118035003a002412d824d016a0294114889d10b612e40c0838f102500760118035048e08e411e84350012096c0d084b3003a058c08284e1040613641d98722806b002412d83b101721a4c420824d11d60eec11e82030c7a210a011c25b0012092c21a86bd0ce212cc00ec4350882245a004c00901420cb407c819b0142124412d801d095e0ae41808023060a0932011c0a1003a03e401c825b095e124415c830103261b443d9844f06cd007600e825b0142093401187630799008e21a8441092205a415a830106cd007607c80a103460ebc1528225003a0b8c18d8022803b03e4050825b03460ddc00e837905e61b9a00ec25b014203e41d782a5044a068c01c8247006a0ddc14a81a9017e02340c685c50b7a1b9c07f882b0a9a007442c887d025221ca0c6c0a104b603e41d7827f034608840c683770e621a942e981fb03be138c29d826e879b054c14943af8142096c24882b5004a0f241b240f984b603e44b8882d04950896248836d07520f3207cc25b04a6092c05084350882124415a802506cd028612d805704b612e41d780a104b613bc1d3824d088210d4112891681430ebc05080f904b6157412d85b9049609344cc81930736100426c8544880316f412d847b08021c4a2dcc4350b72068c2de825b0d821ce449945b984b61db2050c3af04b621140c981a101421cac12640a1889e091c36885b90142245a422c44f04b6094c12584410962245a23cc485052503fe07f8882875f03e41c3825b075e1c6c23c80a9108a13b4068886308621e2a422c25b075e1c6c19a824b087e0b0442244b189620d9a3b6c24b03ae08ec0de40f981f20cca38fc25b03b512c6078835c81f308d407c4225874e0934220843504490e9e012896306c903e6247825b074e0acc07c85fb052503e624782b90ec603e40128364874f123c12d876e8603009425880d080930e9c0c080488017002c1c788e104a10be633e83e085eb1c7c07080db11790bce17a830105f20bca183c3070ed91ed61a9846b07c90eee05c83ba87c70f8c3d083d307a20972353c3b107660b8a34ac18f03b5151e3da88708a8b08e423bc6a70e990d5e2a3854486071c0c34a42bb88ee0d5a07fc0ff0575007618182f711fe23a400e88b0905b10d4416482b91fa239c456801d1119208600b8013017d1f7611c868d0e9a00ec4274087881e0b34043469b847220820fec1fd12ed151e2a3869a8f6706f40ec476f82d60ae2179c30105e51d5620c84728e370d3c1ddc2cb12310ebe1d7833b13260d5416580a9108a0eea383c2db066505de20781768deb10fc16046f3887e0f541eb869590aa09322e6c69503be17322bcc5a30af21c1c0ac87dc8d371a6c37a41ad83be173a0d4c24b049a00e44b0419985aa06b43d9875d08d609240cc414d829a06a4080c91104a503a608080e88a8b15143794685888e1c6a33dc67b0f19084e10987548a17142c13680a30162011233ac6750352053412580af123906660cc882a8ceb06a420982510cea10fc3424675835209443db843f0ce909e61d7827885df068c177476d8ede1db417086b08f831f040d1843f0ed1247e353827c923b0b34381491b8aee255410f4919908a093248bc38f06b9245634982cf0b35244e1678702919f0f6437148a390d202fa0bac48108b605d2450c36f111f10d4451487b889e0cd41b6835c8f5310441f0843f05d91d1e0d182d28e171024176c7470e150676176819c8aaf203c3d445138aae144a40bc45b09021c9a361c2db0f99164e136887b0a1515ee208814302960f9c17088168a93164c2bd85490d85211622088ce838f08e40e3483388be21123c8c36d06bd1b861d888328aef0f444474339867215da2d2c0110f21166e37088a08b27166c2a6815d0b49144e2898592922300ec0b9406780ce00ec19144c182ae13020c5c1bb0315243e209819b097a0e6c11d890b02e6019c486c1ef0415242e0f7878c91c3110412288e090c3112c22d88609213234c100490784c2149e29384d1052511f60d0847c8cc70b5c33140cb8516032a430c53510c123ce1ea876691d7068401d825291cb1104470c577119d236e44e82cb0d25236642a84ed04a5233e11d885505ba1c0a269c44f07f2134a428c85112e122a6130870311b10cee12d84410676)))) (q (q (q (ReplayFast.packedGroup 6 0xd414680aa8047008c083402b809e0fcc44e4013802608e4027839b00c9004e027889d01d6004c0cd82310cba26fc0e9401381d6004c01582c908a100ae0278035051a004c00c81ed005622dc08d402b802600d41dc8562802703ac009839b0cba193c44b4013806a013c075815100061b9c2b18013051a05e415e83f30e1a1a9c05c83550e3600ac0d28939126a0bf4443402b8056040a0a8c99102a210d424b41798d261144386815182a226440bc8104834b1cdc397841d0e61058e35686b681d7006401a828d009e03ac0c688150aee058c1dd81a482c703ac0278163006a0a342bb8019031a1a4c40a811a82c703ac2bb816283531c4c0d68696831b066c4854179886a0e720b1c035050503ae075804f031a0ee400b8019098622dc38640eb806a0a34003804f031a0afc0b180eb0df21f1c40885630e7205e2075c04f006a0a34003818d0d4e0b8c05c84bd082a11b4075849282c700d434f872b0402124c1cd841502c5063600c804f006a1a4c0c6839b049607b40d1828d034b0a0c08d418d88821bd20bcc38f030224da0b9c1231086185c09f41638d4e11b2093c2c1113901ae0d2870c809f013c035837f0fe101ae035804f130a0632057c47d033619d420887eb073608ec0f740778b7a0e22035c04f00d602bc1c6870f00ed02be01a828d015e1f1c0d1824b086a158c2a081218e7220d2057c06b009e0e3403bc04f00d61c341c280b300ed01ae03580af0fe1046e40285cd0e11041e0de81d6815f01ac1bf804e80d701ac23880ae817f1ce439f86cf0a1a19fa057c04f015e01ac46a870c815f092c21f806b0cce092c11d804f04a602bc035870d0666021c3e2406b809e02cc1268441086a0dcc1ae404f809e0ee405f81a300d61c32080c15902ae1b1205fc06b009e092c080843f07720ef4386406b80d602fc0d08193009e041c126885512920b1c1ae84310581041e12388b50575036e2be815b0ae102fe125888f00d70dbc027c023009e08e43b18971034200d40358073817e02343af404f820e013c0d180da809f013c1bb8072820f013c1e4804f06ee041c126823d04a6068c06884f30b01041e0838377009d041e0358035051a01cc0d1817302021d243ae80ab8ac61ce449440738e1a01ae027806b00e601de2df824c80e701ac039802506bd01ce02783a900d602a403b835300e62244100407788820e02039c06b009e0ddc4da807280d70db4027c04f00d60e6c11c80230f62243c199406b809e0e6c447804f097a008c3d8834d06e20e6c21d803509262574199404f809e01ac11c885080d7013c0358077049a10d401a8457015501de38080768157060414689250cae128a03bc035051a05c44da850100ee02ac02387c712ca036c0d080bf07b2112404740db911e092a055c181105d01ae02780ab04a6093401181a1047a00d4405806b02e2036c06884f281b70a340b88077024e152a055c30b009e26d401a838f0f8e0a340b880ab00ee03360b885490fa902ae14682830fed013e01a8899009d01ce2808580809f01cc027888f0499013e054804f00e6054401a81710e0203340d180aa819b1c04054815104960484055c58101a21402039c035009e05c4055819303460684181801700e6093421a89910b02034401184f280e702ac0c981a10606068c027803502e21c040b1828d019a0a0c03940ab809e008c125825308760d3434a40738fee1602027c0351132008c083819303420c0c0278193034225240d1803502e2058c280835d08921602027c1070326068418180171292068c01a817102f202ac19c84f300e6013c1d1811a815700d408381a3032606840bc80ab089e036a055c107048e00d40d18193034205e44a480ab01b70dc40b885810b7a036a055c6f3015505e61818163802e0342083c24b088210d4083835c824310fc22088910f69041e125823b098e2364129824b08820d3c37a41058ff20e3a050c11d0ebd013e03b828d02e20484093854c809306f43d740358092054c0048035009e058c083404f806a01243cc810500120c94004804f070e01243cc848511aa125445480a10336006422d825b03520d0c2268179018a0182050c049090a116c004825b12ea1c7c2208435087e08bc0bc80c500c202840d4c4150f8500d6024844d0092096c01a81930342068c16181a906061c320d4c017067e1a620b4c73708321cc2024c009009223541c3816901fd0636177870c82d301241be8008820b0024027825b120e09ca024c25b0092002408280fd049904a607388f4820b041402481930252096c0d180090cb21c32094c00907520b5c19d84a8820b00244ba843f0092110411d825b12e2198c21a843b020a222c026825b00120dd4269876c820b0a4c11640fd86ea223a024c25b001200d40d18049049a223c21a84b301f30dbc38640b583be10740964049806a012405c81a301fe00d402480090172068c07c4049806a064c02481a304b61dbc234848b0e1a096c00480a911862362024c035034602d4004825b0772012206dc88311ea036c46e40b5806a02d412d81a30326068418180fd01ff0e7c38640fd806a02d412d81a303260684181800901f30dec38640b5806a07340d08009002e02fc163830d001200d40d0801706de02fa055c0570885028616282c0806b002412d824b086a12cc46980350093) (ReplayFast.packedGroup 6 0x1a3a079c01304c609842c040e78026098c01586a481bf00d400982630d91028635b85890d1205740f1894680eb153c2b2866501e501ce080807d02ba169a015c035005600140cd840d04620834346823900e604d43af40738056001403a81ff00e6009c015800500ea225a039c02b03361a34002840d0462083401982390026098401a8072805708e4002802b0142068c38540a18056019423281a4805700140098261005602840d1879b118e20ec3ee40a1800a00ac03a801304c2098c01a83310e62152439786790e6e1b2420e817c805700d411c81cd002600d4002802b00ea08e413080fb1076037c0ea801508be02841d1818e81bf2514374402b839e00aa05fc91f031211da03ec5710202167203ac23908be001403e807503361b3411688bf0d1901f60028075033608c4206868d041a0ca42a84075806a08e40c183f68043057409c40058026098c01a8005034600843a086d70d0e1d1403a86b500fa1ce4286853d0a86126c08781f9053e176a03ec6b50d0e0f3c3bc85db03f213c408f81b104ad01d603a801304c600d401086d70e8a1a1c3a087390a1a14f4290879f02c101b60d182d3082206742b7814b05b201b4486404d89d619a2010c0350042004c131804d0e720712026c005017e1be401a801304c600842b187790232013403e85cf044e0a6427d849f084d02fe01a801304c600842b1828d0242008400281a3002609841318035079e1d743bc88930ac60a3441d81ed0352201203ec4190e25013636981d308321372010c01304c600140d18021009a1be403e82d3033a02fc39c871704721c443a984750a7a150c290810f0ee2175c2e5878908060774187827d022e174205fc00503460674073407d800a013437c801304c61c5c0098263009a01f439c800503461dec34680a5008a1be411c80bf0822058428e81dd107204d4064827f08ea14f429087110f121c4a05fc0350026098c00281a30042013437c807d07c61ce405f875303461a3405286f90472098c10f85a508e606f440f83ff07d61bc436e830f0dc902fe33f80bf0baa0a141e0407d800a068c34680a50df21dec11c845f04061d72026c0050346013406f807d0026098c38b40df8026098c026874300ea1bdc39c873f02c2077420285210a5215b2026c0050346037c026807d85aa21fa026c0df009a001401081a30d1a08e4009826104c620ec11281bd05b201f2026c00503461a3411c801304c200d43bc81990306013206fc021000a068c3468239006a004c130826300ea1ce406f803b044a0b3c26381ad045a08a411582850cda165c1ff80f8845711d4239854307fe043c1154229817e13a4114422d83ce0582115c5750cda13042d042298b0619fc26085ac844b213c064827d04fe077438886690a7a150c290810f0f121a0c2c284c10b5d037e0028889002601d400281a304c220ec0de807d8026098400281a30d1a08e401a83bd12b210f421884110512213c01680de80eb001411c8035079e1de40c18612804300d4009800504c6008437c86be804300d400982630da6008436d800503461a3411c826100ea1ae403e8825107606f4026407d8832068c34682390822058435981dd011a1f3c03e80c880eb00d400982630da6008436786db083208e41ff847304fe01d40ee87cf0a4214a42194021800a068c3bc80e70041080e42d82e4804300d40098263000a1de42e481a310621a343f186bb0b3a016c36d86d308321e12002c0350026098c0108739000a071614685631069058611c80350dd103e60b0856501f2170a0b0c2850a2a057c29f8157093e1e8c2a940f982ae04da023c3d70d010086023819b089e0fe4395825102c2011c0cd800500260fdc0e289bf05d200842a84005800a011c0cd801304c6098434689b501f20d920e9c6d30cd617240fc8690839b25dc374416187e6097208cc5dd0d6e1d1436d86890e42129a023c0350026098c02381190e66174c33c87370d920f0428640e7806a08e40c181610d19013640e874d109e013406fc23703a9037606f80e701ba21b206fc87901be23420c1c1830dd100160098263000a16f439c885282d3055c0af41619036184a002c1a510f6001208cc6c90cf20a1439b40fb85221cd2023c1690e6500ae07d868c800b004c1318005006a00ac0098263006a124c02386af0665011e01a801304c2098c002804681b7036c2a7404782e216f439c8549120900160098263008e073c0e481190e1a00141074119806a004c1318261008e073c0e987010d19011e0098263006a124c13081a502320a340e680b90aae0ec42b1804708da080c2cf8161082a1b6403183f30035080e1d88263006a124c023846d04c2155c05c832102de14b20fdc2f50a8e21920e6c03502320a34009826304c207320e9c28d039b158c06641198472117c0d2801304c600d440183d707aa21540d6868d033625e408481190e521c643648679072a1cda0d6c85507b50696009817984c61c320a8c1a30ed210fc12741278e96012208dc309020d00ae146802a82070b8448940778a620cda027c6a503be174a015c56300ed004e00983770056068c02780fd88ca1c32075c06f108500ae0278013075a00ac246824b087612ac40680fd0496110421f86bd05c6049a055c93111ea037446e402b805608e401a839b113100ae00983770056)) (q (ReplayFast.packedGroup 6 0x131c005879680e3004c1e780a10eb9019e0028035002609ec268807d005b1de4386402b8b561ccc2e9804f0e521b24352867902b60a72011c01303460804081875c80270014161801306520014011823900261134015823f005a066c0d3878d0d1a02f44da8366805b00ac002811d004500ae002844d0056008c22f8013005a066c3fe84130d1a26d408388a300ce11a4042402d800a008c11c8013005a09840e3824d0ece136405f402d80561c34002807100570014011801303460bbc3a3840f00560eac1c782f8804700140098023076600d422d844d005a066c0c680690cf61c1400a833d02e500b601a8013004605d4016807d8d2e19cc35f85cf0e2a06a4253402d8026008c05c880f0df2001419c88e505ba1ac404084ec8047008c002402b8346164a011c02300fa00ac3e0870c805700ac011809b00fa113422d80870059026e011802b02a21c3403ec02300fa004a043c0130816068c3a3809b024d01b636486a50b561c6439480a5029e04ba011c023002609e4015870d03460804043806c814b1a9433c82710e31008e05280230e1902960118071806a004c013827b01cd008e01a801303461d1c2c9802280db103c21f870305be0f92015c261006a00ac0d1870501ae1c32015c02b0e1a00ac01a826104f6035a01dc08903a900ae00985930e8e098401a802380461c140b881810af1008e382838e802701c4009803b00e2008c3b180a512e206840c98239047e03442268124804701c400982c3007601c4015819b0d7a008c036870c804700ec038802b0736066c31a8022805701c427280b503461c3405a81a1034600ec05c83b1020200ac07540b5807601c435e870d006a01c401d824b087e1da435e810a807701c40098071007625c40d08193016a0d0c0d1876308be031422684b11145031610b80b580e200ec4b881930ec608e41cd8476807701c401d8012815f0b54440403b858601c401d80b50e1a02bc0a640b58736066c3e488a1004500ee226807101f6120401d8083018a1fca016c8a3103a0684016403b81f60b0c079844d08b601c40d1815108a210243b4803b057e1d2c21f80b5036e046c06640fb80e2139407d8035021503ee038821701f6242407940fb81f60cca085c6730e261c4435f869703521c5420b8281025903ce37e87310d4a16ac38c804f02161e3a027c04f0e61008e11d802280e30984002844d00e2066c07982390d1a26d408f877b024204963688366824311340f3827d026a082c2338084823f01c4079826103361a344da800504c6047c386844d0fc210f41b3411f84c603e401a826100e2066c079868d03fe26d4002844d0af60cd41b1836f01cf16f407340f982a60012079c0f30c7a03cc038800504c2098c01a821700ea1c141c7806d01f208f404040f9867a113434c40f384c601c40cd826101e61ea407c823d01a21c340028107889a218a07cc0f304c601c40cd87a9041e1c32079c26300e2066c0028261006a03cc12880f90e0a037a079c26300e200142268261006a10fc3f080f301bd01c6002844d04c201c411c8107067a1efc144410780e208e40028261020e047408cc0bf0efa046208ec15300c9046640e8476820f041c038868d034605e2083c0710d1a068c11c800504f601944bc80810239040619a85190dd902061a088ce80e3098c040870d00e200d400281a30202091422682ed08ce2062080c7a104a210fc11e83e108ce11ac1098796810301c405c83b10aae1be428c859f00561e5a038c26300e2020438640d7842e037a040c263042e01c407e803504c2037a038c0fd04c200140d180710ed21e6c21e808101ae00ec27e884f00c20ed206bc071034614943b4408183461da421f843d0f3600142268787069e0d72038c263006a03f4130817100e2035c08086bf01021ddc2e786fb00b6168a080c005066a040412280a901760114371410183460c1a07ec00501f706bc01a828a81f3066c208857b00da1eb44ac40f38906206206fc6c90a92037a073c1710a921f7a06fc7190b561a943f6867881af15ac2c385530aca15c43ce8584819b006c368808b06c100b60168106818f06fc460887501ae233205ac2cf10a90286081877c80fb116c240883680eb11340e8805588d22062015c3b103c1001603a8055000a1b1c015806d112d01d601a801304c600ac00280550346158c3b4843f08121d2c363879b051a09840f688bb00ea123419784bf00fa02842ee85b10e421bfc02d889e8143031c06680a10b2e1a0c33f81570541028606f80a10b5e02d42d640df8b8602842c540cd8cc216640b18806818f15ac2a9858503be201203ec5630b921b3c36986db016a1a4203ac01304c600d4002805508121d2c01581ed0ac60a34130817100ea01f43ea808182ba055c2d3407d82e21724369869100fa226a03ac56b0aa616242b8857d00ea077c2c2405580260154040826301f9020600982630cf203cc06f80130056020402a40a182ae0a6c27b849b0fa611540d4408184c61a942d581570fae042408583a10e31015601a801304c600ac2b1800504c2037c02a872d0142077432e872080ab004c131872901ce037c01a801304c600ac2b1828d04c20334079867902ba0a6c27a894b09f2047c27b849b024a1f5c32f87d304ae085428682590212051406380550992278c288841d0102) (ReplayFast.packedGroup 6 0x10e02188d7114a2484476814700a601e4108852a807b1fbc2b184ad024224a2018c0070371005e1d886470efe048a005c4a501b6002c00b80310c8e008c091403180160ce409784a50665002e09783350f720ec41c984a500ca002c17380030665002e06d800b045e0cd43dc83b100c600f4018811a80cb036c117800b00d2104c0a6400b81b60ec419a845f0226002c209821900d20efc0fb81b5026d002e089845f01b612941d8812f066a002c03181250036104404d81e700ca0a9c103400b81b608bc089800b03220832005c3b1028a0e4c25280db0046045c208800a81b704bc06d414d93761312099c3b1072612940a2812f0dde000c24940db87620e4c05680bf094a14c436c813309be036a0a2c781028a205c13d812f066601dc05d4145828a0dcc19a844d06b9051613d845b025e051424288950bf60cca0a2c27b017e05c403587d0826f143c106412f826e04bc09fc2d5017504de1b78335080d04be2ec8469003e15bc05d412d80361dd43f24127891e1c9a020c827039e0102092c84d0f71048607d80e481b713cc083407386121eea035c07301b501960358064823f26d41b2411d9046030208dc205137e075208cc0050ca104560028028822300142f7410b800a188205fc00504d502060488176806b005401a403b88121d2c0cf86a9063a2432014c639017e18c4014822f0dd6067c35040298c6200a43198779017d00a601486310c7202fc305863707fe18143258110805318e401d863b010218dc2fa85e50a2a14fc24f802881032024075403b8c6218e422280810c6e120405f83e9029606f40cf86a904621e9c01d40818c7202fc318810b0c2a11fc040410b8216107c18a833282170c5c31c40bf822a18dc31c810b0b8217d405f82f10bca0f1c31d847f093203aa085c639022a18cc2248397099a17d405f81150c6e0bc420b86390b6e17943d5804d021618ec03283170a2618141ff8136822b03ac404863880fb102403e8002822303ac20f86390c6200cc199410b800a17aa083c0050207041c081810b0abe15541b885590d960cca085c4290abd041e2af855500661562081c5551012157a080c089005e0f9a07ec0050c1d03ee178841d0ca903e61e883e481e31e6c04481da813f03c404f40a588120292079c2cf110903ae002861c81af03942b183ef124d03161b680c0813f022c06b404d850a0132046c577110a087a040c4110122067c3e686c30c9601dc3b0877908da020418f822104160014310862503ba188c20b87890a4214a40628424810311b418f820c80ef01dc40083bf011a067c10f4077810203ac03483b30822067c0a58077121a027c36a40eb859a0f442bf4081864e02040b740e7876e14e2072c0050c91037e34e861081bb001417840d7869e1e4a066c30f1091032e002861e818f001430340c58c4a0ffc30140bf8bea18dc11385b6817b17e42ad815d0c65004600885a88177001432140b5808a1d5a054c0050c19029611a885f07f502860fc828709b9026e0d581970035024621b87e0810f1d6c07280870bce038c433408781ca1cf442e408581ba211a040c22f033e07d2005c00b07e101f616a876480ef052c00d81ab043d01d621e866f129101c62fb815d0ab101be191833280db0ec405b83990f7101ae0f386aa80ab01a41d983bf00aa04fa033c53106c101560468792808f022c088403580221cea019c223062500b600287d8805700cc04840298836108a011c48f106500764b4876880330f2447a401386e60a5a005c6fd0e320c3c3984005800a0b0c002800b0472004c4798019003a008c0cd804704ba1a32011c013001608e400288f30032007444e80230d1a1dec40d825d00ca062c0d7802902ca09d424e832700dd008e00582390b8e13b200cc7f3000a006419e801308961efa00ec013001608e400288f3003a008c0cd8779008e21543864023801608e400c8118803b002c11c800500321a340cd81a312f214c4386800b0d1a066c0d18763006a072c0e7801904f605c400e800b0ec6004c346823911e613b40d181cb0652217c080401d8e66174c2c086c9044e031a00cc0130896002c11c82610ffa071c11f847d0ec600641ea869b08ed002e009800b0d0a11fc002400b8026113c005801d067a12c400e800b04c20a3c168870c803b002c01180ad0039008e01a80fd0046027403680130016001401a80cb1062235419940238016098425e828f006a004c00280f9019600aa005c005002600d4005833d0e0a008c03a802d09ae0e3a016c013089e01dc431402380aa004a005c00b000a004c07e8023005a2274479888f00d60e3a016c023005a002c410870d0026068c100883111a61a8c3ae4023806a03f4016800b0172008c06f402d80160a3c386800b051e12f4002803504f6037c46d85570762040447580ea8017002c009802d00ab113c08a402d8016004c0028035067a113c1b380550ae5002e009800b048a01c401680710026001401a80cb00cd01c60028013066a02a405d874f10c1002e038803500260014065800b005901c601a8013000a032c0058067806a01f2005c00b0336131c03383b11086018c03840678026002c3bc803500ce037a038c19b00260fcc3db400b806a002c0d187330ba6013c36486a5094e19e2005c067000a004c01a80710e4a037c2ab83b10dc2))) (q (q (ReplayFast.packedGroup 6 0x66008801d0032029c079800680331d4400d8007002200cc00680188067004400ec3910665006600b80190665006e0178033059e028c44280078036001c01d834f003900ee3cd801b800e006c13680278862218a004c0bf02e201ac47788f100120c2c43b401b800e1e440088332800f001c05689b4800f26d4045807b0ea203740178007136a00cc16780b101da02cc1b9801b0116004409684bf0076009c30c8595061e016c459885700da22ba013c7510b75006e28589b4800f1d44029804305c2017c125808b008a1df4003804300a6017c12589b501da075c3a882e1011601143be82cf003606ec01380e480a7010c17082cf011626d4076805f003606140eb4043805e00cc4da402f866a11ac1d88351069a00bc3da80f908620f4c3268855023900be017808b06a211ac01c886e805f0d341a8846b12d20f7a013c0dd0bd216ec32a85ed01f60282008c05306de04bc0138751000a015c2b087ff133602bc3f1846b00c215a406e8619005e010c1878011114d015e3a880ba80a71d4415480ba80471d44006c005001a0b84321400d827e00140068023089e014c02b8437079e055202bc52f0019014e006844f066a014c16783cf0995014e00683f305cd008e16d80ba801b008c006811480471d4400680530176008c05d80050f9617fa029c751027e1d4400280bb05b600340118003052a015c18e80530b2a00bc0ad8776801b01bc16a800d017501be21480e5065a013408c4019820e02244418019126204a41e58454803302244418019069e041c07088ca80130bdc004406d85f60022010c07f0041019608b802080c70d1401040618746008202ec33d0041016622e8020800f02ec00386510ef2016432a80dd01ca106c20f861900ba189c46481c306650176066802080b3016404884110c4e1fa403a83c50fb5016602e86510caa00a402c8021042e189a02ec0530c4d016606e86270ed61864013800901ce1e0c3ac80ba80af0cb4195800302d9014e03e8760807b104c03481f5046201ba01dc337004100de273802080670dcc0d94031874a008601b803b000a00f4010803109aa0dc430d4021807a0e5c01e8103085200cc004802906d6178c1428020806718ac01e80330c3501361ff800880970dac004403b800a17ca01bc0050a0618b2015c0f700550026004842901f9002607e80090b82044400280530c22045402b8037020e05741428009053613d44a5803b01521e9406e403b81fa00b402e86de806f002431f80fc801300240028608801300ec0048607009600ec00480fd091600dc0408602809700ec00480fd073e031c016860307060cca01dc04b0152014c1f483570076013407e8829000a09a406f85ef0b1e05a4083403b81fa00dc305803b00b2031c3f0843709120cca02cc03700ee031a025c04b01f9015e00285de809b014c0028610806f03f4063802d015200dc02b822700a600142ef804d0c21015e00285b2806f00dc088405380a61e0407e4053800a180a01dc0fd007602a4025c02d018d00ee00282f10bbe00ec2f7846b08ce118c07e80c70a0a16cc11383c70e3a184201dc0fd04ce119c25b80fc806f140c07e402d865a00b411a8409090e00dc1bf84b7039605bc30583e70a1210240168487006e0dfc1b884b70a3a072c224843d06ce14c4030800507ce027c21b813b065a10241758319076900de18881cb08b100b620484870859001e01b82330ace08c40cf803b137e00b4003804a806f014c0a5823308221aa411887e1033e10f421883d1041a00dc1b382910125014e3f0843109b5013e00285f08087050c32683d307be0d241f0403d800a18b2018c0050c5d00be30c859500b616ea008c24901de00e400b80c1002225244b48982802f0924060801707ba02fc157802385aa1c1a00bc32d039e008c1ee8017005d008e12480c10752004401c894900460d4a00bc1c1002d00be12480c10752133c05f40238492031200bc45b085e10dc1fa873900b1002e069800b065a08740b580230656029408280fe8017149c139832b01a600bc06984df046607ac3fc823501e2174c02784ba800f002c1d88017028201a409780ad027a1294018803d05460ab40038727066500f61d88017066a04bc005814100d200c4056806d00a2129402b8127066500c619a801700160ec409780ad00da01442528751017e20f402b8133060a09343214017802e02b408f40178172005c3a8812f0006190a00bc34f06da0ec409780310826005a018c12f06da0cca00bc06900dd002e05683350a62002c1b8844906c5002e00580b9026a029c05b80ad025e0cd40188017089e14d40288057100600f4121817f030e082c2088642807b02dc0538535089e1dd4455834f0f15005e01e8391002e002c09a83b1025e0ccc209806e807b00c400b800b026202b4298812f069e00f42de80ab020d00f600580a708220b3c04d886a806302b405f803106da059a018c0ad017e04bc1178017006213141994031815a02fc0058135025e08bc00b8131014e05140a482b708ce1a2c0c883330596191200bc2310016103409a80a7026e082400b83fd006205140f880ad090e02fc246846107fa02dc053801b017204c409a8531007a09dc25681bd0fea02fc20f804300c6237c47b825500a5018e07280bf07da23d405f87e700a719ac2b2815d0ced) (ReplayFast.packedGroup 5 0x108401b4007800a1e54018802100060014069801f08ce118400380110a62003a008c00300c200140698085003a030c005886900e615ba003c003000a097c0038131004a010448681ef00220822020c7bd019100c6001802901a6030402988c5005f05740ac805a8043001402a80210062005c014804f0006057406985b50006148c27a894b005e085401f4031800601b4314402180aa013c00b80030052008c0ae821b0a3e043c29185b48013018c01880590012025c010403d800600f4199403f80ba019400f846900c2019c010403782ba03d410d402b883a0372013c3b7006d001e0158006803b072400340118396001a007c469008e1902003c003003a003c0348077079e11a4230805f004e001c03c800500d60ccc046808f013201bc009400f80d2001c0138079000600740358011066602340078049008201440bd803f03b1010603480610082119c00e8003002201e403583e7037a20fa024c069033e0122027c003009d01a600180ca80ab00140018624807b00cc0348055085600f203dc02f0c5100460ca8010805b05740274007805a001a006c00d017901e63f8800680ef12d40034071801a01c203ac00d107901be006877280db1c74003406b86fe001a032c37b000d0186224800680bf111c003404f801a013a02dc00d0b19015e006828c80a700340b84045801a17f2021c00d0c0101062298006803f007c003403f801a08da01dc00d021209fc237828d00ca0edc0f2821480730034148403581d20f0a019c00d02dd00be006804f050a1782009c0130b21009e1bb80068047012c075401d8772001a009c0050bc2004c00c801b800a155200cc397000d004e0658015001a013c0ab8013050a057c120810a8027005c006800701d611240278157002611fc26a8369027209fc04140178852001a00ac007019600b400286248027001431440118b4a00d2006c503000d002e003837b0871002602e812a800f001431380038ea202ec0088007094a00fc19984090bf6001c3a883350006004c3cd851b0a0e0d6421f843108d205ec21681fd10c614c429b8533046a02fc06b4003881200443a88003000e12940048373020e002c011810102d607ea005c75100120dcc1a584090022000c003803f066a0d6c0688015012a002c3b48005086e1d8425085bb004607a427f81f3055602fa005c347001a0102004c3650022001c25287510012002c067840902862212005c67d0ed1002600187cb017e0072003c0110ea20cd401780070036041c00c8003065a002400b800b003b05c4035800d11e90026204832d00060d4c15780088033001c01c801905b602d43ab808b004d)) (q (ReplayFast.packedGroup 3 0x11a400b802900ca034c000809d00da004403a8087003a002c006865300860574480800f12050036069809d08d201d4014802101aa003401588e2804323e4132802700ad004600180d30c5200bc13283b7007d002600b80d3006600a403680090022057401c88fa80230114021875505e1002600180230052034c036801102ba0114021804d001a01c4086833300120232008c0030c4a000c011806d00520f0c28b894b002204e4021401187160bc2000c017000a01b40008007800601ea000c06d0072001401080d30062001c008800108d200f2008c003000a00a4025802d0069000600087fb0665001e0328006801f) (q (ReplayFast.packedGroup 1 0xc00d800500da001c00080d3002e00ca000c0030012034c000809d00da005c00f802908d2002c07180d9002618a4320807500762342005c009003e) (ReplayFast.packedGroup 0 0x30002107c00a40018032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17160 : (runProg 6 (evenMask 217) (s17160,get4 s17160 0) p17160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [36, 43] [57] 0 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h103 h104 h107 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u39 := (R u103 Z1977 103)
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s17160 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6452,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1108,Z2735,(R Z5351 u26 26)⟩,⟨⟨(R u7 Z342 7),(R Z6844 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1554,(R u126 Z3292 126),(R Z5502 u91 91)⟩,⟨⟨Z589,(R Z7484 u116 116),Z589,Z589⟩,Z1833,Z3620,(R (R Z5762 u42 42) u50 50)⟩,⟨(R u65 Z847 65),Z2279,(R (R Z4892 u50 50) u60 60),Z6068⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6536 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1182,Z2885,(R (R Z5377 u26 26) u42 42)⟩,⟨⟨Z469,(R Z6980 u116 116),Z469,Z469⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3337,(R Z5568 u117 117)⟩,⟨⟨(R Z650 u69 69),(R Z7688 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1969,Z3803,(R Z5832 u117 117)⟩,⟨(R u84 Z904 84),(R u126 Z2377 126),(R Z5000 u60 60),Z6184⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u58 Z6657 58) u101 101),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1280 121),(R u121 Z2963 121),(R (R Z5405 u26 26) u50 50)⟩,⟨⟨Z489,Z7071,Z489,Z489⟩,(R (R Z1706 u99 99) u101 101),Z3427,Z5631⟩,⟨⟨(R Z703 u94 94),(R (R (R Z7822 u99 99) u101 101) u119 119),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u121 (R u107 Z2125 107) 121),Z3885,(R (R Z5869 u60 60) u117 117)⟩,⟨(R u84 Z998 84),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z5218 u91 91) u117 117),(R Z6272 u101 101)⟩⟩,⟨⟨⟨Z272,(R Z6738 u28 28),Z272,Z272⟩,(R u84 Z1434 84),(R u126 Z3195 126),(R (R Z5429 u60 60) u91 91)⟩,⟨⟨Z557,Z7261,Z557,Z557⟩,Z1758,Z3521,(R (R Z5670 u42 42) u60 60)⟩,⟨Z782,(R (R u107 Z2238 107) u111 111),(R Z4799 u91 91),Z5988⟩,⟨Z1044,(R (R Z2608 u116 116) u122 122),(R (R (R Z5317 u26 26) u42 42) u91 91),(R Z6348 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6468 u99 99),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1126 u94 94),(R u126 Z2809 126),(R Z5358 u26 26)⟩,⟨⟨(R u1 Z398 1),(R Z6856 u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1583,(R u126 Z3302 126),(R (R Z5508 u60 60) u91 91)⟩,⟨⟨Z599,(R Z7510 u116 116),Z599,Z599⟩,Z1859,Z3649,(R (R (R Z5775 u42 42) u50 50) u117 117)⟩,⟨(R u65 Z856 65),Z2283,(R Z4903 u60 60),Z6104⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u58 (R Z6565 u28 28) 58) u119 119),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1203 u20 20),(R u104 Z2920 104),(R (R Z5381 u26 26) u42 42)⟩,⟨⟨Z476,(R Z6997 u28 28),Z476,Z476⟩,Z1649,Z3357,(R Z5577 u117 117)⟩,⟨⟨Z654,(R (R Z7740 u28 28) u119 119),Z654,Z654⟩,(R u104 (R u103 Z2059 103) 104),Z3827,(R (R Z5841 u50 50) u60 60)⟩,⟨Z908,(R u126 Z2386 126),Z5041,Z6200⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R u58 Z6669 58) u101 101) u119 119),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1328,(R u121 (R u107 Z3047 107) 121),(R (R Z5410 u26 26) u60 60)⟩,⟨⟨Z514,(R Z7080 u116 116),Z514,Z514⟩,Z1741,Z3445,(R (R Z5641 u50 50) u60 60)⟩,⟨(R u7 Z713 7),Z2171,(R Z4735 u26 26),(R u58 Z5910 58)⟩,⟨(R u84 Z1004 84),(R u104 Z2498 104),(R Z5245 u60 60),Z6296⟩⟩,⟨⟨⟨Z293,Z6753,Z293,Z293⟩,(R u84 Z1440 84),(R u126 Z3202 126),(R (R Z5439 u91 91) u117 117)⟩,⟨⟨(R Z572 u28 28),(R (R Z7381 u99 99) u116 116),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1762,Z3572,(R Z5698 u117 117)⟩,⟨Z803,Z2242,Z4813,(R Z6008 u101 101)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z2613,(R (R (R Z5325 u26 26) u60 60) u91 91),(R Z6364 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6492 u119 119),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1135 7),(R u126 Z2816 126),(R Z5362 u26 26)⟩,⟨⟨(R u65 Z422 65),(R (R Z6867 u99 99) u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R (R Z1604 u79 79) u87 87) u91 91),(R u126 Z3306 126),(R Z5519 u60 60)⟩,⟨⟨Z625,(R Z7593 u28 28),Z625,Z625⟩,Z1888,Z3738,(R (R Z5781 u42 42) u60 60)⟩,⟨(R u84 Z891 84),Z2310,(R (R Z4942 u26 26) u42 42),Z6124⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6592 u111 111),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1221 84),(R u121 Z2955 121),(R (R Z5397 u26 26) u50 50)⟩,⟨⟨Z481,(R (R Z7020 u99 99) u116 116),Z481,Z481⟩,(R Z1653 u94 94),Z3378,(R (R Z5582 u60 60) u117 117)⟩,⟨⟨Z679,(R (R Z7764 u28 28) u116 116),Z679,Z679⟩,(R u104 Z2073 104),Z3861,(R (R (R Z5858 u50 50) u60 60) u117 117)⟩,⟨Z917,(R u126 Z2393 126),(R Z5056 u60 60),(R Z6232 u119 119)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z6708 u111 111) u119 119),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,(R (R Z1339 u94 94) u122 122),(R (R Z3118 u116 116) u122 122),(R (R Z5415 u26 26) u60 60)⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z7193,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,Z1749,Z3488,(R Z5647 u117 117)⟩,⟨(R u7 Z722 7),Z2180,Z4750,(R (R u58 Z5950 58) u119 119)⟩,⟨(R u84 Z1013 84),(R u121 Z2541 121),(R Z5290 u60 60),(R u58 (R Z6309 u28 28) 58)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z6762 u116 116),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z3231,(R (R (R Z5467 u42 42) u50 50) u91 91)⟩,⟨⟨Z576,(R (R Z7446 u28 28) u99 99),Z576,Z576⟩,Z1818,Z3593,(R (R Z5703 u60 60) u117 117)⟩,⟨(R Z810 u72 72),(R u107 Z2271 107),(R Z4836 u60 60),(R Z6028 u119 119)⟩,⟨Z1076,Z2632,(R (R Z5342 u26 26) u42 42),Z6404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6512 u101 101),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1145 7),Z2827,(R (R Z5371 u26 26) u60 60)⟩,⟨⟨(R u65 Z431 65),Z6937,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3322,(R Z5560 u50 50)⟩,⟨⟨Z644,(R Z7633 u28 28),Z644,Z644⟩,(R u104 Z1961 104),Z3759,(R (R Z5826 u50 50) u60 60)⟩,⟨Z899,(R (R Z2342 u101 101) u111 111),(R Z4977 u60 60),(R Z6148 u101 101)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6628 u119 119),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1268 121),(R u121 Z2959 121),(R (R Z5401 u26 26) u60 60)⟩,⟨⟨Z485,(R Z7043 u28 28),Z485,Z485⟩,(R Z1658 u94 94),Z3386,(R Z5596 u60 60)⟩,⟨⟨Z689,(R (R Z7796 u116 116) u119 119),Z689,Z689⟩,(R u121 Z2117 121),Z3880,(R (R Z5864 u60 60) u117 117)⟩,⟨Z943,(R (R Z2427 u39 39) u43 43),(R (R Z5202 u26 26) u50 50),Z6252⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6729 u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z3123 u116 116) u122 122),(R Z5420 u91 91)⟩,⟨⟨Z550,(R Z7249 u28 28),Z550,Z550⟩,Z1754,Z3503,Z5651⟩,⟨Z771,(R Z2187 u122 122),(R (R Z4793 u26 26) u50 50),Z5968⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z2556 u117 117),(R Z5309 u117 117),(R (R u58 Z6325 58) u101 101)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6784,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1495 u94 94),(R (R Z3258 u111 111) u119 119),(R (R (R Z5497 u50 50) u60 60) u91 91)⟩,⟨⟨Z585,Z7457,Z585,Z585⟩,Z1826,Z3616,(R (R Z5711 u42 42) u50 50)⟩,⟨(R u1 Z823 1),(R u107 Z2275 107),(R (R Z4866 u42 42) u60 60),Z6048⟩,⟨Z1088,(R (R Z2663 u99 99) u116 116),(R Z5347 u26 26),Z6416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6456 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1114,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R Z5353 u26 26) u42 42)⟩,⟨⟨Z387,(R (R Z6846 u28 28) u116 116),Z387,Z387⟩,Z1557,(R u126 Z3293 126),(R (R (R Z5504 u60 60) u91 91) u117 117)⟩,⟨⟨Z590,(R Z7485 u119 119),Z590,Z590⟩,Z1834,Z3642,(R (R Z5766 u42 42) u60 60)⟩,⟨(R u65 Z849 65),Z2280,(R Z4896 u60 60),(R Z6080 u101 101)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6548 u28 28) u101 101),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1184,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z5378 u26 26) u42 42) u117 117)⟩,⟨⟨Z470,(R Z6990 u116 116),Z470,Z470⟩,Z1638,Z3341,(R (R Z5573 u50 50) u117 117)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z7734 u28 28) u99 99),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R Z1975 u101 101),Z3806,(R (R Z5833 u60 60) u117 117)⟩,⟨(R u84 Z905 84),(R u126 Z2380 126),(R (R Z5019 u42 42) u60 60),Z6188⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6660 u101 101),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1282 u91 91),(R (R u121 Z2964 121) u122 122),(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨⟨Z490,(R Z7072 u28 28),Z490,Z490⟩,Z1712,Z3428,(R Z5632 u50 50)⟩,⟨⟨(R Z704 u94 94),(R (R Z7828 u99 99) u116 116),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u121 Z2126 121),Z3886,(R (R Z5871 u60 60) u117 117)⟩,⟨(R u84 Z999 84),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z5220 u60 60) u91 91),(R Z6284 u111 111)⟩⟩,⟨⟨⟨Z290,Z6744,Z290,Z290⟩,(R u84 Z1435 84),(R u126 Z3197 126),(R Z5432 u91 91)⟩,⟨⟨Z559,(R Z7289 u119 119),Z559,Z559⟩,Z1759,Z3527,Z5682⟩,⟨Z796,(R u107 (R Z2239 u99 99) 107),(R Z4800 u91 91),(R Z5992 u28 28)⟩,⟨Z1046,(R (R Z2610 u116 116) u122 122),(R (R Z5319 u26 26) u91 91),Z6352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6472 u101 101),(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1127 u94 94),(R u126 Z2812 126),(R (R Z5359 u26 26) u117 117)⟩,⟨⟨(R u65 Z415 65),Z6859,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1600 u79 79) u87 87) u91 91),(R u126 Z3303 126),Z5513⟩,⟨⟨Z609,(R Z7520 u116 116),Z609,Z609⟩,(R u104 Z1862 104),Z3663,(R (R Z5776 u42 42) u50 50)⟩,⟨Z859,Z2285,(R Z4935 u60 60),Z6112⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6576 u99 99),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1205 u20 20),(R u104 Z2924 104),(R (R Z5391 u26 26) u50 50)⟩,⟨⟨Z478,(R (R Z6999 u28 28) u116 116),Z478,Z478⟩,Z1650,Z3372,Z5578⟩,⟨⟨Z657,(R (R Z7750 u28 28) u99 99),Z657,Z657⟩,(R u104 (R u103 Z2062 103) 104),Z3829,(R (R Z5848 u60 60) u117 117)⟩,⟨Z909,(R u126 Z2388 126),(R (R Z5045 u50 50) u60 60),(R Z6208 u99 99)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6672 u101 101) u119 119),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1336 u94 94) u122 122),(R u121 Z3055 121),(R (R Z5412 u26 26) u117 117)⟩,⟨⟨(R Z515 u43 43),(R (R Z7135 u28 28) u116 116),(R Z515 u43 43),(R Z515 u43 43)⟩,Z1743,Z3451,(R Z5642 u50 50)⟩,⟨(R u7 Z716 7),Z2173,(R Z4741 u42 42),(R u58 Z5918 58)⟩,⟨(R u84 Z1007 84),(R u104 Z2500 104),(R Z5266 u60 60),Z6300⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6754 u28 28),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R Z1443 u91 91),(R u126 Z3207 126),(R (R Z5441 u60 60) u91 91)⟩,⟨⟨Z573,Z7425,Z573,Z573⟩,Z1764,Z3575,Z5699⟩,⟨(R (R Z806 u72 72) u79 79),Z2260,(R Z4824 u60 60),Z6016⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z2619,(R Z5333 u26 26),Z6368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6496 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1137 7),(R u126 Z2818 126),(R (R Z5363 u26 26) u42 42)⟩,⟨⟨(R u65 Z424 65),(R Z6879 u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1605 u79 79) u87 87) u91 91),Z3315,Z5520⟩,⟨⟨Z631,(R (R Z7595 u28 28) u116 116),Z631,Z631⟩,(R Z1897 u39 39),Z3754,(R (R (R Z5784 u42 42) u60 60) u117 117)⟩,⟨(R u84 Z892 84),(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z4945 u26 26),Z6128⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6596 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1223,(R u121 Z2956 121),(R Z5398 u26 26)⟩,⟨⟨Z482,(R Z7023 u101 101),Z482,Z482⟩,(R Z1654 u94 94),Z3382,(R Z5583 u117 117)⟩,⟨⟨Z680,(R (R (R Z7768 u28 28) u116 116) u119 119),Z680,Z680⟩,(R u104 (R Z2082 u72 72) 104),Z3866,(R (R Z5860 u50 50) u60 60)⟩,⟨(R Z938 u20 20),(R u126 Z2394 126),(R Z5196 u26 26),Z6240⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R u58 Z6709 58) u116 116) u119 119),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1340 u94 94) u122 122),(R (R Z3119 u116 116) u122 122),(R Z5416 u26 26)⟩,⟨⟨Z546,Z7198,Z546,Z546⟩,Z1750,Z3491,(R (R Z5648 u60 60) u117 117)⟩,⟨(R u7 Z723 7),(R Z2183 u122 122),(R Z4782 u60 60),Z5956⟩,⟨(R (R u84 Z1018 84) u116 116),(R u121 Z2542 121),(R (R Z5301 u50 50) u60 60),(R Z6312 u28 28)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6777 u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1485,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z5471 u42 42) u60 60) u91 91)⟩,⟨⟨Z579,(R Z7449 u28 28),Z579,Z579⟩,Z1820,Z3594,(R Z5704 u117 117)⟩,⟨Z811,(R u107 Z2272 107),Z4837,Z6036⟩,⟨Z1077,(R (R (R Z2660 u99 99) u116 116) u119 119),(R Z5344 u26 26),Z6408⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6524 u111 111),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u7 Z1146 7),Z2830,(R (R Z5374 u26 26) u42 42)⟩,⟨⟨Z436,(R Z6957 u116 116),Z436,Z436⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3325,Z5561⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z7641 u116 116),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R u104 Z1962 104),Z3762,(R Z5828 u117 117)⟩,⟨(R u84 Z901 84),(R (R Z2345 u101 101) u111 111),(R Z4985 u50 50),(R Z6168 u119 119)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6632 u99 99) u101 101),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1270 121),(R u121 Z2960 121),(R Z5402 u26 26)⟩,⟨⟨Z486,Z7049,Z486,Z486⟩,(R u1 Z1672 1),Z3388,(R Z5606 u60 60)⟩,⟨⟨(R Z699 u94 94),(R Z7799 u99 99),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u121 Z2119 121),Z3881,(R Z5866 u60 60)⟩,⟨(R u84 Z947 84),Z2461,(R (R Z5206 u26 26) u60 60),(R Z6256 u28 28)⟩⟩,⟨⟨⟨Z267,Z6731,Z267,Z267⟩,(R u84 Z1431 84),(R u126 (R u121 Z3151 121) 126),(R Z5423 u91 91)⟩,⟨⟨Z551,(R Z7253 u28 28),Z551,Z551⟩,Z1755,Z3505,(R Z5652 u60 60)⟩,⟨Z774,(R u107 Z2225 107),(R Z4794 u26 26),Z5976⟩,⟨(R (R u84 Z1022 84) u116 116),Z2596,(R Z5310 u60 60),(R Z6328 u101 101)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6789,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1496 u94 94),(R Z3259 u119 119),(R (R Z5498 u50 50) u91 91)⟩,⟨⟨Z586,(R Z7459 u116 116),Z586,Z586⟩,Z1827,Z3617,(R (R Z5715 u42 42) u60 60)⟩,⟨(R u65 Z840 65),(R u107 Z2276 107),(R Z4883 u50 50),Z6052⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z2664 u99 99) u116 116) u119 119),(R (R Z5348 u26 26) u117 117),(R Z6428 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u58 Z6457 58),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1123 u94 94),(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z5356 u26 26)⟩,⟨⟨(R u1 Z389 1),Z6852,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1560,(R u126 Z3294 126),(R (R Z5505 u91 91) u117 117)⟩,⟨⟨Z593,(R (R Z7488 u116 116) u119 119),Z593,Z593⟩,Z1838,Z3644,(R (R Z5768 u42 42) u50 50)⟩,⟨(R u65 Z851 65),Z2281,(R (R Z4899 u60 60) u117 117),(R (R u58 Z6097 58) u119 119)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6560 u28 28) u111 111),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1196,(R (R Z2900 u54 54) u64 64),(R (R Z5379 u26 26) u42 42)⟩,⟨⟨Z472,(R Z6992 u28 28),Z472,Z472⟩,Z1640,Z3351,(R (R Z5575 u50 50) u60 60)⟩,⟨⟨Z652,(R Z7737 u28 28),Z652,Z652⟩,(R u104 (R u103 Z2057 103) 104),Z3823,(R Z5834 u117 117)⟩,⟨(R u84 Z906 84),(R u126 Z2382 126),(R Z5036 u50 50),Z6192⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6664 u101 101) u111 111),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1317,(R u121 Z3045 121),(R (R Z5407 u26 26) u50 50)⟩,⟨⟨Z492,Z7073,Z492,Z492⟩,Z1739,Z3439,(R Z5636 u60 60)⟩,⟨(R u7 Z707 7),(R u121 Z2128 121),(R Z4405 u117 117),(R Z5872 u60 60)⟩,⟨(R u84 Z1001 84),(R u104 Z2491 104),Z5227,(R Z6288 u116 116)⟩⟩,⟨⟨⟨Z291,(R Z6746 u116 116),Z291,Z291⟩,Z1436,(R u126 Z3198 126),(R Z5435 u91 91)⟩,⟨⟨Z561,Z7298,Z561,Z561⟩,Z1760,Z3545,(R Z5685 u60 60)⟩,⟨Z797,(R (R u107 (R Z2240 u99 99) 107) u111 111),(R (R Z4811 u60 60) u91 91),Z5996⟩,⟨Z1049,(R Z2611 u122 122),(R (R Z5320 u26 26) u91 91),Z6356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6484 u111 111),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1128 u94 94),(R u126 Z2813 126),(R Z5360 u26 26)⟩,⟨⟨(R u65 Z418 65),(R Z6861 u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1602 u79 79) u91 91),(R u126 Z3304 126),(R Z5515 u50 50)⟩,⟨⟨Z621,(R (R Z7529 u28 28) u116 116),Z621,Z621⟩,(R (R Z1868 u99 99) u116 116),Z3672,(R (R (R Z5777 u42 42) u50 50) u60 60)⟩,⟨Z864,Z2287,(R Z4939 u26 26),Z6116⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6580 u101 101),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1207 u20 20),(R (R Z2926 u116 116) u119 119),(R (R Z5395 u26 26) u60 60)⟩,⟨⟨Z479,(R Z7014 u116 116),Z479,Z479⟩,Z1651,Z3373,(R Z5579 u60 60)⟩,⟨⟨Z663,(R (R (R Z7752 u28 28) u99 99) u116 116),Z663,Z663⟩,(R u104 (R u103 Z2064 103) 104),Z3830,(R Z5852 u60 60)⟩,⟨Z910,(R u126 Z2390 126),(R Z5049 u60 60),(R Z6212 u101 101)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R u58 Z6697 58) u119 119),(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R Z1337 u94 94) u122 122),(R u121 (R u107 Z3056 107) 121),(R (R (R Z5413 u26 26) u60 60) u117 117)⟩,⟨⟨(R Z518 u43 43),Z7191,(R Z518 u43 43),(R Z518 u43 43)⟩,Z1744,Z3469,Z5644⟩,⟨(R u7 Z719 7),Z2175,(R Z4745 u50 50),(R (R u58 Z5930 58) u101 101)⟩,⟨(R u84 Z1008 84),(R Z2503 u111 111),(R (R Z5271 u42 42) u50 50),Z6304⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z6755,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1461,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z5452 u60 60) u91 91)⟩,⟨⟨Z574,(R Z7444 u28 28),Z574,Z574⟩,(R Z1788 u39 39),Z3589,Z5701⟩,⟨(R (R Z808 u72 72) u79 79),(R u107 Z2269 107),Z4825,(R Z6020 u111 111)⟩,⟨(R (R Z1074 u69 69) u117 117),Z2620,(R (R Z5338 u26 26) u60 60),(R Z6380 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6500,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1141 7),(R Z2821 u117 117),(R Z5366 u26 26)⟩,⟨⟨(R u65 Z427 65),Z6892,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1606,Z3318,(R (R Z5545 u42 42) u50 50)⟩,⟨⟨Z632,(R (R Z7612 u99 99) u101 101),Z632,Z632⟩,Z1924,Z3756,(R (R Z5786 u42 42) u60 60)⟩,⟨(R u84 Z894 84),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R Z4950 u26 26) u60 60),(R u58 Z6133 58)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u58 Z6597 58) u119 119),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1226 84),(R u121 Z2957 121),(R (R Z5399 u26 26) u117 117)⟩,⟨⟨Z483,Z7038,Z483,Z483⟩,(R Z1655 u94 94),Z3384,(R Z5584 u60 60)⟩,⟨⟨Z683,(R (R Z7781 u99 99) u119 119),Z683,Z683⟩,(R u121 (R u107 Z2112 107) 121),Z3868,(R Z5861 u50 50)⟩,⟨(R Z940 u20 20),Z2396,(R (R Z5198 u26 26) u42 42),Z6244⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6712 u116 116) u119 119),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1358,(R Z3120 u122 122),(R (R Z5417 u26 26) u60 60)⟩,⟨⟨Z547,(R Z7200 u116 116),Z547,Z547⟩,Z1752,Z3498,(R Z5649 u117 117)⟩,⟨(R u7 Z725 7),(R Z2185 u122 122),(R (R Z4789 u26 26) u42 42),Z5960⟩,⟨(R (R u84 Z1019 84) u116 116),(R u121 Z2547 121),(R Z5305 u60 60),(R u58 Z6313 58)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z6782,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,Z1487,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z5487 u91 91)⟩,⟨⟨Z581,(R (R Z7451 u28 28) u116 116),Z581,Z581⟩,Z1821,Z3614,Z5706⟩,⟨(R u1 Z814 1),(R u107 Z2273 107),(R Z4847 u60 60),Z6040⟩,⟨Z1079,(R (R Z2661 u116 116) u119 119),(R Z5345 u26 26),(R u58 (R Z6409 u28 28) 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6528 u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1148 7),Z2836,(R (R Z5375 u26 26) u42 42)⟩,⟨⟨Z440,(R Z6972 u28 28),Z440,Z440⟩,(R (R Z1630 u30 30) u64 64),Z3326,(R Z5562 u117 117)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z7648 u28 28),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R u104 Z1963 104),Z3763,Z5829⟩,⟨(R u84 Z902 84),(R Z2346 u101 101),(R Z4989 u60 60),Z6176⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6644 u99 99) u111 111),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1271 121),(R u121 Z2961 121),(R (R Z5403 u26 26) u50 50)⟩,⟨⟨Z487,(R Z7051 u116 116),Z487,Z487⟩,(R u65 Z1694 65),Z3422,(R (R Z5611 u42 42) u50 50)⟩,⟨⟨(R Z701 u94 94),(R (R Z7801 u99 99) u116 116),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u121 (R u107 Z2121 107) 121),Z3882,Z5867⟩,⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5214 u91 91),Z6260⟩⟩,⟨⟨⟨Z268,Z6733,Z268,Z268⟩,Z1432,(R u126 (R u121 Z3156 121) 126),(R (R Z5425 u50 50) u91 91)⟩,⟨⟨Z553,(R (R Z7255 u28 28) u116 116),Z553,Z553⟩,Z1756,Z3517,(R Z5661 u60 60)⟩,⟨Z777,(R (R u107 (R Z2236 u99 99) 107) u111 111),(R (R Z4795 u26 26) u117 117),Z5980⟩,⟨Z1023,Z2605,(R Z5312 u60 60),(R u58 Z6333 58)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6791 u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1498 u94 94),(R Z3260 u111 111),(R Z5500 u91 91)⟩,⟨⟨Z587,(R Z7466 u116 116),Z587,Z587⟩,Z1828,Z3618,(R (R Z5741 u50 50) u60 60)⟩,⟨(R u65 Z843 65),(R u107 Z2277 107),(R Z4887 u60 60),Z6056⟩,⟨Z1103,(R (R Z2665 u99 99) u119 119),(R Z5349 u26 26),(R Z6440 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6460,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1124 u94 94),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R Z5357 u26 26) u50 50)⟩,⟨⟨(R u1 Z392 1),(R Z6855 u119 119),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1566,(R u126 Z3301 126),(R (R Z5506 u60 60) u91 91)⟩,⟨⟨Z598,(R Z7502 u28 28),Z598,Z598⟩,(R u104 Z1857 104),Z3645,(R (R Z5772 u42 42) u60 60)⟩,⟨(R u65 Z854 65),Z2282,(R Z4901 u60 60),(R Z6100 u119 119)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6564 u28 28) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1197,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨⟨Z473,(R (R Z6995 u28 28) u101 101),Z473,Z473⟩,Z1641,Z3353,(R Z5576 u50 50)⟩,⟨⟨Z653,(R (R Z7739 u28 28) u116 116),Z653,Z653⟩,(R u104 (R u103 Z2058 103) 104),Z3826,Z5836⟩,⟨Z907,(R u126 Z2384 126),(R Z5040 u60 60),(R Z6196 u28 28)⟩⟩,⟨⟨⟨Z141,(R (R Z6668 u101 101) u116 116),Z141,Z141⟩,Z1322,(R u121 Z3046 121),(R (R Z5408 u26 26) u117 117)⟩,⟨⟨Z496,Z7078,Z496,Z496⟩,Z1740,Z3443,Z5637⟩,⟨(R u7 Z710 7),Z2164,(R Z4407 u117 117),(R u58 Z5874 58)⟩,⟨(R u84 Z1002 84),(R u104 Z2497 104),(R Z5231 u117 117),(R Z6292 u119 119)⟩⟩,⟨⟨⟨Z292,Z6749,Z292,Z292⟩,(R u84 Z1438 84),(R u126 Z3201 126),(R (R Z5437 u50 50) u91 91)⟩,⟨⟨Z564,(R Z7375 u116 116),Z564,Z564⟩,Z1761,Z3546,(R (R Z5696 u50 50) u60 60)⟩,⟨Z800,(R (R u107 (R Z2241 u99 99) 107) u111 111),(R Z4812 u91 91),(R Z6004 u99 99)⟩,⟨Z1054,(R (R Z2612 u116 116) u122 122),(R (R (R Z5323 u26 26) u91 91) u117 117),Z6360⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6488 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1132 7),(R u126 Z2815 126),(R (R Z5361 u26 26) u60 60)⟩,⟨⟨(R u65 Z421 65),(R Z6865 u99 99),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1603 u79 79) u87 87),(R u126 Z3305 126),(R Z5517 u117 117)⟩,⟨⟨Z623,(R Z7588 u28 28),Z623,Z623⟩,Z1879,Z3735,(R (R Z5778 u42 42) u50 50)⟩,⟨(R (R Z887 u20 20) u50 50),Z2294,(R Z4940 u26 26),Z6120⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u58 Z6585 58),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1219 84),(R u121 Z2954 121),(R Z5396 u26 26)⟩,⟨⟨Z480,(R (R Z7016 u99 99) u101 101),Z480,Z480⟩,Z1652,Z3375,Z5580⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z7757 u28 28) u101 101) u116 116),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u104 Z2070 104),Z3854,(R (R Z5855 u50 50) u60 60)⟩,⟨Z915,(R u126 Z2391 126),(R (R Z5052 u60 60) u117 117),(R Z6224 u111 111)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z6704 u111 111) u116 116),(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1338 u122 122),(R u121 (R u107 Z3058 107) 121),(R (R Z5414 u26 26) u117 117)⟩,⟨⟨(R u107 Z523 107),(R Z7192 u28 28),(R u107 Z523 107),(R u107 Z523 107)⟩,Z1746,Z3471,(R Z5645 u60 60)⟩,⟨(R u7 Z720 7),Z2177,(R Z4749 u60 60),(R (R u58 Z5942 58) u111 111)⟩,⟨(R u84 Z1010 84),(R u121 Z2535 121),(R (R Z5275 u42 42) u60 60),Z6308⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z6760,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z3211,(R Z5463 u91 91)⟩,⟨⟨Z575,(R Z7445 u28 28),Z575,Z575⟩,(R (R Z1791 u39 39) u43 43),Z3591,(R Z5702 u117 117)⟩,⟨(R (R Z809 u72 72) u79 79),(R u107 Z2270 107),(R Z4832 u50 50),(R Z6024 u116 116)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z2623,(R Z5340 u26 26),(R Z6400 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u58 Z6509 58) u101 101),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1143 7),Z2826,(R (R Z5367 u26 26) u50 50)⟩,⟨⟨(R u65 Z430 65),Z6923,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1614,Z3319,(R (R Z5549 u42 42) u60 60)⟩,⟨⟨Z635,(R (R Z7622 u101 101) u119 119),Z635,Z635⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3758,(R (R Z5788 u42 42) u60 60)⟩,⟨Z897,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R Z4964 u60 60) u91 91),Z6136⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6600 u119 119),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1232 u72 72) u87 87),(R u121 Z2958 121),(R Z5400 u26 26)⟩,⟨⟨Z484,Z7042,Z484,Z484⟩,(R Z1656 u94 94),Z3385,(R Z5586 u60 60)⟩,⟨⟨Z685,(R Z7793 u119 119),Z685,Z685⟩,(R u121 Z2115 121),Z3875,(R (R Z5862 u50 50) u60 60)⟩,⟨(R Z942 u20 20),Z2404,(R Z5201 u26 26),Z6248⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6725 u101 101),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z3121 u116 116) u122 122),(R Z5418 u91 91)⟩,⟨⟨Z548,(R Z7248 u28 28),Z548,Z548⟩,Z1753,Z3501,(R Z5650 u60 60)⟩,⟨Z770,(R Z2186 u122 122),(R Z4792 u26 26),Z5964⟩,⟨(R (R u84 Z1020 84) u116 116),(R u121 Z2548 121),(R (R Z5308 u60 60) u117 117),Z6316⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6783 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1490,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z5492 u60 60) u91 91)⟩,⟨⟨Z584,(R (R Z7452 u28 28) u119 119),Z584,Z584⟩,Z1822,Z3615,(R Z5707 u60 60)⟩,⟨(R u1 Z817 1),(R u107 Z2274 107),(R (R Z4862 u42 42) u50 50),(R u58 Z6041 58)⟩,⟨Z1082,(R (R (R Z2662 u99 99) u116 116) u119 119),(R (R Z5346 u26 26) u50 50),(R Z6412 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6532 u119 119),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1149 7),Z2878,(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨⟨Z467,Z6973,Z467,Z467⟩,(R (R Z1631 u28 28) u64 64),Z3335,Z5565⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z7650 u28 28) u116 116),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z1968,Z3764,Z5831⟩,⟨(R u84 Z903 84),(R (R Z2347 u101 101) u111 111),Z4990,Z6180⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z6652 u99 99) u119 119),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1279 121),(R u121 Z2962 121),(R (R (R Z5404 u26 26) u50 50) u117 117)⟩,⟨⟨Z488,Z7059,Z488,Z488⟩,(R u65 Z1695 65),Z3425,(R (R Z5615 u42 42) u60 60)⟩,⟨⟨(R Z702 u94 94),(R Z7813 u116 116),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u121 (R u107 Z2123 107) 121),Z3884,(R Z5868 u60 60)⟩,⟨(R u84 Z997 84),(R (R Z2477 u46 46) u64 64),(R (R Z5216 u50 50) u91 91),(R Z6268 u99 99)⟩⟩,⟨⟨⟨Z270,Z6737,Z270,Z270⟩,Z1433,(R u126 (R u121 Z3157 121) 126),(R (R Z5427 u91 91) u117 117)⟩,⟨⟨Z555,(R (R Z7256 u28 28) u119 119),Z555,Z555⟩,Z1757,Z3519,(R (R Z5666 u42 42) u50 50)⟩,⟨Z779,(R (R u107 (R Z2237 u99 99) 107) u111 111),(R (R Z4797 u26 26) u60 60),Z5984⟩,⟨Z1032,(R (R Z2607 u116 116) u122 122),(R (R Z5315 u26 26) u91 91),(R (R u58 Z6341 58) u116 116)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6839 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1553,(R u126 Z3291 126),(R (R Z5501 u60 60) u91 91)⟩,⟨⟨Z588,(R (R Z7472 u99 99) u116 116),Z588,Z588⟩,Z1832,Z3619,(R Z5752 u60 60)⟩,⟨(R u65 Z845 65),(R u107 Z2278 107),Z4888,Z6060⟩,⟨Z1105,Z2672,(R (R Z5350 u26 26) u60 60),(R Z6448 u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17160 ok17160)
