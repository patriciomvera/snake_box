import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s27442 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 9371972895929856196636) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058123378647646346) (lf 9371981927318366765128) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411765419) (lf 972862187813208090) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1138699) (lf 1053936877918584843) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 1144046255204073512) (lf 11879702699) (lf 11879702699)) (node (lf 16174948497) (lf 8855491117547673960538) (lf 16174948497) (lf 16174948497)) (node (lf 1859763) (lf 111062486171696) (lf 1859763) (lf 1859763))) (node (node (lf 14027202705) (lf 963886877818667092) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 918834384642424884) (lf 1564735) (lf 1564735)) (node (lf 136903762043081) (lf 1103496271069052996) (lf 136903762043081) (lf 136903762043081)) (lf 3211529)) (node (node (lf 18143888236557) (lf 918820090991247388) (lf 18143888236557) (lf 18143888236557)) (node (lf 7822338331541218279556) (lf 1144050653250650164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832836817) (lf 891789696731185164) (lf 14832836817) (lf 14832836817)) (lf 3342661))) (node (node (node (lf 1335431) (lf 85770966892555) (lf 1335431) (lf 1335431)) (node (lf 1333091880732508196) (lf 1026915279751708712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724033677) (lf 8855464088253328293964) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735787) (lf 936856480001851424) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112709673787525) (lf 117653515960331) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 7822239236948668891180) (lf 11879702701) (lf 11879702701)) (node (lf 8043744303020015894674) (lf 9371999958209550696550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 118760007204926) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122323) (lf 1117018060974129252) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819292319) (lf 1053952271081603124) (lf 12819292319) (lf 12819292319)) (node (lf 1558297154224209946) (lf 76974940848136) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326223)) (node (node (lf 2214846491) (lf 8486322014807327686684) (lf 2214846491) (lf 2214846491)) (node (lf 8486430125394151096454) (lf 8043744286519220420662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772459235) (lf 82473304375316) (lf 15772459235) (lf 15772459235)) (lf 3178833))) (node (node (node (lf 4630618117) (lf 1026906486007955484) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 139646432870440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 9150566961834990714964) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762366017710) (lf 7674737337554715590692) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81605370723245044590002182) (lf 139646432870411) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187605) (lf 8633995055385167888428) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 1103490769752735756) (lf 1761367) (lf 1761367)) (node (lf 136905708437720) (lf 118760544075846) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14429708439) (lf 1117024658043895920) (lf 14429708439) (lf 14429708439)) (node (lf 14161584323) (lf 1035944469373550644) (lf 14161584323) (lf 14161584323)) (node (lf 14832853149) (lf 828753600028393480) (lf 14832853149) (lf 14832853149)) (lf 3277089)) (node (node (lf 1297054836638056464) (lf 7896125283639350624284) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 114912455614661) (lf 7896125307828606435400) (lf 114912455614661) (lf 114912455614661)) (node (lf 134155788370084) (lf 7305793440084505690132) (lf 134155788370084) (lf 134155788370084)) (lf 3490139))) (node (node (node (lf 188423) (lf 9328558120) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 1026937269984591912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388905489) (lf 9372062998708729348180) (lf 44535388905489) (lf 44535388905489)) (node (lf 16174940336) (lf 8781650069469870669862) (lf 16174940336) (lf 16174940336))) (node (node (lf 1187857) (lf 963880277192015879) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 8486484153190006341676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571222) (lf 16443015204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204243271870)) (node (node (lf 118759605059732) (lf 1144000075715117084) (lf 118759605059732) (lf 118759605059732)) (node (lf 97926090784102505085681668) (lf 1117012562409111604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038159) (lf 114358336749576) (lf 14967038159) (lf 14967038159)) (lf 3211569)) (node (node (lf 12013854883) (lf 8043744272225569259548) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 8486466154184659615816) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720846534) (lf 91269531746326) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441003)))) (node (node (node (node (lf 155659) (lf 3473785) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 9371981903129110954012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 9150666034429723279432) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857655943338) (lf 7674728324857902694426) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 614411) (lf 1116987274916986924) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 918828887084269612) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 9372063002007264231514) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 12752191550) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 1117009265149542484) (lf 1812127763) (lf 1812127763)) (node (lf 1432213954964602910) (lf 1026920777309929524) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 16711885013) (lf 16443293766) (lf 16711885013) (lf 16711885013)) (lf 3326217)) (node (node (lf 1946378253) (lf 1026906483658752028) (lf 1946378253) (lf 1946378253)) (node (lf 8412670172896167501956) (lf 9150485880549023481910) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 14899937488) (lf 7305658327697637818380) (lf 14899937488) (lf 14899937488)) (lf 3260743))) (node (node (node (lf 1597579) (lf 85771235426332) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1144008871808172072) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 8855473095452583051340) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192058063) (lf 14496235552) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293049477) (lf 125351036878859) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686381) (lf 9371765739143089799212) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257522515988) (lf 9372063010803357253738) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130743) (lf 8781541999571487998020) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312403) (lf 1144039659006836836) (lf 10537312403) (lf 10537312403)) (node (lf 12819308721) (lf 954875276826345524) (lf 12819308721) (lf 12819308721)) (node (lf 122610245066955) (lf 7305577260705321746440) (lf 122610245066955) (lf 122610245066955)) (lf 3162391)) (node (node (lf 2080595991) (lf 9371765730346996776988) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 9371909859828724056118) (lf 1646665) (lf 1646665)) (node (lf 15504007363) (lf 7305604288900155785236) (lf 15504007363) (lf 15504007363)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 1053928081825431563) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 963880277192015912) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 8855464092651374805076) (lf 14027448519) (lf 14027448519)) (node (lf 9372022478413690945710) (lf 130852890460196) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1433745) (lf 981884780365135883) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1103472078725873686) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 130855440597066) (lf 2007261) (lf 2007261))) (node (node (lf 7896026205551422750854) (lf 774704900767809564) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235342531) (lf 1144030862041055284) (lf 15235342531) (lf 15235342531)) (node (lf 14832804045) (lf 828759097586614280) (lf 14832804045) (lf 14832804045)) (lf 3309863)) (node (node (lf 158331889221648) (lf 8633995046589074866204) (lf 158331889221648) (lf 158331889221648)) (node (lf 114912455614601) (lf 8855355999663247949896) (lf 114912455614601) (lf 114912455614601)) (node (lf 61029808365607) (lf 8191237155624174780436) (lf 61029808365607) (lf 61029808365607)) (lf 3375461))) (node (node (node (lf 1237127) (lf 128649974317067) (lf 1237127) (lf 1237127)) (node (lf 96768634421388) (lf 1144031961552699432) (lf 96768634421388) (lf 96768634421388)) (node (lf 132505178595533) (lf 8634103164865969160278) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 107763548586026) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1026930675263766600) (lf 5435957261) (lf 5435957261)) (node (lf 16711622839) (lf 9371927868729675431980) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 1103500667102363686) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 1269787) (lf 7527046286976412385308) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 1080989262411497524) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587295) (lf 7231790286609372577804) (lf 17114587295) (lf 17114587295)) (lf 3473717)) (node (node (lf 8338730055520019054755) (lf 9150548916650155622428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 9371909869724328706120) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720617126) (lf 104463671476246) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375473)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 9150666010240467468316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104460) (lf 8634031101774372962380) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856929895) (lf 747687700647411744) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1663115) (lf 100059182432267) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 1026915279751774252) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 9371981942711529554020) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 13960151120) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1026940568519524363) (lf 14161191059) (lf 14161191059)) (node (lf 1564831) (lf 1116992771199516724) (lf 1564831) (lf 1564831)) (node (lf 1777865) (lf 16443441240) (lf 1777865) (lf 1777865)) (lf 3260685)) (node (node (lf 86322065875085) (lf 1116978477548339228) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848774) (lf 8633995060882726027318) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181475939) (lf 96766418878476) (lf 7181475939) (lf 7181475939)) (lf 3457353))) (node (node (node (lf 7158066364012550996100) (lf 819740903148535836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 116553870114856) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 9150639015030982262860) (lf 1695823) (lf 1695823)) (node (lf 140203773485287) (lf 7453232293481722200100) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 6346382602072256233604) (lf 128652189450292) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 8043681230626878980140) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 1103489669972656136) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781975) (lf 8191291225207982391364) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 1117019159478976523) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1556656) (lf 1035940071326974004) (lf 1556656) (lf 1556656)) (node (lf 999920078253867210) (lf 693629111553441800) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293463)) (node (node (lf 6375596055) (lf 8043681221830785957916) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 8855464076158700388406) (lf 48933703852103) (lf 48933703852103)) (node (lf 8634112179769926238370) (lf 891794094777696276) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359063))) (node (node (node (lf 10000375941) (lf 1116978477548142603) (lf 10000375941) (lf 10000375941)) (node (lf 3288703013) (lf 1144024264971190312) (lf 3288703013) (lf 3288703013)) (node (lf 14966972619) (lf 8855473099850629562452) (lf 14966972619) (lf 14966972619)) (node (lf 202317723713584) (lf 96768163708966) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695883) (lf 1053942377423388726) (lf 1695883) (lf 1695883)) (node (lf 11437512780695877238806) (lf 8855392013067104190508) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441649815) (lf 1103486372645683226) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563640414) (lf 130856380121176) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14563860617) (lf 918820090991149084) (lf 14563860617) (lf 14563860617)) (node (lf 46734143692867) (lf 1053959967663112244) (lf 46734143692867) (lf 46734143692867)) (node (lf 69825364451415) (lf 7305793433487435923464) (lf 69825364451415) (lf 69825364451415)) (lf 3522857)) (node (node (lf 2886000675) (lf 7896161312436369653788) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 8412670170690432434248) (lf 119310502109321) (lf 119310502109321)) (node (lf 13208400238163494748198) (lf 7674755343157132083220) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506533))) (node (node (node (lf 9740061023700435124228) (lf 94561490010123) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228259887) (lf 1144039658134208552) (lf 4228259887) (lf 4228259887)) (node (lf 14027432137) (lf 9150621006130030886998) (lf 14027432137) (lf 14027432137)) (node (lf 2023669) (lf 114360618450986) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 1117002667811340360) (lf 3288604689) (lf 3288604689)) (node (lf 12013887643) (lf 8634112148975479734316) (lf 12013887643) (lf 12013887643)) (node (lf 66526426865737) (lf 1103490772168654896) (lf 66526426865737) (lf 66526426865737)) (lf 3285391)) (node (node (lf 120407194837147) (lf 8412490002516081475612) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377215173) (lf 1080990361923141684) (lf 125908377215173) (lf 125908377215173)) (node (lf 140202699612367) (lf 82472767504396) (lf 140202699612367) (lf 140202699612367)) (lf 3408183)) (node (node (lf 55528357437477) (lf 8634058096983858167836) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314784459) (lf 9371927884122838220872) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 111060741341206) (lf 61030076604459) (lf 61030076604459)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 819749693805658152) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301387) (lf 9150548943038434689100) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826438324327) (lf 11140382752) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000833945388945089052676) (lf 112155286732811) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695672361) (lf 1116987273641361452) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 9372026978707803340900) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 7674737351848366751806) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 1144034160575987723) (lf 12013756563) (lf 12013756563)) (node (lf 17114325175) (lf 963880277192015924) (lf 17114325175) (lf 17114325175)) (node (lf 52232909905995) (lf 5460866824533992112136) (lf 52232909905995) (lf 52232909905995)) (lf 3211535)) (node (node (lf 120956816408716) (lf 7822239228152575868956) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023060679) (lf 8486457137089800208438) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913024067) (lf 108861046964236) (lf 6913024067) (lf 6913024067)) (lf 3391821))) (node (node (node (lf 2483101701) (lf 954848891969896476) (lf 2483101701) (lf 2483101701)) (node (lf 11745452195) (lf 126450682724392) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 9372062994310682837068) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 7969786163542802956324) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7527046286980775231620) (lf 136348502523956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 9150485875051465343020) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1103466580496564236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716307161176) (lf 130855037943876) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256777044238822162438) (lf 1080992560946429963) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5033730115) (lf 1144026463994478644) (lf 5033730115) (lf 5033730115)) (node (lf 999919527894007962) (lf 9127067656) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244315)) (node (node (lf 14966579355) (lf 8855337961075482624028) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 9371981917422762115126) (lf 44535120437257) (lf 44535120437257)) (node (lf 1603336999258325028) (lf 93468420816916) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 1144000076588236828) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 1080976068271767592) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 9150639019429028773972) (lf 16040845519) (lf 16040845519)) (node (lf 16175186128) (lf 7674737338654227218470) (lf 16175186128) (lf 16175186128))) (node (node (lf 1433759) (lf 1116992771199516683) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 8412679162496524402732) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 2007072) (lf 122609976533143) (lf 122609976533143)) (lf 140204310388927)) (node (node (lf 14564139157) (lf 1026906483658653724) (lf 14564139157) (lf 14564139157)) (node (lf 55530505183301) (lf 1026940568519524404) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070935) (lf 7674737322161552801800) (lf 14967070935) (lf 14967070935)) (lf 3309867)) (node (node (lf 11476967587) (lf 8634031075386093895708) (lf 11476967587) (lf 11476967587)) (node (lf 972888033719779464) (lf 9150539933640156676168) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805726941383) (lf 84672461881366) (lf 135805726941383) (lf 135805726941383)) (lf 3424615))) (node (node (node (lf 9740205152083120300038) (lf 981879282806915083) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468971) (lf 1080992560946429992) (lf 7449468971) (lf 7449468971)) (node (lf 132505178579089) (lf 8855464095949909688410) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 104465416306736) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 1035940071326973963) (lf 11879456909) (lf 11879456909)) (node (lf 11946770586) (lf 9150666019036560490540) (lf 11946770586) (lf 11946770586)) (node (lf 136903762043093) (lf 134704671424600) (lf 136903762043093) (lf 136903762043093)) (lf 3514795)) (node (node (lf 14698111123) (lf 9150359765465805717532) (lf 14698111123) (lf 14698111123)) (node (lf 117111747289221) (lf 1117021358502264884) (lf 117111747289221) (lf 117111747289221)) (node (lf 9371950412022486253726) (lf 7969687071156861091852) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3309887)) (node (node (lf 125905692565637) (lf 8486529180390187106332) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 9150611991234194735176) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630361895557480490) (lf 130851950936086) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 8634112140179386712092) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058124478159274122) (lf 8855491107652069310536) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 93468823470106) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 106507) (lf 1053936880133685292) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 1144050653250650152) (lf 11879702695) (lf 11879702695)) (node (lf 8855378520966094717072) (lf 9150639022727563657306) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1728691) (lf 114361021104176) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 1026937269984591883) (lf 1204243) (lf 1204243)) (node (lf 69823216672815) (lf 954863182198259764) (lf 69823216672815) (lf 69823216672815)) (node (lf 14564384969) (lf 16443277380) (lf 14564384969) (lf 14564384969)) (lf 3227913)) (node (node (lf 2214830107) (lf 954848888547082268) (lf 2214830107) (lf 2214830107)) (node (lf 8412634141899923931268) (lf 7896107283534492270646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122060556402896) (lf 972854491231813644) (lf 122060556402896) (lf 122060556402896)) (lf 3162439))) (node (node (node (lf 1597575) (lf 126452897726475) (lf 1597575) (lf 1597575)) (node (lf 1333088032240467976) (lf 1035922479140667432) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 121509793800333) (lf 9150611993433217990732) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192090831) (lf 13153894432) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 95118293082253) (lf 119852807651339) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 8043600165833586163756) (lf 132503030849709) (lf 132503030849709)) (node (lf 46734814781461) (lf 9150666050922397696102) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114800375) (lf 7674737355146901635140) (lf 17114800375) (lf 17114800375))) (node (node (lf 46732801187861) (lf 1117018059967332363) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325175) (lf 1080973869248479284) (lf 17114325175) (lf 17114325175)) (node (lf 1558295504352788506) (lf 5682263782215928414216) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178773)) (node (node (lf 2214846487) (lf 8633895967397272535068) (lf 2214846487) (lf 2214846487)) (node (lf 8486466154191170060422) (lf 8486466144289054965814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789635) (lf 6051225691885624573972) (lf 15369789635) (lf 15369789635)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 1026906483658555403) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 1116992771199516712) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 9371927890719907987540) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 108862657576996) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187979) (lf 139647305891892) (lf 1187979) (lf 1187979)) (node (lf 29140480991253) (lf 8855355984270085161004) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775721031) (lf 16442818572) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905708437688) (lf 130855172161606) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429905047) (lf 1117024657037197323) (lf 14429905047) (lf 14429905047)) (node (lf 15235326147) (lf 1053958868151468084) (lf 15235326147) (lf 15235326147)) (node (lf 1810645) (lf 7453232278088559411208) (lf 1810645) (lf 1810645)) (lf 3162407)) (node (node (lf 1297054836638056464) (lf 8043699236229295472668) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 119310502125765) (lf 8412634141893413404744) (lf 119310502125765) (lf 119310502125765)) (node (lf 1099004218327990436) (lf 7453367392674450538516) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3318163))) (node (node (node (lf 319495) (lf 109960223064104) (lf 319495) (lf 319495)) (node (lf 96768634470564) (lf 1117009263874179112) (lf 96768634470564) (lf 96768634470564)) (node (lf 12396576851988690042896) (lf 8412697199984778100822) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 130853024677926) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 963880280480464968) (lf 1140957193) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 8634058105779951190060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 1103489671985922086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204243140798)) (node (node (lf 972878684649324680) (lf 774704901304713244) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 97926681079912863791333380) (lf 1144034160575987764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587351) (lf 118756383326216) (lf 17114587351) (lf 17114587351)) (lf 3244337)) (node (node (lf 15235080355) (lf 8412679153700431380508) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 8634040106774604464200) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108016365720846502) (lf 93468555034646) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 8855491083462813499420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 9372026963314640552008) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207784521898) (lf 7674737332057157451802) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1155211) (lf 1144008871808172043) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 954857684640104492) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 8634112179761805312100) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 13154844740) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 1035945568885194763) (lf 10134659219) (lf 10134659219)) (node (lf 11732696719070564040734) (lf 1035927976698888244) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1777877) (lf 1103500669518282826) (lf 1777877) (lf 1777877)) (lf 3178765)) (node (node (lf 18143888187405) (lf 1035913683047710748) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 9371846809433940754486) (lf 56630687899719) (lf 56630687899719)) (node (lf 14765719760) (lf 7969741114352389636108) (lf 14765719760) (lf 14765719760)) (lf 3293511))) (node (node (node (lf 1335443) (lf 774704906874748956) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 100059182432296) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 990906280989769868) (lf 9150621000632472748108) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507192058031) (lf 15972810784) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112710479093893) (lf 126452897726516) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030833297) (lf 7527172396562072010796) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531270608053633044) (lf 9372063014101892137072) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783975) (lf 7674755369545411149892) (lf 17114783975) (lf 17114783975))) (node (node (lf 14295408787) (lf 1053968763756265483) (lf 14295408787) (lf 14295408787)) (node (lf 12752191664) (lf 963882476215304244) (lf 12752191664) (lf 12752191664)) (node (lf 122610245066907) (lf 7969660047360073564168) (lf 122610245066907) (lf 122610245066907)) (lf 3211543)) (node (node (lf 4228112411) (lf 7527172387765978988572) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 8634058111277509328950) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007331) (lf 84672327663636) (lf 15504007331) (lf 15504007331)) (lf 3424597))) (node (node (node (lf 10000343173) (lf 1080949681536499740) (lf 10000343173) (lf 10000343173)) (node (lf 3020251173) (lf 1026930672914726952) (lf 3020251173) (lf 3020251173)) (node (lf 14966989007) (lf 9150611997831264501844) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 828759099599880230) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 1026920779659116598) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 8043735273822407524396) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151174) (lf 1103489670912180246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1999068) (lf 118761215164496) (lf 1999068) (lf 1999068))) (node (node (lf 10134659209) (lf 85765396955164) (lf 10134659209) (lf 10134659209)) (node (lf 14161633475) (lf 981902372551442484) (lf 14161633475) (lf 14161633475)) (node (lf 14832803997) (lf 7969786148149640167432) (lf 14832803997) (lf 14832803997)) (lf 3326247)) (node (node (lf 1335331) (lf 8855355975473992138780) (lf 1335331) (lf 1335331)) (node (lf 119310502125705) (lf 9150503904843137646664) (lf 119310502125705) (lf 119310502125705)) (node (lf 61029808136231) (lf 107762072190996) (lf 61029808136231) (lf 61029808136231)) (lf 3391845))) (node (node (node (lf 1368199) (lf 136347495235595) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 1117012562409111592) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 8855464093750886432854) (lf 14027448521) (lf 14027448521)) (node (lf 811059) (lf 7674737340853250474026) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 1026930675532202056) (lf 2214731785) (lf 2214731785)) (node (lf 2039993) (lf 8855464070661142249516) (lf 2039993) (lf 2039993)) (node (lf 48934106603593) (lf 16443031590) (lf 48934106603593) (lf 48934106603593)) (lf 3195139)) (node (node (lf 10404098780955983101962) (lf 7822194192156302082076) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 125908377182403) (lf 1117018059967332404) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099727) (lf 7305577262904345001996) (lf 122610245099727) (lf 122610245099727)) (lf 3506485)) (node (node (lf 1351717) (lf 9371909845535072895004) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 8412697192288196706376) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870067985174806694) (lf 107762206408726) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 9372026939125384740892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495237412451287052) (lf 8855392030659290234956) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826572574827) (lf 792723697592205344) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155085) (lf 109960223064116) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 1035922479140732972) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 8855491123045232099428) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 14497022040) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1035947767908483083) (lf 10403111059) (lf 10403111059)) (node (lf 2089151) (lf 1144014369366392884) (lf 2089151) (lf 2089151)) (node (lf 2040025) (lf 16443490398) (lf 2040025) (lf 2040025)) (lf 3293453)) (node (node (lf 121506572230797) (lf 1144000075715215388) (lf 121506572230797) (lf 121506572230797)) (node (lf 118210990497987) (lf 9150503894947532996662) (lf 118210990497987) (lf 118210990497987)) (node (lf 6778806339) (lf 12349177868) (lf 6778806339) (lf 6778806339)) (lf 3162443))) (node (node (node (lf 1089541) (lf 900805696441352220) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 117653515960360) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 9371999943915899535436) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994831) (lf 7969741127546529169444) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7526974222789667537028) (lf 131950455947316) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 8412616112101741101100) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 1103490769484300296) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 114362363281476) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 1117019160754192486) (lf 1237015) (lf 1237015)) (node (lf 1507504) (lf 1053954470104891444) (lf 1507504) (lf 1507504)) (node (lf 999920078253867162) (lf 738665108095631368) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326231)) (node (node (lf 6375858207) (lf 8412616103305648078876) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 9150611981338590085174) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 9932374036) (lf 1876069) (lf 1876069)) (lf 3408215))) (node (node (node (lf 11074117765) (lf 1116978478823964700) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 954875276826345512) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 9150621005030519259220) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 12349390886) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302663) (lf 1053942375476805643) (lf 1302663) (lf 1302663)) (node (lf 101717107957927) (lf 9150539918246993887276) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 1103490770692259866) (lf 122609976631495) (lf 122609976631495)) (lf 1720444884563640382)) (node (node (lf 14564139159) (lf 954848888546983964) (lf 14564139159) (lf 14564139159)) (node (lf 55530236715075) (lf 1080981565829988404) (lf 55530236715075) (lf 55530236715075)) (node (lf 69825364451407) (lf 7674728314962298044424) (lf 69825364451407) (lf 69825364451407)) (lf 3162411)) (node (node (lf 3422871587) (lf 8043735265026314502172) (lf 3422871587) (lf 3422871587)) (node (lf 972891882211819716) (lf 8486457146985404858440) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13208400242012120989734) (lf 114359142055956) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539301))) (node (node (node (lf 9740205138888510980100) (lf 900814492534374444) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 1053968763756265512) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579145) (lf 8855491115348650704982) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 118758665027626) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 1117002668079775816) (lf 5436088337) (lf 5436088337)) (node (lf 12752142506) (lf 9150620983040286703660) (lf 12752142506) (lf 12752142506)) (node (lf 1549287205854937160) (lf 1103496269726875696) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3318163)) (node (node (lf 120407060603027) (lf 8486276978811053899804) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853765) (lf 1117019159478976564) (lf 117111478853765) (lf 117111478853765)) (node (lf 140202699612319) (lf 6051225687487578062860) (lf 140202699612319) (lf 140202699612319)) (lf 3424567)) (node (node (lf 55528894308389) (lf 8855419025868775440412) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416439491) (lf 8486529204579442917448) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545429098570) (lf 114359276273686) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 918828887084204072) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 9150566957436944203852) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324303) (lf 11811553312) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81000834017446539126980612) (lf 116557292929076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695639569) (lf 1144008871808237612) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430134419) (lf 9372063007504822370404) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 108864402407486) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 1035953265466703883) (lf 14161240211) (lf 14161240211)) (node (lf 17114325167) (lf 981894675969933364) (lf 17114325167) (lf 17114325167)) (node (lf 52232909840411) (lf 5682227753418909384712) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 990878240020267148) (lf 7896026204447548293148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044291) (lf 8634031089679745056822) (lf 127008023044291) (lf 127008023044291)) (node (lf 6913024035) (lf 7969903243938975268876) (lf 6913024035) (lf 6913024035)) (lf 3440973))) (node (node (node (lf 4630585349) (lf 963856091224653852) (lf 4630585349) (lf 4630585349)) (node (lf 129204361715875) (lf 128649974415400) (lf 129204361715875) (lf 129204361715875)) (node (lf 5302214727) (lf 8412679184486756958292) (lf 5302214727) (lf 5302214727)) (node (lf 140203773452495) (lf 96768029491236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 253969) (lf 136347495333899) (lf 253969) (lf 253969)) (node (lf 1466531) (lf 9371846803936382615596) (lf 1466531) (lf 1466531)) (node (lf 9002984002601856041108) (lf 1103472078054785036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 25233924214) (lf 111063962566726) (lf 25233924214) (lf 25233924214))) (node (node (lf 10256777044239291965446) (lf 1117021359509012586) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 5033746499) (lf 963886874261880884) (lf 5033746499) (lf 5033746499)) (node (lf 1810651) (lf 828752500516749320) (lf 1810651) (lf 1810651)) (lf 3178785)) (node (node (lf 12819095703) (lf 9150485866255372320796) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 8855491097756464660534) (lf 48933166948361) (lf 48933166948361)) (node (lf 195719848296484) (lf 96766955749396) (lf 195719848296484) (lf 195719848296484)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 3489988615) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 1117004865827602472) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 9371999948313946046548) (lf 1712209) (lf 1712209)) (node (lf 16175186096) (lf 7969885243834116915238) (lf 16175186096) (lf 16175186096))) (node (node (lf 1695903) (lf 1144014369366392843) (lf 1695903) (lf 1695903)) (node (lf 100617327796375) (lf 8486466138791496826924) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 134702523777060) (lf 135804653068439) (lf 135804653068439)) (lf 140204310257855)) (node (node (lf 14564139145) (lf 1053928081825529884) (lf 14564139145) (lf 14564139145)) (node (lf 55531042054213) (lf 1035947767908483124) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070927) (lf 7969885227341442498568) (lf 14967070927) (lf 14967070927)) (lf 3326251)) (node (node (lf 12013838499) (lf 8855392004271011168284) (lf 12013838499) (lf 12013838499)) (node (lf 972891882211819656) (lf 9371900862525073948744) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 135805726941351) (lf 10066591766) (lf 135805726941351) (lf 135805726941351)) (lf 3457383))) (node (node (node (lf 9731907717) (lf 1026915279751708683) (lf 9731907717) (lf 9731907717)) (node (lf 4228243495) (lf 1117021358502264872) (lf 4228243495) (lf 4228243495)) (node (lf 16174948553) (lf 9150612001129799385178) (lf 16174948553) (lf 16174948553)) (node (lf 2023635) (lf 107763951239216) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 1080976068271767563) (lf 14026940557) (lf 14026940557)) (node (lf 434221) (lf 9372026947921477763116) (lf 434221) (lf 434221)) (node (lf 14564384981) (lf 2007224) (lf 14564384981) (lf 14564384981)) (lf 3547567)) (node (node (lf 8043492070650799079562) (lf 9371720694350722990108) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311429) (lf 1144042956669141044) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967087321) (lf 84671790792716) (lf 14967087321) (lf 14967087321)) (lf 3350935)) (node (node (lf 94569074278532) (lf 8634103132980131954716) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 9371972920119112007752) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355938164155175485482) (lf 738675003700281370) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3473779))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 8855473069064303984668) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 9150639012831959007304) (lf 1679437) (lf 1679437)) (node (lf 130857656139978) (lf 12349292570) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 221195) (lf 1080958476085461003) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 819749693805723692) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 9371999951612480929882) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 118759067680816) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1543675923) (lf 1035944469373550603) (lf 1543675923) (lf 1543675923)) (node (lf 69823216672799) (lf 963870381587218484) (lf 69823216672799) (lf 69823216672799)) (node (lf 16711885015) (lf 1103496271203270726) (lf 16711885015) (lf 16711885015)) (lf 3260681)) (node (node (lf 15944730714125) (lf 963856087936040988) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670170696942895236) (lf 8412616117599299239990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14899970264) (lf 90169349013516) (lf 14899970264) (lf 14899970264)) (lf 3211591))) (node (node (node (lf 1204363) (lf 85764591550471) (lf 1204363) (lf 1204363)) (node (lf 1333091880732508168) (lf 1080958476085461032) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 990906280989769924) (lf 9371972922318135263308) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 132507192090799) (lf 13288128544) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479126669) (lf 119856096297012) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 8633895976193365557292) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 9372063008604333998182) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 7969885260326791331908) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122309) (lf 1117018061242564708) (lf 46732801122309) (lf 46732801122309)) (node (lf 17114325167) (lf 1117002666804314164) (lf 17114325167) (lf 17114325167)) (node (lf 12765570287405265141786) (lf 666607513789169672) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195157)) (node (node (lf 4228128799) (lf 8855256896282189807644) (lf 4228128799) (lf 4228128799)) (node (lf 8486466157489772093574) (lf 8634040096878999814198) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369789603) (lf 6125012668180596998164) (lf 15369789603) (lf 15369789603)) (lf 3342673))) (node (node (node (lf 4630683653) (lf 1035913683047514123) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 918844280247222312) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 8486529211176512684116) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762365821102) (lf 111061680865316) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1187975) (lf 900819990092513334) (lf 1187975) (lf 1187975)) (node (lf 3557072917) (lf 9150503889449974857772) (lf 3557072917) (lf 3557072917)) (node (lf 52232775720983) (lf 134702523645972) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531563521802424) (lf 114362765934666) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118209782145171) (lf 1144050653854679160) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624729795) (lf 1080980466318344244) (lf 13624729795) (lf 13624729795)) (node (lf 1810637) (lf 7969741112153366380552) (lf 1810637) (lf 1810637)) (lf 3211559)) (node (node (lf 158331889238044) (lf 8412634117704157593628) (lf 158331889238044) (lf 158331889238044)) (node (lf 110514274869385) (lf 8486421118188385828936) (lf 110514274869385) (lf 110514274869385)) (node (lf 134155788124324) (lf 7674728321559367811092) (lf 134155788124324) (lf 134155788124324)) (lf 3342687))) (node (node (node (lf 581639) (lf 112155286634503) (lf 581639) (lf 581639)) (node (lf 96768634470540) (lf 1144030862041055272) (lf 96768634470540) (lf 96768634470540)) (node (lf 101553901283135817486237712) (lf 8486484176279750525014) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 7305703380186586021930) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 963880277192015883) (lf 2214731789) (lf 2214731789)) (node (lf 1515703) (lf 8855419034664868462636) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061472918) (lf 1103490771497566246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140203706269886)) (node (node (lf 118759605059720) (lf 6715389547731715719196) (lf 118759605059720) (lf 118759605059720)) (node (lf 117111478853827) (lf 1035953265466703924) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967038111) (lf 6051198665889813790732) (lf 14967038111) (lf 14967038111)) (lf 3309873)) (node (node (lf 12013887651) (lf 8634040082585348653084) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 8855401035659521736776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071983720075411622) (lf 96767089967126) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506539)))) (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 9150638988642703196188) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388872717) (lf 9372062992111659581512) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071985919098699946) (lf 108861986488346) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1269899) (lf 1144008872681259052) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 963864884029063212) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 8855473108646722584676) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 13289062470) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1053959967663112203) (lf 10403094675) (lf 10403094675)) (node (lf 1564855) (lf 1053942375476805684) (lf 1564855) (lf 1564855)) (node (lf 14564368585) (lf 16443326538) (lf 14564368585) (lf 14564368585)) (lf 3195149)) (node (node (lf 2214830101) (lf 1053928081825628188) (lf 2214830101) (lf 2214830101)) (node (lf 98530627489893313900199942) (lf 7822338321638029361206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859683) (lf 91268860657676) (lf 1859683) (lf 1859683)) (lf 3342663))) (node (node (node (lf 1597587) (lf 774704900767711243) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 109955995041832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990904631520952460) (lf 9371981929517390020684) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735759) (lf 828753601907441700) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 112711552835717) (lf 126450682724363) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686353) (lf 7822320301741961707564) (lf 16174686353) (lf 16174686353)) (node (lf 1531272257522401300) (lf 1103472077786349576) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114783959) (lf 111063828348996) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295474325) (lf 1080990361923141643) (lf 14295474325) (lf 14295474325)) (node (lf 12752191664) (lf 981896874993221684) (lf 12752191664) (lf 12752191664)) (node (lf 122610245001371) (lf 81372987424776) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 6375596059) (lf 7822320292945868685340) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 9150566945342316298294) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442819) (lf 738671705165398036) (lf 15772442819) (lf 15772442819)) (lf 3473749))) (node (node (node (lf 11074084997) (lf 1080949679992307723) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1080973869248479272) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 9371972926716181774420) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 7453277330577507614758) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302667) (lf 1026920777309929483) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 8412670155297269645356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511405016791359471638) (lf 16442900502) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089087) (lf 130855843250256) (lf 2089087) (lf 2089087))) (node (node (lf 12416376981) (lf 819740897712603164) (lf 12416376981) (lf 12416376981)) (node (lf 15235375299) (lf 1026938369496236084) (lf 15235375299) (lf 15235375299)) (node (lf 14832738461) (lf 96766150443016) (lf 14832738461) (lf 14832738461)) (lf 3424553)) (node (node (lf 2617548835) (lf 9150503880653881835548) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013061) (lf 9371864833728054919240) (lf 119311039013061) (lf 119311039013061)) (node (lf 13208400242012121219142) (lf 7969885233938512265236) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424613))) (node (node (node (lf 1630343) (lf 136348770959400) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 1080989262411497512) (lf 3288719403) (lf 3288719403)) (node (lf 132505178595529) (lf 9150611998930776129622) (lf 132505178595529) (lf 132505178595529)) (node (lf 679987) (lf 108863060230186) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 1035937872303685643) (lf 3288473609) (lf 3288473609)) (node (lf 12819259563) (lf 9150611975841031946284) (lf 12819259563) (lf 12819259563)) (node (lf 66526426882133) (lf 16443064362) (lf 66526426882133) (lf 66526426882133)) (lf 3227907)) (node (node (lf 85232590831888008332066826) (lf 7895981168451274506268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747322053) (lf 1144039658134208564) (lf 117111747322053) (lf 117111747322053)) (node (lf 140202699612375) (lf 7453151215494289850380) (lf 140202699612375) (lf 140202699612375)) (lf 3522869)) (node (node (lf 55528088969251) (lf 8412697168098940895260) (lf 55528088969251) (lf 55528088969251)) (node (lf 120410282221763) (lf 8634058121173113978952) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925227) (lf 7674737329858134196246) (lf 1925227) (lf 1925227)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 9372062967922403770396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495239061920055308) (lf 9150539935839179931724) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 69826572574823) (lf 11006148640) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 42334217805837) (lf 109955995041803) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 1053936877918650412) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 9150639028225121796196) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 14899675230) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1053962166686400523) (lf 12013723795) (lf 12013723795)) (node (lf 12819292335) (lf 918844280247222324) (lf 12819292335) (lf 12819292335)) (node (lf 16711885001) (lf 1103512765488545886) (lf 16711885001) (lf 16711885001)) (lf 3326221)) (node (node (lf 86321998758028) (lf 7379517370382741323804) (lf 86321998758028) (lf 86321998758028)) (node (lf 118211393167559) (lf 9371864823832450269238) (lf 118211393167559) (lf 118211393167559)) (node (lf 6778806307) (lf 104463000387596) (lf 6778806307) (lf 6778806307)) (lf 3195211))) (node (node (node (lf 872488965) (lf 900805696709787676) (lf 872488965) (lf 872488965)) (node (lf 129204227498147) (lf 119852807651368) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 9150666036628746534988) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994799) (lf 91270471270436) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7527046280383705464964) (lf 131948911951883) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499315) (lf 8633977040986658373676) (lf 1499315) (lf 1499315)) (node (lf 121510330671253) (lf 1103500665089097736) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 118760409858116) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256632915856606773254) (lf 1144040757645852683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1597507) (lf 1080976068271767604) (lf 1597507) (lf 1597507)) (node (lf 999920078253801626) (lf 747672307484590088) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162395)) (node (node (lf 10671579287) (lf 8486403079600620503068) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 9371972910223507357750) (lf 48933166964745) (lf 48933166964745)) (node (lf 195719848542276) (lf 90169885884436) (lf 195719848542276) (lf 195719848542276)) (lf 3178841))) (node (node (node (lf 13221601413) (lf 1144000076319801372) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 1026932871938015272) (lf 3020201997) (lf 3020201997)) (node (lf 14966972615) (lf 9371981933915436531796) (lf 14966972615) (lf 14966972615)) (node (lf 202317723467824) (lf 7305793449980110340134) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433735) (lf 1053942377691824182) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 9371900847131911159852) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 1103492969715548186) (lf 122609976631447) (lf 122609976631447)) (lf 1720444884563509310)) (node (node (lf 12416360585) (lf 963856087935942684) (lf 12416360585) (lf 12416360585)) (node (lf 46734412128323) (lf 1117010363385823284) (lf 46734412128323) (lf 46734412128323)) (node (lf 12913288357382309134366) (lf 7969876220142187741192) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3195179)) (node (node (lf 6644097059) (lf 8412670146501176623132) (lf 6644097059) (lf 6644097059)) (node (lf 7969930299079227113608) (lf 8634031099575349706824) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407143526567) (lf 118757188632596) (lf 131407143526567) (lf 131407143526567)) (lf 3359079))) (node (node (node (lf 79791760605864921497911300) (lf 954857684640038919) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 1080990361923141672) (lf 3154468903) (lf 3154468903)) (node (lf 16174948557) (lf 9150639020528540401750) (lf 16174948557) (lf 16174948557)) (node (lf 2007251) (lf 12349472816) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 1144024265575612488) (lf 5436219409) (lf 5436219409)) (node (lf 12752142490) (lf 9150638997438796218412) (lf 12752142490) (lf 12752142490)) (node (lf 14564384981) (lf 1103500667773452336) (lf 14564384981) (lf 14564384981)) (lf 3449251)) (node (node (lf 14698127515) (lf 8633850931400998748188) (lf 14698127515) (lf 14698127515)) (node (lf 125907571875973) (lf 1144040757645852724) (lf 125907571875973) (lf 125907571875973)) (node (lf 140202699579599) (lf 6125012663782550487052) (lf 140202699579599) (lf 140202699579599)) (lf 3522871)) (node (node (lf 55528894341157) (lf 9150566931048665137180) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509461699) (lf 8634103157169387765832) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545429098538) (lf 118757322850326) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 954857684640038952) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 8486529206778466173004) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291535) (lf 1507360) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81000834017453136398098442) (lf 116553870114827) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11215841098488869093392) (lf 7379517379178834346028) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 8855491124144743727206) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 111063425695806) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 1053967664244621323) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325151) (lf 1026930672914726964) (lf 17114325151) (lf 17114325151)) (node (lf 1558297154224275530) (lf 630578716770140168) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260687)) (node (node (lf 120956816359564) (lf 8043600157037493141532) (lf 120956816359564) (lf 120956816359564)) (node (lf 127008023109831) (lf 9150539923744552026166) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181459491) (lf 118756651761676) (lf 7181459491) (lf 7181459491)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 981870486713761799) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 131948911951912) (lf 15772016811) (lf 15772016811)) (node (lf 6375989323) (lf 9150548947436481200212) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452463) (lf 12349374500) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 385041) (lf 136348770959412) (lf 385041) (lf 385041)) (node (lf 1466515) (lf 7822338316140471222316) (lf 1466515) (lf 1466515)) (node (lf 9003002017000365523092) (lf 1103473177566429196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161176) (lf 7969930297422576746566) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12282159251) (lf 1117021358502264843) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 981901273039798324) (lf 13356277955) (lf 13356277955)) (node (lf 14832853205) (lf 7969732104954111623176) (lf 14832853205) (lf 14832853205)) (lf 3211553)) (node (node (lf 14966579351) (lf 9371846795140289593372) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852041) (lf 9150639002936354357302) (lf 48933703852041) (lf 48933703852041)) (node (lf 125909316706469) (lf 12349243412) (lf 125909316706469) (lf 125909316706469)) (lf 3440987))) (node (node (node (lf 1105927) (lf 9060122664) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1144026463994478632) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434573) (lf 9150666041026793046100) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124760752) (lf 108862791794726) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695919) (lf 918844284206678088) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 9150548925446248644652) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1103489671851704356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140203773386943)) (node (node (lf 101165137297544) (lf 1080949679992406044) (lf 101165137297544) (lf 101165137297544)) (node (lf 55531042086981) (lf 1053962166686400564) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587355) (lf 108860778528776) (lf 17114587355) (lf 17114587355)) (lf 3391789)) (node (node (lf 15235063971) (lf 9150539909450900865052) (lf 15235063971) (lf 15235063971)) (node (lf 972891882211803272) (lf 8043744296414825070664) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131407143297191) (lf 90170020102166) (lf 131407143297191) (lf 131407143297191)) (lf 3359083))) (node (node (node (lf 13490069641) (lf 1035922479140667403) (lf 13490069641) (lf 13490069641)) (node (lf 7449468967) (lf 1144042956669141032) (lf 7449468967) (lf 7449468967)) (node (lf 14027399313) (lf 9371972930014716657754) (lf 14027399313) (lf 14027399313)) (node (lf 2023603) (lf 7674737344151785357360) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 1117004867103031372) (lf 11879456905) (lf 11879456905)) (node (lf 434205) (lf 9372062976718496792620) (lf 434205) (lf 434205)) (node (lf 14564384969) (lf 16443228222) (lf 14564384969) (lf 14564384969)) (lf 3383707)) (node (node (lf 1286173) (lf 819740897712701468) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 1117024657037197364) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967087313) (lf 738667307118886924) (lf 14967087313) (lf 14967087313)) (lf 3547567)) (node (node (lf 125355869642914) (lf 8855464061865049227292) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634004080183119200394) (lf 8855473093253559795784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962059) (lf 747682203089240090) (lf 131407411962059) (lf 131407411962059)) (lf 3506547))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 56628540153895) (lf 9150620974244193681436) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921925) (lf 9371999941716876279880) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857656139946) (lf 7305793443383040573466) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 352267) (lf 1116987273641295883) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 900814488306352172) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 9150666044325327929434) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 130853695766576) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 1080980467862077524) (lf 1812111379) (lf 1812111379)) (node (lf 1432179319744348190) (lf 981884780365135924) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14564368585) (lf 1103500669249847366) (lf 14564368585) (lf 14564368585)) (lf 3293449)) (node (node (lf 1946378261) (lf 981870486713958428) (lf 1946378261) (lf 1946378261)) (node (lf 8412670172895966150788) (lf 8633977046484216512566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14899970256) (lf 6494001588452941152268) (lf 14899970256) (lf 14899970256)) (lf 3227975))) (node (node (node (lf 1335435) (lf 85770966990876) (lf 1335435) (lf 1335435)) (node (lf 1333091880732491784) (lf 1116987273641295912) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8117504253868195217548) (lf 8634112166567665778764) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735783) (lf 972891874627551264) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552868493) (lf 125353386082356) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 9150404810258172526636) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522516036) (lf 9150666053121420951658) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130775) (lf 108864805060676) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 1144039658134208523) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 17114325151) (lf 1144024264971190324) (lf 17114325151) (lf 17114325151)) (node (lf 121510733373595) (lf 7231790284410349322248) (lf 121510733373595) (lf 121510733373595)) (lf 3227925)) (node (node (lf 6375612447) (lf 9150404801462079504412) (lf 6375612447) (lf 6375612447)) (node (lf 8486466157489704943750) (lf 9150548930943806783542) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772475619) (lf 6493947549655459119124) (lf 15772475619) (lf 15772475619)) (lf 3375445))) (node (node (node (lf 4630814725) (lf 1053928083772227612) (lf 4630814725) (lf 4630814725)) (node (lf 3288703019) (lf 954873077803057192) (lf 3288703019) (lf 3288703019)) (node (lf 14027448523) (lf 8634103163766457532500) (lf 14027448523) (lf 14027448523)) (node (lf 9372026984762097385646) (lf 114360215797796) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1302673) (lf 963870381587218443) (lf 1302673) (lf 1302673)) (node (lf 1387137825643986964) (lf 9371864818334892130348) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106488855) (lf 16442884116) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905573990584) (lf 118760812511306) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 118209782210711) (lf 1144050653250650123) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161600707) (lf 1117009263874179124) (lf 14161600707) (lf 14161600707)) (node (lf 1810589) (lf 91268592222216) (lf 1810589) (lf 1810589)) (lf 3227943)) (node (node (lf 158331889238032) (lf 8486421093999130017820) (lf 158331889238032) (lf 158331889238032)) (node (lf 119311039013063) (lf 8633995070778330677320) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892455) (lf 7969876226739257507860) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 1122439) (lf 112155286634507) (lf 1122439) (lf 1122439)) (node (lf 95119165653132) (lf 1117010363385823272) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448525) (lf 9150566962934502342742) (lf 14027448525) (lf 14027448525)) (node (lf 974899) (lf 12349423658) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 963880280748900424) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 9150566939844758159404) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 1103496269055787046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 118759605043336) (lf 7379472334386467536924) (lf 118759605043336) (lf 118759605043336)) (node (lf 125907571876035) (lf 1053967664244621364) (lf 125907571876035) (lf 125907571876035)) (node (lf 17114587343) (lf 6124985642184786214924) (lf 17114587343) (lf 17114587343)) (lf 3391797)) (node (node (lf 15235113123) (lf 8855401011470265925660) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 9150548940839411433544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108012517094375590) (lf 12349259798) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 9371999917527620468764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495239061920104516) (lf 8486457149184428113996) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1957999) (lf 118757591285786) (lf 1957999) (lf 1957999))) (node (node (lf 1400971) (lf 100064618266676) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 981879282806980652) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 9150621013826612281444) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 13557497930) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 1080981567373705302) (lf 12013707411) (lf 12013707411)) (node (lf 1564847) (lf 1080963973643681844) (lf 1564847) (lf 1564847)) (node (lf 16711885001) (lf 16443375696) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 1946329101) (lf 1080949679992504348) (lf 1946329101) (lf 1946329101)) (node (lf 98531217785703672605851654) (lf 8412634131997808754742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 7674638245168773726220) (lf 6913040483) (lf 6913040483)) (lf 3408201))) (node (node (node (lf 1597603) (lf 85765396856843) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 112155286732840) (lf 11745468587) (lf 11745468587)) (node (lf 990906280989720716) (lf 8855491109851092566092) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203907735727) (lf 7305658340891777351716) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552966797) (lf 128651921014836) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080961229026328720) (lf 7896107278036934131756) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 117112149942421) (lf 1103478674856214536) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 7969930296323065118788) (lf 17114783927) (lf 17114783927))) (node (node (lf 14295408773) (lf 1117019160485757030) (lf 14295408773) (lf 14295408773)) (node (lf 1556664) (lf 1026932871938015284) (lf 1556664) (lf 1556664)) (node (lf 120410684874907) (lf 82472499068936) (lf 120410684874907) (lf 120410684874907)) (lf 3277079)) (node (node (lf 4228112407) (lf 7896107269240841109532) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 9371927874227233570870) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442787) (lf 747678904554356756) (lf 15772442787) (lf 15772442787)) (lf 3490133))) (node (node (node (lf 13221568645) (lf 1116978478555529244) (lf 13221568645) (lf 13221568645)) (node (lf 3020251149) (lf 1117002666804314152) (lf 3020251149) (lf 3020251149)) (node (lf 13893198023) (lf 8634112170965712289876) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713616) (lf 7969786164642314584102) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433739) (lf 1035927979182309430) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 8634031084182186917932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881991) (lf 1103475377529241626) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826438225983) (lf 122060286967896) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416376969) (lf 900805692213231644) (lf 12416376969) (lf 12416376969)) (node (lf 1613893) (lf 1035945568885194804) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 12349145096) (lf 1826911) (lf 1826911)) (lf 3457321)) (node (node (lf 2885984291) (lf 9371864809538799108124) (lf 2885984291) (lf 2885984291)) (node (lf 114912455598217) (lf 7896161336625625464904) (lf 114912455598217) (lf 114912455598217)) (node (lf 13208400242012121219110) (lf 108861583835156) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381))) (node (node (node (lf 1122313) (lf 94561490010119) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 1117018059967332392) (lf 3288719399) (lf 3288719399)) (node (lf 16174948559) (lf 9371972927815693402198) (lf 16174948559) (lf 16174948559)) (node (lf 1666396739890462770) (lf 111062083518506) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957257) (lf 1080973871060746312) (lf 5435957257) (lf 5435957257)) (node (lf 12819194011) (lf 9371972904725949218860) (lf 12819194011) (lf 12819194011)) (node (lf 66526426882121) (lf 1103489672657010736) (lf 66526426882121) (lf 66526426882121)) (lf 3260675)) (node (node (lf 10671595675) (lf 8043555121041219354652) (lf 10671595675) (lf 10671595675)) (node (lf 125907840344261) (lf 1053968763756265524) (lf 125907840344261) (lf 125907840344261)) (node (lf 122610245099679) (lf 7674512144379207122956) (lf 122610245099679) (lf 122610245099679)) (lf 3359031)) (node (node (lf 29140078370853) (lf 8486484144393913319452) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206375243971) (lf 9150566955237920948296) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076801067) (lf 108861718052886) (lf 61030076801067) (lf 61030076801067)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 94561490010152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082885) (lf 9371900864724097204300) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897103) (lf 792724797103849504) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 80999653353768227677749252) (lf 109960491499572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695688745) (lf 1080958476085526572) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 9371999957110039068772) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 15973417070) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 1117012563684425818) (lf 14161207443) (lf 14161207443)) (node (lf 12819292319) (lf 954873077803057204) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 16443621486) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 120956816408724) (lf 7527091322972686172188) (lf 120956816408724) (lf 120956816408724)) (node (lf 127007486189767) (lf 8412670160794827784246) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181492323) (lf 7674737324360576057356) (lf 7181492323) (lf 7181492323)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 918820090991050763) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 125351036878888) (lf 15772000427) (lf 15772000427)) (node (lf 6376005711) (lf 9372026965513663807564) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485263) (lf 828759099465662500) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7527046286980976582794) (lf 131950724382772) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388643) (lf 8855337969871575646252) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406084) (lf 16442785800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 122058944790596) (lf 2039929) (lf 2039929))) (node (node (lf 10256777031044682629126) (lf 1144040758518464614) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4765294659) (lf 1117004865827602484) (lf 4765294659) (lf 4765294659)) (node (lf 990912328639266970) (lf 792708304429383688) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195163)) (node (node (lf 12819095707) (lf 8633977032190565351452) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 9150620988537844842550) (lf 48933703852101) (lf 48933703852101)) (node (lf 195719848542244) (lf 91269397528596) (lf 195719848542244) (lf 195719848542244)) (lf 3342681))) (node (node (node (lf 11074183301) (lf 1144000075715018763) (lf 11074183301) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 1053954470104891432) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714439) (lf 8855491114249139077204) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 107763280150566) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695879) (lf 1116992772206690358) (lf 1695879) (lf 1695879)) (node (lf 101717107859607) (lf 8043744281021662281772) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 16442933274) (lf 135804653068487) (lf 135804653068487)) (lf 140204310388959)) (node (node (lf 14563844233) (lf 981870486713860124) (lf 14563844233) (lf 14563844233)) (node (lf 46734412161093) (lf 1144031961552699444) (lf 46734412161093) (lf 46734412161093)) (node (lf 105785658223678075989245982) (lf 107761266884616) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244331)) (node (node (lf 11208532131) (lf 8486457122796149047324) (lf 11208532131) (lf 11208532131)) (node (lf 936859236700815496) (lf 8855392028460266979400) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 127008828350631) (lf 130851816718356) (lf 127008828350631) (lf 127008828350631)) (lf 3408231))) (node (node (node (lf 9740205152082650513412) (lf 954857684640038923) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228243499) (lf 1117019159478976552) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 9372062999808240975958) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 7305766433879904206896) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 1144024265844047944) (lf 9731940489) (lf 9731940489)) (node (lf 12752076954) (lf 9371999926323713490988) (lf 12752076954) (lf 12752076954)) (node (lf 119311441764553) (lf 16443113520) (lf 119311441764553) (lf 119311441764553)) (lf 3482023)) (node (node (lf 14698143899) (lf 8855211860285916020764) (lf 14698143899) (lf 14698143899)) (node (lf 125908377247941) (lf 1080992560946430004) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202699579551) (lf 7305604284502109274124) (lf 140202699579551) (lf 140202699579551)) (lf 3162431)) (node (node (lf 125905692565667) (lf 9371927859933582409756) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314800843) (lf 8855464086054305038408) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545428901930) (lf 122055857782806) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 981879282806915112) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849485) (lf 8634103159368411021388) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192090855) (lf 12751192096) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 95117487743109) (lf 117656804573236) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124826914795126800) (lf 7527091331768779194412) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 9150639029324633423974) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 114361960628286) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1080989262411497483) (lf 1220629) (lf 1220629)) (node (lf 12819292335) (lf 1035937872303685684) (lf 12819292335) (lf 12819292335)) (node (lf 1558297154224275482) (lf 7674476113383164837896) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293455)) (node (node (lf 1302559) (lf 8412535038512355262492) (lf 1302559) (lf 1302559)) (node (lf 7896134315035445444742) (lf 9371900852629469298742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504023779) (lf 7231799298206673846292) (lf 15504023779) (lf 15504023779)) (lf 3490125))) (node (node (node (lf 2483134469) (lf 981870490002604060) (lf 2483134469) (lf 2483134469)) (node (lf 15771984035) (lf 136347495333928) (lf 15771984035) (lf 15771984035)) (node (lf 7449731147) (lf 9371909876321398472788) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762366017742) (lf 104464611000356) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 647215) (lf 139647037456436) (lf 647215) (lf 647215)) (node (lf 3557187621) (lf 8412634126500250615852) (lf 3557187621) (lf 3557187621)) (node (lf 9003002018649834291348) (lf 1103478675124649996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25233924184) (lf 114362497499206) (lf 25233924184) (lf 25233924184))) (node (node (lf 14429642899) (lf 1144042956669141003) (lf 14429642899) (lf 14429642899)) (node (lf 13624713411) (lf 1026937269984591924) (lf 13624713411) (lf 13624713411)) (node (lf 14832853197) (lf 90169080578056) (lf 14832853197) (lf 14832853197)) (lf 3244321)) (node (node (lf 14966841503) (lf 7822338307344378200092) (lf 14966841503) (lf 14966841503)) (node (lf 12101460473106039095364) (lf 9371999931821271629878) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 134155788370116) (lf 104463537258516) (lf 134155788370116) (lf 134155788370116)) (lf 3473755))) (node (node (node (lf 73735) (lf 3489988619) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 963886874261880872) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 9372026969911710318676) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124760752) (lf 122056931524646) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7600842271574581133446) (lf 954873081225707592) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925142) (lf 8412697176895033917484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 1103490771363348516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204243271902)) (node (node (lf 118757323341960) (lf 1116978477548240924) (lf 118757323341960) (lf 118757323341960)) (node (lf 55531042021381) (lf 1080983764853276724) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967070879) (lf 7969930263337716285448) (lf 14967070879) (lf 14967070879)) (lf 3178801)) (node (node (lf 11476983971) (lf 9371900838335818137628) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 8412679177889687191624) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 7305658333195195957270) (lf 135805189808295) (lf 135805189808295)) (lf 3391851))) (node (node (node (lf 900799099506311300) (lf 1035922481624170540) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600047) (lf 1117024657037197352) (lf 7449600047) (lf 7449600047)) (node (lf 132505178546321) (lf 9150621008329054142554) (lf 132505178546321) (lf 132505178546321)) (node (lf 1859795) (lf 108863462883376) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 963886877550231636) (lf 14026940553) (lf 14026940553)) (node (lf 368669) (lf 900819985864507444) (lf 368669) (lf 368669)) (node (lf 1777879) (lf 1103490773510832196) (lf 1777879) (lf 1777879)) (lf 3178761)) (node (node (lf 18143888236565) (lf 900805692213329948) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172896167502018) (lf 1144046255204073524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967054545) (lf 747674506507845644) (lf 14967054545) (lf 14967054545)) (lf 3227973)) (node (node (lf 1026915284114751620) (lf 9150611967044938924060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478226456714) (lf 9150620998433449492552) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962027) (lf 891797393312579610) (lf 131407411962027) (lf 131407411962027)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p27442 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ca60478f289de701b477943fb81220fea05cc08b017102d604580b48b831a242e0420f80d6083a1fec09107f910060488400842f01ac10b421380d6084a108c06b0421085603582148483023c12044b98d1612e21d0c06d0741052603481488167022c05940b1811602c205bc08b016d171634485c48b871a242e144bf8d1612fa25dc68b097512de34584b6897b1a2c25e407f80ce01fa361c6870d851b1634386c49db7023476d417b811a05ea1d1c06d07450e9603683a4873f01b41cf4ff78d4a3ce2787c3451e1d3fd60268efe9daf01ac76b4fb985263e8a7cecfb900e11d862d680308d8303b47ce45018a021a9c36047558ec21d527d9c1ab00c60b2c7d943a780da0e9a3e1c6210dc91de63e187788f2f1dec3cb4ff388e610927f8c70b0e6b203c39a4fef8106039c129803f012d3fb608281349fd700b41c34fe9811a06e47eb4fe783e63baa7f2c02f070d3f8e0eb82009fc30e642714fdf851a192238ec067009a01fa060c71d01813f7627f858a9fb714442c54fd98202112406f4fd78202112c06f478b8f16026a7c6c47b0cc13db606f80f903392a063c186fe94f309d47b6479590221e523c3c08f0502037a1ffc09107fd0aae15580de8aaf1b3c2ab471b81823e3409b471781821c5c38d880f0ffe1bfc3c38073000e0e32201c091080529d653a8a790c322a027eac06b0506037a7e9c3b908c53f4623a86609f9f112c2bc400d859600327e6c03501351d5e38187568f4310cc02f833b07660e3a232c7a108c93f2e07c86609f930a342f386488e431c840604fc78e061e8a7c9c71701811fde40987f70cdd3df602f821b007201c23a4c7030ec5003602f8f930f861d24104800d000a3df27c9c05f0e0e1cc47c94fc58d9e0c2a39cc72d0e713e0e00980c11f061baa3acc7c30eb13f0e14386488eff1ffc3bf4fc183b209923c6c77b0f191e2e3c580c09f7f014c12e8fbd83b207ea38cc71901813eee14386589f733e7c0e04fb783ae1cba7dac7030e1d3ece08481348fdf01ac3f74fb18912129a115c08704553ebe110874f10113eb602f80eb0346070409a872d0e7d3eae15481fa8f4b1e943bd87148e271d643e187129f33022c07c825f1f313ea6141820e8e9f1fc43a746f98df21eba3f7c2830fdd3e9e34786ba9f4b20643ddc8130f75201640388048e3f1c7c06047a990261ea240ac817102a3d52392c72510221c027d1c44d01bd1d0e07b87429f43075c0fd4753901e1d4a3a3c7ff0e8d3e7e39f87038ffe1c0a7cec063043a00dc038470d90221c327cdcedd0f913dce3378f730f913e6602980b09f171d1440887548f171c5c407870a8e87022c02480b08de7184c50446e98e861d2437486f30dfe1e2c7c54f978e3603027c5cf8b00e93e563ff87869f2701c40018134853f0a7c060476190221d827c8c0911f1f111c06f46f18de20302396c7ff0e593e3639687ff0e351bc6378871c853f1c7c14f87658de61d927c5c007071d1ca640787289f1301c47b5c0c11ed61bfa397c28f00d60b5410746f18de21cbc09a4f799ef21d0a7c3c1a902693e1640787428e6f204439b4783901e1e0a7c1c8110e313e0639d81c29eff03047b5873a9efb04d40388f7b8e523de640786fe9eef1cf47bac8110e493dce40b87f49e1b02447864f718be63dbe40c87df90261f7a101c14d066507f60fe801b04053db60e882088ebf0a74060875f1ed7203c38b4f6980d60a3c3f7c1d7041d1bde37b87ee9ecf1a3c37e86d29ecb00747b1c02f03f53bde0278ef69dbf1a3c76f4f618c4e1b823bac6b505ca050c15b82de86db1a2c1b68549096d1bee37d877483c707840f186849ebf12a47aec7af0d7a1be637c880a8dfb1bf440a4f5b82860b827acc0a5085d3d5e34886b89eab1a3c36a4f5390061d9e40987668dfb1bf440086bc89971a741c584ca9ea31a3c35e4f4f9e2200c20ffc1d900a607fa7a6c69b0da91dbe40b876e9e971a2c24784fb0a9604b425c4f49891212a27a3c53f0d953d164b882fd1521141635385051e713d0e159820705991fe63fc866e9e8311e432e47ab900e1eaa79fc6a30dc13cf63d387b9902e1ee279dc7b9102e200279cc6870d811bd637a8773059d3cde26587a70f63205c3d84f3585ea0bdc15d82409e670cc4798c2ad054a037a796c54d1e593cbe0f3828d04813cb605281989e5719cc7774f2985120902793c6d10c9e205440b87e88b7f1a242df4f2589d63c8e24384a69e43006401683809e3f076c0ec82f89e3b0bd417c808f03b20a2c1204f1b86260bd2272c34509c93c66048844f068a100a3bbc80f0eed3c5e03683a10d620e7a78ac7e70e5d3c4e06880d700613c460ed81dd0d093c3e036844f073d3c3622884029e17196433082871e13116406f4f078a8a10aa782c6790cfe1382781c545085d1b1e34386c69e031a1c35186c49dff019c07e807e9dfb0a1c32344e58122113c1fd44df89ca19ec26f4efb8afa1b2a77cc44900da0f0419e83a09def019c07f83cf00fd3bd6033844907920e82779c44907920e7a778c6751ddf15343654eed87c217da775c6bb0b6e3ba640187cb90261f2a773c6751dcb15143654ee387c2148a770c46b08fa037a76fc6bb0da6200476ec81710293b6e08d817a9db31a5435e4495892612540184ed783be0a2410b4ed5891a1472769c38b077d) (q (ReplayFast.packedGroup 6 0x150c25b5085892e14ca290c5212109430630986d28a43151c29050bf892212da85ec345074142ee2da83898f8e1f821bfc37f003a0e2285cc0fb016942de02a841d12630cfc1c045218a423fec49846a78d4e3ce284cc79d0825425e29e84910971208e4018f508a43208c401852090471eec042808921321b2c33a868b1046425a85ac7a90f9616d433484a6a167121c3d484a6a153124425e42df8d6a0b7a668c48f097524d61b884be8a4314847d38934915b11ec2c5487d891e12e21bbc3770b85211635a814305bd208e29d88230102021404188ad05fa0bec422887d215205d4668853319720c44187855b0146037a858c23705f142be2768f5ea15b184c2fb50ab8b421812854c3010a7605d417a90a78cee1b2a852c53f07e214c2850c6b5028613ec27050898b4a00c2841c8030d7924ae29f891b8d121b2a489c541120b05d429948f98b4a168c018462f892214c2290c5210f7e1f7431790890d9624ac344891a8c5f151c84242ab8112021c2fb42a385460aaa290c0850112241424285210a46244a290c52111f2241433d86df0c4218b484c882301021274317853507fa24b623a85868c5f19ec36f862d0c5e1b8c0db90a4920b021404490a1120a41c44899083108a148447c9099104602042998171214e1b7c338892ca14f18bc31690a581be12042c350a38c5e037a850c68b125b4264365490b825a12e247cc0850112153c2ae85631226242c246852491db0a4c3214521925a42640448083010e1484489855d214223e485185310cf61b8c36f82930c1e422449586430bee11343f285830f3e104422f851111d9428e81d89050aba422404480871256428c30784530bee190c3f08293100a1b8c34686ad0d46242c49884ed0d79428e18986e4a1431574850909d0dbd42862ae8ef90a620fc41f586430526427e371909d8ce21b2a84dc34f08493be633a86ca8a434264042808920e2148429189050a9e1214246890b0d5a13d426e85831df212da84cc085011214ec2a19097922641c4482509585520cc2849c2370c0d424618986e2a11f0aa4330508d82b2065a845c5a10b81422618986cb0cee22b417d887d210f08dc1795085908a420e17e88aca1030aa432e491b923602240439072a0ff1ae483ec8050fc141ee36d82f4a0f31ef440286bca0ef0c4c37050758896120406f50738b2217e2838c4890a4510fe044843f0f2541be00c81faa0db14fc29b506b867a0f0c1cf506980aa02ca781c3ff08060cfc781506780ae08026c7c0ef01c603b46c75065871e2a0403a50638e521c2a830c18b012d417e3448200a0bb169c30243078e3e1de4183505b8a8e067282cca8100e5415e02480b2a0ab0a1c32b844d0c85414e04685670aba037c00f817a9db715ac24b85308a5714ac76d50518d5a1b82827c5110b11413604b90150385412e0d782cb0269412624b853b0ab214c2823c33d09b2403a389c27503a21c4a822c0e90082103404d50438b021b2a820c03900e91d862d78760a07f16c4342503d8a9240ee34586ca86930d241a38684a0731514212503786820e0281ac449074140ce1e383a4a06318b436f502f89121472816c24303f93de614386e084133de4104502b88aa0e9a814c0690376037a813c6ad0ac61b8a7c0c7291f0140962d085bea0471884304502184f23e5a80fc31101bd407614281bf1fad3c260df8f08a037191c32290198b4e182a1b6c4f7091e0db2311c62301bd3ee60dd80691f71405e0e18099202b1c3439e500d88b24032784c2931e11404e2d0860aa0231c9c387500f88aa0e7a806c6dd1ff1203e126880e900f1c0c393872d100e01ca805c40d013140262a484b8a00f00d40385005805e0802801c449073d400609b80139e2a004a7ffc33d07013ff601783829ff71a1c36544658f2611927fcc2930c8d3fb625281269fb33c7c0fd4739826e1ce40b64fd3867a0e9a7e6c70300e93e4e22b833d0741205e22483a690271ee428e473582120684385873502d5204619e8384901f00fc0e78713812e1c4c1164807824e13ac09b43438eae01d21a0c34306821a123ffc6ad0ac61b7a3fec48906ae129a3c5c0830f151ba603286e88ff703bc7e94557888a155a3fcc1a31fd91fc60368fd88fcf020c7e647e380ae07ea03ac05f00e901c602f807080ef017c03b407380be01ca03cc05f00f105ae042816a8413018c104409b8106026a116c087045905b6042816c871f01941c740978106025a1f2c08907c90e36032838c872301941c8420b80c6082a09bc061026d04e603081388277018409d413580c204d21f1c08907c502660418098813b020c04e43e781120f9a280c6870a011f6640387f88f9b201c3ec4773900e1dca3a6c8070e991f1e40387cc8f33204c3cc475d90261d72376c7ff0dd91c9e3ff87268f27203c7c946e7901e1b9a3bec80f0f251db63be876c8ea31df43a847c18f8e1f023d7c7c70f5d1e7e3e3879e8fbb1fc43f147db8fe21f6a3cec7f10f391e463f887908f9f1fc43e746ef902e1bba3eac8170fb91f1640b87d48ef71dec3e247b78ef61eda3c0c77b0f011d063f387408dd72044375466f8ffa19ba3fac7fb0cdd1bbe3fa866e80271bbc00946ed8dda004a375c6eb00251b9e37380129f3b03ac02f8f9c94f3018c53c4f87821201847c34fa980d63ea2797c08f1e5d) (ReplayFast.packedGroup 6 0x36228eaccb301d6070c8e0c06d096232cc683818b1b31341e0bf817d00da034c062801f002a02cc2a28421238205ec6838cff0d95341e06280150166106c2a2806d0776475433a8d070afe14c28eac0c5002a3b9405951c180da334c36550178316039404c4cb5804600542a18cb482db01140b64dcd8316405a6c0c03d01ca3602659c06700da3572258ccb3096247040338dcca38312c48e04dff80da019c6ae8d57075635826e6c1591a5917a682c864e896347542588dcd0bd112c6258806d1bfd4766129809aa3af202435f51d5875e12c4659806d1bfe05646e5442388461b2a6e6c15919651be637c86be9a570ea42c08d2689630ea42588d2783aa1b2a2aac7330ef61552258c3a91966008c00a84b1196932ce65983a90046007c00a85450a8e150c1c08d27026234aa6e3c6930d7934a637c84a69a4f007c00a813100da019c6938d2907763702693c3b5075a349a695c06d00ce34ac6e683af1b8d32ce1d4806d0d96075465991d51a0e0eec67f51d5875e0ed475a4d059a0a0ee467f51d3902a3e9a65ac545070132ce0368067196a32cc1d68cb0a3a3068c0e351cf8c621b820eac023002a1a2c344838483a707540e986eea39b1ae48e5c6ef100100263c48f951e2a3e5c0048136a393167c2e051c78cfe19e42714d4d9a9a351a808c8b905fa213a2f4c06d1b9d17962f486790bc937fe74583af1d1936060c590109aef35dc6ff81851b0135de0c5817f1aed471635f86f91e49470e34786d0a21f0fc43024e19815e10ba698ccb70d9534963558e189a470cec1f14d1d8352443a68dc53d0d95346668d8d251a3206046914d1b9a3634740c28d309a37062c0bf8d1aa02302648088126a383019c6a75065802200148324d2f80d2019c69751bf8d461b0a8dec58f0b6946ee154833285cf1aa417386c2a3730acc8dc4d4b8432086c6a551b98b1e432434f8f72a36f1a8c79c4d4d843235328dac54102ea065a70cc06d00d6189c2f44d399c3234e28d9c313066146c62a086ca9c6f087410d8e36a35f167c2f351ad804208028d5c52707f5180e30086030bc146a635a83488dd31ba41054ff1856a0bd20b6c0e9035a061428d900b1fe205b28d3c337075a0e327e6c27d04151e8e2318fcd0f45469678983a0a347115c1d04e199c36087470c51a18c66169c2f0519f883a467619f83fa82db041c0c2816ca3371abc370519983c6083a8cbc0b11dde02d27e2c1b304fe3f128cac34d0d09464e29684e4a32301641c1838709660f6a8c7c53f07d63b6a39cc1a9021205fc39c518d81ee01fa8c5c313204d462623b85868bfb114c2fe834d07f9461e27a9120a30b3bb48c1c7dd0f7d4606034806702bd45fe40187cb0b6945f6313917b8d561b7a8bcc48f0d6a1a1240bc3d9102e0f728bbc493070545d633582c6a2e70d6c8b8c5910b6945be2a38586a2db1abc18c86e2a2d70d642da4f53a2d61f3c2db86630cd61aec7a982c6a2d71da440482c70cce1aea8b4c1f3058e1da43b587cf0f5e16dc33484a8a2cf0d6c85a44a38cd2128c2dc51658b3e16fa8b1c79f0fa124c62e085bf00b624c285dc591217617ca8b0c5910f921f542f9515f8c22165c2f9515d815e09928adc36706ea00c27f5c0191fd5456602a80b8a03302440479018a2af0a5432851558f8e1fb28a9c37107b145467338d93049239d27b0c6ab1ec1453e0f885baa29b117c327514b8d4a1b0a897c545225d44fe048808f2026022c0148017227d452633791478f5e129a8a2c54d0855450e30786d2a283140c270513f885a10ac23883849b4f369c10c8da2a27b183c370513b8116005c04780270402099a89cc08b011e099289bc507096d44d6045808f05520992899c6b11fc144c62a184f510f935966d681811ac944be048808b08ea10aa896c5910b6d44ae1f085f28d4f0f8428e44f989f21a9a894c091011a14f42488536a24f009c0fd51258dee193a891c0172047009c10046fb8df61aea406c091011e408a37ac6f510351bee37d880ca243158c2c2511f806a01cc7da87e6a23b022c04685470331446e06780c3055d4466310865c9b0706146c151178512077c108511585064442889c0550169294e5308a5306b2291a0f2c1e503ce1a1238fc08704da1c7a888c1d70421443e084871aa10b0ff4201853f21094436028910b81f2096c05a51098d2e1b4a883c457074944166c9803d1b79205640a8800a207164477551018912147a87fc5bb21fb3ba435d4905892e241287dc5910b7143e687780df011a0be26b4c409080e35a287bc65120b31bdc4044fa5a0b20e323dbcfa50a3d1c263db8708a1eb115c36f50f388120262878c4330e353fb60228feca1df023c14580de9b1b08746c650ed851e083a392c3bb094a01cc39281268e37018438d47578eae08aa875c1d1045543a602d8030a1cf16a4872c6b30d09438e15380a704c91d56136829d0eaa08aa870c26d039e091411650df836a044c0a450dd899e11541d250bd889e42f286dc30104520bca40fc7c1103e1efc3ee86130be6198c36850d981f202d286bc30d0c370ad417945538aa6186c36850d58a9a02bc0ce50d38b0a161c2888482a19b433419950d188b23bf2867cedd0da1432e17590caa19b40742c550cb8a261b1a864c58f0b6d398610386151cc1431e2e787c50f9143162a186caa187))) (q (q (ReplayFast.packedGroup 6 0xbd418091d2a41342d4401441f9072107a232c0f508c9481e00e82009e773cec35d441f845e024415492070806008c19f9209083e482c20c8660a4171b2c217867708f2407c17a441f8552481c04880a7083e037c36583110cee0bd2904c2ef0661481e234920188a6197241cd201107148167ae84aca4070a9c1344389871217e2900c53f02ea3bc429948a7914e17ea8ffc61118a9205640a86bc8bf7165c30c85faa3fb184c37e51fb86b63c9241cc83923f5202e3d7880b1ea147ee29f91f99df214ca7b3c6131ecd479685686130fba2074369489b86f6213e0fc85c2908320147d3483b9422048c62e483985de14fc36586710dc60bc444d852f07d608a404883df23124794034806b00da0b8c273892d0d121a1c41c82fd108e210442a884b109e20ec4188591215a1a3c24382b3114f1f643f0489f8c2a442244dc52f0a7e0fac114809107be0bbc36586710dc6226c8c491e491371a24338868700d201b445388af1172226c45f84e70b221a3c44f85f909da41fa449c00d112541f683e8f56a3ef0bf44ec51f58b2217e47d2cfa50fc147ce1ad90fea3e3420c3d487df094e19a42fc51ef82c20f440ae4833801a20ca8f6c00d11bd47ae146865aa3d31b9437186ab1cd5479e0868130a3cb08bc0bb80de907320e417e889aa3c70a3432251e1931e42b44c951df8d1e1a5458951d99ea23b6458947a381de1e8a6bcc4531af11d660728758a0a706e482941d388b6074a8e5c03f23b145e63459178a01703a48055061807a4182115c2770455155e0d98556a26f150c89b518d8a82472a6c4c4331b111d4e0dc87529a0b03e46825017807a405a70cc54d1c3144fe2a2913e920b150448247f980c21fe23f3c0e30fcd3cbe024918c8a5706e429545ff8bfe3cba8cdd19b016a477600d801d23b709048eac0dd07f91ba62e586e8a39705d429a51c182ea14cc34182f8a33703240658241005e0ff28bfc459051a037a87dc301066143ae33e82f2a18f0a54198508585fa2122832c7e120af201435d504d8d863ce42f185e1051e0b5422a84cf20d6170c7e6c1d7041d221617d88849f5b07cc2db4fa58f8e16da3f9c79f0fe53e86355907686330c648cd4f7d8a06137a7bdc1f121913ca614182148e2f00ac00c820080031c5c000800b1f493ade0eb82129d670fec8094eb18caa416435f4eab8d060b8274ccf7b00e539f60268fa09cef03ec05b4e6b88a60a3430086428dd341943744e6580ae04c272dce8f1d2e17c47334e0186ba43ea6c1c2fd05fe2a62360c6c11b06380272cc5430971074e1d981d29c831acc2cf85e09c430be412c8f1c9c172c745e88123136538261ae835b1489381e8aa86509bff03dc82b4ded92d225c41ae896a9bbf03a421c878a9b9b16ac01846fd8d1e1bf26cbc33d2005362619c840707c535e630090849a63077c7944d2f9a5e34c44b181f312e134c60f781f1131134be4a4895903ea252a320c5470d9518fe31f80dd0c8134ae11b82629a531854369881b0ee61f34166866b0b9d349e2c790c90c2a431a683c2830421341612d8ce580aa02c2669c6910b1e45fc35d4423a3961aea0eac5cb1f990036034800d0846075469783b51be9332e2a6819c83ab108c00683a919a633941d7904300d207546654ce5884634ba669c4231a5e00342118069076637ca65ac6750ce2139a659c6891dc91bf637e86d08eb300f46e644238752108c65a8758900f201c09b47598752349c21147538a5a05ea38fc1fb0b85146e11587590e3d108e21187530a3637fa410c18b0eaf0394826451b8b02019c69844b181aa031415744238846146c00683af0ea634ac71144238a3600341d784b10ea60ea4082857f034603ac2118757100f1cb439f81c68eaf0d4475b442383aa108a28dc4b1001a146c3a94739875e3aca28dc3b3075e0ea406b80d30046007c3ab853b0a8a32d42a3857b02f60fec7108eb11c123aac264851b0e711d5e1d98d0f0d951d4e258811f23011b060c5817f1af1108e65a86ca86a306c4264813683a73a9c1dc8ebe801b00340368e24801b01b4034800d03a60d440d18dee86a332cc25880eb00da01ac0e1873f0e060d443608e5c86a301b473f41d3900e0ca465981d309620d44082800d00da3eb41658e9a80bb121c3498d290d71003602e8cb3096203ac062806d00d601a400a817d031605fc2118e591bda365c70581a30162090c0068f9904b639047358f7d039a09d43ab400d80d201b46f6806b1cb239f441086c1043a003437f8e990ea60bbc8758e6a884712c40be8cb30772108c0c5806d19a6366266fc53f0855334e02e8cb319a6031400a80b301a6007c0bd853f00da107468286ca99a7031400a80b301a6007c0bd853f0752349c212482180da09bc13d82751cee0bbc732442382fe05f403680c5002a334c6bb8e07084602ca403c4b1023e1336034806702b9025e386809680bb01740d1835180d201b46f741d380da01ac72e405d996612c48ea873f00ba341c38180eb006e01b4035806903a6377c6728105100e410c72d41d381d6019c08f80691efa074c821815e83a701b400a802120be337a02eccb3096200dc39e870d08b6047c036806b00d2019c02e905b238220840af84e90a1613fc28988391076213c24386930d72202440087910f620efc266835706a2041480b86eb03a6) (ReplayFast.packedGroup 6 0x4854549526d8f360e247fd8d828f3714ec12a838907be1b2c33b82f30f3647da8eec47b0cb11e6e2c8830123ba0d7417f8a9b0d1e1e6c207845b24d63dc67b886d2a4d7183c32c479b8f361f1c2da51f785fe2a428eec2ff151109561c4825523ba47dc8fc926785f625aa8fbc3892336260c2a081750331477617e838904aa476e17f8a8a84ab0e248ed91dd04520f7c8fb91f924ce47e412a920d20e61f8417d87c712d21e7e6978e0084ab26044b1898906ba41cc3f087e50f8e1e7c70082550825499e4c6926585f625d291ac6750a65483617d8970a3ef0e248ed91dd04520f7c17e91f724030bfc54a51f785fe2a449068a88a3b700ac01691daa3bb47748fb802f0e3f0d3419f871ea3ef0ff491a8f12883f014c0594389883e47e41c482a91fbf098c1328053016603ec3304823a2c6104a251d0b510450e2684f83890466107c2514fc9a3ee2d0a2fecb4705fa2772251c4a31fbe09642e0834d0bfa0ff42fdc4470cb1128e2fd91c9005a096425183fc8bf7167c2e085bf03f20cfc78983fc8bef14ec36544a3888e48021c4c41f23f2128c2fb909f071247dc154822923f20f7c2c8907305fa1f844df87c722d63e344d644a3a13e0aa4119822f083e128c7fd8527247a17ec7ef44a38bee427c1c482a90452107c92d91f907be3f2490b835d24ca2834507868f19a6280c93386bd10061ea425682c50945499e27484ed24862792251c6bd10061f2c3d484a3094d499684f82fd0711485e17e89c89f9341cc17e87e10fca1f1c3cf9267100a27347d389ce933f0b9419645f7a13e0e248fc85f705fa27ea2fbd09f071247e42fb88a785fa27522fbd09f071208cc1178229083e47e41ef85f71ff6149c91e85fb05fa28044cf89f90566229c243850513c517ee92d8fc88bef427c1c482a90452107c92d91f907be0bf44ff8a010d1e17ec4fc85f709d213b492189e28bef1af440187df24be17da2fdc68f0bf61f8440286bd09e23e344d9509f8626427c371852723e319f478d4389883e47c41c49216a4bf183c32d521787be08a45a190730fc21f1c2c88b29055245ac7c68b168713107c92d91f9071226345bd8b3324be49945bc4fc98d4a3f2490b5269888e0ff292fc35d0d1e334c5b7925f09d213b45a89243892e490a92fc3df21061e643d4925e87130aa411483df20e61f843f287c70f3e0e24933c35d1c02104c0f5809304d10e2611482a907be3e341c48b14a3e3107c5978b3f23e22dac932c53b1ff53f2622985fd041e3f228f8cb6d16ce0aa411483df0d1e3e3458e84f106ae47c27efc6610cb6111c7ef526386ba3c8a930c981131248361ae920ca4bf12b40c78412a4bb1ac42f0525b868a113c1fe52598d060bd28fcc54102ea47e2875d0eb0dc5495e85382f8a4ab0be48d6c2f3036e05ea20fc53f1236107c8d640ad815a09928d6c53f07d6024436582a921c619d433b826304ca14cc17980ad02ee0c3c8d680dea4a70d342df525188a61962927c6ad0d093e3e2a8851c91e31f843e3917090730034478441f883e20e47c7524985660b1a7c7c22f015e3e3c01192488b0711d42c1524d823e43527c7c54d012246240cc916f02de3e3a925c6950d75492606b8402a48f153448d5245869e3862921c6b109b9108e2cb86910845229e2cb8697114d48fe255923b8f5e1f4291cc34d20fd48d60f381d90b81107e659841ea4674894420c8411035488e27f84dca43f19fc33c84dca3eb0dbc8b241b5836a044c0bd51e1869e459283fc33f0b7d345633684a8883f488c20f822f10723c641ef91e9247608a42a28ee70d9619dc33891e1246648fc68a82fd13ba48e44ef4d158ce2345417e91f520fe15145009235243d47d62a284e909da13c42c184dd08e226ba68ac67105fa27d44ff8a15091242b430987e11a2a1eac2a889e909ba13a425482c523e948fe91b923f24830bf44ed523f84520bf450989fd13e61a3c2c884890bf21f843f287d90f820acc83889a502d248f61868ff0a477114c322523785fa2842919d1f71dce151490c82fd141e27ec9198f51100642d41ad89b7246b11c42c3523389d213b426e89e4a4330bf450651e19dce48cc8f08b49168a48e45a351e19dce48f490c8991132648dc8f052199dce48ec91f9219215a184c34787e50fba1f0440e9071245a1b4a90cc54516da48d490c84e908e2160a91fcb59246a13a427684dd169548ee5b08b81091242b43f087e50f561f04838851d030e1544254923b16a948f65af8b7f131e2da424485910bf21f843f287ab0f8241c428e81870aa212a45a9923b89d21372919cb7b16f22d744c68b430d1e122491d86b910061ea43dd9232a47713a427684dd16a141fe856868f20fd48e685692378d1e419291ac5910bf21f843f288050f561f047a886b916c61994919d071030e12a2918c8050d7d48be40186bea3d30c4c8f4522d860205a417a522b8b3e4852914c16906021f6415882f4a44f1fac32749f785fa27da361c2eb0d85489634b86150da1488e3438ee4a42f0b9c90b522185fa280290fc38905fa26f290ec5911f59486e0f990c8a4332db45a48389164d313e6278c56a42f083c2f252158d4a1782627c615189d3146309861918a1484e309861916e1484601882bd241f126c34243898b220e248b94f3d891241c479e84a6a41b16441c485b4a417)) (q (ReplayFast.packedGroup 6 0x14dc11c8f2d07f94d1e3099346a6b718b47995101a20248c43de535985f62d829abc62722fa196c80e8658a6ab1df438551d78f9e475a123c2470fd61f2c3ef912d04964cf2478c8f126793ba677486be8a3709b428d51cd8d2a47329a9c1f126a31ae4774cee922592f261ae835b17914d3e91d8e009027204c3e45147a28e38029a6c6ef0f9244b250fc1f3143d4d2e15986a10fb14d260b48196a68f07c48969155048d2b7e56f8b58a68b2bbc17d8b6ca687184c36892979f3644b28edd1db05f64a5a8edd1db15354d068ab8332a67f0bec5b14fa582d2147a123c5910ca2091c1288fa526792ad617d8ab4a67b16442fa5213a42618445ba533b8b2e1a7c3089339840e173a99bc14d032d4656229919508054cd68389183a30617ca999c4ab247645c2998c2fb15654cbe1f0840ea4c30d6c58a4f3d87c20d747d88f3d0f5a05a43ee926105f14cb691d85ba8ca70a64329532b88be103a84cd0990f7d4ca61489198a64f16fc992c05b03f54c8e28a91b6a09b167c82650658d2241948af48058f7a1efc40287dd0d76198c2fa53218d561b8298fc61525c14c7622883fea637126434253198c264aca98bc3df213546fe17591bea62b145495e531395aa3c9c5505311869e3ec2987d15b0b7d3d8e02d8f6307010b5616a82f2a61b0f848af530b8c2a194295fc6130d361b4282bc68f257e415c40d4f3586263cd2984c54112354c1e22883fca60b047c0cb530386ae3c92980c8090fb6173a979c59f25e54bfe316846d0cb14bf692e92fb8522083a97cc39907b54bde0ec92c8a5eb167c2e1484585ca2112979c39924b94bc615982cea0f341e496952ef85020cc2969c51d25a6148a96dc3e125b63b8a7aec4f106ae3d747d852ed85ca4bae186832ea5d3122477152e78c26193a972c01b005e0e02872c6890b3e43925ccc6950d222e62946d28d168d4b8e17d8ab8a5c30a649594d298d3634a296fc2b30d2a0b3240fc0cd103d4b7696782f2847300840f4823901bd3fce04680272539093e1278ff297731a3c34a869117714b6e28e92d382d24b4a96cc5970c2217d2582c6950d262c12793c6130d363c9a2cec3e10b394b5e14080f9055d4b5617a82f7011e4b3a969c54f23e14b46046808f05ed4b3e15d82bd00613cd617b82f5011e3cd2966c0dd01960aba8f8d1f121214b2e189832ea5930a041204f358cfa0c4c79a82f7258f0a3437052c58d5a4242961c4590dc117fe17985ff0d093dde0938f7703854b0619f83fca57f184c8e152bd85d61b1a95dc7770e7517a627485e90d794ae62a5812d0a1a12fa95bc1691dc54ad62a891c2a56743dc7d352b18c2a193a957c5e70bc6115c1cf481f81b206fc79a459d891a154440f851c8aa7184c34d8fa71dbe200c404880106060c143ef86f71dba42b42f986510c9e154c2ce80f50a354ab678881fa9f1f12347c75215867e10028f4d1e924294aae3478695177d4a6608f8f52a50304b425f5201a50248044c645fb849e4a6481e85faa5530bec4b652a78506196a952c1f503e6289a951c2fd140d42268448a92a5432a6c94fc2ff13254a7617c82f50516090250fc1f5143d4a6e34082f2a533346c1274d839b0626423cfc2fd0f3d4a5e0f88a40a52b3ba435c4a199fce2862949c6b10d09346e3458d1a8f9b1f843e685cea45b48b47aa4f6f8c323dc47b791088e3f0ffc200844708a6420438f529184824a3e18882f2a51b0bec569528b8d1e41947b850fda1fa45c283ed07d1ee14a268a39170a50f0d6c8b99147a28e1f42942c4892507121c633520d85fa48327acc54d1eb14a0617d897585fa25d2938c35d06b62f1a571cae305f62d7257bcb7b05f62bda127c24f2502111c9385281a50215142c35281a4a20ffa496c545125949fe17d896ea4fb08a417c527b85f62b9a8e6c2b3239949e61ae90b495bf0bec56f527783e23baa93ac2fb15f949ce1148266a4e311d41ff526f8ce219cc2f045838a8a160a2fdc5fb07fd49b60f78a60a4cb2a2c17f8982a4c308a4839524388f6413a90ac31321d547de11490d6a3b707cc51451c180363ea284fc2ff12f91b0e35286c2a1130bfc4c5498985fe26227e1c7c510013eee2c786911dd5334e159869f0ddd2bd61038e34959f17142e0837b211125c67dd866092c73f0c330452f8a5e1a12411caf505f62de2127c24f0a7e24b22f2c6a30dbd093e84f824e8713458c8b842558d221aea127c25523820e2412785e524ce260a3cdcacf05f62d0a2f2c24f07120bf48ed424f84aa47041c4879b049e49941c491f70bc91e7e17d89788bcb0e2412a91c10f36093c92d879f049e496c17d896912e225e44bd8ffb0a4e435c2f282f905ee259440c868106021a6c369860f0c3248544b9479f85f647044b4897112f637b43478cd312e6179440186bd09d213b4921896c8bcb1f2c3cf424fa4b602441ef899312c6263412786890e3e0ff406e844708a617944c586191ee21f7440e910906023cd429386ca849f0f7c4c6898113120d742c892610b6a093c41151c18a8247023cdc3890f360bf49005195869646522f2d1c90bca197c72087ee8f370bf41c4879b23ef1c7c1fe85fb88a617ea38fc02f003a1c7a7b8c5970c3217ca3cdc25524b60e241ef879b24da149c17b82f906021a0415a91f70b220bfc6c18a9b150a1a6c7b8860f0c32) (ReplayFast.packedGroup 6 0x2ae976854701ae13a42c584711452154c0558247084e13c43cd42478a8e13a42c285630a9e162c23a845b1452091c278866f07fd091e2a384e90b0a158c40f854f0b16119c23b911d049e1efc19882f30502091c3c3424f88e20c0418791d311ea4da2055c5470b0a207c2c5846708ee11d451480ab0626093c198867d0dc20a1c157455381ae154c3db850510451ede2a380d709d216142a985630b1611d440f854f08e2119c23b8a290a0a1edc3dfc6771ddd1ede47887b7251a05a43df84891836147c3de87c722e5154e2a384e90b0a207c2c5846708ee154c055c57902ea31dc0cc86770156465a2a9c5470b0a207c2c58471145244741898331236e093c41c867d1ef2154a55ac45507b50fa61f48f06954b10ac1f4cf0307d23c32551c2fb16452a8655084f109da2aba550cac909de2ab23dbc2f5253a1edc17c4a9f8d62178a54ec2fb1549035e2a3903b01ad28a62a3903a94331e1c17945f3845217ca43ac1750a6d1ede01090ee8be70f7c2fc45538a8e4da42c5438988de120487c41e78b2217ca06bd2ed03ce035c2a38389214e4aac35c88030f3631dc5718553216a0d7456082fb1665154e24492ab0d72200c57b90b5245a0d6c2a7916f08e2109e55a8b208713035c0f3879b1e6a05a40ba824f0cfa42442a7910115c5093e18983311e6a05d40b7911d0a8e0bcc1408241003600840179371223a151c9b4916f1e1a109c9b6838483cf151c853859101ae151c63b81e70aa64bb412793630d1e21d41c487b714322a123dbc4891e7a16442a391cd151211d461c8ed8871316445478aa307121af455887b7100521d6347859126ce2a2a127c55318ee21d4514824f0d1e4d4c17d8f3d145e1a3c2a3847518b1093e63b855310ea28a42448f3d0a8e0bec8ec92891672200c1a7835b0f76093c5934a29a67e1a3c9a982fb146921d611c868f26a60bec5184553a23a0c4c32082f3066219c4152935b048f008412041e798ee164406b854719064bb42a98247145231d479e848903ce473454f928726da2a720f3ca971512079c8fe847126f9091e63b92ed0aa621d45508acb048e0bec5874acb85f62c4a550cf3d0d2a0bec5508247166a1af42448803245a1f2c2a7917322de11c45914aa18912151c59c928726da2c9a43ac2fb16be30645b145538b2230c45658ad110ea2a2c550855326c530c617d8c311689320e06b854706260bcc11486bf10061f7c99e860f213a1b8263bc1751e5a3fca63acae515d230667b38c1918cf0c048634c598d7a30e62448803245a1ea42a78fb10bf6426a618c2471691306630990f71ea12f2e1ae8bca920b144445640d781ae19dc320466f85f619ba1ffcb4516063c9c5a441e7a50e2a1a06bc0d70a0a079c411438989fa22b20f3c0d703ce1414478838926b23cf456282fb166d0e2606b81e70a0a23c42a38c59182a31041f08c1908b60ffc5ec83590712103a1ffc4fd08d60ffc68586ca91e3156448241e781ae141441181e723164a3460c847508e223c424492871837303455c8c09268e293a478cc890f7e2fbc64390d706b6184c11488f09833151c7ee47bf9912321c5d686130f7e116c2388bef22e62b9e3e592268f7f151c8b7858b0a9e13f495f8bef10321ede3e591728cdf4c4c56840d79996035c9bc87bf18ee19bc63a8c311952320c243835d0aa2129c3d387b90a3e05a47f9466f8a8e164461c866f1e7a0d745738c670f6e2d82337cc1b18322cdc9b585510d3219bc9768b929873322479e8c3898ef035c2a3817518ed1efe06b9379187a316460a85911fe605a40ba8c4126d60f8477187bd0f7e1f74839822921ae2e749a58b469fe7151c63bd29d05f2065c0cc801b221642e49b7833295bb0bec59c47b7890e07d48a340d799963fcc2a393791e5a1edc23a8587103e15e406b8451085611d42a38587103e0294785481f82de207a3dbc82318ee4e043db8add05f62d52337d34b05661ef4337851f0f5e05a498284a88f6f1a643db861315f20bec5be53819e5a4d629bfc51107b931de2a38c7718c2121c943936d18194df62a7916ea6f72abc93bc2fb16311ede2a887b70da205a440c927705f11ede34c8551091a1edc36853798a8e3fea8c6c0cb0af13cb60ba82f5061e0c447f98175253a3cb401080df07d6156c8c65377864e05bc17a4bcb86b62f2a9bac359229d332e7f9854719963cd4189833102de0bcc1408241003600849b8d10b033a42749b853738ace1b929b8c31305e60cc4140832f21223f5c9b7c1590b15332e7f985471e6a0c4c197833102de0bcc140824100424da48b7858b0ace037c052815919954db62388fdaa6d712242468c3ca58f0c9496382f2884f151c9b48427014a45bc2b380dea6d311dc23380dea6b70c4c79a86e102de4d6a2a9c591239a47f428c8552a6cf3f9c50e53659e620cca9b1ca2915a9373635886850b5316a46e6536182ea0bd29afc5512459091e3098246a6bb1224916c80310021eec76e922d0a3d49de11487df267949d62c89276902b1a3c40a51d7a3ae16da56bc27101ea1d7a551cacb15462b5c24391cc9a6349d45c041e79fe605d478e929d05f234c40f35359a6b22b9a514cae909122a6c8e68aa88ad7290417d8a28849f11cc12784250a9e0f7c28e423985f62d220f3c17505f2079c01782f50622150448284970ad6)))) (q (q (ReplayFast.packedGroup 6 0x21470153cd83ae0b7487646e988861ba29e5c4c717494f260718074a78f18fc32184590dc536be22483a49b534c143714d6b9b5235aa6b3cdaf1acd4f1600e807e9b6313640a4802d200536a66d881811b5136be6d281811b5d4f0e5378a3f03ea289a9e0c1ef03e22daa82cd0590ca94ab602692aca77f249444481f511794056072818b202e40540e44071807201c21c1c02907054ef60848136a777150c81d423b8c6a08ec30347498e920a72038c21f00e11e4e13d8792a7730f046cb53b7867610ec1c753b5818e036c24144b9a262150c28581670b0a057c25c82e5037a045c0a452c1888e4b023c0c0190f014ece33783308e6f1cdc39e53b1839e09143aa4781805a0e0a38ac7810e294ebe02685bf04010a2607981c283bf077c144820ea75b113c1a283a6a757018403182d080270b449d2806100254ea61f8906ca74f050c0b2480b890e13b440584a8a74b0b3416881af026d4e8e22883faa7431a0c33e84e0a73f184c573912ca73b117c1ac864f22aa16d29cdc4070c9d4e560d98307886e0c1a56bc43703662b5a970c49b09c53e6e44f8f9b2191418618093948b9b184c34785971f4e3b7c3db92e1100620240d987df0fb61bdc2e6806520c1472e07a84370ebd1f762c887cf0fba472c2db53998c264e5e7bc939586620a54959539380b63c9a859c4ed21654e462e58e8ca71f1f2c3d485bb058a12aa37ac69b0dea3d323dfc7bf05e9469e22091a6a71b10ec19d838c8e4b00dc3925063a02e418c3fc51e38c02478a9c5c5a10c0d4e26310865aa70f1884303478f8f521e3a9b3c1a526cd4e1607680749d3303ac3fc80371d314e0e2d39092a703110c1c88105035e1e2478a8136a4b305d492c507b8cfa19ec0ba907b12254df62a081752119242e2a5890aa6e318041fe536b84820bca42ac2fd10a94d9e07581c11f3e01ca9b1c65120b3416435d535b8a7a14c29acc4871ebd4d4e15a9086a5071f2c3ef90c923974cf40f5822904c5461e154865aa1673d448598802a17f424c11b929aa0c31854348915f0b2e17d495892b3087a173c0e880f50a3541362ee8c769a4f1a5c6934acb815e2b2a43ac54110e93ac607391ca9a3b03948304bbd8a7a42fa5ddc543230d1bc603086f0801301840044bab8d4a41325d2c1a31e252e6e1dc803b00e52e46038800504152e1e0428d1c953b0a9c15080de91ab1f2c2dd48d1a50623442b3844d08d6119c3ff86df0bca2e1c5c88ba50d1a2ef427786bb10061ea446a93030b0a142c5cd463d8d5618f437048d58a76150c5d587fd17352346468918b1749234618992cb05d62ef44688b8709de4a0c22d8331052a23541548eb11775235654e8b0c91a34b2c1758bbd2506116c46a88d108f611f45dd9305204e2e9434993478d76202437b9327a18e1952989d0550dc94aae9ab8f60a5074c4c3ff8ba525064aac2c3858b0aba142c289851117562e6c5de8b87091a1a4c99352ab8a8e4aaa99fc05907014a0e98987ff09d2162c2a19283267d4c4e989933fa37e2ef2989d313204e2e9499f858b0b1214ec2a185470a8a153c5d58b9b2506268c5c8848d268e1ea43dd8fb10952147c28e8e2782fe101c71353478d26420a99fd313204e2e9434984e90a1614445cd8b87090e4c9e84187a90f764c9c2c3854f0aba2eac7d8851d069e0d5c1ef842517214c9e2a284a706ae2e4298dc5690b0d4c4e36e8587209e16242a18545170e13a428984ff17362e445de8ba5238b0d5c8e250a38dc20a3496382f7023205ea72cc50b1cb118b631690a2a6130cbc982c31d0636037a955cb0d05fa268a946c50b0b09258e4b18658a5072e6c2768ba4a503096417b522784b20ca417b520fa1ae0c3412c8330a407028c90151fd81b2036c32251d98116024421651cd811a024429b5197828a138c6a484e085c305141704ccb856e332a314c39d0c52497205ac0f7016946362d1836b0b7d316662c85c4a28f176c34251458d66179a69dc6b3092a34ea885c5a503ee1702880c5a50b8143e635a931aa1ef38f46c9824d1ccd42e62ac8584a137187c303507f8d62483a837c08d011e0be280fcc390cbd3c9e0488f26a01706fc17a4ff385020a1c3034f7986023b7a641c5a10b823cb46414f678082402a7adc68103b64c9a79ec02b20dd3cb602d85be9e4f0cfc0184f13820a04da781c2a904d13b8e1a583fa9db3152c9404e4b818e463216fc14318320b7c71bc28f042138b614986489a9311541d04ac1827e04720b9c541093e05cc56093070a6d2b062a08ac10a660ff40b98f1298834dac9418c4082e305c42994d418d6634ee15b86849a1700dc0394ae395c634ec71b8e2c99971ad49074c838b42182c7de85c0856f0adc6414c398192032c3244ae398722b8a641c2b90061218e006886298ef0a441084c758cca129a62cc3810b46170261cc21f04323502618cd4f1cea08747294c1b8d6a126c15c868498331ad47ad4af7815e4512571ce4b1c6e3522000c0650001206e3b9881a821f043c0888684959715342164ac18a8214c208ac11509c523d634486409083028c0cc482388be10421ffc23707fd207e24685228f6f21048e1479b8a9e43aa2a9d309248e154a337c30f203d154e11b84278b420ffe305860708a641fc1fd424f82de0bda123c0a3054e0992011c0150046019c036838707b1) (q (ReplayFast.packedGroup 6 0x4b026afc52d1e3135566af8d5507663aba6afc3ab075e357a6e2c6b509c105c62a081709adf12348c14d699ad237126b6cd6d1ba2102c6b74d6d881a101c6b654458d123f8a09dc1a3098e04eaa10c0872841510e1628cc4a883345c68485cb19d550fe2638036a87b016c1c3511f81c6447aa02c0550d121a2ca02543b80b204c2a02c33f28093f96344868b00363f928a0c1411ca2450220dc41b24b550e60ad8cfaa86f340c9fac05527e950d638d80091b23003c1c64d8d9c7a394c10d8d4e9a4336446c68d208597377471a82cb1c7d50ce0f58d2a9a5b36ec696821d1b6d50c63d687cf0b6950be1d983ab1aad50b607e942b809e01faa14c93106fd410e2cf86270d56410c2f05427891e4a4aa12c5471209508e18092dea44f023491344a9890e13b425449358a86141c49a518387c2460c28e542184ee1bc2821c0d10052189c3ff865908f60e7a6fdc67d0d0217826d6c0950829368e80d86089acb35946d14d7d9afa37ec0c28dac9aff410c3304d77830a35fa6b5cd771ad5507e048808f0c1550760c081c2a83712cc1c254198d0241ba7fec6ab0b4e3ff2a0bc6dd25a1058e095813f09f6058aa06c25b050a0be40db80dea7cf00c40bc92d4a79f0fac2ad8530a7670a8454e936907d63c1a99bc5a1005a08dc15e909320260be4229817907f5213e047809120250df61be884ea09b08dc695901584ce03e40594fdd8d923f72802c35d22e136c665b8db11a1d3fe62298ff89fab3ed43f34bcf979e2d1a7cfc3b3077250346844db18766342261ec1d720992f3e1ae8b3694bf0e542714a1981de03b4679495585fa26b2480cfd50bc51ba6082813880e72cec17e89d0808728040f98960806f13a408f86c90d121a2c021815f00d200dc2528073120216140de93ed143213643748cd91a060dfc2028bcf202a330a374c6c90b160ea4770895504d60a0c1438cd9196e34246758d1701d61ba250cc4e90d92162c2c2844b0d121a1c5a68b55146607c42788a8d16322a74a0089549203047c274804302ce1a24172890100e600dc25284e9023e010c0af80690d924fb42c58585089606f454e8a19280236c250cc0690d121a2c4aa8d0319c2016c802838492ab0cc418086c90b0a153c2c5844b0d0e1cc452f930516ae474c5aa470986620bbc132407389d2047c021815f0d923e7c039819d0e124f3a374c21b0dd11c2686f93ed00d21b242c58585143203ec2b0866e80e73e7c0398043006e2554159812309d2047c0af8133187a0acc34381330d9216148908a190a9e1c2450a4c3d8d2a1bec1678301143125567cf8073006e048c2528955187a4f9c34a81f321fd3e7e08f84e900860b940b34bcf8d92162c2108d02959310548b185ba80e700dc09184e9023e010c0af81670d9201cc86f933713352866198814100d21b2433b858b0b0a04042b08a1880e7047c274812302be0494364858509b2336465b8d0901d60ed40398f9f0391297e364858507521cc49f88f0904d60a3c66c8cb71a1233ac68b8cf701d60874374490183fa3382384c3010de900de274811f0086057c03486c90d121a2c2c58585037a1c2452f8901179e00dc8019047005e00741008cad07763372480c68b16762404364858b0b0a112c39882fb15922a749d9470989d2047c021815f0d92161426c80378086336465b8d09006e03ac1da80730e1213ca664c0eb00e5010e27486c9008612946818ef70b1532ee0a78cfa94bf1a243458a5f187607cc59d47b58f061ed2021c4e90d92162c0218cd901fe505c38e8f2f00fe336c65d8033029e03940c58f771991010e0218cd9282e3cbc67d8cc3029e03940c58f771999505e1d484f319f61ed40a78729174a3332a0ac1752479504e54e8330a823106c07d84470905503e11b90d6828f19c433a856f028e13827b9cf730b695036681805b27e9502e0e6820b84de082aa04c1a70eb1501e5408076a80b10741c353e387b20f6c9f19403884241a2a00c3c11a054ffe0d78f12973703bc5cd4c3d8d0e30f29f3c68927ce2d329fec6c90aca16129fdc123137530f65aa86870d1630f409189e8a06315d481853f98cb225c49f586710cea3c2c06f845709b94fde0278810a7eb1a243458810a7e7036c2258f0aa7e34fac36485850b16159477053ef8ce219d41ca84dd08960f6a9f6c67720dd4fae338867500d201b427153e988da196422b83daa7cf048c4f148ad8d9222b29f2c47f0cc13db63648f6ca7c703ec07b83da8ef3163c3488fe68e631b2423e858a86171cc4165877906154a5e94b90c0a7c3169c30353398d3e4ce29cdc6112736457a294c2950fb90d2e1a5852908053ff631885e09e7f006c7fe4bab8c620c622f2cf3f17561792665cccb0061402e35685770dc5128e1ab84a29ca306e48054df7892e3b8a6a6cdf71a9a34fa6fbcdf7043a086c71d4df79c6a087c72841ad835206b46fb4d478432351a833c1d720cd4f7e24793dd8d6a050c27153db8a1612fa7bbc10503463dda94ac53b0a8e05ea05ac049016921f60a6887ca143123c8504813891216441ae85b507c2204a8b9d17309e24a5279bcf23090e3cda9ecc48d0d4d4f5e30985f48a5f14bc17c53d5846e0bdc179868102321d4c305509b8b4e426a9e9c7470ec60a7281cc47520714f4630f905ca79f1b240cb4d75831605fc6ba4e03810e) (ReplayFast.packedGroup 6 0x3b4c1a7835b0b7e2d9a265c58906261b94a3790550661128e8658b790f662c8428784a30a86151c5a184f10a11128e25184cb09d21612251c4a30a1e14264c682ff0a122a52251c50f16f6132c2c284e90945143e26588af1162389c287916f0d9611bc24086711b51389e26587b3125a2ccc590917d16de1a442a1853b16863d745ae450f899624b44c68b33099645f45b787b3164222bc458858708de12049829027212a2d446d78a95016e0e2c04a8d9889471ecc59084cb11ea2d9c4968b330946143a552cef90a611ece288847b099616223d8c54325191426284850fa7762d0a284c4cb0bf60aa45bd84cb1ea2200c3d485091666151423a84251dce0d3c2988fb116b914262848f231f622d448248b5c8a13142423786608a130d3c1ab835d16422d9c23d916512c5132e2848b79099611d423d8b3316421ec45a183570a1e15a42b287b28a1f132c23a8b330f622d0c23d8b2106ae14245bc850f16ba15742ac87b396f642cc5a8450f9162132c23788af0f660a8c23a8b3308f62c843d88b4306ae143c2848b790a9e3ec43d38edd154a2dec92f91c2954b132c458846f115e1ecc15184810c5a196a3d9c8b1099622bc23a8b330f622d0c23d8b2106ae143c2848b790a9e2a543d9856316a21a4c79b838b25562dba3d9cb2116f22dec25182ff16ce23d44c647b18d163bec265450f899611ec590857d0a122de4278903b1685132e32c850916f2153c307850f0b1613a43d9850f0b1613a42848b790a9e15742b1862716ba2d445b7848d1d7a20043d884cb0a222c82287c4590a122de42a785430a8e151429d857b168626345998b5d0912143c5a884ed1d7a200c3d487bb1e4612a476a8e270a3d1ece37e8b7a8a1f22bc45885651e621982284c5050a9e22bc4588b51236e15fc284850f16862c843d992ab0cb22dec3078aa50f4e47ec79291e116cd2a9634c90ce8f672d448db85091686121c2878b210afe13a42a78b6f09961ecc3d49303166619642bd857f115e22c4a4386610aba15a431680f9154946dea4491b716f552267fb86cd290e15f47fd54878cb211644b1548589e2128a75ecf5116f6158c6e38b509ab7356c75e44ad824612b2a41d4831946186465354838c26185464f4ca9994a32ac3088ca8a7a7086412980e727a5173e2cb86190b9d20560d381a5102905c62b78170a90307bc0f88b689c0f0a64703547f86de16fa573c61315ce45c2a3ec60b0c0a0a3432345498a9212daa0dc05928354dbe79e8e64a527167c94953658a8e162a8c9c58f175d15b62b690908e2b1db4163436180820d8438a8098a287163433191430c0d418e992867f2751391e0fe8fc1040139163b0860a9b0b36d470a8d851bba3914723840920c5304e10d8e568407116414981bf0a8e0664046819d28fe080c9b2907526dd080e320947f28fa0a4c0df86dd0a8e0664046820318264da47ee4c13811a06fc72593690a5a337a101c64128fe51f42a3819d0332080c36e81751c95080e33886750dba0a4c22c82ef2036464c27f8fdd09c604041014bc997922f5c1ac8c12a8ff151ca3f81989ebf121c3498f5ea8ff151c36e81bf08b205d42bc86cb09fe4faa0e1c1a3038551f688e8f08a8f74c14805862ca8f31aac2b3863b8c761b7aa3bc36f0b8938267048a4b14a92b3e015802f25ca2b3c1c25475963a51ce58a8a5386ba2c5a525ca531c120d5c5254e099c12294aa38c42f0a7e100c21447b58c264cf2279c44109860e343da84f2a8df1aac371525589ca0f548cfc44707f5066e02b805303353e2602f821d04de3e220f1c237266e154c92a416387261ad4247868b06e60f1415b81631832078c0184fe1821a05ea059c05101653dee1a483a29c2f0bf45934e138a063f82708c60b04ce114c8cf4d378abe05c269ac5af264934ce6998d351a6e086c70b4d35843e086469a4d339c2634cc10e8e109c0f18547038f7aa8db08dc1335175a52a1b2a1a6c34d08011b163e5876722ea16da354c6210dc1044e91e90d7061a044c88b82e28a2b145435486c4a6b3187c9c146238c4a188a350c6a109da4d625d7c35d0b692e865d086950d1e4bb45d7546b861a4252892c45f2249267e186899ea8d30e648d754678a86162a5d0d18b0d261a545d0946585ca4b2aa31c56322d91f367b885970f99356e6aa83b91ab54d7e246935ea8c308fc8ad9024a8bf0b3c2628f4ca4c713b49315157a7c2098c3079156a8bb08dc305532587e2182a88ac1d7222a07f49929164a22718fc32384530c15107620e9112a8b30324107544d867a0e7a077c03b077203baa1ad4590d954b06140944c801703fc9604009886a068c1d884c70012002ca1a40098762068c2638008a8b716842e154598a8a120a3a5c1010e95515e20183fd0a7e14ca2efc5d70bbe1a1216ec2b902260b7417a51478baa451aa2ac6df0cf21812a29c43904fe3e5a7d1c21d27091d2e1438fa280ef1d2c7c2878d0dfe0e3c0038076801300241c6407181da01c27f8c1b91fe15146399878d0721513e2648390a89b0964157544b83760522874c1af21d10d0603582db0d0a0d0408b849509415126219833907c9511e14884570c854f1619d838ea5830f249e28ef488cb193423251c180ce03f406f50e9810e09dc7cb4f19868243a2077c0ef00e93abe8e0807e869711441a54dd1882e))) (q (q (ReplayFast.packedGroup 6 0x2cc00481051d8e3b047398ea10876508207bc0f3034601840eb81df0fde083c7b48eb7019209ac14885c721ca00247608e731d423b4421a80870c9a514c14f8f950486092405e841d1b39002607981a300c200247368ec3010e10e47bf91d0817f068c04e83d1078a3bdc0eb8dd31d963afc08284c7017e077c3f7820f1ce23a0c1358291010e03c438d84431d9902fe77b83a9078a3afc1e88ecb098e02746e993cb0e661e349c68ec50266013403380b383ae3c9c15c833f288a08040b085bd06de0b6416e8c1d0d0a4e2c24f9214813b3bdc04e81551d21027604e810d02064c9c9a481a306560b241e281d7009a04d4396873f017e38341448b5d02fa366407b80b306de080205fc103034603cc08682b9009a075c21a8111222e380c5a8409d80ce075c9c9934906560b2499383d1078a3bdc1d4804d261e023406791110b8e027475f8ec508761bc204ec09d010202340aa934906560b2499383d1078a03cc0848e8c813b033c88885c7011602349a4832b05924c9c1e883c51dee0ea405f86f11d7e02741218e7c8de302f43c48f1502763e1c70740bd87224f142638ec6813b02f46cc8ebb1c1a10240c08735013904260d1843500121bc40848e0ea1cb4d0473f4111822243941005349829605546f3432b8fde3da40aa832aa6833a0c0048e84a64f055470e530fa2b60802955d2ab1fc54b5e6df8dd51ba6373c6dd827100113f8e0268fe2a55739041e29164a51b075c026806725a24b741798201005a168c15a903b236d091635d88030fbe4d8c12285f4a45b51742299092a413014c10051e3852a50ca8e2c4810cb909d61c58d6a845b074413a822ca2ff16bc11a8606a09308dc1324ead80d600c4108820f093e439260ec45318ee467424f91468c07114c9b842dd8122077c88b86b3056e180c20082dd02f2127c08e44c5811e45fa0d4c4c50351303e5e28c0f06b63072734c31305e5361675c8e690be23ab2165c2cb1b093c168248f049bb7069c0d88ddaa38701840318de0a36f516403f4deb9b4212946f551af83e207cc54d51a7892e13828ccce972722394a8c4cb5709da2d22232c43908c932a6a418ca899cb08dc9c5478f8856339421243bf89d63c943c783bea2fb114c8ce516b8b1e45aa8bdc50302bd0e0e00b8382a213165c99c50cf86de516a866c45307f509860458260a18f277c27889bca14700b400e8130a09335248e3503ba2164c3a818cf212875401e07190069fef123c8614f7b81ca026a7abcedd22113d3e34082b9261d2ea634a868f17513cee2c88f729e6f04ac097803096bb06845ae47fd8a7a1ff22e7c6970b9d384e3588e1282270ae40894f018882513a004c0f300113b5634594269a8f087c6a34173805605ca055c5b30155035e2d980d696f72dec7b04d238876348a769c40728911ece28687b2964319cc5904ebd88fa413a28ac54521390ba617485149d5f096c96b41ff84ba07fa755c5dd288d3a9607e8eae9d4714ec9e7423b8b5608ea730c4ff27f9389e15482629b2f00d49e44d5b89f64f7a398c5110e61356622991e28987130c8d34d558a8a4622317c53d0c5d354e35690309aa303eca014d25864a428a0b9c01902e52dee692935696f315149b64b779e1e365c2154b6f891e3d2c9ad817a96cf015c7a74b5d81ca50720d4c1a927792d461098211059209ac3784b438a8a162a0dbc1b721dd2cce2968f0c8cf719ec75543bd877a35541da83b1075a354a1decb33077a0eec1db8d58877b3a8c1de8d509667356c7524b218cf21a047bd4b0d851e085240ec58f09da2072178d2090d7d02b617880ad259d2a5615693e494770aa47238f0292171a9491591af239222c61488fcc903b50c479143dd87ba3f4c1ed47b3825e0dcc25d44cb8cd60b32251c4cb0f662de42a784a316ee144c1758ff71e022dbc5bd8615244a207437b9340915f151c866832e9017142c48547b3899622bc45887b316f615a42b3880b153a46ca405c7b316f6132c2ae8b5d0ac62d4424686930a9e3cd40b48f3b0a3d1ece2518b770996153c7d388090dee200c3dd87a923a60c043d98547218e195422d858b09d2202c2858b429017151c265854f131a2d742ac91b516a2047c405498d89123d2428f811f26911ece2518b771f4e263417f8a950996153c3db861516de474c180860f115e22c419882a127762d0c3d98b5d0ab6157c54e47b390061eec3d48489245a147c34186770cfa1a0415a81872332202c7a485eb16a213c41cc8b208bd3185476f450f8a8e1612265c7b309962d4427f85848997132c5bd86990a1e2ccc3d985e909462ddc8c485870b0a119c274851316f21ae440486f7264e22bc458866e8ffb2ef46e8862e8a1f1ecc3d885850a1e2d0a3d9ca3b25da2c342a28b330a862d0c28784cb0bd2162429d8b5d16f6128c5bb87b316f20bac2828ff706662d445b7863f1e52154473047b389462ddc45788b12496200c40487a90dee195414a8331061e0c447708b210f2313c43fe45e988b6128c5bb8587209e1514590845f166514262c793388997132c28485430a8a2d0c599850f89d2144428984ff16422de48e28b508a13132c284851316f11426284845b0b0d1426284916d1619142626585090c1e1a5425185e916ed142626584e90dbe1ffc8bd867916a22dbc7ab88090f2214442858b211686) (ReplayFast.packedGroup 6 0x1ec41fe44af8a224604257812d0f62404492588011dba175425d884b05fa22ca2eac855117d12ee34a92331eaa1b4495f83010c1e175445584bb0945175617e82fb108e4f5441544af895e200c40c924b1282251434d8f4d244a1b4495f8301125e183c49d84bb86624e0c25844af8a22460400a801f0262151c08f8767095e22e415982c703e6246c49044af8f52460400a801f0262151c2c5811f095e241c254890f27d61b2a257c69508b612bc8e98301268d12be92588090dee1d9c22d806b00ce22fc15982c71a8e195224fc511093d1286289849f80d2019c0b244638a224d941fe441d862642521fec01f002a04c48c043918a7a42a21b5cd39031634821a5c06d00ce14348a943418a2211ec036806707b50176276805c86570cac27884ef11fd0cae47184ed11bd0ba62c7930085bb087c6a242db847e0be216cd0a721610a7e9068989152109de4bb82fd152d074e0e98d610e723afa136c6810cfa1a0c2f393291bf5074e0e9942f1ab909262a584be83c31f6c99c410f8d16043c2578b66835b16940eb85c0835751ec9829050830b10243f340bd9aca35f40c5817f1ae5027604e92eb017905ce6c9818b1c3902f604e8ea50665027604e801b0e5e0b9405e413d93660bf458e40bd9d4a0cc204ec06700fe030c06580ff073e0274015849b236e0adc7ee85de813b056c0aa807f01960e7c26080ff0186019c01881e1013a177c66380371a2102761cf84d30b11025e5b782f8807b47241c2400980ce01340eb9445001201fc8db80c30192032c888803d0bae027419e82b7022e0e7a01ec067009a075ca228009236e01fc06180c9222200f42ea8201013a025c35980bd056a40da05ec067009a075ca228009236e01fc06180c9222200f42ea8ff501fe080404e86b303f63cbc1b482b7017a3c1c8ca860104c9025e1b58d3a807b075c0268009236e01fc064803d2221002600480968277324c63c8c4925d2308209cc6931751026e219840908c61e9404d41358a0e150c25f4117a1f2332a088c61114f904268e393ae81ef3cdc25d40bf805a1d4a05ec6850167127c24e8030801300240eb809d809a08042cf93ae812f075c71b9117009a4a340fd403d83ae390410040099dee002401e8df31dee053c748403d809a075c100810905223f340eb8c770baa171c2ed80bf01ee0ea41e2809d001202f421a804d288a019c1b3836f012e023c7a7915b18363ab405983411b4237c46f28dd9278a03d43c2870d007a35c412e80b4807b00f40c290f2812f0dc41b381d7021231dc2e380bf01ee0ea41e2809d001202f421a8111011a022c08b8da11be237946f18dd91ae24f1407a803d0492061404b8784822f013401282911f9a075c63b85c7288a4f340a7814305b6451c25085171cce04d470d8e811cf203cc13b8116826b03d41368e8f022f022c040808d086a01949e287851f2a1e547cb8d23081236540d58d7a82230d9c08482911f9a075c63b85d5017e03dc1e28009017a0134a2280671e9e456c08881171a8104468ad836718ee17542e38291086a01941d48df11bca378c60d8ead016602249e280f504da37647ca8f97033e06b40d584590af21b746f44109817e03dc00483d11dee0134a2281d700ce197c08492ab222e0844067820105d216f41b8938b22b6306c09e8df51be237946fc8de30be219346538c7309da315a084c0bf03ae077c1078eb7019e036406e83d1078a3bdc026806703f608049f085bd06ce0dbc8ad85e124ba09943558dff02e615e42c440f783ae013407b811103be083c06e8201067e0422088c33f03ae0134955911704220374100810986de4e2c1fe40f7867e013403381d71e4e0244a2282911f9a0adc60e836f1fc502fe04e87ef05ca47bc9e6832e817b37bc0a78e8c801302741e883c51dee0ea40eb8009017a077c3f7820f1ed23adc1488e250b8e0184084843501ee38a426383911f2a04446dc8dbb017e36fa088d3ff1c3d03de21a87330e5a1e3407b84c7072104266e98ecb1d3e3b342639380817b02741e883c51dee0ea4026944503ae019c16480bd1ba63b2c75f84c70dd20804399836706de1e349c68ec501223c9c7a782dd183a39049c591d5042102f616483d1078a0ea40eb804d00ce02f46839117042238dc63b80cf01ba08041b3836f2716456c1fe810302123b0c73f8e6d1d3610e407a81af284104260848139026a131c0d78ea0821310d403087330e5a1e3407b84c7271a39bc74080bf1d3903de0308e851ce63a8405fc0f521d102f600483d10752171c05e8435017e1ccc3c68391098e38a205fd2ab0baa0b2404e83d1009a51140eb80671f0e080405f86e9098e02cc70740bf816636aa05ec009078a3892059c367011a456c08d8d40801302741e883c51dee0ea4026944500ce068c05f80f70592002488b85c72556175405987f90e661cb43c6873f017a0a240be818b1b3209743a140bd8b8e023c21a80bd1e020e4419f8601098e35041a58ece816737546e784350276131ca28400987a204cc04e8009222a05847db928c80130ea477b83c507a202fc07b80092222171c16480f3034604cc04e804d00ce05847db92d7020a1fe4399878d016602f47368e9b1d7610cca1040bd886a02f2004c3a91dee0f141e880bf01ee0b2407981a302660274026806704d60a44147828325ae)) (q (ReplayFast.packedGroup 6 0x2aec7a990ff225a047c1a78c07097a1a0c248881f17e12f3660e82fb15763d4c87f811f06ba43545e64ccb8b1e3eb4528481fa70608dc2d390b10c6618d480d8ed502d20f7c40f8be8994f1dbc96f44f589ea3fda639c475168530760f98a508fcf07ac3f34bcb8c2614a2457d11d115e143a062c0c523a52f0e35d8fa70d2a2e2a0e2c1c513592ea6319863501bd2dbe31991a1089e41725b3c94f05fa28b25aec2ad1e812d46514852a80cf4eec0334acf8ad21612523cab913570bec592499585f62aba4aac9b9125f0bf459147f9a78e1b823eac7c90faa4cf23f3c34f21fd1e96247893a8f3705bc45947798aea037a39ac3410c191cce2b486430dc91c4e2b486e28c771ab42ba863a81c715a445940359b2600d40718712897715a4266833080cf46fc03342cb85fa2652089d3311639019e189806717a22f640898f6117a6291c3bc8b168227019c58b82fb155a2b3c4aa406786264b4403381131aa6402c49741138626019c7b092d1022613a419884cd0ad21f0c37290550b11044e03383131ec217fc089802325a2425419881fd055a0a9479484cd01b615a41d29091125a1f0c37291f121d617ec34680b70482415486f84bb0036479c39982cb17964a149448c0485970b2c35087e68e670dfc5ef8bc31c1635b43d244cd855a1332089c0230d5e48f48b681130ad205ea397c6570dc906ae6a981aa8bff0c4c9688547065e0cc415682a50aba42340b784cd905618b49b940d585fa26ca033c31325a2462c03384e9066203542a285850b16159c2b484770e961e1c370867d1cd1035627480d5038a1fe4276872e838b26ec27689ae81ab151c287855d0b16159c064848280cf13341898067038a0cc406a852b8a560bf417f8a868a5725fc17d896681ab151428a86cb05420a9c848867701a90d7e295817b057a17fa0e2c54506264b447778acf0cee19c40559377258e1ccc6884067899a0dfc03392cb05ca0d7c5c48a4f164a0714159916886bf13341bf806723161e6c39a89ab00b9019e189817d065e46cc56780d700ce416c0ac81551d6a3a847148d6306be4d9a033ceaf01f239a4157867d00cd2b3e8d98313065e151c96882a10aba0564846905b02de3abc459856721d51576287855d26c926ae17e94748f3726ec2eb89aa8abb15a441844cd8046462c1898bf917be2fac24384ed0d260cc435e8803099a1ea43dd811f1c16416c2a38eaf0f362632011c55d0045043e07c80b6801b003408744c5801a131254ec00d261102ce00680b2822f003408b40f7801a03da548c00d16cd29160068f369313003481d41b7801a06da457c00d115d02b600680ac92ef00347224163801a058a4a2c00d28c125060068ace8b5300342d4493b801a3732497c00d1e65188e0068622835700340d54921801a3e42487c00d1e31241e00693928e9700343a548ff801a503247cc00d276523a6006941291c700346a048df801a4f9a46ec00d11f1235e0069210919700347b648c5801a4fca45fc00d1b5122e600692dc9167003454e48ab801a4c12316c00d0c59224e0068f268cdf0034337488f801a4da21c4c00d07110ade00682b690e700349674863801a4b5242ec00d22b51e1e006878690ab003487742a3801a0a8a425c00d20e9211e0068f089073003480e4833801a3fa2418c00d1fad20ae0068f30904f003478540df801a037a40ec00d1dc100c60068030892b003424a47f985fa2c923f3c1f314891e966e08dc90992367a3c4c7d726711d863ef87d68e87158c49647398902162239acbe70bae2f02399c00d26d245bc2b380df1eb2029482d842b07de506a397c2fd16311c6e58f82fd13691bc69da916e8dd319a45d746a1a4f2420a32fc1f32371177e05782668a531bdc29486508bb70f8485d45d7a4f248ba2eac6ab239d13365ef90af17f112ee5928b17163e51d458e881d163112c600693a902f242941f882ef1c8a182478484790142337a257c2372536517205cc0b922b2014ca2d44a1a4b221d224fc49f05de4ea224fc3f1264a18242d3900c88c7429433f853f07e24c94177853487fb2f645e58bf886971a141a0c00d0ec10cae17e89ae838b4fec5ec406d89f6425a034c6312705019e19286390dc1008e848867123e205e40bb9174801b003417584a1001900563079362801b003442e832b001a0054034806702be0714033806d10c60f6c2388022865700540068863069623d41fe40158a2200520e2c12d038907268e5864e838b0bf4413401590c6003600a800d107103162a7850e801b031400684ff27d619041fe400d818a0054195800d23da238c6e388030f520714266811f095107166e388030f5200341728893118a0bf417d883310e6151c48d88e924c61a8492688dc818b005444982fd145220ca035c1691e3500861038d28802b0d04062801500d620c447a88cb11ae223c01081f3253101ae00a80c500d503568298f1a818b0b9424f406b85fa223a010c5112301005628884bb002a1a24062401f8532416200ac01f093e0ca40358067002a00841008d4c81a738c4726821f1a8502ee0e480bb0389007e2578511003d031677d86cb0a86118a00fcb7901a6007c19884b1018a0bcc17b867722e903162ea86e101aa031411b92c1278e47249dd80228bab034c00f867d0ce245d478d44af8a2212bc2a784bb8a1e) (ReplayFast.packedGroup 6 0x4ed439a4b919d223a2c2068d928e6b120c226892101a21cd25c7d1130c0d2e365c68b8e8683181c304809106811d8e152832926d51d1e7d490ed06610b7616e8d4b1a7a087471c42dd9c9e0b747194419883249a2381c0ed04de0a743b187030e8e2e4274dc25925ed3a0e8b0912c9d0303ac0e34e7f889616126a7ce911a9e0ee47454e7d9a9e3a441d98e8c9cf3296c1f08a6a8de718443794e73850e190a738c35b265a47ea737c45f1cdd0efe1ab83be9cdf0d5c1c583be91c71f2c3ef9171262e079a0cec12d033916a687385a911c539b60338b269b37101c2068d9a8b6b1f2c3d485b51cb319a425546e98dd24e3a726c08f0116099a2a4c4fb091e1522653cca71001391627f8c729c83165c30c93389c6313c459141e184aa165c30c81e1101131be62684ed18dd2cee71884f109de2cea718cb1909da2c5a61dc48d19a52f2661d8bc89c4b04b48378e0f1489387e2a1891a9c37184c8a64e11830e4ba2707c2bb0466202e17c928f1fc106762a3819d01524354405850b22ee0922706c34f023e0922705c35d0bb52b5e17d84a28f1b2b5c327475b8f1a1d6a3bcc5770ef1380e1d78d4e93c72d3417e89e28beb18642fa4a4d949a27ea60ec53b18392fc62cf8bf086430c847f84941804e25026fec3a91f3d37ee8218b7a918b032c4624bfb80ce2fea6a0c5a31a8137ce34c945e9be309bc9e94def9c22181a6f4c0ed1f111f3630c87cc88cb09cc23248ff811623fa692c0d91a49251604789449497101452549418036250246fd2d111bd379627e93f0918b034446248b9a5a222e22f9c5df0be62b2a6f1d103094537667458e8d07563a42631c35726063ec46314c3f80b20e1a5c6c35b17192f6e61f8be909da2f6a61fc4ef09e230fa6eac3271ca251ba6e6c3130ff1141e2838dcd2571206e40d90c09ba749f42fc4dcf9aa64bec9794dcd825a4d946e4cef70971371e12f90d89b8313f42b185889b7f0c4ca374db985fa254a6cac2fd24cd23b62358d9511d936ae17f8a929a8f0bf46a389649b5319bc1974da1a6260cc26cfc2fd13cd367617e89a49b33153c2c248eda04e23b43ff4d9588fa0e6481385630ffe13f47dc84de98d731242768c6a9923184c6484d7d8732442c2cf92fd1aa5042e0b3810b02c935ee22686449aef05dc6ba85350d0639426bac1770a6d35ce2b4904e84db19dc1364d7183be4a3a6b3cd671aea35dc6fe44bb8dba12ea5d1c69117451a9e24486a69acb496c6e883d8929335944a482fb1295359617e82ff142d02c602980b09ac705047094d61837e06ec26f4bbd8a1a2ef26aec2fd12c9354e35894689a8f0bec84f4ba38d261a545d14bf597ea098a694c6ab06263cd401190910dc20d7e0dc835e8f4b1a2c3d2427784ee34a417f898e987713bc2788c3a9a8b288417d8a3692b328dc17e89589a8705641974d4186d216fa69dc05300ae067269cc2fd14092ff624d8bfc9a530bec13b40b3816614c2691c6890c8227ba68acb3509460f845af46bd8d7a200c3d487671a2a0b1a690c0d9018e0aba665c28302020aba4aec2fd12b931967a888030f5242cc7d88c6498ef13f497c4c67892a291472c4c1d8abe161a601c371257130061088c77254d297e2818a5e816302c47cc901e97fb1ad48cb4bf5883e09925f9c68117e510a6a38925108512fce7ad85c097e3168c782449788f211a406f4171892e05c25ebc50b28cd0c7e50f8a34862f0c7c18b4bd58afa19625e6c263241209925e4cbdf09da2f425e3c1bf01bd2f0e2888acf16a320742c54ab18a76162c2c2855f10392a8e7258ebc92770b9428888ae8baf151c2889365159e20721f9c55b0a623a8c8b783f307ee49a2106c20d2289152e22c88e8862f0c5c06f4491893224ea127c24f0a96124455185d70a56035c2748b8a95472a8c55b45d780ce12445e1824f0a962d442958b8b272e13a430785d71dde3cac33b910f09fe2ac417d8b1b26be2c62558cab126be2aba2ebcbc705f62c542eb8b16978f2ab42eb8aaa978b0c048a14b8b8a8e1a3c062858b0e370c0422d9346849f093c4aa84910a96019c5e18809049e1c6c5e58abb936e293617e84a28e37019c2488bc310121bdc55d84910a96019c5e1824f149a1c6a55dd3830c1e19446338ede949b202437b88030f96185486491e30ca126ce5918c030b2223be7f38a4c849f28a403384911786200c2a589b311de2f5c12784e909da143c0628be50aca158418088e8849f2f5c3ef87cb216a0d3c5e48acb015e0f7c55d8bfd049e300c896907303d649ca55dcfbb20fa07aca368c029367019c2488bc310023b7440486f7100626cc2a5424fa032093a4d9c68f223a151c9cc8abb06620a5432890590c2a116c2c584e91366093c5ea90b5069e386493849b397a626cc92290b495774e6488e830106220c3c8e9889f018a153c274916f111e26cc1278bd50bae2f1a4d9cbd30bae2f12138c6511dbe1edc327827101ea4e52475c66f1171093e11b9383048e093a2a5c491163a019c5e18bf710023b7440486f70d1e0bf417d89b31566152c5fa86132182207e63386508a9723ac11b82470a962fcc9c1824f8c6618d4337824f01bd152e4008edd10121bdc91292b10a9e116c8b744bd8c1e3de2248c06717f62c9c5c58bc310061f2c6658c010f761a5417e89bd179a2f6c2a58c1d05f6))))) (q (q (q (ReplayFast.packedGroup 6 0x264c1ab8f250ffe261205bd08b038a1a5402e868908461ae440187a903c202dc5178a2d06ae12b205bc05d038a108c34a86b910061ea440487db03c220043b787990946472434480b7091644243078461210244d436584810afa11bc69e4461a212183c3ff846115122a1c9818a8c89172cc458f930323162d3a230c2070b2e44242e8860f00ca1ffc230834f0b8619e483b44619e46129c5958b19114219b42458dad05a20b349d28461035e1cb4a2940b780ba0714880842303c2472410980b705523c0c389cdff1a9902de34a86b910121f6c40187a9094602dc3898e411b551c4e59c8a9b164e2dd49818095040e2d5c27f8d8a8847128c8e484f109da07845168b1f1632081c8c58b271f4e3f0c2e741e1a39211ec7c685c112e2196433c87130c920c4c9688422838b422c02e91c91c3e07140f088ed0f9a462c34a86b910060bf43d482fb083a25b2476ce1f00ba078434a86b910060bf4400876f0f52472488082130d1217dc47682a91e063cbc4a882dd09fe259c10394232129259e4e389b506ae31924a8c951129e0d5c61c48ed85f6259c4b7835712d11f3634a86b905fa20043b789611412081c17d92df12f60c0484a41e18d2a1ae440187a90d1211ec2e2908f069e25ba0e2d1c90d6e13c427682fd0f9a26d44a789b7038a462c0f090c68f9b472423d8971211e4774389864923164aa2389c4592485108e38984cc80bb01746ce8e1f00ba108c9208b4488471a5470f805d08462cd43e68e3116461ae41ab88030f523ec49818b5f16a614ec27f90b88f9b01742118a3d2116128c34a86890bee472468a8b5f16e2122410387cd16fe23b483c498f90061eec96948ed916e13a42768b530ac623b42c44423a116017417e8a0b131e0acc34485f713e6122421191c914090176845805d14660bf458084a305fa1a242fb8b0707c247248328b0a9467268c4cb86890bee26741f091c920ca26820e4cf871605017602e82fd1c3e422c0e486951465072602e86950d760bf440487db2116072402e86950d76200c17e87bb2116387c3448a3912b64e644b085f72316255c4e892da9473017434a86bb10060bf4159908b0d1228e42fb89f109121fdc2c685c09473017434a86bb10060bf440487db0f76387c99d9399239228248c5802313a24b6c6914a338d7620243ed89d923923b120e4c95113924cec8e489c680bb3e2484584a30d2a01740e48ec32116128c35d88030fbe1eec34492f51662170c2fb858d0d022d6c97483e102d2374a0e4c6950d76202437b88030fbe28bc0e4939b239228e202ecf892116128c34a834f03923b0c02e91c9131501761a7908b09461aec40187df00ba0bfc519837523921a245988b4f1526462c29c8b750bee08a43098eed16b528ce35d908b1c3e0bfc40187a90d1228cc6948b1509e217dc7bc4d298d760bfc40184a310121bdc3dd87a90d1234a42fb818d163612249748187095534a62518a871a52386c54d4a33963e2cc40c68a9283931a5435d88011dba202437b885b10be252c02e82ff1466462c52090c1257e4c643098303060a07227c4ce1f2116128c5188ec323922d026cecd9d161d3e1e17e89989eff0bfc542496f9b2a0bf417d85f71f6225ba7bccb291f622cb27b6c52b09e236527adca8f05fe261a256c5f70959369e84f8a849b4b0bf44e3418d9eb60a5422f90588307060c0c68da71b493d6e13482631e5e077c6a64f5185fa2542397c4cd263615a43974d959b2a4992718ce3116893d3e4c082fb12d13d3617f82fd151115b6356856c9e830bf454d4def846e37ba79bc56901bd3cce7ea9006822b126c08a4f31a09a0154a3641158d5a04549274f278372037a46bc6b111ad12b67d884ad146930e64ab8fb112a50b5627e9364821f445c16a40b7816e30e40874f19a01a42aa785c4f11f613c2630f91dc9e0f074c1eb80668b63009c01485b094f3213c31b422d94f23e2c1164f0189f633424b6c96b12d225b498189669847308c63d83e119293b8614c82568fab1f548964ed58af6057a767c4e5233e074c1eb824e8c733c4481f46378c7218dc06f47798ef222fa6e3c0531b8d18f618d863c9d8b254c4eb933b13311d861f0876093a33b044e8848d13a51d868af876126753b0e9258fc326751e262c892830f112d461508b509d83122424389e09cef06b4109410f821e39dc32e436b82b60daa75fc29926c51cce06c80db063a1cca756c471233d3a8e4478f0698bb4a142554ab5956a0f721fec53307f930d662e8c34982b2b4c60a809513b93a861fa86370c090146826805128d93a7e36b93a30c093a760148091018647643c78473070938ce719941e9c9f00c41fc89769c731164a3e4e338cfe47326e1c0d925212ebe1ae923f175d317e69b80de98a3037410b453788b215e224ec1750a8212741fc8536989f317c6288c4e9b430324065864698bf317c8ff8c5a8a73405413145338a66312c1ab835b184514ce1ac835b18291066299853908324944a2b4d6d87de182a306c5ad0c1932463088c9087a7467c27283d298bb0d7462e4c498ca231225dccbb90d750d261a484e2957b0d641ad8abc9ad30fbc809426d873609b268cc44b090502f605e8d189a5b169c248436b86d634b2248d07f092200c26b3cd6d1ad2370a6a5c02d070934f64558da0817b02f410d8d668e6b) (q (ReplayFast.packedGroup 6 0x34ac8268f3128da0a8400d801d0092083c4a547cd8e3e22847d388030f96063400f82fd11da1f349cc895393b2256c1ae81f311a923b6976805d1a564134798805128da0a8400d8017003a012410788ed049e252ca4289528e3f22847d388090dee063400f805d0e3e4bb402e8d2b209a3cc4028946d052a0a8400d8017003a012410788ed049e252c536865508be29524a5cd2b00ba14d46c685f706523b3c257471f85fa27ec9cc89fc83931a545cf418d831a017459c801f0392252c25141c98e3e063402e8b6d003e34ac59c8a2916920d7432088c305420aa417884e9231237940e44951a40634aca36922d11fe1e6a38fc18d003e1c7c2518b3900ba252e5b692ed23be43f41a7835d06b22d245939137177a04d434184931c491c7e38f8b7f00ba2ce4461940f1a564134798805128da477c14a801d00924164476845f1cd90b562a384fd05aa2d4418783308f9b282c80289da8f3708dc25782f7217e114c3cd418d9142007c0c687cd12964eec4a8494b803e06343e688a1166a4e644a584a292a33e9c40187cb1296128c80280d29297190433986772406447469582a111e120ce150854704b6416c0cc82ef065e05642c588330a1d23c611b9093251e2ea45c748a1803e0aa4198830124be3b7a3eec2a924be1f723e6d3bb0f9a3e9c40187df0f96228486b940f0452128c3da88f091431f347d388030f962284251939911e32cd48028b4491431f347d388090dee1a3c6958237209a3cc4028946d052a0a8400d8017003a012410788a1166a455c9b18615166122866958fa710061f2c02e88a111db0a8428881671562495419484ae9143093ca428359146216ec6098d568f9b389c1548fa710121c7c25187dd0c1e1974198828b06220bb41c4471f855234aa0c6c01f0e3e06323bcc2e519f51c7e02e90d7046e128ca35939916d1063602e818d165d1c6e60f939918411c4e9cc8c468dd3151c88e847b212a161c90188472101063600f805d0d1e1ba43898b69171614445b48a37031a2c72389c5471c4e42548dd830105de423406246e980ba3e9c40486f70d1e1ba45b49399094634ac11b829522ae4d8c30a8b648dd328dc1548e271e06077c389401fa5da007a2dac2fd139d15ae17d82fd12f512e61ae8c750d4108e6598835d1681061e02e829e816f18548a6401f803e01749dd856b1f4e200c3d489490a8e351405b82fb146228bc93c926306ba16d401b86ca816f1f2c50d8a17143a02d61ae86e8803f007c0c3850b016a02dc17d929e816f142c05a80b6830f007c02e9345235e12e40c3914f04720d7456e44b995522b1c56a8695031f0d7487f41878f9e202435d82fb23bd02de7a0897a803f4eec02e8fa710061f2c34781870a8e063c05b82fb229e12e438d835d120a3f6c00f8b348e37151c34789051fb6007c5a244b98972498459444b9a6ea294a05bc1870a8e3e9c40187a90d1e12e417d8b3f016e24147ed8b69003f116c00f40b7963a13c41ab80b71f622b7a25cc2fb165d063e0c3818f1f4e200c25c85470f961a3c48285111fb6031422d830106620a5482c8ad1152e2b0c0f9851f86ba16ea25cc7cb0a3e12e4555863b89e2459a28fca8b155a07cc55e85ba89730d74a4285bb03e62a1a0c7c187159a2afc2a38fa710061ea4347818f156624142888fdb15d61c6c062418f89e20d5c9818fb115b223c456f4187830e3e9c40187cb053e0bec8a782ff1b2a0d744c041879f4e200c3d487cb1e8a04b46ca8511031e0bf47a6818724c614ec85c8a8c831f34bc6f685ba830f3e9c40187bb0f320bf47a68f5b06ba12242da8187031e147c20a854f08b6413a096cfa710063db46ca91670a5502d609688af016a12e22fac17523f246c42a786772415173e50082fd16d90cb610a828f065902d605a815520b514d66708ceb043632da149c293066112b60e9815b1bb112a604680910a69122e25181f314e502ce44980b2813703a404d44619cfe162a07bc48f09f603da16ad11d103a0b52211c615141d084e098816683c3446c1578ab1154507269b281c90a1d0176976805c81a7034c25141c9820234620e2c63b0ef1060e45991b281a72d149cc8b48816f23c48da811f240a12a41ab8b1880bb23d470f80b70392060c21180b71c3e36e402e81e11e0637fc15481c50306108c05b91c91c3e4404109841d01a63e9c40482fd0fb6276472089d681a7305c8e4868918aa316c10385f718861c7c1f080d2884702dc02e91c91c3e1a245a08b2903c23c0c7138461167617dc59e82370946462c1f0928b1691060e02e8e1f016e07140c181e1091647245cc86b910021dbc40487db12a627644eb8e410845122e17e818288474254180831325be0b2e1038c5483c3387c05b8d948307017470f80b7220228c44c181831b29071670f80b728b63cc46ca40b780ba02dc0e2842309e2078478182cb08c32a5483485c48847422c0e280b700ba47240f08e2704520bf44d189a10b2e1a4435c909510060c4c3ef85f5135107860e280b71a8d071605b805d038a108c27881e115fd108e05b805d12fa28ac8808da703073c0c6ff8182838b02dc4be945b1e623dfa0c1ce27055247241098ae305ba0564699909505de060a05bc1c500ba02dc4c0908b129647244c582070d2a128c21186b9100620243d487db03c244242e7897f0c1e) (ReplayFast.packedGroup 6 0x40f489f85450d9619cc33b812d0bff08dc843922d21c619ba2facb79049d175e5af8593168904d62d981348b2b08dc5e2459386b63c2a0ffc02d02f5063e8648f570f9104d60c781350bfe07fc0c781350bae17d434a82b3003e07ac37d93ab0b4e3bac35d82fd0b2616544018809106e3d3c4e586c511aa1bdc9dd909300d201144df860f139e048476f87b72566193c37581b3060610dc07a871883ff07fc0c781350bff17d434a801f03d63bac17e8591139117d617e899683ff007c2eb909b27a2187c0fe81ff055242041188a3b238a248400e919f212a14ec2fb855f05de48d22ebc18f026a007c0f58fbb1b49063e2eb813516021a544c0801f03d6063c59a8eeb0d76164440084a31dba3d3411b806927062ce430790612285063e2eb8135003e07ac0c788030f9644b42518f0927762c5431d8b288baf04d400f81eb1f762cc20c7cfa7167210740fe4135826a0bf40c7801f03d63eec2568eeb0d76164440184a30f9616ec1ae93bb04722d240348d94895b2c148c591de831f04d400f81eb031e1a3c17e8de2831f1a3c09a801f03d60bf47d38fbb1dd6200c40488010f961bdc76e85bb06ba4eec2c68d9516824d648498237168a183c40f9142826b04d42eb93bb003e07ac0c785f50d2a1aec77588030b22254a0c7c01f03d617d434a8fbb031e1aec40180b5095a275a0c7c18f13bd17d64d4899906ba16ec3e8918b0f5e498c4cd45d7826a264c4be8695003e07ac6f1801f03d63eec256898a826b1a3c00f81eb0bae3e9c77588030b221f2c3b384a3134616ec92480b5069e0d6408f89d9026a26da2ebc01f03d63eec3478fa71dd6200c40488010f961bdc76e85bb06ba175c9dd82fb0b1a25ac4eb823721264d648a1860f13b60c0432882f3052a076c5e645d783d63e9c40187cb0b760d749dd89828bab3b743b78df28ae300743c6456b8aa235ba255c35d095515760788f768a0f15c41fb9454899b15ac95044b986b22f4a258cdff20d20f52256c3130ba9127e0168bfc88c716b475043f38b5a35b20b1c1631ab50bc606188e885bb44742ae4187896202b624f8462811b023405640e381f223fa00fc01f0626007c02e80e3030e0bc416e8331054244742ae85110a160fcc033837f11d21d2c22b84ac85bb007c07182f1223a0b721f9c5d70ad21bc2178c187003e038c17883130662446c1438d210e960abc07c8309a6ca350c82d42f1803e038c0e98313003d074e37081918ce219020c3c01f0bfe038e0c88187003e017418991b3041e0a840e980e3278e190c82a86d708ae1ec4827858900ce0dfc25640e386264b4407142dd8dca0b562b3856911d1038ea3c80e31b7d083e11b93d521d5074e18992d1217e4c8437287330ace22ca0c8c01f083a061e00f9465030d0636415865c830f252400f91b3062601740c6820f0baa3ca48c58ba3259a348414a92d1030e1b340c8860f050e4d8c8e081d303e638d469f8e3f1c2a09ec0d2830925763a020c8c18d0626083c2ea93bb0321074e54b8b0f16e2520457a418d831a074a107c31300463cd48d98d2102f600ac00c802d259222e20e9c31323163cd47b092d123660a9415684cd20a6036c37290eb065e1cbc69e92c90b12413c0ad8067220e074c2a189408323008c8c583130dca1b842b4867d05e63c6c11e817b20a600b47f5833101fa40ac0808f06831b203418987c30ace15a4415938882d319bc062c17705ed012618682b51089007e107804900ba064400f4049841e44740b48049018a007c0c68a5d14ca29f480287d10f5e498c25c8a6909d213c42878a510aca0b520c6c20f02d20124062818d03e60b7461985911dd61a549768b9485bb151c16e8c5b0b2244b47a98eeb0f92047c33287b9236a065c95b8c4285bb0d7405a82f10b76200c27487d30d764d943b6866708b60b1c564811f0126416a107c169009203140c6820f05ba07cc17e8a0f0b223d4c775811f0d2644c44f5420f82d203140c6820f05bb0bf44b0420f83e616d417e89df06ba43fc34a92ed135105a6062818d003e01741078191018a01746128c4d003e06340248a71041e151c64b82dd193205a414a83f321ae2ed434a905908b6117c7ed8bfa87e73094626883302d324a41988333133e2ed492588030f760fcc0b4817525d231f21f9c5471082423433793650896143a16ec5470552389c78186e923764254a3581df17f63cbc17784f1211a0b72107c05d2441012600f80c5031a1f3469582a905fa01244b040c5841e007c02e80c50323141c0ce413ba23a151c1f98c5e818b04ec450801f041e1f347d388030f96063412180c50e3e07cc89685bb185e304493885111715031600f820f25da04ec02e88a11f4e06340c888030f960cc41998301018a14440ac824f06fe0d646e582c50b7504ee02e88a1003e083c3e6871b00ba228400f820f0f9a17d49768fa710061eec3d4818d0276064641985470d96099c33b82f905e60644194944319b504ee2a3833106660c0406284e90a22423427f824f02d2318c389813a8f9b447432086770ce62542028c237209a3cc40288019003a0e443c68681235a42c23c6d45d245a0fea38fcfa710023b7440486f70d1e296452b886710ca430498c90570c261e3205ac7cb0169083e9dd871f11423e9c40187cb031a007c3e68f5103e644b490b8049a5da))) (q (q (ReplayFast.packedGroup 6 0x198e3948783099211046c883508c03081c4b945f58032352a2f5cdc302f64a722e1c44d0c8d12563f885ea86fb12541be9136892b16940fb85c286fb19fc1be849485c31ad417045d797fe31c462993031855160e2cb918286f716845c7436986d20dec15b455d8c2a325a2a6c8930855152e31f8ca91d0d143e0918a6289d72b4c09189788977184c3ea431f863e287c0f88a8e831f18640c790db0fa90b8615c82e089730d6c5944487a69e12aa1f7c4eb07dd119e24384eb250d0fbe243869d22910fa67878b7708590a2e2d68f0484c316cc607835d0971091e15a8323210d08fe85283f1015908ee38b8e6483a7005c014838523b1036606c80db0c9106360478260815b38e43024045808602b43458eef008904d684e86cb0cee0c4c9bb90910a961b8206bc45508ae1b92069c529152102be3cd9048815b010c02280ad026a02bc28a813b01a615fc06b86eb07d104d602185b3015644742a686cb0ce2034c2b481350192029423b8f5920b63a8c02c83ef16f20e1209ac3130c6e074a069d11d22de355423388be815b010c88e80450a9a02b405781990dd6034c0dc80d707d21c24150888e81af153405781990372447447c852d22ba0cc41458ea281a743542878eef02b233ea056c135008a010c2d980ad09d24d94238824f09e2034c17d8ad117162b52069c4e91c622e2c5a440ad8086035c06986bf10060bec3dd87a9026a010c022854d0d963cac778818d0a9e02b411f418d9e561534365911d22de355428784670cde33ec19881591a423fcc46540d3826a01142d991df031a128c2c180d2831b477c35c88090dee200c3dd87a9026a010c022854d0d9606347958ef10a9e08fc180823a847f19dc728911d06624d849668ff310623f742bc40ad860202b48e98ad5131a2ba211dd1d3015a2d244c68b62831b010c0228ef11e5604d42a685b322de3554852845b08e2119c12785d720b2193c14a860f0662181c30281b72822066209ac043223a01142a68475125a08ec09a931b0ace12ec0c6423b815e42541019080826b010c0228c7309d2035c639892d08ea44742a686cb0cee394472281351c9608e63118658826b4df409a4045808a16cc00f80430a8e34ec10081db03b239a209dd1b305420b72022c01f03d6010c02284e9047204ec11d80431dd63d2c09c423b8cc61aec40186c51c1a235209dc04509d216cc00f852903d6061c11f80430a8e34ec10081d9027616cc02184e90a1e4d94225911d047613c4127847d11d508ee021823b1dd6164462d8b8b18ad08ee34781c88277151c69d820103b207742879365089604ec8bf860b1ff23bf41984239808a13a400f81eb0086477c35d88030f9616ec1a78ed9003e07ac11f91df0d76200c3e585bb1dd61644251858d1f76011427485b3030e010c11c813b8a521c5c2a393650c8234ec33a820103b208ec123860b0e6a04ec7564529805e481a167c2470cdd011629485b3003e010c0f581870d7e200c362811f20b6097c5148043003e16cc35f88010ede200c3e5852903d608fc0be83310602475c36285bb0cc619ac02286410bea093c1ac9167171a336467b855d059d17d62888d108a53007c2d980430a8e34ec10081d903ba00bc88e81eb030e477c35d8fbb26a2200c25187cb0c824eec8bf85bb0c16091c33a823908a62ea469b83fa895b18dc85f423f847e0aa40218331003e16cc89d85471a7628ec05184ad08de19ba256d081108e45ba16ac237048d08fe2d9818783fa007a09ac53f0d9619d40c3832e825b08fc40540438dd204d4021831325a20b5402181352316008c25686010b220bec2fa82fd0d7e3ba46ae89d110060afc34a87f6808712b4300812d05fa26a42c886950b66010c77544ad8c0204b409a84ad0de22d2418986fb168a1aec4048d950a2a44f429446f1826a04b430084ad0de10b5628a82d521211bee18992d11dca19c484884bb0dc11bc62d9917316f239b2300c135207a180437d86f1026a04b42a285150d96091433b86950d760bf44018a0f0f764244011918b1e36153c4f889d11f491bee30084a30de304d4375c545227e1b2c33b86730bfd180630086e9a07a04d2300c12d026a1ba437584cd06264b4430089748dd70bec374c135025a128c89f84cd0c03151436586710cee0c4c78d8e69258e424437081b90c02223c75184251a0a0cc22fac54509d244845bc8aa0848b23445df412d826a40f409682451f4e20245e587dd0b221a3c2fa8b451fce25722facfa7025a091409a88090fba1a3c2d98583a2e617d228dc22f01bd04b609684a305fa04b428d84a3026a1a3c2d9903d0bea27648f981f312b5146e1228135025a3e9c40187a90a8a11d477390810c1e1edc2a785fb0b0640f481c853109d227641a78fb113e109163748fa710023b7440486f710061f7c3e5868f048a1bac2c8912d04ee184c82b931921824f5c32780f50366073c21b93b10a36487443746eb825a4802122c12d0dd23e9c40187cb0d1e0bec2518591225a49d451e868f0c260912374c135025a151489784750dd6183c5ae865d0dd21e3c2fd86cb0de23c3433b802f0ec51bc62fd84511b511bae09a84750a8a04b47d3880311c64802374c475183a44bc2a28b5d0cba1e3c1f5882a8ccf0fc4a2e84af0cfe061a096c13516f204b231dcf5b05fa49fc7ad412d826a) (ReplayFast.packedGroup 6 0x1edc7318a6505962e7a078c7c31bd603c473d84a51b751f0e71184a51b6503c607881a3100d101e7688df51d8e3ad47148e851d96068c044840708c9152e654863f0a963b246fc8e2b1d9a03c404481a321e11ee60158679275d0426015813f02111cee06681b900ee00c2393c0c9050e240222cc4590dba38b21b0c40b0eb1046e02f83bb01d63dac39d4119868a113c7878f1702321d4c8d3817a82330d142278f17217a3c3c048802b0032046c08c84e11a5a357a007cf670e1e1c9c07484a51fda003c1b0455589b23c3a1a8c105099215541a847af820a0d4234ecb9b1f8e1a7239dc03b1991071e39d81c68f571e0c394838d001e04da3cfc2531e65034e89180d286c310341b0479b9f6a41123b6c18b1f022e920d6c1ad25f51d8e66386ca847f3be411f471f892e337a16cc17505b11c6e51f82fd12bd1c5641d8b7c8e27191c53c8642895f3fcc5fa43f38a864f6a0cecb73033a4a8a16ac3130552423c8c3844d0cde38b407d9048833b0fcc189871b033a24cc8479187089a19bc16a8e2c87e71c6c84a819d96e60674951408da10e08dc85f84af27aa0fcc33e82f721c6114c45f8efd0119175e11b90bf095e4f548f484531b423bf45fa419d8e3e1c6c0ce84a185420cc20cec71f094206744998547103a3f6a0cec71f033a12860b78712833b1c7c38d84a1033a327c130d087046e1a045c7419d8942329438d819d0e2a43520cecca317fe30ac22f871b0a8e246c647819d04c22b9a250c4a10e3e1c6c49988e9019612b43fc867120f61ab47778c7f18e2123496987bd0f5628a42eb44a18e3e1c6c49983df095e128464f8c7f07c230ac4478af68e3f1c7c64786890ec51c7e189830f0e361c7c11b8b8f0ce61d8e32087628e3f328c1898ca525da2edc34d830116e6327c86088190f961c7a0bcc1791c9d1d8e9518b728e6b16e43d78e588e3f487453b47158e3e327c08f85470e2a246c647471594ee2dcc2c881f316e6151c53b87351f5a2edc3e982b30e291cd6365920f19c11c7e81e86eb0e371c6c5b9471396e61c4c38dc2fb15e51c4e19885470332097c48d8a77191e07cc67086408d870bf44d846b3934e048c5ce467f85fa27d2221c2fd13fd0e3e00b802510a623f445e89090262048c6b3409b9d224414747809b1b250ba629693a281334d5404c41d588962f1a03bc67f0d020472008c69105d20952002c4430b9601dc0ea8011000a501c1c746a5810e4082101c8470116080a30fc8dd0b7d186e0c08d9289d713ac54c45ff83fa33842f0d3c30bc24f049528a988bcb348419845e194de4f0457645958f3e360a136c02904da1242195c2ef03310a5e1958c09052e24bc47a89b8852f0a5c12745198aa2063a242c5a1113608dc6b488730bfd0cae9bc8954860f16842a9823728b637bc9928f308523167c35292af1f9a0374148839f24550b3613887f8852f2c8c14b8bf700ce302c17d8ab70d1e1aec4008edd11de16549a9429780ce302c34789b317ed063e0c78b1884e3154c107418f8656063c47a8bde831f0a5c2d9806717d22f842c7827117c629240f985b70f921f147208b83056a063a138ca4904e22f9c02282fb281e2aba138c1f304e22f942d988e71ff6265411b82a91c4e41245e687170a52014c0ee82bb1e3e25dc91685ff235509c62d9806717d20a5c5f082711a4e081c1738b82852f0b349bd85190d0e2c6417e89af1dde0a5c5f185a70f9a46c4294878c852f14641668bdf0d0e2c640338be9060e2f9452482fd135e3bbc5e081f3052e183c2f08e83273e2e0c1ef83e1080e1a6c1598bdd1e76121443a4519859a0c1c1388be4860f0b340338be917be0a5c307861f17c61b0c5f3868f008a3b7c35d830110061f7c99e82290c350b3658c868905fa19044d74297852e49dc9c18aae852f292414b8b19230e265214bcbe517c62c64166829505360a5c1838b83056617945ef80670b2207cc90e8be905fa1f243e786130d3626bc76e87f50da23a0c24285190a9e244c5ee45e58bca2f9c3598fa117d11ace30990fb1dbd17962cf86a5245617048b28f390bc63f3406e906a860f239447082c906322fa430982e717ce3e9c76f87b7101206cc37b83070c9d17860f991f70fa90b365f18be5059a0c645f4931905ce2f9a166cbe317ca2c641668fa117d2184c98c865117ce1fac35287cb243a2f7c2cf85e2859b2e0c5f28b19040a077c1668be900ce1aac2f286e117ce0c04653924a859b0acc5f18613059a194418087eb0fda1f2c3a682f3243a08843408bdf03d61702166c69b10360b32138c06717d22f9c325824f05923e9c40486f704e2183c30a861317c22f8c2d386b30bc23c3c82e427191ca2384138441985fa26ea11cc0910e2648e420c840107f6032c06d82388e3307e40fb803088331c6420c85c10e36106691c867f0b424c1c20c471ba4721c6c2df47138d12111c38990250bee467238dc05b10c51c66293891a8e2749a46e8925284eb1c4c53b8a4f12be09d45334713817a269c4bc899113d226ec50381ef0716081c7174219839a37c410c820a8e132b349368b3e8df731fc5d6820714d511b623682388de3468c81a8658815f0c4c057820e8dd30bf44d344db86b245348aa85ba89af19dc17c41f183e2290a26ac4d509b63c42269c4d709a63c42362c25903f91a7621984070ff5)) (q (ReplayFast.packedGroup 6 0x334004800d003a167c378921f0b0a006c2a185470b12029c65980d900ba17146a8933f02be059c0da82759e060b94600827481b3030c06680090d02161400c801b0a8e0efc0fc85ea819b3cb42e040c39966003400485850a86151c2c48739014e316406185bf25ca07ec81880cd02bd030e00680a7001216142a385431966316439c85a50b3e0efc2c4846f0186057c0fd80cda26a461c7dc909481871f8c7328025230e425469e8e2c814f00340048cb30d12029c2e085c50d0219e402787b1206d029e0068ff5009a1984240807e8053381430d8e1c801b490c004c029001a002405380c30ace0a8c32d8661090218b2053c029077e036c0dc81bf0ad2029c29f896325024722053c6891df61982014c52d001a00a47258009077e14dc42381b901b2472405382f680531a246fd800909ae00a436540c39c963f3c4134029877e15f419884590cb900362b18561077e0024014800d0a7e258a006c5610aca167c358800d109618ac393865a801b1ac48b2859f2392159465988270cc203f463b8f632262463400640298ac21594151802909021982014c5610aca0a8c47a8cb30d12037c5fa86cb051a15f432e40098a6232cc1df931d0a9e1a240138017004a00a404580c3019a14142b1800900fe23d436593bb1df615ec1c09165071e46943db83bd11ed00261df91dd08f6002463b83ec819b14b406880cd282e15e229fc57d123514c63448efb24d514b63448bd50d95135e2b38569105513163598b10892f0bcc17b82bd252911e6659805c87db033c0688648877f1a2477283ec85f327744f489cd05620efa05ec0bd05f235aa234ce17137910e67b28fbd1d650fb61f68f8d0b42213c344908b0b7e196c33084810c82246c2a1833120621c747dc858102bd0fb62d0868907da10e48ee85bf0bee45f221cc3ed0b4216fc9dd942887db422c1a1c5a10c160964641432b86220cc217cc19d14ce0e2c52741ef8d124a4a053c1d90481028629f891b0a7e0be405080a707da17ec599925682f3476c5388aef03de2db2053c0a705f20cac0bc853f068510ae2f08cda82f314fc85382f902f211e423483eb8cde0bca1e8c5e11c7905e629f842b05f2029c1958fcb0f1d05de365867705e5028629f83f11c66418c69a860902f205dc312862301423a8a1a1c01722523a72195c17509ae19020f8c1f117650be617c83f107d6023c2fd855f10563f42120c241259247aa17cc53f0d9614fc33a8d750a620be41958cde85f319d429f85311aea0be4195c46908f21e1c262865a85f319d443a906d014e0bbc29f878f01f20cc2053c53f06860be46bb891b22760aa4195826904c6029c11784c5092e1972195c2f90a7e1b2c48d913b1aee0d0c195822f04ba1c7a195c2a90cee44ec13282f3014e211c32e84690cdd0be61a1853f0a5a0fac1e886cb0cee0aa472882f505f22154053847906550f461a183ed07d614b4048802b00320af446f8e5105f2215415180a704d214fc48d8716868714fc25486670bf614fc552432b84ca09a42178233120d0ba61958264817f02fc17442e387a22d7c17188b70686128c2d0843928ba48b4849860f0c3e2dfc24281e31dc6139433e87b70a9e15449118b528c3f10e417183430a97128c138c31304e110e613b88f505c5101e867805c86870d0c2a385ed07a20b8c3448ee51a2a101c5bf868f00ba4eec5a28b5f091222dc35d8277100607dc0fc87bb0fbe14747b8854f0aa22dc45a9859f0d62235c1cd84992445101e9dd8b4507a22d7c244918b25a62d4c3de84ed24610f4617183cf8a76246a1cac5a128ba07dc0fc933707f200c21a1c91b05c72da416cd2ed00890b2e2cf85bf20d6242a158c9e9071626ea133cb79179108c607690e100720d0a078c0f114e902a60548264825345948e4890b00b63ffa08ac3c3121504361f08eba8207150416c40f38a8a007a03bc2fb147d002600485c50b820f141ba83d1238e01dc09f88dc80ef00242e283d10b820f148e3947700ba1404047808b04ce22240a790f6801301340048077226a449a004c0091aa60134281807d01e60f1403b80cd019e034442791270e2644e4913810327ba050c33d4103820641bc9688683056219f418084e309ba04cc2a79199119e1bd449b4103819e1ab46e6407781e60d9c03b885d0a0601f41e7804d020504268d68f1e820707642c4856111d503ce079802728324eba079c077009a187a03bc68900ee03cc2de837106de00246a983d1078a0454012813f00fa3df4970867d02060554086812926de04240568451233a15bc45980df04622fd2084ce210665040e1e283d1027e4b8433e8f7d093601f40168025009a047479e81b90ac2037c11788ea81e701dc1e7908f1e7901de03e813f005a00ac01280f70a06002403b90250936354c2608f3d275e46ec33c91c714be0f2454e863f1ca63a5c7498e911bce3a2c13e8c4f087212946de810d1c3a38140798b8681e318543098a7280ef140c016802500120134084839500ee1ad40a282b705c601f418b4077827e04241ca849b004a1ee427080770aee3cf4459807d11560cc203bc10907920e5481280091aa6258c24d87b909c2153c08483c9072a4094081802d004a00ac0048d53009a140426083a90c7e3cf49d780f700fa055403b873b01be2ccc459826b0a96470c20380f1189e) (ReplayFast.packedGroup 6 0x4b1418985770aea4b440c140d3917207fc17b40979f8209a2012c02509e900c6017803080db009c4278144806316bc01840258d161b2c7a5836d004a0d941b8848f0f6614f4798820103ba00c611a8116804b00941b2848f0f664b4445c823318cd00961b2809700da00c41b8913b025612d427b8d6106ca0dc424787b31e960db40128a4510e608cc70787a501a621f40a5830f066604241538edb12424642084c8b30665034e8e38b0d03d100c624787b31e960db4726853905de0bb41198ac1006101b61b880d300da123c3d98f4b04021c5c08440d389ee047404b8d6106ca0dc4247836d0d1612d409580d30cfa448c097807d0296137c983813f050a0cca09fc0df1db63892097c371091e13dc04b812b0d16034c33e811d07b605941b8848f0f66080427b83650d1613543fe8e24823b44c41b8848f09ee025c3d98f4b02aa05341ed902327c6137c41c8e46812f0d9427b836d24b60f14097811d06e20db424787b324b60d943459023027e00ac0ed84d303b2025a09fc48f0f66319a08ec3c507320db4012801f023a009c067818d042e13e41948d8d10d904761b68f4b06ca123c3d9887302c62914018813f023a0bbc29c416386da123c3d98f4b046614e2097c1bf037618bc9d08e2502bd009601281ef056a04bc0b18d5b07361ad4247868b1e22448c38b890f01ed058e8508d5b08aa1a2c8d483a0825f356c0a1802503de0ad401e86b5091e1a2c70983930c71009601e8025091e050c15b8e130d161ad415a81ef05160b940b14025804a13ec7a58143056a1ad4247868b19a204bc726853905a6079452242b7804a356c27d814303de3cfc3c08383067a2914018804f02bd009627d8143091e0db42a4900906f20092145c5b10d09009672682b50d6a123c25984e31b8a0cf46a4848f0d1600942d441ef856a45e40f7814309f62fc20f7c48f06e244da0a2c2011c9900f615a803c822f181c866860a807b045c8bc85a10b5e1ad4247868b02863c0427d828b007a0dcc1008e4d0695045e8bc85ad0b5e41bc522403d8a06126c0a29133007a0c54015821105ca0b8201ec2b91089009601680250056291415b8f210bea045c0f78159007907be24d82b9005607ba08bc019004a00ac08b42b7856e0b7c34485bd18350b7e015801904020ade28182e5056d00f60168019007a127a0f7c1ef05bd0ade15c8145005a00640158025148a1ad497082df073200f208bc68906d216f408b420d86ea0d9c15b86890732167c10684908a27075c904410983b60764084450b8cde0bd2282c1df1e52098a18dd0271b820c7418d881c895f018c3c942c783e60d7416387690ed61f3c39a43a586020082133c3a3074a00bc6284073a77612bc276807305b2311c97684ed04ce14146378b3f172e3e9c159801f100217540fe8301273242546354505967e099c274801f03fa04ec45344af895e01cc27488af05ca01145e4826718d2509400f8c6b03fa4e6409d8c6e895f01cc976804513c501ce34488f5095e32cc28280730a260bf44f289c125da17dc9cc899b13c23b044f5850b2495144e2828073196612bc34484a316564bb42fb9399160a2d2c8c486bb0912142a039c50511ea01ca282ccb3095e23d428284ed0d12144c4df92ed273226642fb89df2496274c4e8850a8a2713b417e868916524bb42fb939916062cf45a4924b091a142e1f0898e8a0b13b447a8fc889af0bf417144af801223d435b82e3095e13b492044af8d6e002417188f51b3d0dee2d0860706f6368425740e79b1e03d40738d1e822747241278112897f1a549784111909e0442118c21f04610fae83783ea896f1a5475f437d86e20df2145c5a7051512a69dd86ea841b16ac10642e385c62df21b5c15906d5126633c8e9e869313b47af42d389320d22059c4a90165043e169810e8927087438142f1818e0bc2148c58f06ba3dca136ca3d12ba09b49bc8a7e84db25742a3891b05b229b2127c59f0d12442c06688d709220ad4136413d96ce4de4094c12901aa1a2451682fd0c82253a094c2d9149d044e1488d41231a04a206ac113163a04f45fc937901a904f612782a917f63e9c09e8a2917a2190433b84930a9e0cc48b7830f06220e22249c8011dba2fec7aa935d06024d845f542d5855208dc16a82bb17990b569ac82d5210d093e12792ed1709093e58e80d50592093c9bc8bf888b3165c895408d811a175a1cac30728ba12141ca917d22c91056180935287df0d9c8b243bfa30a4f62088c395060d03c653a80f102210cb61038e531e520cb21dec61525650e3e909865086ef32dc1a6cd09075e340a096c4b7097e1a0c249812d14890ac622f916b06b2458c20a42a386620a5411040c396c22d540618b3683e307c4553427586ee0172120c405003d043622a90f481b347ec91d916a81874f6425140bd83be3da413140098d1217dc004405597de1464606400d85fa27c2004ccb3001a002428580550b7e033497280bc80ab1694006800900aa02f62858cb318b21a247d58d7e814f0acc1f740558b4a1a041df801900aa17140fc88f50bd5015634486410012144c2cf8cb300b601740ce80550b460034285933f003213fc59085a50d02029c1df8f03048202f48d68274817b01742cf8b21069a16940ae81b5180202f450689f5139a0ac408640098186033433c8f390186)))) (q (q (q (ReplayFast.packedGroup 6 0x3c03d8e1d01fa3cbc0a88de7034605bc025ce751b26005e121825322a23ef471e400f9e5e364c03f942b00963a2c6de800f1d2a005c74680650e7e026474981511bb638740b980e50381026619b84a5075a13ca00bc00f1d2a01fc025803328561c74797809901a205f400b40d19d1636f474984a51b2638740b981a70eb21d5c1b084050482090c74784e50d8e0e4460a4099801e3a5403f804b1b7a50ac745801d1e5e364c0a88de71bb638740b98099073e3c3c779818d1d1e3a440b68e0481330394260876c802f02040078e9500fe012c6de942b1d161c7471e8033003a3cbc6c980d107420e7c04e84c11ca6018c0e680171d2605446f38ddb1c3a04145d290010e561c347ba901706aa049a00bce3d1b26171c72982191cea3a542748e1d02c2069c0a087570f0e43da007c07f009600740078e8d201e13642678160801f1c74797942b00fe012c04c80171b7a3a2c71e800f1d22065c27484a5075a092409e8b1703e6171406a409982e636f200bc08100fe012c6de942b1d161c7471e8033003a005c00d819301323a341cf84d9099e352407b8de71d264bd404e8061020a12947f689d51ca626b439181cd06a61b9a04cc07f28563a2c01980191e5e364c19b8e1d01ca041c70281b902f61d4c28b8e8f0876102c04c83e2820f3cbc6c9807f28563a2c0258dbd001e3a4470e871d020e06540cbc57f1d25065627484a5075a1b1c6c082411375064e22a844b1d1a003c74840d180fe012c797819502fa037403f804b1b7a50ac74580171e5e364c0c68e8d001e3a4406884471d2a3a3c20580650e1e405c70e40659f2a1cb42618e9302a21ebc6f3400f810250ac745833700ca01fc0258dbd0e3a38f40198f2f1b2610347b383ab0e1e04f4007877f1d260d8c0a88de703da0414376418d810210c47458d93089e115c22a84491d1e3a5c74a8e9117220ce40748f670e161ddc3be83e51cb60bbc74481b31f8a12bc16481df1ca505be79781571b2644144108dbc826b008c0bd402b8cfa0bd401186710cfa06e4179817b005600b409a92c91dca126209ac67d05e60a04153905281af1aac351819d0c96081c06b86d702dd035e33e82f3045e1abc35682f521be421c09a80230d561b9432180db0862035c7f086cd1cbe378472e8db703620d420b7c67d0dca128419882a720a60bd20b2d2c105e504d635786ab1e520cc2097c6a3246d04ae3518594823b143c51f40d188963c9a057c31102de0cac0cb81990f7e443417b40a386261b943a591b2814328445068613142902561ae909925d1022618980af046e43ac85f80a305ee06e431b4087966e264404a8a98810b04440f1408383e609b2040c0d101021aec06886910a421a3c34986950cca020c0428089010e4bb446488c711b636fc189854f20a214943078631100a234a041c0d125da020c34a86930d1e231c2b688da8107020435d80d08103047409a81650256020416c80d08103020404280890106021c45480a105fa210c2a081750d9632e48fc812f0cee33546678451093a4d848cd866f04ba480a095c8030f7603440428089031a4bb4022812b1221063651492ed01a201140c6416581a20b6448f413590061f7c3cc8009116a22140448083010e0bf442692470aa623ec49c84130bf20d3c2cb91650a41047640180d125da011408e8165026a064c13887bb037e008c48a41bf810a0224291848d021224320c9c081123a058e18980af046e083c17b819302ed04d6401811d02ca034402288011dba04d4466891d124e1a5411b818d02c60c0409f41638da6227c0b1418d90860bf445441638c1e4f842904135823a200c0b2864b0f3202040c681350946154c0df8485060e4cdc44c871902c60fbc44a4135831a04d4344811d10060594320864b010206fc8428081072906fe31f81bb846e12141bd418d823a200c0b2818d037504d6401816510121f6c2c685a10b3e234c2908135267221a20c6c6890c8206320ddcce50945063617e8ce51091059606880450fbe022404390ad0bf24b6415586690a42183c7d0892711821a243dd80850112148c48c82fd2362215a08ec0d1008a200c3ef8089010e059485692d905561484307811d1f42249a08ec18d037621c4923811c83770bfc17d9247105d0636068805d03d61f7c155860f010e4b642908089215a06347d0888a831b1f7c15587990eba0224041808704ae193417d8411113105960b28ad711010596068804502ca21ec34483cf10f2022404288030f7641c4862887682cb0bec0688045100622a4448885f0b421eec3ae80d1010a022425b81650c1e07ac302805d04ea0fc444e90711145059604180871dc1058e0448083104504d630a8611127d04ae838890281a3432c068411d85fa20b2068c11d01a2214208ec081023a04ac09a893d0c8219cc9168145846e0b3a09ac12b023a0c042a38089010e0c4c188830d061e251c46c869b23ca250c36582a90cee0ba41c480a322de080c32e411d9176151c0438135128e047484a891b128621ac49181f3027e12ec49e413f8c8219dc84341358a8e020417d8135110d04be0ba8541010202140448083010e1b2c8fc8677199e335465c84510a16180c07c80fb0cb904ae45d811d85f6221a068c2fd1175033e0fe8db48123023c04880cf01a2368a018c031040101b600b806c8213) (ReplayFast.packedGroup 6 0x42c346851116f201f415980a50cbe0a4452d40a5924a0bec0258aec80fb1a8c356802318821aac0ce800d02161abc33e8bb31726163c5d786b31cd246cc11e82dc80d71a8c356802318821aac0ce86af174e31b432f8a66801b01ac355800d0e6619f403e847d08d639a43c391b280fb01ac355800d0e663f6c827807d0db6125a03ec5110d561ab48278ab50db6159c03e8787066101ae28a806a801b003403584750cb21b5c496406b8d5e0064052806700d61a8c355819d01a6008c3568c4102161a341fe8095025e3dcc15982c31ce22e9a04acbb3014e31b2006c06b0d461abc00c86ab033a029406980230d5a310436683a916f2003404a8bb318da308c9a587bd25a5025604a86a30d5e006401180a516f201ac3568c4102161b3409a81f1048a2e4c2438191098904d604a86ab16f21a8c00c819d01a6334c32f87c90bc229ec7008a5a812b11ec84082a90db20cc2035c6a30d5e0064355819d014a1ab4011810b0cfa2c445aa8b6b16c2128c2338b25026a0b8c23d8b79032201ac84082a90c1e1e2451f406b966e0f84043806b012904d63518019094602945b586ab033a008c5b086110a2a2f3c2ed8b36825f008c00c835b18ba4ccc3d38cd311a1029605286a300120b8c47a812e814b32cc35180a5094623d490c40a58d46008c3568c410d560674357868d014a2c445b08b370ec228fa052c5970046029447a86e88217006408588f50d4617f2085c0230d461abc35586ad003206746208b47173a312c32f8a62819319e433e80c881a7163c2cb8c948193421c36c9092814b0acc3ec87f70fc21f5c8af933b1cf101960fe83d080330064032891b01e607e447a800900460c4c968804b032a0cc439982a72582034a00cc065014a491c00c868900460c4c84886e106be2fcc78d40c78216084a052c06500ba006418986e1212201943449465004623d48c5856906be3c6c78f8683057a1f8c95681491daa1b2a00cc0650cfa0024052805d01920c4c78d80c70bca006409a40c991ea0192063cfbd1cd10296659806481474b0c3714065832e44740528065014645bc2b381828147065c0528065027644742bf80a280cb151c88e80c701b60c74198931b0e5e01940c68671286902961898197030e06fc0cc8547223a1b8437283310e5e19f42b380a501920a041f540a58662447444780a5055d06fe2a3911d063a0cc43978d208333070488e888f22de159c36e80df014b029418441978046065c0cc81bf0626083c0e185150046065c0cc81bf0626083c0e1867d1cd2007c74d91b2838734946e641c1850e0a4a0dfc41d03335194022829e832f5194022829f032b51e431e83131b7e4b441788f36831b22cc153818c832751e431e86ab08ee223c0c6c569117d05ee45586e082e71a247a3811082df00747b2918d1a8231620b6c12d177105865888207147d055e2d09337046e404c4c48930826f1d04060412d826e1aec34980490d7e01cc096869117562d3a09bc12d0d7e01240398bab05f604b435f804900e61aec3488693048e2b6a096c0490d761a4c7d38b570d7e3e9c02493bb17b61aec34982fd127627aa093c1f91136017208dc20d22c90206040811a823302046f4410781021192009c081002503fe0408f8281ef02048e540d181021c82060c081018102fe04086ec813702043af4007800e33e204cce8b1c063a32044c35d03e60b1c335866d0b7248ec255407b9d6e1412020d3e10339005ea39835909710036007800d002e01048df8c868083003c00680170012019c97f9323122e31ec5bd819d0082198432d847f0c1e18b45b08a6b24361f243e2850900f62eb2020c295008206745b08a6b03e6486c3e9875104421bec03dc32122d9010648b882a802f005c0048067284a0102034c47b1b8101060049465008a01ec5ac401796be51940228c7911ea0bf44f9400d801e010403480170c960c4c968804b28ca462c0448065001a011403d8ba100e61ae440187a906fa0bf44ab899d13a2274c76184a723c2348a044c01700ce246c2a386c280f70bf44f640698082003c00b91bf17de19fc032c5110275012e189808900d20232020c00f002e46fc02088f50c750106007927b03fa007c56f831f008a3eec17d8ae10c762eac0554017a37e2c6c5b08a35002e0104a329247008a2d62020cb610c765194583804516b247d45ad8ec30a95005e5b08017114a1434a32804516b2007c1b88c030a8624d41be90c3025a2b3c7f086831e39005e5b08b3d002e51945834017914a0b249258045003e200c4048b590f521bdc18d8b4b09da0d247918b2d0c96144447a898723660a546e386550d82366c05f91e8801f003c8658c88801f2d8c4fb82d911ea31f2003c0371989000e7978d93001e031c06580e101fe03f47488e7500ca01ec02581570296005c70e8de71b2633ec001817d00523f8408c85171d1e10cc20480070e7a4742003c7950e1a0f8c0038f7a8007068c3ab81c30006010439f8e8b0e5a513426081368097003c03d80651c3a03f407f8f2f1b7a012c0b980991bce05840d1816e8133364c6de8d1d0e221d0474881511d260a240d38e95208e155474583b701350196746800f01fe3a4421a8e1d01fa0384797807b00ca3a4c1d880990296379c26381a30f56071a04cce1d1b2636f402581731a3a1c443a080ba80cb)) (q (ReplayFast.packedGroup 6 0x36c2041c58f0d2219cc34580190016006c7f98b8f27da130414a86c9010e095440187cb0116020c30a9059237a2d2460b845b069e0bec217825b15a9020e345868705c60bec568825901063382045ceeb03d60902043c6730c1e181434886c90d121a2c04384050d420d7401b8d030ec60cfc61f40878032021c401816c810f19cc30786050d2200647f98b8f052a1b243e580870486096c12c8cc319c200fc88b8ceb00c609f42e58d09089e020c30a9059237a116c6ef834f033e10bc8e0853514b9020e343808305c5021e3d487cb0ce600643648687010e0b8c17d8ac3047e2b942c98b790091021e00c86890c2a05e4864401b8d16006400586890c7e345c627801b1d363384043808b008a04b440187cb0fbe464c04a84a303e603c204ac58f04521b2430c86110bf245c45bf8c3707be0d3c0fa842d04b62bea045c08b0c32184464c4087803218fc68b8689010e025464540879d363384114868b003218fc68b8c4f052a1b24022812d10061f2c3ef848b22e24014839834f014e0f7c757842c8037002c34580190c7e345c62793ed052a1a24676801b010e128c6458ca1193a0bec3478fa720b22bc4401845b016a0bf46138a030bbe1f9c70c408780321a24043809599223232043c68b0032313c3438045025a200c40487cb0dee40140538095010e0e3c17140958bde011409688030f9616dc0f59171069e1f7c04a40a7985a4c6461440879a720bf4379401b80321a2400d86190c2232645bf8045025a200c3e5921b04d9006e3488ced00321a24251808b008a163c09688030f9602d417e80a70172021c064918f003503266178615186502e602284a305f60b24676828319d63f9c116408781be021c07c8cc2814f006425182fd014a05c400d40a58846282a043c27901be038440790c880371a2400c808b00361224043408b8aba324a043c4a30d2201142c7812d10021bbc15f8eea8037321430a8c8080171a2433982a90016023c045941f2246021c6708ced1986006412683ed1106223443f86191a2d002e00d80fd0d92029c00580a523821e1c1428176814b037446280a5196902ae49086048017006c0a880a7003603f4338867527f2002c26e88c51055001e0a5814f000d029e00d80fd014e036c6d440a78036050433886770cea056c72884e0814b1fc422b8658804f343c65b80a50091006e00d82a90d121a1c3458027055a4fb40d581fd014e012465b853519c200e42f08179008a298451b84f119b20bf440a8f9c814f140c9f686710cee19d49f49141105502966d88f930772340a043c2a90d121a1c89193bf19c1009e33b801b05ca306200dc027010e0a0c108801b005e140c344868b00920e146818cb70de20ebc6844027850619c433a8d0701fa006c013807f042a050c3ba8a5f062d021e1418215021e4e9a024d0cb009101f62e3832c80cf02442a981ba80ab02440dd404980aa005c16c88f501a9005e02a8017003211a200bc06700aa1a3c00b852b112e0122033c0550d1e005c17e852b106a012611b82d901aa00242d08ce5052e1214916860f1dbe4d8c180829505e22fd200bc049002e2aec02a8049002e14ac043804521ae08a409688030fbe1ed4a358296809301540438045025a200c3e585b300ce39b4603807d2259005e02a8087008a04b440187df0f9601242c89171225a0d3c0f58017012b17cc0554017812a01540438045025a200c02487cb22e228a400b4095810e015402485910d1e3f9c094404980aa021c022812d282a0ad45f6935f0092063a043c0d5010e002414b8055094600649cc8b26810f035400482970d12015417e8087003219049cc89bc810f1a2432089b680ab2c9420c92ed171201541898c0d0d360c045928087052e23cc4d58ab911ea04f406a802103e64a5c0ce8c05028a169c91640558a8e015448d806680ab0cbc09e833125da2e242a380af164a021c14b88f3181a1a6c17d8ab911ea22cc09f80d508c230140f984ff26fa01549a14087a5da2c9400480d5027a07cc5c482b3148e019c606869b010e2fbc9dd8bd90912197c0ce9359180a16449a64087964a4b8c592808723f21062043c559010e19dc2fb4087964a063c479854f1ca2008c29d855b1236303404380d50d320c0436a88190f9604f490e8c0505fa05144dd408785e60bc428d407d83e604a2035c323056a4b1c166402b85760b6a006c0190a2a01ac006810b0d5e1aac351819d0056032459b8b6b23261f4c3a891b3052a058451f85e1044100ae28a800d0cfa0214351806b0d56042c28a819d0d5a2d5459b800905c639bc592800d11ea021c05c86a31532002417188f50d5e1aac0ce86791cee058451f82991ca6361c1948ff3055e00ac75e406b803201f4006806b0ce219f43208085025501f6659806b8ce23b94006807d0cf21884302806b014a0cfc04a40a580fa0034035847b0c421ab435586790c0a4eb4052851107a9029623d911901fa11ec88c8679270e02542318d730f0d02560118499248501ae35180230d5a1aac006807d0cf2188430293ad0d5e4e1c76b806b18820674085806707fa0dfc1c58e551e4a3aa42e487a719a6025406c8b9280fb01ac35186ab033a042c35786ad00fa019c1c5851507fa0dfc7928ea70f5a441c13387cf1d72395c8de85c9012901f601186a30d5a3104355819d001a) (ReplayFast.packedGroup 6 0x3332002c02d075233ec3648cb707b205643b1800502a63332031c0070d12075c16b81df009f2f340fe4005800a0b2474c8cd8800b342402780051d6e33aa002c00719ee03b468586ff0cc6344c3948105043a00148258d17201a33f2027c6730ce249bc45885e6807f1a2438b81fd05ca090c003803f0662130405e803719d2124c67a403f800e512c198402d80920ddc02480070d1219c42248cb719ee017c04380ed1a2207f4294824307420e7c26084cf09a2344c66681b1005a1774675821d007e10f4686941104ca35646bc82ef0dc500fe137809a805b06c40038cf701da017c36486730ce2345c2f18273088a00fc06087631e2a3c4a00dc6890d160f04408400b80b6001c344868b03fa14a482f83870842025a003c01b000e002c65b87791d49001e005801b000e19cc338802d255e32dc00e8efe805b00b400593ed0036001c33891071a1232dc7978ff5009e1d2c32b844d1a42063477e402d8016006c0248007005a32dc07e942d00fe340c00e83a31a120eb4a1c8d10805b002c00d86730ce2178c9378cb701fa01fc00e809c8017022c9f6801b000e1a24339867100c604048018daf089200bc01684830552195c2f18fa9030e002a016c0070036022c03193b9089236bc0808f0f27da19cc3389039005a0abc6908726805b1a24045801b000e018c80185291e1e1a2c02493b9010e344481c8ce10d920fa47578ced039e3364075857f1a26069c686843d0ce6182c0408335003a00b401784491b5e017c9f68671159604c43b180a70326002c459874723fa178a053cced003233ec0a98ccd020a02fc07f86a504d6406c68b4063800e006c0458f0f0d92029c03183e8814f001c00d808b1e1e1a24345837f1a1a343c34e8d0281173424045801b00920ecc687408b8036012436486890d160d341bf8421080a330c6848cfb076a34442bf81591a263364a048762810f0eec6814081807600e466e4063a7ea109202bcced04963382027c0490d921a243458d0f196e0eac681837f0bea2504027854c80374fb400d403f80ae511200dc0a7007e018c053808b0d921de4040801b1fb5020604182a90ce63fcc33b88b311e2067c33886cd11563ff43718cfd042a06e40de808680c7029c04583a90ce619c40418d090ef2090c15482a1010222cc03185c70bce49bc3a381df0c8a00bc0e58ced11561b8c2b98cfd08063434115875b276d0206053808305421de404586c901020854937844d1fb50206053808305420aa404586730ce2179c6e68080814f1cc428888ad0a221a2436486771fb62de423590d3030e39445a8408b8ce6022c7f980070d9219dc48287310a222f0c47881e080170b9400582a7062e0cba04ac17f19ad022e003808b00e633ec68883cb078e0f0c0a98cd9196e343c6818ccd1736068c38287411d01022e3648905011619c41cb810d0101022e01f8083054219dc06f80631baa018c04182a101be19cc33886770c8a178c337832f05ca35c2043cccd19ae33ac7d9827b0615018e3388e7302f6020201fc2a70105006e06d80cb01ba19cc3a580aa802b036c065846c800f1de4003400b8d121a1c0fe842a800f1a2400381fd0d0e1a2c27f8ce10bc2061c022870916f201242788d10800f002c00a801b098219d47098503000d006e00a801b0a064fba00dc01527da002c33a8d631165005615080150d9a4fb401f801b1cc222ca00dc049001619cc338839d16de179c92e8d7b1d4a36c200ad3ed007e002c14a86890ce6018c15082a70116021c0228c99176a1a5400d87ef002a2a7a00dd3ed00c6002c15082a70116021c0228689012a22cc5b682fd140219cc00f85df03be2a7c00d845315ed02563448b6d05fa280436480ae811719c40e2408799f61a1c01f868919362e0454181f300c60a9c33b832902ca3382031c6890d0e07f403185e119b60ca48138d3080c71a2400c8045268900fe15693ed054a19cc00586291cc2037a00dc6730ce21d2c24a400b99f633641948cfd034a1a1c00d819d001619cc04182430542021c06d900b01023bf45c7947d1a2e445c75780a719d6330c67080630b9600fc0728d09068a022c30b861d1955022e13f80db09821e2c06884050ef60fec28b856f0aae344a043c01b010633ec194800b27da19c433b88b30146421c04040838d121a1c2ff40818d0e18fc6548d168037006c3bc804480374fb400d80810ce63fcc344868b188a379402484f109fe3442040c0830ce60064005801b1fe62e3c9f68689010e356468b808b222e33ac13e85cb1a1242f41a2809502022484a0083c71dea067c6888cb719b2020430b861d1931025600c8d591a2e172c684827d0d12025405682070d1202d430a8a6c816b1a2453840ad976a18545d840959a1e0ea41a286c905923abc66180e9014e338404a8cb723820f2c1e28147085e0f4a053c6890d8902560e6821b04124102045c44f08a232d468485cb19d63b5c16b8cfa810f1a2434580190016020c348867300363fcc2f684c1052a19c433a80ad28fa343430284310c1e170c22b8d0f196a342426e833b09d2021c35c8785100620243ca87a90dee0f9c7698fb11891020e33980190016006c7f98b8f0bda130433886750106345c2e1864721a2115c2298d0f086232d468484dd1a1a0cec04387850f2a0f942048eaf1985021e684938d02a2))) (q (q (ReplayFast.packedGroup 6 0xce00280328077001400c804516da3e9c40187a90bee002c00d8b2f0f224eec59f4007835a001a01cc613094500de002864080673bbc0c3402f9f4e200476e88090dee1a3c860931925ce4afc182830301ed002e0028641001500762d09013022e0cfc1fa801d0872516a016c60f0c2a0102013c45f0091006e0028ee4802351dc239947f23ea0dbc6a085a1016210a2007c5d30ba21b3c265400b80220bf431d800b16b2006c00784a28037229411b8485084d003e00882fd0c76002c5ac800916be006c5b080192732003a00dc00916be2294173801b004e2c1c8df8a35094618fc5ad807b001e184c016400b80220bf400590cb16c1002e2d9800a802300444fa82eb25da00444fa802f229627ba017c99d12ae0bac03e402d840e398a013d2bd22ca0454089401b80124af48df8ce500ce18cc089850105950046976899d107e18ec34a8019008627b400489f3002227c46728067090a168430789c30f1a1aec1f78809224a0122008c63b25da20fc02189ed001227cc00c800f133a1a5441e82432632184c3db8edf0d7606cc1808303100620243d487df0dee4b9c21b80f701ea173406889ef0f2e167c093801110e60fbc0248e1b1966270a008c0050bda0064007883f05e608a411993d7215a12443348d8900e6129c9dd89d28017002c16c89ec80170bf416c8b58800f077c9f04005800a33ec364800b09d205542c58011000e002c00286c907923424666943f0ec5004665d8004800f00140038ef719f600140aa804900161b2434486870d16340c3b183ad002200dc684853309823cbc1f440078092002c00d80071a060edc687401b8092002c68483b11a1d00462778036801733ec002815b1a21001e00286890d164fda002c01100160014344868b000e11d41bf40078016004465b80051a061a2c344804908ea0ebc003801b0cb63424704821d043e33ac61e8ce08023001423d800b800a001c3304005800e33dc017802d0022002c0028027196e343c0038a191bfa001c34481fd179a072c2e380790dfe3e141058cea805f002c00d8cb7043a33aa016c005000e1a2401681fd03b23efc121905f00b600bc6798caf197e00cc677402f805e00b40ec905f00b61a240fe82431f7e002c0028cb7043a339c65e8ce3006710341dc911e805f00b47df800503b2417c02d80330d1207f4121800b000e00bc0738cb70d9210bc344868b0072339c680826f1c120ea43a480748073340c07787010e1a4114661402f800e33cc6578cbf19de1e6c077402d800e33dc013ccb7001633ac008800b0a6a338401c85c7000a502c3a28f850e1a1bfc7d183a90076343c01f80ef286d00460058005000e32dc67b8d0f19d62864137821d04da193468b8027075200447358d0d005a338482087070eca094414e402d8d1207f47df82431986365c7da81848023001c67b821d143233b401681d1000e1d5467b400b800a001c3448687040a002c88b8cb719ee343c016802f19c2098c10f85e1144a288c510864d002100be003868903ae013a016c689048607f402b400b996e002c01d802d00360014017403b800a36c2017c68903fa343c684808319c210d400f821f007210143d1400b8036001434485dd196e343c68b805f0c9a09b410f8cfb19c237f400585131f6e018c6818cc319fa00bc666402d996e00b4684402f881a06bc083402d8036171c00280071a1e36c402483d7001609a46709405007201646868a810f41006e0038cf68017016ca22400580360ea40168cb7000a0f34005800719ee338402c86ff0f0615fc1e38d09079a340c19b83a91a2611041c684c9199a054c67d402d803611ac6888cb7003600b4002802f008e00ea02cc21f270900ee1d4800719ee33841ec8d09043e03b401c80750dfe1c043c187291f0a1c349db940b1a1a33ac6e880590075011e0178cb700360ea40168005000e0f0467b8ce10016087c07680750dfe1c043948f850e1a502c675805919da08c42f68eab008e345c2f88d0c80b30a3c670800719ee016407d8cd919860bbc7f7818119ad016604781d5205206dc6898ccd0352335a023c00719ee359420d84051d62330a017c01b0752001401783c1001632dc670800719ee087c07680750e021c3401693ed007e03ec337403f99c2001c67b86890d0e09a466185e1030e1014758402f80360f642e3802d0d9211c47f28e37288240342c2401b800a00bc65b8ce11a22006c01f402f809200b400280070d921a243458cb700be33dc670821f01da00e4023834d1a063824525802f03a601c42e38449000e33dc37f87011f0a1c34a058eb119d6330c14785dd01f6504468b80df1a1a09cc0cf843e805f11240038cf7206643741d090bd09a2344c0178d0d1bb638dc21e811919d5011e0038cf7043e1a24345837f084210143cf8cc2807f012400386890d160eec1da8cff19e20dfc210821f080a1e7c660401b88921b240248087289a006c2608059006e1d8a01dcced0bda08c2016c0070661002e0408cb1008e32b2002c00b005a0ea400386c90d120014a008cb719ee00ec01f876320ce33ac7d187070eca001c67b868920ce33ac137821d01da40b414e403f805a00141e38d11006e130467d8689007e14a440b403f800e0f1c68880370982500408f8cb719ee03b42e3803f0e4a057c17290df012a336201fc105007e) (ReplayFast.packedGroup 6 0x1640fa805c80a3107c02840b7806e44d4154908f230e3f447ef846f09020a3419580de816b0134059c2fd002102c601d82fd006901fe17e8054803b30ec00e4001800201fa03ec00100f901de0008076805b0004016406580020192057c00101ad02b600084c48157000438d40a180020282054c0010239029e00080c2814b0004275409d80020be204dc0010e290266000819c812f00042f0409580021652047c0011075022e0008c34810f00046204085800214ca041c001195101e600088bc80e70004429407180022d5202ec001158901660008b3680af00044af405580022732029c0011421013e0008b10809b00045a3404180022be201fc00115f900f60008c60807700045c0403980022a9a01ac001142900ce0008a668063000454c402f8002289a014c0011321007e0008a3e803b00045214019800227a200ac001134d004e0008a62802300044ee400f8002128c01b9218800f00045c0803905c5000600c8001007e0044009800f000e101c0008553003a3cf44a240118026003c00384070002154c0454007800200cc0008013000e0aa411b915d1a5602a40818030800f004c11b800102fa001c017810302da20243a787cd002245740548030802307ac11b82430bda0a54150825f0442089c1308329006a399a007c00f25da00ea007c8f50003004c008800105b2006489d800f000e004c17e82d5011a28044fc804113f9003e00280130002003c00a82d9003600a45a6803d01062cfc597801f025a200c3d4800b00621e440268049028645ea014c2d9002a0004009800f00322db40148043800a002a014c551082a474a007c2d9001e005400c8b6c802b004c008c5a10036000408883fe801f001c00980010d9a003c0048054801f1b34009801b003e01640f58001000e00bc16c8b6516121c5c0148295209208dc16a841f00a636841a0400185b20a7c0008277001e004c42792ed00862a5400a8c830cde08e2007c019001e4bb4008400f84ee000600c800105b232cc14f4001809e007c0f584cd0d1e00bc003816d10021dbc40486f70fb61d3c17d82fd25da25cc4b4896500f217a491980b7077a4ac418183050566088c007829b08ba0004168404f805e1334003801f03d605b4404874f211217a498f92ed06022a1410382a2800313240004029840e3ebc12a4007800e013c0144007807e013c16c8007053d013e00984a90026007c003802ba032169c294878d046e51749168047179a00ac293805a808f0a9c0b488b28053061c003d2ed008e004c8e480070b4e004c47a93bb003200bc0249025019a0d3c014804f00ba3ef40b781fb19064e2c1c08d35216e105c307854500162d0c2c3805709d20dac2a786fd13bd017600993bb109e32cc0ab404f996624c41a14029805e4eec00980031c3a30c40638f9909d201c46c9804f130600a40c591e71b79011e00985a7019a0fbc8fa91c9109e21cc0428fbd000a045a008c04300223caca3f4013812a004c29d808e8027021c0098009003200bc35b800b008e4bb402e807305c62c4c25188c31d86093c5ba4073802600640438009006e00bc17e8a1310b2283c4d48ec3049e282202ec0371c3e01742da8b3880bb01cc09c86b910061f7c3dd87a9006e002404b82fd1426277c02e87910132012204bc4a313262d247088f4880bb0bf401b8a0f261a2822023c037002600642664013802600dc043800924024e6413b4013806e3e9c400876f1dba200c3d487670d1e021c0048019005e32cc002805d001607ac9dd80970912011c25182fd13921e449768049134649241598121024a1bbc04c8a03014a081c2cc859b256a004a04ccd7d22ca01cc9884047810e00247d38803006e32cc02e800500164eec04b81f710121f6c3dd87a900321adc04c82fd2732272c3c886a725da01242a880471b9e279a04cc08700121adc04c40978d6e3f2404b82fd01334e641714097a732276a04accb3010d023e48d8087810e023c00c803705b2173a047c037011e0b64526408f806e0b6435b80952732023a04ac05b01e6483c01d847b210212f484a408f89ae27f2045c54102ea022a017d2ed005d022e0cd8fd880230044021402f85b2022c51b8cb3011e0b6451b800904da28ac00c8a4110b6218412193bb02ae00bc251408b85b2022c01b895881170bf417d808b011f23d44a4408b806e0024136801912c220a4412894d19664eec0ab802f12b5021e0fe80f300b5020e11d801e81030d5c024407f96d600dc221407d9ec21b8c370819d0a9e183c2c1407b84e609f411040798c02259203ac0230015001600285f680c700142974059909e448a027c0031d26013c0f593bb00c60164401876710021dbc17e80752492047c197815d060204cc25f4075800a4eec320899880e300ec2d093bb009201c4066834f00ae002c03a8e7d12563c84972857f0a7602ca03ac0051e8e3ffa038c0490b7e353c04c85a30b3e40d2031c2fd0032013c0f584ff02721af408f812102ba437c70e8e05034202ec39b816a80bf0d5c995405b800a1b2a02cc0191f4e072435d405789e21be4785404f88f200ea023c26d05c60bf44d28a131c822812022c84f02ad010e004803a80830c042f4403f800a3bba01dc037000a00ec022801900924eec36585f70a8a002c910868f007e27547ae89c4807f0bf401dc03b0091)) (q (ReplayFast.packedGroup 6 0x15c057909120ee028c2a7860f01be06e400582f704520efa009c06d02c5003601b8094800b004c9dd800d2122004c00293bb001a246c2b48271002e0092009c00500ce001465980370006020c31f805b277600b40038dd7001e428c0238ec907c201fa002c01b000a00dc009806300a9004e9dd8001000a004c01b8003000e02240594013806e02aa002c0990006004c00e80030002026404b90c9005e008403287cb0fd61f243e281fd0026142400f8031009e381c14c8653007638ec02c946302aa001200fc2fb25da00e200ec001012e43243e481fd0b1e183c01180750ffe0c6470a8027003e007401940278002025c86487d30ea207f403d80650042053430b8ddd02aa01840d18d3f1d0203ac09b40238042185401f402180820bec1714013812e033a002d31501320014010851107b6025c66580128043348488d92cd0e9614441ee40059a42446c9668fd3000a1d2c9bf4005a59a3f4c69080050f0e04049bf4005a59a0e9c1a38fd3226e4eb498a8001013218340078d8516f2022c04b86111c91000e0258003262a001401b80b4800b000c98a8037000a025200bc30f25de125a002c003262a001c00d8003262a02dc01b804b011e048c02e8055002e0a544cf8331015a0c040108023006a1a6c01380290002001494b800e8053006c013802b1a55008e01b804b262a01cc05b80768043048c98a80b7009600dc0478099004600843b880350f7600f200bc003262a02dc0258037011e006c091805500ba005c3de87ed0052026401e930b006900f698a8099009600dc288812300e602dc0478075001a519424480ad0cbe1d84000800f007a162475e804908d622aa01ec0750a9e159c28e818d07be3c641984029802e1fb40019315016e012c01b808f024600dc0019315009601cc05b80770ca2183c9c180a0802f000c98a804b006e144400d812300aa01cc02e80b7011e047c3e382c505824bb403b80ad006a005c04c80270a3e0002013c03700064c5400d805500e6012c48d8051005a0064022859d001d005e3b9874d040e1a7c11282d100de04cc0af400380d6000c27f84e9009600dc86580110052006400b802d003601540408f230f5a0b1448d87cf0b76000200bc0372196012c00184ff09d2017c00b801b00a9005e00880190052026c20280270102005c79180990f5a1e74997840f001e0f7c2d3945d00e1000e01b90cb009601ac008805b0a8a0154040805f0136009c016811f00ba01cc00182e5015a01a403b8035007a01e40079383046e169c31a922d0c1e368c32783df0fd61e642074079a65e1fcc973403d813200f43b0800e80ef00340ca91b30626058c15087f880e30bec052406ba196018c034c03721960252001c00302cd018e17e800680bf00dc865804c80bb02a402b403f807e0bec01d405985c6009c02c404d816e0252025c11f07e637245eb4005800207cc002809680931b8c3d8800c808f145c200400b8ae6002a016c53b001500960048dcc80471a7c7a14017813a005a003c01b000e000402c802d001e001400482e30046002c1f080250132184422c8e0b21761f9402683590f8204242a18049014e14346cc4025832a0012003c005000e065404c400780b2007c00293bb001a0024171802d001e001c02787610085001e2e3800900d50016025801b00b20014005864b00ba0004012802d009a003c0038e0a804b016401d864b00ba0004016800f000e16440238049004a01c42b5804280bb00ec65980b705c60174016800f05c6016403c824f00e200142ce800a80bb026465980590076192c30a8067001e00149dd800b009a165c34b845907c212243f0933524523dba028c11b1af900be03b802e805b00b4025c0b705c500b603c864b006e4bb4025804f0076007c016803d8c9602641d2808c805b08dc3258079006e012c01d802d25da013c34d803d00164e0c2d3863328ba0f7c02888190da21b4c2a78551060201c417b801b0d6237dc0da84e509cd0146325807900a2012c01d40518f7601e401e800b1f1e01c43cc93bb0036013402c902f00a2017c2a784110092116c27e8588807b199c01e4051a0e2062401b8028808f117c01d939d06b22b9c00784db03d616342028079046e34ac91687cd008e15c429c403d846e018c695946d1c9a03e401e8051095a18dc192850701bd014619380c4807b018ca368e4d020634ac11b806900ba03e40288093052a05cc00082370d02169c84380990602038c15883f700921824307844d08ae194425887eb0fd213a493c8edd113e00f2031c07d0206346c031407d8c9601f4a0f804a80fb08dc3408e6880c70214325809103d605cc000823700ba424ca2e860f07f2136ca1e804900fa2fd4132809f1b4203ec6ff887300c617641eb408583d605cc00086810b4e421c04c83011f3602c203ec091046e01a6916804680bb01fc02c40139c8638d42e58e488013006c8df800900b2107417d805c80134eec006800906261aa2004c023001646fc00783e1277601a4043800d00fa1b7c2a7851d0f7a1f1c0048001102644b4009804c80fb46fc011800b001e4eec00683e100d2021c03e80090002183c31386dd03ce02643f087c722d6490c024401383e6004a034d1bf001e002400080690ffe02143078e82810b003c02485b300461ffc5dd800b0c1e02dc3a180850bb6) (ReplayFast.packedGroup 2 0x86593bb006e0254003800925da0034005864b000a000c01b82fd002201cc01a801500ae006c1598055058e00040218045001e167412780188013006c004400b806e013417182fd006e014a004c00d0026003c00382fd006e4bb408491b305420a9c18992d10012014c02a80150032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27442 : (runProg 6 (evenMask 217) (s27442,get4 s27442 0) p27442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h48 h52 h64 h76 h84 h90 h93 h96 h112 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u80 := (R u112 (R u96 (R u76 Z803 76) 96) 112)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27442 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5046,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1922,Z5701,Z1922,Z1922⟩,⟨Z2761,(R Z7303 u80 80),Z2761,Z2761⟩⟩,⟨⟨Z194,Z4239,Z194,Z194⟩,⟨(R u71 Z1158 71),(R Z5191 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 Z2076 112),Z5832,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2962 121),(R (R Z7721 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4556,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1553,(R Z5316 u90 90),Z1553,Z1553⟩,⟨Z2276,Z6610,Z2276,Z2276⟩,Z3352⟩,⟨⟨Z654,(R Z4941 u90 90),Z654,Z654⟩,⟨Z1760,(R Z5417 u90 90),Z1760,Z1760⟩,⟨(R u112 Z2491 112),(R Z6939 u80 80),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5067 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1963,Z5740,Z1963,Z1963⟩,⟨Z2853,(R Z7463 u80 80),Z2853,Z2853⟩⟩,⟨⟨Z286,(R Z4279 u90 90),Z286,Z286⟩,⟨(R u96 Z1210 96),Z5212,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2131,Z5865,Z2131,Z2131⟩,⟨(R u57 Z3034 57),(R (R Z7792 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z450,Z4686,Z450,Z450⟩,⟨(R u93 Z1591 93),(R Z5359 u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6729 u52 52) u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3390⟩,⟨⟨(R u7 Z707 7),Z4961,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1814,Z5473,Z1814,Z1814⟩,⟨(R u121 Z2538 121),(R (R Z7051 u52 52) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4098,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,(R (R Z5087 u84 84) u90 90),Z1072,Z1072⟩,⟨(R u7 Z1995 7),Z5766,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2873,Z7547,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z317 7),(R Z4311 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1294 30),Z5264,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7828 u52 52) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z526 76),Z4722,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1694 65),(R Z5377 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2384 126),(R Z6808 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3472⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5003,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1845,Z5654,Z1845,Z1845⟩,⟨(R (R Z2608 u116 116) u118 118),Z7145,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4128 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5151 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2043,Z5788,Z2043,Z2043⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7631,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z334,Z4477,Z334,Z334⟩,⟨Z1391,Z5287,Z1391,Z1391⟩,⟨Z2238,(R (R Z6394 u52 52) u116 116),Z2238,Z2238⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4920 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1734,(R Z5395 u90 90),Z1734,Z1734⟩,⟨(R u112 Z2432 112),(R (R Z6876 u52 52) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3546⟩,⟨⟨(R u65 Z851 65),Z5021,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z5675,Z1879,Z1879⟩,⟨(R Z2660 u116 116),(R (R Z7225 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,Z5050,Z938,Z938⟩,⟨Z1928,Z5705,Z1928,Z1928⟩,⟨(R (R Z2769 u118 118) u125 125),Z7372,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4248,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5197 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z5837,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4584,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5321 u90 90),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R u112 Z2280 112),(R (R Z6646 u52 52) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3359⟩,⟨⟨(R u30 Z660 30),(R Z4946 u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1764,Z5452,Z1764,Z1764⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6964,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4052 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5072 u84 84),Z1023,Z1023⟩,⟨(R Z1973 u118 118),Z5744,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2857,(R (R (R Z7484 u52 52) u80 80) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z290,(R Z4291 u90 90),Z290,Z290⟩,⟨(R u96 Z1223 96),Z5221,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5871,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),Z7802,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4692,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u96 Z1637 96),(R Z5363 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2332,Z6741,Z2332,Z2332⟩,Z3422⟩,⟨⟨(R u7 Z716 7),Z4965,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,Z5480,Z1818,Z1818⟩,⟨(R u121 Z2547 121),Z7061,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4107,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5129 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z5776,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2877,(R (R Z7566 u52 52) u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z321 71),Z4339,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,Z5268,Z1341,Z1341⟩,⟨Z2207,Z6178,Z2207,Z2207⟩,⟨(R u126 Z3205 126),(R (R Z7842 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z545,(R Z4904 u84 84),Z545,Z545⟩,⟨(R u65 Z1701 65),(R Z5381 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2391 126),(R Z6829 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3505⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),Z5008,(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨Z1851,Z5660,Z1851,Z1851⟩,⟨Z2626,Z7149,Z2626,Z2626⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4175 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5164 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2059,Z5803,Z2059,Z2059⟩,⟨(R u57 Z2945 57),(R (R Z7665 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4490,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u76 Z1430 76),Z5291,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2242,Z6434,Z2242,Z2242⟩,Z3318⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨Z1744,(R Z5405 u90 90),Z1744,Z1744⟩,⟨(R u112 Z2437 112),Z6893,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3568⟩,⟨⟨Z859,Z5027,Z859,Z859⟩,⟨Z1898,Z5679,Z1898,Z1898⟩,⟨(R Z2664 u116 116),(R (R Z7263 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),Z5054,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5713,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2826,(R Z7398 u80 80),Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4255 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5202 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z5856,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4627,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5325 u90 90),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u112 (R u76 Z2286 76) 112),(R (R Z6694 u52 52) u116 116),(R u112 (R u76 Z2286 76) 112),(R u112 (R u76 Z2286 76) 112)⟩,Z3376⟩,⟨⟨Z683,(R Z4950 u90 90),Z683,Z683⟩,⟨Z1790,Z5460,Z1790,Z1790⟩,⟨(R u57 Z2512 57),(R (R Z6990 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4062,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,(R (R Z5078 u84 84) u90 90),Z1053,Z1053⟩,⟨Z1977,Z5748,Z1977,Z1977⟩,⟨Z2862,Z7495,Z2862,Z2862⟩⟩,⟨⟨Z294,(R Z4300 u90 90),Z294,Z294⟩,⟨Z1235,Z5250,Z1235,Z1235⟩,⟨Z2173,Z5998,Z2173,Z2173⟩,⟨(R u121 Z3058 121),Z7809,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4703,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z5368 u90 90),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨(R Z2342 u125 125),(R Z6764 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3428⟩,⟨⟨(R u7 Z723 7),Z4994,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,Z5496,Z1823,Z1823⟩,⟨Z2556,(R Z7075 u80 80),Z2556,Z2556⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1087 30),(R Z5137 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2018 71),Z5780,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7586 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4354,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),Z5274,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2224,Z6258,Z2224,Z2224⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7851 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4910 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1714,(R Z5386 u90 90),Z1714,Z1714⟩,⟨Z2413,Z6856,Z2413,Z2413⟩,Z3515⟩,⟨⟨(R u1 Z823 1),Z5012,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,Z5666,Z1859,Z1859⟩,⟨(R Z2637 u52 52),Z7158,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3782⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4191 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5182 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 Z2067 112),Z5809,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2949 121),(R (R Z7680 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4506,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1490 93),Z5303,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2256,Z6506,Z2256,Z2256⟩,Z3324⟩,⟨⟨Z629,Z4931,Z629,Z629⟩,⟨Z1752,(R Z5409 u90 90),Z1752,Z1752⟩,⟨Z2441,(R (R Z6915 u52 52) u116 116),Z2441,Z2441⟩,Z3574⟩,⟨⟨Z877,Z5032,Z877,Z877⟩,⟨Z1905,Z5686,Z1905,Z1905⟩,⟨Z2735,(R (R Z7281 u52 52) u116 116),Z2735,Z2735⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z5058 u84 84),Z971,Z971⟩,⟨Z1952,Z5723,Z1952,Z1952⟩,⟨Z2836,(R (R (R Z7421 u52 52) u80 80) u116 116),Z2836,Z2836⟩⟩,⟨⟨Z269,(R Z4271 u90 90),Z269,Z269⟩,⟨Z1195,(R Z5206 u90 90),Z1195,Z1195⟩,⟨(R u121 Z2123 121),Z5861,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),Z7777,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4647,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1586 96),(R Z5354 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2306,Z6713,Z2306,Z2306⟩,Z3384⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4956,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1799,Z5468,Z1799,Z1799⟩,⟨(R u57 Z2521 57),(R (R Z7020 u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1060 93),(R (R Z5083 u84 84) u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1987 7),Z5752,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2866,Z7518,Z2866,Z2866⟩⟩,⟨⟨Z298,(R Z4306 u90 90),Z298,Z298⟩,⟨(R u121 Z1277 121),Z5256,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2185,Z6038,Z2185,Z2185⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7817 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4711,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5372 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2347 u125 125),(R (R (R Z6791 u52 52) u80 80) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3445⟩,⟨⟨(R u71 Z746 71),Z4999,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,Z5502,Z1831,Z1831⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7116 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z5145 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z5784,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7613,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4363,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,Z5279,Z1376,Z1376⟩,⟨Z2233,(R (R (R Z6342 u52 52) u80 80) u116 116),Z2233,Z2233⟩,Z3255⟩,⟨⟨(R u76 Z588 76),(R Z4915 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1724,(R Z5391 u90 90),Z1724,Z1724⟩,⟨(R u112 Z2428 112),Z6864,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3524⟩,⟨⟨(R u65 Z843 65),Z5017,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1868 u116 116),Z5670,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2656,(R (R Z7186 u52 52) u116 116),Z2656,Z2656⟩,Z3787⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4223,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5187 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2072,Z5825,Z2072,Z2072⟩,⟨(R u121 Z2955 121),(R (R Z7703 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4535,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5310,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2271,(R Z6554 u28 28),Z2271,Z2271⟩,Z3337⟩,⟨⟨(R u93 Z644 93),Z4935,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1756,(R Z5413 u90 90),Z1756,Z1756⟩,⟨Z2453,Z6928,Z2453,Z2453⟩,Z3611⟩,⟨⟨Z909,Z5042,Z909,Z909⟩,⟨Z1914,Z5696,Z1914,Z1914⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7292 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5047,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1923,Z5702,Z1923,Z1923⟩,⟨Z2764,(R (R Z7341 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4240,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5192 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2079,Z5833,Z2079,Z2079⟩,⟨(R u121 Z2963 121),(R (R Z7725 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,Z4567,Z387,Z387⟩,⟨Z1571,(R Z5317 u90 90),Z1571,Z1571⟩,⟨(R u76 Z2277 76),(R (R Z6622 u52 52) u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3353⟩,⟨⟨(R u30 Z655 30),(R Z4942 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1761,Z5445,Z1761,Z1761⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z6942 u80 80),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3955,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5068 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1968,Z5741,Z1968,Z1968⟩,⟨Z2854,(R (R (R Z7466 u52 52) u80 80) u116 116),Z2854,Z2854⟩⟩,⟨⟨Z287,(R Z4283 u90 90),Z287,Z287⟩,⟨Z1212,Z5214,Z1212,Z1212⟩,⟨Z2145,Z5866,Z2145,Z2145⟩,⟨(R u121 Z3045 121),Z7798,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z459,Z4687,Z459,Z459⟩,⟨(R u93 Z1592 93),(R Z5360 u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6732,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3412⟩,⟨⟨(R u7 Z710 7),Z4962,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1815,Z5476,Z1815,Z1815⟩,⟨(R u121 Z2541 121),Z7054,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4099,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z5100 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z5767,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2874,(R (R Z7550 u52 52) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z318 71),(R Z4312 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1296,Z5265,Z1296,Z1296⟩,⟨Z2194,(R (R Z6094 u52 52) u116 116),Z2194,Z2194⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7832 u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z529 76),Z4723,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1695 65),(R Z5378 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6812,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3498⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5004,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1846,Z5657,Z1846,Z1846⟩,⟨(R Z2611 u118 118),Z7146,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5155 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2052 u48 48),Z5790,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2939 57),(R (R Z7632 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4478,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1393,Z5288,Z1393,Z1393⟩,⟨Z2239,Z6418,Z2239,Z2239⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u76 Z596 76),(R Z4921 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1735,(R Z5396 u90 90),Z1735,Z1735⟩,⟨(R u112 Z2433 112),(R (R Z6879 u52 52) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3547⟩,⟨⟨(R u65 Z853 65),Z5023,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z5676,Z1893,Z1893⟩,⟨(R Z2661 u116 116),(R (R Z7236 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,Z5051,Z940,Z940⟩,⟨Z1931,Z5706,Z1931,Z1931⟩,⟨(R (R Z2770 u118 118) u125 125),Z7378,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4251,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5198 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),Z5853,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4603,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1578 u32 32),(R Z5322 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u112 (R u76 Z2281 76) 112),Z6658,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,Z3372⟩,⟨⟨Z663,(R Z4947 u90 90),Z663,Z663⟩,⟨Z1773,Z5453,Z1773,Z1773⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z6967,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u29 29),(R (R Z5073 u84 84) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1974 u118 118),Z5745,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2858,(R (R (R Z7488 u52 52) u80 80) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z291,(R Z4294 u90 90),Z291,Z291⟩,⟨Z1224,Z5247,Z1224,Z1224⟩,⟨(R (R Z2161 u46 46) u58 58),Z5872,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),Z7803,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4695,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5364 u90 90),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2334,Z6744,Z2334,Z2334⟩,Z3424⟩,⟨⟨(R u7 Z719 7),Z4991,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z5484,Z1819,Z1819⟩,⟨(R u121 Z2548 121),(R (R Z7066 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4110,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 Z1081 30),(R Z5132 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2012 71),Z5777,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,(R Z7578 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),Z4346,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,Z5269,Z1358,Z1358⟩,⟨Z2210,Z6202,Z2210,Z2210⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R Z7844 u52 52) u116 116),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4905 u84 84) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1703 65),(R Z5382 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2393 126),Z6835,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3506⟩,⟨⟨Z811,Z5009,Z811,Z811⟩,⟨Z1853,Z5661,Z1853,Z1853⟩,⟨Z2632,(R (R Z7150 u52 52) u116 116),Z2632,Z2632⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4183 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R Z5170 u84 84),Z1129,Z1129⟩,⟨(R u112 Z2061 112),Z5804,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2946 57),Z7668,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4492,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5300,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2244,(R (R Z6442 u52 52) u116 116),Z2244,Z2244⟩,Z3319⟩,⟨⟨(R Z620 u29 29),Z4927,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1746,(R Z5406 u90 90),Z1746,Z1746⟩,⟨Z2438,Z6894,Z2438,Z2438⟩,Z3569⟩,⟨⟨Z864,Z5028,Z864,Z864⟩,⟨Z1899,Z5681,Z1899,Z1899⟩,⟨Z2665,(R (R Z7270 u52 52) u116 116),Z2665,Z2665⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z5055,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5714,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2827,(R Z7400 u80 80),Z2827,Z2827⟩⟩,⟨⟨Z247,(R Z4266 u90 90),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z5203 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z5857,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4631,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5326 u90 90),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u112 (R u76 Z2287 76) 112),(R (R Z6702 u52 52) u116 116),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3378⟩,⟨⟨Z687,(R Z4951 u90 90),Z687,Z687⟩,⟨Z1793,Z5462,Z1793,Z1793⟩,⟨(R u57 Z2515 57),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3661⟩⟩,⟨⟨⟨Z35,Z4074,Z35,Z35⟩,⟨(R u93 Z1054 93),(R (R Z5079 u84 84) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1981 7),Z5749,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2863,Z7497,Z2863,Z2863⟩⟩,⟨⟨Z295,(R Z4302 u90 90),Z295,Z295⟩,⟨(R u57 Z1239 57),Z5252,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,Z6002,Z2177,Z2177⟩,⟨(R u121 Z3059 121),(R (R Z7810 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z4704,Z493,Z493⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R Z5369 u90 90),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨(R Z2344 u125 125),(R Z6779 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3430⟩,⟨⟨(R u7 Z725 7),Z4996,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,Z5497,Z1825,Z1825⟩,⟨Z2560,(R (R (R Z7080 u52 52) u80 80) u116 116),Z2560,Z2560⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R Z5138 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z5781,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R (R Z7595 u28 28) u52 52) u116 116),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4355,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1369,Z5275,Z1369,Z1369⟩,⟨Z2226,Z6266,Z2226,Z2226⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u76 Z582 76),(R Z4911 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1715,(R Z5387 u90 90),Z1715,Z1715⟩,⟨Z2415,Z6858,Z2415,Z2415⟩,Z3517⟩,⟨⟨(R u1 Z825 1),Z5013,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1865 u116 116),Z5667,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2638 u52 52),(R (R Z7165 u52 52) u116 116),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3783⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4206,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),(R Z5183 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2068,Z5811,Z2068,Z2068⟩,⟨(R u121 Z2951 121),(R (R Z7683 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4508,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5305,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6514,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3326⟩,⟨⟨Z632,Z4932,Z632,Z632⟩,⟨Z1753,(R Z5410 u90 90),Z1753,Z1753⟩,⟨Z2443,Z6918,Z2443,Z2443⟩,Z3575⟩,⟨⟨Z879,Z5033,Z879,Z879⟩,⟨Z1908,Z5693,Z1908,Z1908⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7285 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R Z5062 u84 84),Z973,Z973⟩,⟨Z1954,Z5730,Z1954,Z1954⟩,⟨Z2839,(R (R (R Z7442 u52 52) u80 80) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z270,(R Z4274 u90 90),Z270,Z270⟩,⟨Z1201,(R Z5207 u90 90),Z1201,Z1201⟩,⟨(R u121 Z2125 121),Z5862,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),(R (R Z7780 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4675,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1588 96),(R Z5355 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2310,Z6715,Z2310,Z2310⟩,Z3385⟩,⟨⟨(R Z703 u94 94),Z4957,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1805,Z5469,Z1805,Z1805⟩,⟨(R u57 Z2522 57),Z7023,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4086,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1062,(R (R Z5084 u84 84) u90 90),Z1062,Z1062⟩,⟨(R u7 Z1990 7),Z5755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2868,(R (R Z7520 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z304 7),(R Z4307 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5257,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2186,Z6046,Z2186,Z2186⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7821 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),Z4714,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5373 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6796 u28 28),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3469⟩,⟨⟨(R u71 Z748 71),Z5000,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,Z5503,Z1833,Z1833⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7126 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4125 u84 84) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z5146 u84 84),Z1105,Z1105⟩,⟨Z2030,Z5785,Z2030,Z2030⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7614,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4367,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1381,Z5280,Z1381,Z1381⟩,⟨Z2234,(R Z6362 u28 28),Z2234,Z2234⟩,Z3256⟩,⟨⟨(R u76 Z592 76),(R Z4917 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1726,(R Z5392 u90 90),Z1726,Z1726⟩,⟨(R u112 Z2429 112),Z6865,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3525⟩,⟨⟨(R u65 Z845 65),Z5018,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1869 u116 116),Z5671,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2657,(R (R (R Z7200 u52 52) u80 80) u116 116),Z2657,Z2657⟩,Z3789⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4231,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1146 7),(R Z5188 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u112 Z2073 112),Z5826,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2956 121),(R (R Z7710 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4543,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5311,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u76 Z2272 76),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3339⟩,⟨⟨Z647,Z4936,Z647,Z647⟩,⟨Z1757,(R Z5414 u90 90),Z1757,Z1757⟩,⟨(R u112 Z2481 112),(R (R Z6930 u52 52) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3613⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5043,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1919,Z5697,Z1919,Z1919⟩,⟨(R Z2745 u61 61),(R Z7293 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5048,Z917,Z917⟩,⟨Z1924,Z5703,Z1924,Z1924⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R (R Z7360 u28 28) u52 52) u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4243,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5193 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z5834,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7728 u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4571,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1572,(R Z5318 u90 90),Z1572,Z1572⟩,⟨(R u76 Z2278 76),Z6634,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3355⟩,⟨⟨Z657,(R Z4943 u90 90),Z657,Z657⟩,⟨Z1762,Z5448,Z1762,Z1762⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R Z6957 u52 52) u116 116),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4049 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5070 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1971 u118 118),Z5742,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2855,(R (R (R Z7472 u52 52) u80 80) u116 116),Z2855,Z2855⟩⟩,⟨⟨Z288,(R Z4284 u90 90),Z288,Z288⟩,⟨(R u96 Z1217 96),Z5218,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2151,Z5868,Z2151,Z2151⟩,⟨(R u121 Z3046 121),Z7799,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z460,Z4688,Z460,Z460⟩,⟨(R u93 Z1594 93),(R Z5361 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2321 u61 61),(R Z6733 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3413⟩,⟨⟨(R u7 Z713 7),Z4963,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1816,Z5477,Z1816,Z1816⟩,⟨(R u121 Z2542 121),Z7055,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4103,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z5127 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z5774,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2875,(R (R Z7555 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z319 71),Z4322,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u30 Z1305 30),Z5266,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2196,(R Z6130 u28 28),Z2196,Z2196⟩,⟨(R Z3120 u128 128),(R (R Z7835 u52 52) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z535,Z4730,Z535,Z535⟩,⟨(R u65 Z1698 65),(R Z5379 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6814,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3500⟩,⟨⟨(R (R (R Z781 u12 12) u32 32) u48 48),Z5006,(R (R (R Z781 u12 12) u32 32) u48 48),(R (R (R Z781 u12 12) u32 32) u48 48)⟩,⟨Z1848,Z5658,Z1848,Z1848⟩,⟨(R (R Z2612 u116 116) u118 118),Z7147,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4145 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5156 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2053,Z5791,Z2053,Z2053⟩,⟨(R u57 Z2940 57),Z7636,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4479,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5289,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2240,Z6422,Z2240,Z2240⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4922,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1740,(R Z5403 u90 90),Z1740,Z1740⟩,⟨(R u112 Z2434 112),Z6887,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3550⟩,⟨⟨(R u65 Z854 65),Z5025,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,Z5677,Z1894,Z1894⟩,⟨(R Z2662 u116 116),(R (R Z7246 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,Z5052,Z958,Z958⟩,⟨Z1937,Z5707,Z1937,Z1937⟩,⟨(R Z2771 u125 125),(R (R Z7381 u52 52) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4252,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5199 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),Z5854,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3018,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),Z4607,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5323 u90 90),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u76 Z2283 76),(R (R Z6666 u52 52) u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3373⟩,⟨⟨(R u30 Z664 30),(R Z4948 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1787,Z5454,Z1787,Z1787⟩,⟨Z2507,(R (R Z6969 u52 52) u116 116),Z2507,Z2507⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5076 u84 84) u90 90),Z1046,Z1046⟩,⟨(R Z1975 u118 118),Z5746,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2859,(R Z7491 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z292,(R Z4295 u90 90),Z292,Z292⟩,⟨(R u96 Z1228 96),Z5248,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5974,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3056 121),(R (R Z7806 u52 52) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4699,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5365 u90 90),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2336,(R (R Z6746 u52 52) u116 116),Z2336,Z2336⟩,Z3425⟩,⟨⟨(R u7 Z720 7),Z4992,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,Z5486,Z1820,Z1820⟩,⟨(R u121 Z2550 121),(R Z7068 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4111,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z5135 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z5778,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z7582,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z324 71),Z4347,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),Z5271,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2213,(R (R Z6226 u52 52) u116 116),Z2213,Z2213⟩,⟨Z3211,(R (R Z7848 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z575 76),(R Z4906 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1704 65),(R Z5384 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2394 126),(R (R Z6837 u52 52) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3510⟩,⟨⟨(R u1 Z814 1),Z5010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1855,Z5662,Z1855,Z1855⟩,⟨(R Z2634 u52 52),Z7154,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5180 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2062,Z5805,Z2062,Z2062⟩,⟨(R u57 Z2947 57),(R (R Z7671 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4495,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1484 93),Z5301,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2245,(R (R Z6486 u52 52) u116 116),Z2245,Z2245⟩,Z3321⟩,⟨⟨Z621,Z4928,Z621,Z621⟩,⟨Z1749,(R Z5407 u90 90),Z1749,Z1749⟩,⟨Z2439,Z6895,Z2439,Z2439⟩,Z3570⟩,⟨⟨Z868,Z5030,Z868,Z868⟩,⟨Z1902,Z5683,Z1902,Z1902⟩,⟨Z2719,Z7273,Z2719,Z2719⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),Z5056,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5715,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2830,(R (R (R Z7409 u52 52) u80 80) u116 116),Z2830,Z2830⟩⟩,⟨⟨Z267,(R Z4267 u90 90),Z267,Z267⟩,⟨Z1182,(R Z5204 u90 90),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5858,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4635,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1584 96),(R Z5352 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u76 Z2288 76),Z6706,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3380⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4954,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1796,Z5463,Z1796,Z1796⟩,⟨(R u57 Z2516 57),(R (R Z7007 u52 52) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4076,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1056,(R (R Z5080 u84 84) u90 90),Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z5750,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2864,(R (R Z7499 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨Z296,(R Z4303 u90 90),Z296,Z296⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5254,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2180,Z6014,Z2180,Z2180⟩,⟨(R u121 Z3060 121),(R (R Z7813 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4707,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1659,(R Z5370 u90 90),Z1659,Z1659⟩,⟨(R Z2345 u125 125),(R Z6780 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3441⟩,⟨⟨(R u71 Z742 71),Z4997,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,Z5498,Z1827,Z1827⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7093 u52 52) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4118,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1093 30),(R Z5142 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2021 71),Z5782,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7605,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4356,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,Z5276,Z1372,Z1372⟩,⟨Z2228,Z6270,Z2228,Z2228⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u76 Z586 76),(R Z4912 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1717,(R Z5388 u90 90),Z1717,Z1717⟩,⟨(R Z2426 u48 48),Z6859,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3519⟩,⟨⟨(R u1 Z827 1),Z5015,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1866,Z5668,Z1866,Z1866⟩,⟨Z2652,(R (R Z7168 u52 52) u116 116),Z2652,Z2652⟩,Z3784⟩⟩,⟨⟨⟨Z164,Z4213,Z164,Z164⟩,⟨(R u7 Z1141 7),(R Z5184 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u112 Z2070 112),Z5812,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2952 121),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4510,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5308,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u112 Z2269 112),Z6518,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3333⟩,⟨⟨(R u93 Z635 93),Z4933,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1754,(R Z5411 u90 90),Z1754,Z1754⟩,⟨Z2444,Z6919,Z2444,Z2444⟩,Z3579⟩,⟨⟨Z882,Z5034,Z882,Z882⟩,⟨Z1909,Z5694,Z1909,Z1909⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7288 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R Z5063 u84 84),Z976,Z976⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨Z2842,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),Z2842,Z2842⟩⟩,⟨⟨Z271,(R Z4275 u90 90),Z271,Z271⟩,⟨(R Z1203 u32 32),Z5210,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),Z5863,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),(R (R Z7785 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,Z4679,Z436,Z436⟩,⟨(R u96 Z1589 96),(R Z5357 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6716 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3386⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4958,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1808,Z5471,Z1808,Z1808⟩,⟨(R u57 Z2525 57),(R (R Z7032 u52 52) u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4089,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1064 93),(R (R Z5085 u84 84) u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1992 7),Z5759,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2869,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z305 7),(R Z4308 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5258,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2187,Z6050,Z2187,Z2187⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7823,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4715,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1689 65),(R Z5374 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2380 126),Z6802,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3470⟩,⟨⟨(R u71 Z749 71),Z5001,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1836,Z5504,Z1836,Z1836⟩,⟨Z2596,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2596,Z2596⟩,Z3737⟩⟩,⟨⟨⟨Z88,(R (R Z4126 u84 84) u90 90),Z88,Z88⟩,⟨Z1108,(R Z5147 u84 84),Z1108,Z1108⟩,⟨Z2033,Z5786,Z2033,Z2033⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z7616 u52 52) u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4470,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨Z2236,Z6370,Z2236,Z2236⟩,Z3257⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4918 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1729,(R Z5393 u90 90),Z1729,Z1729⟩,⟨(R u112 Z2430 112),(R (R Z6867 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3528⟩,⟨⟨(R u65 Z847 65),Z5019,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1870 u116 116),Z5672,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2658,(R (R Z7213 u52 52) u116 116),Z2658,Z2658⟩,Z3801⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4235,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1148 7),(R Z5189 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u112 Z2074 112),Z5827,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u121 Z2957 121),Z7713,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4548,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5312,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u112 Z2273 112),(R (R Z6594 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3341⟩,⟨⟨Z652,(R Z4937 u90 90),Z652,Z652⟩,⟨Z1758,(R Z5415 u90 90),Z1758,Z1758⟩,⟨(R u112 Z2482 112),(R Z6932 u80 80),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3620⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5044,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1920,Z5699,Z1920,Z1920⟩,⟨Z2757,(R Z7294 u80 80),Z2757,Z2757⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,Z5049,Z926,Z926⟩,⟨Z1925,Z5704,Z1925,Z1925⟩,⟨(R (R Z2767 u118 118) u125 125),Z7370,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4247,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5196 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z5835,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7732 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4578,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5319 u90 90),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u112 Z2279 112),Z6638,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3357⟩,⟨⟨(R u30 Z658 30),(R Z4944 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1763,Z5450,Z1763,Z1763⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6960,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4050 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5071 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1972,Z5743,Z1972,Z1972⟩,⟨Z2856,(R Z7479 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z289,(R Z4290 u90 90),Z289,Z289⟩,⟨(R u96 Z1222 96),Z5220,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5869,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),(R (R Z7801 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4691,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u93 Z1595 93),(R Z5362 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2330,Z6740,Z2330,Z2330⟩,Z3415⟩,⟨⟨(R u7 Z714 7),Z4964,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1817,Z5479,Z1817,Z1817⟩,⟨(R u121 Z2544 121),Z7057,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4106,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1078 30),(R Z5128 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2007 71),Z5775,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2876,(R (R Z7559 u52 52) u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z320 71),Z4335,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5267,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2198,(R (R Z6162 u52 52) u116 116),Z2198,Z2198⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z7838 u52 52) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z538,Z4731,Z538,Z538⟩,⟨(R u65 Z1700 65),(R Z5380 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R (R Z6816 u52 52) u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3501⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),Z5007,(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨Z1849,Z5659,Z1849,Z1849⟩,⟨Z2613,Z7148,Z2613,Z2613⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4147 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5163 u84 84),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u112 Z2058 112),Z5794,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2941 57),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4480,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1427 96),Z5290,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2241,Z6430,Z2241,Z2241⟩,Z3317⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4925,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1741,(R Z5404 u90 90),Z1741,Z1741⟩,⟨(R u112 Z2435 112),Z6888,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3564⟩,⟨⟨(R u65 Z856 65),Z5026,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5678,Z1897,Z1897⟩,⟨(R Z2663 u116 116),(R (R (R Z7255 u28 28) u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),Z5053,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5712,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2825,(R (R Z7393 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5200 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),Z5855,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3019 57),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4610,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5324 u90 90),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u112 Z2285 112),(R (R Z6682 u52 52) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3375⟩,⟨⟨(R u30 Z669 30),(R Z4949 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1788,Z5458,Z1788,Z1788⟩,⟨(R u57 Z2509 57),Z6987,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4059 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1051 93),(R (R Z5077 u84 84) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1976 u118 118),Z5747,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2860,Z7494,Z2860,Z2860⟩⟩,⟨⟨Z293,(R Z4298 u90 90),Z293,Z293⟩,⟨(R Z1231 u84 84),Z5249,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2171,Z5986,Z2171,Z2171⟩,⟨(R u121 Z3057 121),Z7808,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4702,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z5367 u90 90),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2339,(R (R Z6762 u52 52) u116 116),Z2339,Z2339⟩,Z3427⟩,⟨⟨(R u7 Z722 7),Z4993,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z5487,Z1822,Z1822⟩,⟨(R u121 Z2551 121),(R Z7069 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1084 30),(R Z5136 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2016 71),Z5779,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7584,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4352,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),Z5273,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2220,Z6246,Z2220,Z2220⟩,⟨Z3231,(R (R Z7849 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z580 76),(R Z4909 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1712,(R Z5385 u90 90),Z1712,Z1712⟩,⟨Z2401,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2401,Z2401⟩,Z3512⟩,⟨⟨(R u1 Z817 1),Z5011,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1857,Z5663,Z1857,Z1857⟩,⟨(R Z2635 u52 52),(R (R Z7156 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩⟩,⟨⟨⟨Z141,(R Z4189 u90 90),Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z5181 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u112 Z2064 112),Z5806,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7676 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4504,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1487 93),Z5302,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2250,Z6502,Z2250,Z2250⟩,Z3323⟩,⟨⟨(R u93 Z628 93),Z4929,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1750,(R Z5408 u90 90),Z1750,Z1750⟩,⟨Z2440,Z6896,Z2440,Z2440⟩,Z3572⟩,⟨⟨Z875,Z5031,Z875,Z875⟩,⟨Z1903,Z5685,Z1903,Z1903⟩,⟨Z2732,(R (R Z7276 u52 52) u116 116),Z2732,Z2732⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R (R Z5057 u84 84) u90 90),Z969,Z969⟩,⟨Z1951,Z5716,Z1951,Z1951⟩,⟨Z2831,(R Z7412 u80 80),Z2831,Z2831⟩⟩,⟨⟨Z268,(R Z4268 u90 90),Z268,Z268⟩,⟨Z1189,(R Z5205 u90 90),Z1189,Z1189⟩,⟨(R u121 Z2121 121),Z5859,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4644,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1585 96),(R Z5353 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2295,(R (R Z6710 u52 52) u116 116),Z2295,Z2295⟩,Z3382⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4955,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1797,Z5467,Z1797,Z1797⟩,⟨(R u57 Z2518 57),Z7017,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4079,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1058 93),(R (R Z5082 u84 84) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1986 7),Z5751,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2865,(R Z7512 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z297,(R Z4304 u90 90),Z297,Z297⟩,⟨(R u121 Z1276 121),Z5255,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2183,(R (R Z6022 u52 52) u116 116),Z2183,Z2183⟩,⟨Z3071,(R (R Z7815 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z515 u12 12),Z4708,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5371 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2346 u125 125),(R Z6782 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3443⟩,⟨⟨(R u71 Z745 71),Z4998,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,Z5501,Z1829,Z1829⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7105 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4119,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1099 u54 54),(R Z5144 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2022 71),Z5783,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,(R (R Z7610 u52 52) u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z329 71),Z4362,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1375,Z5277,Z1375,Z1375⟩,⟨Z2232,(R (R Z6286 u52 52) u116 116),Z2232,Z2232⟩,Z3254⟩,⟨⟨(R u76 Z587 76),(R Z4913 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1723,(R Z5389 u90 90),Z1723,Z1723⟩,⟨Z2427,(R (R Z6861 u52 52) u116 116),Z2427,Z2427⟩,Z3521⟩,⟨⟨(R u65 Z840 65),Z5016,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1867 u116 116),Z5669,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2655,(R (R Z7172 u52 52) u116 116),Z2655,Z2655⟩,Z3786⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4215,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5185 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u112 Z2071 112),Z5816,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2953 121),Z7698,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4512,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5309,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2270,(R (R Z6526 u52 52) u116 116),Z2270,Z2270⟩,Z3335⟩,⟨⟨(R u93 Z641 93),Z4934,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1755,(R Z5412 u90 90),Z1755,Z1755⟩,⟨Z2446,Z6925,Z2446,Z2446⟩,Z3606⟩,⟨⟨Z897,Z5035,Z897,Z897⟩,⟨Z1911,Z5695,Z1911,Z1911⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7290 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R Z5065 u84 84),Z982,Z982⟩,⟨Z1959,Z5739,Z1959,Z1959⟩,⟨Z2852,(R (R (R Z7459 u52 52) u80 80) u116 116),Z2852,Z2852⟩⟩,⟨⟨Z285,(R Z4278 u90 90),Z285,Z285⟩,⟨(R Z1206 u32 32),Z5211,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2128 121),Z5864,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R (R Z7789 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,Z4683,Z440,Z440⟩,⟨(R u93 Z1590 93),(R Z5358 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6726,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3388⟩,⟨⟨Z705,Z4960,Z705,Z705⟩,⟨Z1813,Z5472,Z1813,Z1813⟩,⟨(R u121 Z2535 121),Z7045,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4092,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1067 93),(R (R Z5086 u84 84) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1993 7),Z5760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2872,(R (R Z7537 u52 52) u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z316 7),(R Z4310 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1293 30),Z5262,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2188,Z6058,Z2188,Z2188⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7825 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),Z4719,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1692 65),(R Z5376 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2382 126),(R (R Z6804 u52 52) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3471⟩,⟨⟨(R u71 Z751 71),Z5002,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1839 u52 52),Z5505,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7143 u52 52) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5148 u84 84),Z1114,Z1114⟩,⟨Z2042,Z5787,Z2042,Z2042⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z7630 u52 52) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4474,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1390,Z5286,Z1390,Z1390⟩,⟨Z2237,Z6374,Z2237,Z2237⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4919 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1732,(R Z5394 u90 90),Z1732,Z1732⟩,⟨(R u112 Z2431 112),Z6874,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3545⟩,⟨⟨(R u65 Z849 65),Z5020,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5674,Z1871,Z1871⟩,⟨Z2659,Z7220,Z2659,Z2659⟩,Z3803⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4236,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),(R Z5190 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2075,Z5830,Z2075,Z2075⟩,⟨(R u121 Z2961 121),(R (R Z7716 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4554,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5315 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6602,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,Z3351⟩,⟨⟨Z653,(R Z4940 u90 90),Z653,Z653⟩,⟨Z1759,(R Z5416 u90 90),Z1759,Z1759⟩,⟨(R u112 Z2485 112),(R Z6933 u80 80),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3635⟩,⟨⟨(R Z913 u84 84),Z5045,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1921,Z5700,Z1921,Z1921⟩,⟨Z2758,(R Z7300 u80 80),Z2758,Z2758⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27442 ok27442)
