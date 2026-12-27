import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s40414 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 16844718116) (lf 90117)) (node (lf 2617548835) (lf 819738703118647320) (lf 7453178242589612261398) (lf 2617548835)) (node (lf 5436448781) (lf 900818889976905780) (lf 5436448781) (lf 5436448781)) (node (lf 132507192058031) (lf 125351037141068) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81000833945388945089052676) (lf 1008900883591462956) (lf 1130525565012131902) (lf 81000833945388945089052676)) (node (lf 11216124835161333661712) (lf 810733699934355484) (lf 7674701306558673305632) (lf 11216124835161333661712)) (node (lf 981902380672499858) (lf 1008906378532192310) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056429) (lf 126452293746772) (lf 2056429) (lf 2056429))) (node (node (lf 29139004465171) (lf 105558753935371) (lf 1071939182068416520) (lf 29139004465171)) (node (lf 12685058205) (lf 1008892086491807772) (lf 8191291226307494019142) (lf 12685058205)) (node (lf 1826911) (lf 128649974612026) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 134701583253512) (lf 3490073) (lf 3490073))) (node (node (lf 85232590957989897410068490) (lf 119856096591962) (lf 7231790286609372577804) (lf 85232590957989897410068490)) (node (lf 1026930679425286276) (lf 963864884029325356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808136231) (lf 105561170018368) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 1130534358286712852) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597573) (lf 105562176487435) (lf 138000118136870) (lf 1597573)) (node (lf 10773132750418740527108) (lf 8412580072309605793816) (lf 82466593619990) (lf 10773132750418740527108)) (node (lf 16040730831) (lf 1053941275965423668) (lf 16040730831) (lf 16040730831)) (node (lf 16175194321) (lf 119854821228620) (lf 16175194321) (lf 16175194321))) (node (node (lf 1187979) (lf 98965375320116) (lf 1130525565549002822) (lf 1187979)) (node (lf 819754100241744018) (lf 8855256896282189807644) (lf 909835981346619428) (lf 819754100241744018)) (node (lf 14430134423) (lf 8412679167994082541622) (lf 14430134423) (lf 14430134423)) (node (lf 17248821441) (lf 8855464095949909688410) (lf 17248821441) (lf 17248821441))) (node (node (lf 702645114753925252) (lf 1053952273028038728) (lf 3221520392) (lf 702645114753925252)) (node (lf 106115691372719) (lf 8043591158634331406380) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269373654) (lf 1035947767908483130) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309861) (lf 134706147213320) (lf 3309861) (lf 3309861))) (node (node (lf 88521223397525) (lf 126452293746699) (lf 7305604284502109274124) (lf 88521223397525)) (node (lf 127008023109831) (lf 8855446056262632734764) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974503) (lf 1008911877701107776) (lf 1974503) (lf 1974503)) (node (lf 3211601) (lf 1130512368188047382) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630618117) (lf 83567984181255) (lf 134701583302698) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 83571340050456) (lf 8191237156723686408214) (lf 10994736881380117200906)) (node (lf 62128917192777) (lf 1080962875072053300) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023635) (lf 1080992560946430028) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 1008906378532012039) (lf 693631310173929480) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 8265006121918684200988) (lf 999910174259494950) (lf 11437512784544503578662)) (node (lf 15034138824) (lf 8634112154473037873206) (lf 15034138824) (lf 15034138824)) (node (lf 3482023) (lf 123153759010912) (lf 3482023) (lf 3482023))) (node (node (lf 118207768879251) (lf 131950455947340) (lf 108856349163528) (lf 118207768879251)) (node (lf 1597507) (lf 900814488306401324) (lf 1597507) (lf 1597507)) (node (lf 1153045214564843680) (lf 126451891093562) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260721) (lf 1130507969470382092) (lf 3260721) (lf 3260721))) (node (node (lf 4228128799) (lf 702645110390882328) (lf 7231799298206673846292) (lf 4228128799)) (node (lf 13490512069) (lf 94566456688684) (lf 13490512069) (lf 13490512069)) (node (lf 130307900137643) (lf 105561572966464) (lf 130307900137643) (lf 130307900137643)) (node (lf 3318163) (lf 1130507970409906202) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 900805696441352220) (lf 138001997414448) (lf 40133852274697)) (node (lf 129754989961386) (lf 8634112137980363456536) (lf 7453376403172240179226) (lf 129754989961386)) (node (lf 8855446076609906933904) (lf 864791189650931766) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523800663) (lf 119854821228628) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570224147) (lf 5637619723) (lf 855765297221763080) (lf 5570224147)) (node (lf 1581237) (lf 85769960652828) (lf 999907975236206640) (lf 1581237)) (node (lf 1126021967331868874) (lf 1026926274868150330) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162383) (lf 128651317149802) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929301) (lf 131948912214023) (lf 909835981346619400) (lf 88520954929301)) (node (lf 8338874188302428700867) (lf 8855301941074556616748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 963875879145537600) (lf 15772442787) (lf 15772442787)) (node (lf 3522875) (lf 134700106825748) (lf 3522875) (lf 3522875))) (node (node (lf 87046200935750735069642768) (lf 774702706844860440) (lf 936830091722620948) (lf 87046200935750735069642768)) (node (lf 99740291233317385788735498) (lf 1053941275965210676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1080973869248577608) (lf 1957999) (lf 1957999)) (node (lf 3244399) (lf 1103489671583268896) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 138001863180324) (lf 548871)) (node (lf 3422871587) (lf 83567984459800) (lf 720658406301761558) (lf 3422871587)) (node (lf 5436465223) (lf 1008905279020564532) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913796782) (lf 8053751884) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95118293082253) (lf 1053936877918584843) (lf 1103492972534120516) (lf 95118293082253)) (node (lf 3959857203) (lf 8412526031313100505116) (lf 8191237162221244547104) (lf 3959857203)) (node (lf 1531270608053633044) (lf 1080963973643862070) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105533) (lf 131949449314388) (lf 2105533) (lf 2105533))) (node (node (lf 29138736029701) (lf 1053947873035026443) (lf 936833390257324040) (lf 29138736029701)) (node (lf 35738356244535) (lf 8855473069064303984668) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701903) (lf 119852807913530) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 134702925594632) (lf 3244315) (lf 3244315))) (node (node (lf 981870491076804746) (lf 1035951068658057312) (lf 8191020978444014092300) (lf 981870491076804746)) (node (lf 56629748359235) (lf 1053936877918912556) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400238163494748198) (lf 8855401031261475225664) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342663) (lf 134700241027094) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 117656804573195) (lf 138001460477990) (lf 1204363)) (node (lf 10773348927599370608644) (lf 900803493458673688) (lf 999881586956877846) (lf 10773348927599370608644)) (node (lf 14966972615) (lf 8412679166894570913844) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 1053965465221333068) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 1035926879402246196) (lf 1130517869235929162) (lf 1433739)) (node (lf 169328347856916) (lf 85767544586268) (lf 104457765781542) (lf 169328347856916)) (node (lf 16577650887) (lf 8412697182392592056374) (lf 16577650887) (lf 16577650887)) (node (lf 3195139) (lf 1035947769519194202) (lf 3195139) (lf 3195139))) (node (node (lf 810733705035423876) (lf 5637767175) (lf 3221536776) (lf 810733705035423876)) (node (lf 105565935550638) (lf 810742498980167724) (lf 105565935550638) (lf 105565935550638)) (node (lf 1843297) (lf 1026943867054456890) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 1103464381473275916) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186381) (lf 128651921178730) (lf 882782497342275596) (lf 103914386186381)) (node (lf 8486466157489772093574) (lf 8855464070661142249516) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1974473) (lf 8855464081656258527296) (lf 1974473) (lf 1974473)) (node (lf 3277139) (lf 1103503964563554326) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10000375941) (lf 963853892201398296) (lf 1103490771766001706) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1035911484024717336) (lf 8191246163922941165590) (lf 8633859947400709554314)) (node (lf 101553901283135817486237712) (lf 100061195747382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056371) (lf 131949851967564) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 1035927976698888199) (lf 765688905285599240) (lf 5436219409)) (node (lf 12819292339) (lf 864776898415689756) (lf 7305793452179133595690) (lf 12819292339)) (node (lf 15034024088) (lf 8855491097756464660534) (lf 15034024088) (lf 15034024088)) (node (lf 3178761) (lf 1053967665586847844) (lf 3178761) (lf 3178761))) (node (node (lf 7896026202252887867526) (lf 9329115212) (lf 130849266073608) (lf 7896026202252887867526)) (node (lf 5033746499) (lf 1008900880973905964) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 131949449314362) (lf 6778806339) (lf 6778806339)) (node (lf 3391797) (lf 1103496267310956556) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 8855139800492854706200) (lf 720657306790133780) (lf 6375596059)) (node (lf 14027399365) (lf 8043600170231632674868) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234498250) (lf 1026930672914759752) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3391845) (lf 1130517866014703642) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205143287027277830) (lf 85767544340491) (lf 138002668585008) (lf 9740205143287027277830)) (node (lf 129754989961356) (lf 1080947481506611224) (lf 87964151758880) (lf 129754989961356)) (node (lf 6107603027) (lf 8412580088802280210486) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 1053965465221333076) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 123151745236999) (lf 936830091722391560) (lf 10403094675)) (node (lf 105565331554456) (lf 1026906483659014172) (lf 7453376422963449479230) (lf 105565331554456)) (node (lf 9224371956382669815962) (lf 105561169854522) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 134700106678280) (lf 3293455) (lf 3293455))) (node (node (lf 10805780631) (lf 8053751819) (lf 1071967769371164680) (lf 10805780631)) (node (lf 55531042021443) (lf 900814489111822380) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603336999258325028) (lf 1035933474257207360) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 137998641790996) (lf 3309887) (lf 3309887))) (node (node (lf 123705863938201) (lf 8043591147639215128600) (lf 7305793440084505690132) (lf 123705863938201)) (node (lf 981897982089117834) (lf 864790089602433076) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826572574823) (lf 8634058121173113978952) (lf 69826572574823) (lf 69826572574823)) (node (lf 3342703) (lf 1130514567882424352) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 138002265882660) (lf 286739)) (node (lf 15235113123) (lf 1053925882802421784) (lf 7305631311597431685142) (lf 15235113123)) (node (lf 6375989323) (lf 1080962874132234292) (lf 6375989323) (lf 6375989323)) (node (lf 1076488969238724782) (lf 1053959967663112268) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 774698310208405636) (lf 94567329153068) (lf 1130525565414785092) (lf 774698310208405636)) (node (lf 3691405331) (lf 810733703289798684) (lf 8191246169420499304480) (lf 3691405331)) (node (lf 65427317907527) (lf 981884780365381686) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153058959936815292) (lf 8486529212276024311894) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 46732801122309) (lf 109960223096904) (lf 855771894291628040) (lf 46732801122309)) (node (lf 69823350956087) (lf 1080949680529866780) (lf 69823350956087) (lf 69823350956087)) (node (lf 105784551419033653416149022) (lf 128649974677562) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178785) (lf 134703462531080) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 123153356161035) (lf 675616912469835788) (lf 18143888236557)) (node (lf 56630687948871) (lf 8265105209906579554348) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 8486484164185122619456) (lf 16040911047) (lf 16040911047)) (node (lf 3490121) (lf 1103475377260806166) (lf 3490121) (lf 3490121)))) (node (node (node (lf 7158066364012550996100) (lf 702645113813434392) (lf 134703730999334) (lf 7158066364012550996100)) (node (lf 1324114369164140550) (lf 83568521478168) (lf 936831191234248726) (lf 1324114369164140550)) (node (lf 1712209) (lf 8855419039062914973748) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 1035953265466703948) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695919) (lf 864791188308672523) (lf 1130534361910591562) (lf 1695919)) (node (lf 12148170901) (lf 1035913683047759900) (lf 936853181466918950) (lf 12148170901)) (node (lf 122609976533143) (lf 8412724203990356328502) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 1080983765390327898) (lf 3260675) (lf 3260675))) (node (node (lf 30238650343447) (lf 119852807847943) (lf 111055640772616) (lf 30238650343447)) (node (lf 175926223028272) (lf 819749695282135084) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321425) (lf 123153758814266) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 134699569938444) (lf 3195179) (lf 3195179))) (node (node (lf 103914386137229) (lf 131949449314315) (lf 882782497342357516) (lf 103914386137229)) (node (lf 40136939708425) (lf 8855473077860397006892) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830516477995) (lf 8855473088855513284672) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359063) (lf 1130491477735243802) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 1035911486239457304) (lf 1103503965905731626) (lf 1105927)) (node (lf 1417261) (lf 83571340115992) (lf 7305631313796454940698) (lf 1417261)) (node (lf 123709085573321) (lf 1026920777309962294) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056518695862450) (lf 1053959967663112276) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 114359947894924) (lf 1080963973643681799) (lf 936825693675814920) (lf 114359947894924)) (node (lf 16577388695) (lf 900805695434719260) (lf 891817184522125360) (lf 16577388695)) (node (lf 6107586635) (lf 1080963974583681078) (lf 6107586635) (lf 6107586635)) (node (lf 3293449) (lf 8855491124144743727206) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768341) (lf 119856096297044) (lf 936853181466918920) (lf 18143619768341)) (node (lf 13624713411) (lf 94566053527596) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 900825484228100160) (lf 7181459523) (lf 7181459523)) (node (lf 3359031) (lf 1103512759985618956) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 6715389545532692463640) (lf 7305631310497920057364) (lf 1318945)) (node (lf 1663051) (lf 864790088797077556) (lf 1663051) (lf 1663051)) (node (lf 9224444022773874507946) (lf 109959216463944) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3359079) (lf 137999446999072) (lf 3359079) (lf 3359079)))) (node (node (node (lf 614411) (lf 94561892663303) (lf 138004682096688) (lf 614411)) (node (lf 130854635823274) (lf 6715389547731715719196) (lf 936836688792305696) (lf 130854635823274)) (node (lf 5839151171) (lf 864791192066850870) (lf 5839151171) (lf 5839151171)) (node (lf 135805122822326) (lf 1035953265466703956) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14161207443) (lf 128649974464523) (lf 720658405899026440) (lf 14161207443)) (node (lf 1414164371814629402) (lf 85769960718364) (lf 8191291221909447508030) (lf 1414164371814629402)) (node (lf 745501) (lf 1080973869248479290) (lf 745501) (lf 745501)) (node (lf 3277077) (lf 134700509380616) (lf 3277077) (lf 3277077))) (node (node (lf 1319065) (lf 1035945568885194763) (lf 5534689831825006821388) (lf 1319065)) (node (lf 55531042086981) (lf 94563637755948) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789637) (lf 105561572606016) (lf 15369789637) (lf 15369789637)) (node (lf 3440961) (lf 1103490770289606676) (lf 3440961) (lf 3440961))) (node (node (lf 123705863905425) (lf 810731503863889944) (lf 7674737328758622568468) (lf 123705863905425)) (node (lf 8634058124478159274122) (lf 8486367063997741006900) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324303) (lf 1026930674659786824) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457393) (lf 1130525562998865952) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 138003608223780) (lf 1106053)) (node (lf 55528894275619) (lf 7379562404179991855128) (lf 82465922514966) (lf 55528894275619)) (node (lf 7449862223) (lf 981883680853753908) (lf 7449862223) (lf 7449862223)) (node (lf 202317723713584) (lf 1026940568519524428) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 647185) (lf 98961147199499) (lf 1130514570432561222) (lf 647185)) (node (lf 12148170915) (lf 819740899725983772) (lf 891817184522125348) (lf 12148170915)) (node (lf 12618104422856248672278) (lf 1053942375477051446) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1720444884563509310) (lf 1080981566769725526) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 86321931657349) (lf 963880280480464968) (lf 936836688792256520) (lf 86321931657349)) (node (lf 69823216705567) (lf 7084360466799689891884) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025195735) (lf 981902372551442490) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178789) (lf 134704133701640) (lf 3178789) (lf 3178789))) (node (node (lf 1946378253) (lf 1053968763756265483) (lf 7453160222693544607756) (lf 1946378253)) (node (lf 98531217821735768226848774) (lf 8634058105779951190060) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846534) (lf 981890280339488832) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260747) (lf 1130507970141470742) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483101701) (lf 810731505138958360) (lf 134705073340454) (lf 2483101701)) (node (lf 58827831861283) (lf 1035911484024651800) (lf 8191210135125922136086) (lf 58827831861283)) (node (lf 62127843434569) (lf 1026919679543509044) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007251) (lf 1053968763756265548) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 100060658843659) (lf 1103512765488545886) (lf 2214731789)) (node (lf 30239992635415) (lf 864776895462899740) (lf 999906875724562470) (lf 30239992635415)) (node (lf 15101255881) (lf 8486529194683838267446) (lf 15101255881) (lf 15101255881)) (node (lf 3326211) (lf 1026943868799320160) (lf 3326211) (lf 3326211))) (node (node (lf 84022336846697872777953286) (lf 125353386082380) (lf 882798990016725000) (lf 84022336846697872777953286)) (node (lf 12953575585) (lf 8855256905078282829868) (lf 12953575585) (lf 12953575585)) (node (lf 17248821457) (lf 125352379449402) (lf 17248821457) (lf 17248821457)) (node (lf 3391789) (lf 1130496974353940492) (lf 3391789) (lf 3391789))) (node (node (lf 846763051944411276) (lf 6346382606463792283672) (lf 7674737324360576057356) (lf 846763051944411276)) (node (lf 1477224663142154248) (lf 1053936878858616876) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1630361895557480490) (lf 1053947873974894656) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3162463) (lf 137999044362266) (lf 3162463) (lf 3162463)))) (node (node (node (lf 581639) (lf 83570936971275) (lf 138001460478000) (lf 581639)) (node (lf 26941055082509) (lf 8634103130781108699160) (lf 7674701303260138422298) (lf 26941055082509)) (node (lf 132506252353681) (lf 100063611666486) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 1026940568519524436) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 9060319290) (lf 720657306387382280) (lf 3422724115)) (node (lf 12282405017) (lf 1026906483658948636) (lf 936856480001851440) (lf 12282405017)) (node (lf 52232909840411) (lf 105558753935418) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 1080990362862747750) (lf 3244301) (lf 3244301))) (node (node (lf 1261025489527685140) (lf 125353386082388) (lf 909834881834975240) (lf 1261025489527685140)) (node (lf 14161600707) (lf 864785692092792876) (lf 14161600707) (lf 14161600707)) (node (lf 15772475619) (lf 8855337980866691924032) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 1130488178797658132) (lf 3359035) (lf 3359035))) (node (node (lf 53328528777233) (lf 774702704428941336) (lf 891794094777745428) (lf 53328528777233)) (node (lf 58829979639883) (lf 981883680853540916) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 1008916274136907848) (lf 16175177957) (lf 16175177957)) (node (lf 3359083) (lf 1130496975696117792) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1663115) (lf 963864887317676076) (lf 1130512370872401982) (lf 1663115)) (node (lf 62126769446929) (lf 8486276978811053899804) (lf 882793492458635296) (lf 62126769446929)) (node (lf 14430134467) (lf 900819989488533558) (lf 14430134467) (lf 14430134467)) (node (lf 3080313) (lf 125352782102612) (lf 3080313) (lf 3080313))) (node (node (lf 1220629) (lf 9329115194) (lf 882787994900283400) (lf 1220629)) (node (lf 12953559221) (lf 8412697168098940895260) (lf 8191291225207982391364) (lf 12953559221)) (node (lf 696397) (lf 119852807847994) (lf 696397) (lf 696397)) (node (lf 3277079) (lf 16441966600) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 1035947770391609434) (lf 666609713215078412) (lf 50031738740763)) (node (lf 125907571875973) (lf 1053936877918847020) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808365639) (lf 1026926274868314176) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178821) (lf 1130517865612050452) (lf 3178821) (lf 3178821))) (node (node (lf 1008894837687255184) (lf 7379517368183718068248) (lf 5903651740395191353366) (lf 1008894837687255184)) (node (lf 5167996997) (lf 900818886621462580) (lf 5167996997) (lf 5167996997)) (node (lf 13503584177088541540430) (lf 109959619477576) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3252619) (lf 16844636196) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 134702925594660) (lf 155653)) (node (lf 2885984291) (lf 819738703521300504) (lf 7674539171474529533974) (lf 2885984291)) (node (lf 12248998395249496195084) (lf 98961684267060) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 131407411994831) (lf 126450682986572) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81000834017446539126980612) (lf 1008900880973791243) (lf 1103512763341062206) (lf 81000834017446539126980612)) (node (lf 1369155863667154960) (lf 810733700471226396) (lf 8781505950983259668512) (lf 1369155863667154960)) (node (lf 5704933445) (lf 1026920777310109750) (lf 5704933445) (lf 5704933445)) (node (lf 2056381) (lf 1080992560946430036) (lf 2056381) (lf 2056381))) (node (node (lf 46732801122323) (lf 105562445086784) (lf 720660604922314760) (lf 46732801122323)) (node (lf 12684992669) (lf 1008892086894460956) (lf 8781587036667273412678) (lf 12684992669)) (node (lf 53332690034775) (lf 131948912148538) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522841) (lf 138000118136840) (lf 3522841) (lf 3522841))) (node (node (lf 120407060603027) (lf 1026943867054456839) (lf 7305577262904345001996) (lf 120407060603027)) (node (lf 125357547602052) (lf 1008900880974118956) (lf 125357547602052) (lf 125357547602052)) (node (lf 65427854647335) (lf 105561572671552) (lf 65427854647335) (lf 65427854647335)) (node (lf 3227975) (lf 1130488178931875862) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204359) (lf 109960223064075) (lf 16442064934) (lf 1204359)) (node (lf 10773348927599370608674) (lf 8633941001194523066392) (lf 882787994900414486) (lf 10773348927599370608674)) (node (lf 13893198023) (lf 1080962874132299828) (lf 13893198023) (lf 13893198023)) (node (lf 16175177937) (lf 119855223881804) (lf 16175177937) (lf 16175177937))) (node (node (lf 1187975) (lf 963869285364187188) (lf 1103512763877933126) (lf 1187975)) (node (lf 1482805) (lf 819740902544556060) (lf 936857579513495588) (lf 1482805)) (node (lf 14967038151) (lf 8486466144289054965814) (lf 14967038151) (lf 14967038151)) (node (lf 141303352131776) (lf 1026940570264436826) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 810733705035423890) (lf 1080973870792310856) (lf 104457765683208) (lf 810733705035423890)) (node (lf 105565935550638) (lf 8412526040109193527340) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269373646) (lf 1053962166686400570) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162407) (lf 138004682096648) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397517) (lf 1080992560946429959) (lf 7231844329804901122060) (lf 88521223397517)) (node (lf 7896134315035445444742) (lf 1008900882987483180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892553) (lf 1008911878103760960) (lf 1892553) (lf 1892553)) (node (lf 3244369) (lf 1130514567211335702) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 83571944030232) (lf 138000118186026) (lf 2483200005)) (node (lf 129204361732267) (lf 963853888913047576) (lf 8781532967083465801750) (lf 129204361732267)) (node (lf 53331750363153) (lf 864791188308705334) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023603) (lf 128650914381900) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 1008906381149601846) (lf 720652908340805640) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 8412580074508629049372) (lf 999913472794427430) (lf 11437512784544503578646)) (node (lf 15034138776) (lf 8855473083357955145782) (lf 15034138776) (lf 15034138776)) (node (lf 3514795) (lf 8855473108646722584676) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145171) (lf 8053686279) (lf 111055640854536) (lf 118209782145171)) (node (lf 4765294659) (lf 94563100737580) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 126452293746746) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 1103489670241091596) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 8043483061248158040088) (lf 7305586274501646270484) (lf 6375612447)) (node (lf 14027399367) (lf 7379517383576880857140) (lf 14027399367) (lf 14027399367)) (node (lf 131407411962059) (lf 109956800544840) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342687) (lf 1130511268944838682) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9739988966106397196292) (lf 85770967285788) (lf 134703730999344) (lf 9739988966106397196292)) (node (lf 129753983303820) (lf 1035911485635477528) (lf 87963480653856) (lf 129753983303820)) (node (lf 1080987069898621072) (lf 7896071254737473241142) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8523800631) (lf 119855223881812) (lf 8523800631) (lf 8523800631))) (node (node (lf 3422773267) (lf 117656804573242) (lf 882786895388639240) (lf 3422773267)) (node (lf 12953493657) (lf 85770363306012) (lf 7305793463174249873470) (lf 12953493657)) (node (lf 1126021967331868826) (lf 1035933474257109050) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211535) (lf 131949852033136) (lf 3211535) (lf 3211535))) (node (node (lf 10268893333) (lf 131950455947348) (lf 936857579513495560) (lf 10268893333)) (node (lf 1613893) (lf 864785694508711980) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 981890277923455040) (lf 1876069) (lf 1876069)) (node (lf 3211583) (lf 137998641709076) (lf 3211583) (lf 3211583))) (node (node (lf 87046201075363972919820304) (lf 774702707247513624) (lf 7231979442191768993812) (lf 87046201075363972919820304)) (node (lf 129207314800843) (lf 1080962874132086836) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 109959216529480) (lf 62129856929895) (lf 62129856929895)) (node (lf 3260783) (lf 1103490771094913056) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 134703462531108) (lf 155659)) (node (lf 6644097059) (lf 83568521330712) (lf 720658406972850198) (lf 6644097059)) (node (lf 6376005711) (lf 1026919677798481972) (lf 6376005711) (lf 6376005711)) (node (lf 8855513644349823500462) (lf 8456405068) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293049477) (lf 1053936880133685292) (lf 1103496271069052996) (lf 95118293049477)) (node (lf 3557187603) (lf 8486313007608072929308) (lf 8781532972581023940640) (lf 3557187603)) (node (lf 1761367) (lf 100063611813942) (lf 1761367) (lf 1761367)) (node (lf 2007277) (lf 131949851967572) (lf 2007277) (lf 2007277))) (node (node (lf 46730922074117) (lf 1053947875249963072) (lf 87963346403336) (lf 46730922074117)) (node (lf 35738356244511) (lf 1035913684658733084) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451415) (lf 123151745450042) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 138001460477960) (lf 3277083) (lf 3277083))) (node (node (lf 119857170497674) (lf 1080987064931844192) (lf 8781316788803793485836) (lf 119857170497674)) (node (lf 47834058006599) (lf 1080958476085788716) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911075) (lf 963875881829974080) (lf 16040911075) (lf 16040911075)) (node (lf 3408201) (lf 137998775910422) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1335443) (lf 123154362793995) (lf 134703328296998) (lf 1335443)) (node (lf 56628540137507) (lf 900803493995544600) (lf 7305676347593705472022) (lf 56628540137507)) (node (lf 16040714439) (lf 8412697181293080428596) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 1080987063388209228) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 98965107228724) (lf 1103503968053215306) (lf 1695883)) (node (lf 1387137825643986964) (lf 981870486714007580) (lf 108856349163558) (lf 1387137825643986964)) (node (lf 14430036119) (lf 8634058111277509328950) (lf 14430036119) (lf 14430036119)) (node (lf 3219847) (lf 8855491117547673960538) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 9060384844) (lf 104457765699592) (lf 1237015)) (node (lf 12819284142) (lf 810742499382820908) (lf 12819284142) (lf 12819284142)) (node (lf 6510338081) (lf 1035951066443415610) (lf 6510338081) (lf 6510338081)) (node (lf 3309863) (lf 1130488178260787212) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 128651317035019) (lf 891789696731234316) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 1026915281094344748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131956832239816) (lf 1026926276210622528) (lf 131956832239816) (lf 131956832239816)) (node (lf 3342675) (lf 1130525562327777302) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221601413) (lf 981868290710913048) (lf 1130512369530224682) (lf 13221601413)) (node (lf 1053937981860438154) (lf 1053925882802634776) (lf 7674755344256643710998) (lf 1053937981860438154)) (node (lf 101553901350691461298487312) (lf 963870381587251254) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 8456699980) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 1035927978913873974) (lf 76969035268104) (lf 10805715085)) (node (lf 12282388631) (lf 864776898818342940) (lf 7453376411968333201450) (lf 12282388631)) (node (lf 1794139) (lf 1053942376416755766) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 1080989262948466788) (lf 3211529) (lf 3211529))) (node (node (lf 963870386017198214) (lf 117653516222471) (lf 882809985133166600) (lf 963870386017198214)) (node (lf 5570617411) (lf 1035922479140782124) (lf 5570617411) (lf 5570617411)) (node (lf 6778806307) (lf 131949851967546) (lf 6778806307) (lf 6778806307)) (node (lf 3424565) (lf 1130517865075179532) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 702645112806801432) (lf 720657307461222420) (lf 4228112407)) (node (lf 14027399365) (lf 8412535051706494795828) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023324234498218) (lf 1035937872303718472) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3424613) (lf 1130525562596212762) (lf 3424613) (lf 3424613)))) (node (node (node (lf 106507) (lf 85771235786780) (lf 134705073340464) (lf 106507)) (node (lf 12819226795) (lf 1080947481909264408) (lf 882793492458553376) (lf 12819226795)) (node (lf 5704933443) (lf 8486367065097252634678) (lf 5704933443) (lf 5704933443)) (node (lf 16577781975) (lf 1080987063388209236) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 123151745237003) (lf 999880487445102600) (lf 14161191059)) (node (lf 34638576115755) (lf 1035913683047972892) (lf 7674737351848366751806) (lf 34638576115755)) (node (lf 794715) (lf 105561572507706) (lf 794715) (lf 794715)) (node (lf 3326223) (lf 137998641561608) (lf 3326223) (lf 3326223))) (node (node (lf 1253527) (lf 9060728916) (lf 999913472794427400) (lf 1253527)) (node (lf 46734412161093) (lf 8486403088396713525292) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 1053947873035124800) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 1103486372243030036) (lf 3350935) (lf 3350935))) (node (node (lf 106113677893777) (lf 8412526029114077249560) (lf 7674728321559367811092) (lf 106113677893777)) (node (lf 1053955576127045770) (lf 864790090139303988) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826572574799) (lf 981894677983346760) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375473) (lf 1103496268653133856) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 134704133701668) (lf 548883)) (node (lf 124256760709283) (lf 1080947480969297944) (lf 7674566193072293806102) (lf 124256760709283)) (node (lf 7449731147) (lf 98964100186164) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 1080981565829988428) (lf 1974385) (lf 1974385))) (node (node (lf 774704907479523466) (lf 819754097288069172) (lf 1103512763743715396) (lf 774704907479523466)) (node (lf 3959840803) (lf 819740897981153308) (lf 108856349081636) (lf 3959840803)) (node (lf 52232641372183) (lf 1008906378532257846) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 1026938371241181270) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83418980732527781374738436) (lf 109956800512007) (lf 882793492458504200) (lf 83418980732527781374738436)) (node (lf 69823350956063) (lf 1080949680932519964) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424664121374) (lf 131948912214074) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211553) (lf 138001997414408) (lf 3211553) (lf 3211553))) (node (node (lf 2214830107) (lf 1080989262411497483) (lf 6272568601973985820684) (lf 2214830107)) (node (lf 98530627489893313900199942) (lf 963864886713696300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 8634058116775067467840) (lf 16577781959) (lf 16577781959)) (node (lf 3162443) (lf 1130496975025029142) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 702645114081869848) (lf 138002265882662) (lf 1089541)) (node (lf 10847144912192639614982) (lf 963853888912982040) (lf 7231979443291280621590) (lf 10847144912192639614982)) (node (lf 44535523156041) (lf 981883682867068980) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023669) (lf 1080989262411497548) (lf 2023669) (lf 2023669))) (node (node (lf 927837190414745734) (lf 900819990092513334) (lf 1103503968455868496) (lf 927837190414745734)) (node (lf 12685058197) (lf 1053928081825677340) (lf 1071961172301299750) (lf 12685058197)) (node (lf 135804653068439) (lf 8855446061760190873654) (lf 135804653068439) (lf 135804653068439)) (node (lf 3285391) (lf 1080983765792981082) (lf 3285391) (lf 3285391))) (node (node (lf 47830836387863) (lf 119856096297036) (lf 114354578309128) (lf 47830836387863)) (node (lf 175926223028256) (lf 819749695819005996) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248821471) (lf 1035953265466703930) (lf 17248821471) (lf 17248821471)) (node (lf 3244331) (lf 137998104821772) (lf 3244331) (lf 3244331))) (node (node (lf 720662262378037388) (lf 131950724448368) (lf 936825693676109836) (lf 720662262378037388)) (node (lf 44535120453641) (lf 1035922480349102124) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098570) (lf 1035933475465379904) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408215) (lf 134700509462554) (lf 3408215) (lf 3408215)))) (node (node (node (lf 73735) (lf 1080947482513244184) (lf 1130525563669954602) (lf 73735)) (node (lf 26941055131685) (lf 8412724187497681911832) (lf 8191075029336124031002) (lf 26941055131685)) (node (lf 132506252353743) (lf 1035927976698921014) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007269) (lf 1080981565829988436) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 1080963973643681803) (lf 999876089398525960) (lf 1204243)) (node (lf 135802505322647) (lf 85767544733724) (lf 936853181466918960) (lf 135802505322647)) (node (lf 6107586587) (lf 100064014827574) (lf 6107586587) (lf 6107586587)) (node (lf 3326217) (lf 1053968764695822438) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 123154362794068) (lf 999903577189629960) (lf 13745439023113)) (node (lf 14161584323) (lf 94566456180780) (lf 14161584323) (lf 14161584323)) (node (lf 15772459235) (lf 7896107289032050409536) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 1130534357749841932) (lf 3408183) (lf 3408183))) (node (node (lf 35736342749209) (lf 774702702684110872) (lf 7674566191972782178324) (lf 35736342749209)) (node (lf 50033081294923) (lf 900818886352912436) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177963) (lf 109959619117128) (lf 16175177963) (lf 16175177963)) (node (lf 3408231) (lf 134700912132128) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1155211) (lf 900814488306286599) (lf 1103489673596534846) (lf 1155211)) (node (lf 35737416605713) (lf 774704902915325980) (lf 999887084515016736) (lf 35737416605713)) (node (lf 5839151123) (lf 864791192469504054) (lf 5839151123) (lf 5839151123)) (node (lf 25233924214) (lf 1053967664244621396) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013756563) (lf 128652189450298) (lf 82465788182536) (lf 12013756563)) (node (lf 1414164371814563866) (lf 85770363371548) (lf 8781587032269226901566) (lf 1414164371814563866)) (node (lf 794709) (lf 109959216431162) (lf 794709) (lf 794709)) (node (lf 3162391) (lf 137999044263944) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 1080981567373705302) (lf 5682263784414951669772) (lf 1269787)) (node (lf 55531042021381) (lf 1008900880974053420) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676933) (lf 963875879145603136) (lf 15906676933) (lf 15906676933)) (node (lf 3473729) (lf 1130512368053829652) (lf 3473729) (lf 3473729))) (node (node (lf 123708011454617) (lf 810731504266543128) (lf 8191246162823429537812) (lf 123708011454617)) (node (lf 44535388921925) (lf 8633941016587685855284) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 8855473093253559795784) (lf 69826438291535) (lf 69826438291535)) (node (lf 3482023) (lf 1103512761327796256) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 134706147213348) (lf 1138821)) (node (lf 29140078338053) (lf 864774696439644184) (lf 891795194289356822) (lf 29140078338053)) (node (lf 14027448523) (lf 1008905279020630068) (lf 14027448523) (lf 14027448523)) (node (lf 202317723467824) (lf 1035947767908483148) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 253963) (lf 98961684070407) (lf 1103496271203270726) (lf 253963)) (node (lf 12148170899) (lf 8043600157037493141532) (lf 1071961172301299748) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 1080963973643927606) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884026638398) (lf 117656200872022) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 99516339658901) (lf 981894678989979720) (lf 999887084514967560) (lf 99516339658901)) (node (lf 69823216672799) (lf 7379508371979579588652) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025195727) (lf 117656200593466) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 138002668584968) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 1080990361923141639) (lf 7674521151578461880332) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 8855419034664868462636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504023753) (lf 8412724209487914467392) (lf 15504023753) (lf 15504023753)) (node (lf 3342667) (lf 1103489670912180246) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 819738704125280280) (lf 138003608223782) (lf 4630585349)) (node (lf 10994520700901422022666) (lf 1053925882802569240) (lf 7305793441184017317910) (lf 10994520700901422022666)) (node (lf 53331750395977) (lf 1035926878798266420) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 1080990361923141708) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 100064618512438) (lf 1130534363252768862) (lf 3288473613)) (node (lf 34638307581975) (lf 864776895999770652) (lf 909835981346619430) (lf 34638307581975)) (node (lf 15101255833) (lf 8855464076158700388406) (lf 15101255833) (lf 15101255833)) (node (lf 3350935) (lf 1035951068054077536) (lf 3350935) (lf 3350935))) (node (node (lf 84023517438318590189256710) (lf 125351037075467) (lf 891806189405683720) (lf 84023517438318590189256710)) (node (lf 12953559201) (lf 819749698234925100) (lf 12953559201) (lf 12953559201)) (node (lf 15101206689) (lf 125352782102586) (lf 15101206689) (lf 15101206689)) (node (lf 3178801) (lf 134699570036748) (lf 3178801) (lf 3178801))) (node (node (lf 846764701413179532) (lf 702645108646051864) (lf 5903633724897170210836) (lf 846764701413179532)) (node (lf 1477224663142137864) (lf 1053936879261270060) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407546245347) (lf 1053947874377547840) (lf 131407546245347) (lf 131407546245347)) (node (lf 3211615) (lf 1130496975293464602) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1237127) (lf 83571944439832) (lf 134703328297008) (lf 1237127)) (node (lf 1351106279510458380) (lf 8855464059666025971736) (lf 8191210137324945391642) (lf 1351106279510458380)) (node (lf 1080987069898670280) (lf 100064014319670) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8121147479) (lf 1035947767908483156) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 5100748811) (lf 81366276538376) (lf 5570207763)) (node (lf 1581239) (lf 1035913683047907356) (lf 999906875724562480) (lf 1581239)) (node (lf 122610245066955) (lf 963875879145439290) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 126452293894246) (lf 3260685) (lf 3260685))) (node (node (lf 1261021641035644936) (lf 126452897726548) (lf 936856480001851400) (lf 1261021641035644936)) (node (lf 15235342531) (lf 8043645201829859950636) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 900825486644019264) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 1103469879568367636) (lf 3391803) (lf 3391803))) (node (node (lf 35736342700049) (lf 8412490000317058220056) (lf 936830091722539028) (lf 35736342700049)) (node (lf 58829979607107) (lf 1008905279020417076) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177901) (lf 1026930672914825288) (lf 16175177901) (lf 16175177901)) (node (lf 3391851) (lf 134700912214048) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1155085) (lf 981879282806915079) (lf 1130514569895690302) (lf 1155085)) (node (lf 1369129474381414416) (lf 8855211860285916020764) (lf 891800691847594016) (lf 1369129474381414416)) (node (lf 14430134419) (lf 100061195894838) (lf 14430134419) (lf 14430134419)) (node (lf 2056427) (lf 1053968763756265556) (lf 2056427) (lf 2056427))) (node (node (lf 15944596496403) (lf 105562176585792) (lf 891795194289242120) (lf 15944596496403)) (node (lf 12953559213) (lf 8486484144393913319452) (lf 7674755370644922777670) (lf 12953559213)) (node (lf 696349) (lf 123151745384506) (lf 696349) (lf 696349)) (node (lf 3293463) (lf 16844619784) (lf 3293463) (lf 3293463))) (node (node (lf 85231410240267290920763402) (lf 1053962166686400519) (lf 6272559594774731063308) (lf 85231410240267290920763402)) (node (lf 125357748953282) (lf 1080958476085723180) (lf 125357748953282) (lf 125357748953282)) (node (lf 61029808365607) (lf 1035933474257272896) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227973) (lf 1103503964429336596) (lf 3227973) (lf 3227973))) (node (node (lf 1008911880453062808) (lf 819738700165857304) (lf 693636808537489430) (lf 1008911880453062808)) (node (lf 42336231399437) (lf 900818887158333492) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538450182222) (lf 117653516222540) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3375481) (lf 134701583253540) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3506553) (lf 138001460477988) (lf 286725)) (node (lf 3422855203) (lf 864774695634288664) (lf 8191048005539336503318) (lf 3422855203)) (node (lf 1695823) (lf 963869282075770932) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 128649974677580) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 86321394720901) (lf 1026915282100977708) (lf 1130534361105285182) (lf 86321394720901)) (node (lf 1466419) (lf 8043591149838238384156) (lf 7305793446681575456800) (lf 1466419)) (node (lf 5704933397) (lf 1035927976699068470) (lf 5704933397) (lf 5704933397)) (node (lf 2105589) (lf 128650914381908) (lf 2105589) (lf 2105589))) (node (node (lf 29139004497941) (lf 963875882433953856) (lf 882790193923571720) (lf 29139004497941)) (node (lf 864795044384964764) (lf 1026906485403975708) (lf 8191291228506517274698) (lf 864795044384964764)) (node (lf 69825498701915) (lf 8053686330) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 16442064904) (lf 3162395) (lf 3162395))) (node (node (lf 85772310036618) (lf 1026943869403299936) (lf 7453151215494289850380) (lf 85772310036618)) (node (lf 125357748953220) (lf 1026915279752036396) (lf 125357748953220) (lf 125357748953220)) (node (lf 13208400242012121219142) (lf 8486466149786613104704) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260743) (lf 1103469879702585366) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335431) (lf 9060319243) (lf 16844718118) (lf 1335431)) (node (lf 10773348923200854310916) (lf 8855301930079440338968) (lf 891795194289373206) (lf 10773348923200854310916)) (node (lf 14966972619) (lf 98964100251700) (lf 14966972619) (lf 14966972619)) (node (lf 17248952529) (lf 1026943867054456908) (lf 17248952529) (lf 17248952529))) (node (node (lf 1433745) (lf 1008905281637974068) (lf 1130534361642156102) (lf 1433745)) (node (lf 29140480991253) (lf 864776894657544220) (lf 999907975236206628) (lf 29140480991253)) (node (lf 16577716439) (lf 8855401025763917086774) (lf 16577716439) (lf 16577716439)) (node (lf 3162371) (lf 8634112174264247173210) (lf 3162371) (lf 3162371))) (node (node (lf 810731505810817156) (lf 109960223457352) (lf 107756703219720) (lf 810731505810817156)) (node (lf 12886466742) (lf 8633886968994110799916) (lf 12886466742) (lf 12886466742)) (node (lf 123160269340878) (lf 1080983764853276730) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211559) (lf 1103463281961631756) (lf 3211559) (lf 3211559))) (node (node (lf 103914654638235) (lf 1080992560946429963) (lf 7305631306099873546252) (lf 103914654638235)) (node (lf 8486430125394151096454) (lf 8486529189186280128556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974501) (lf 8486529200181396406336) (lf 1974501) (lf 1974501)) (node (lf 3293521) (lf 1103496267982045206) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630683653) (lf 83571944095768) (lf 1130507971483648042) (lf 4630683653)) (node (lf 129204227498147) (lf 981868287690965016) (lf 7453376400973216923670) (lf 129204227498147)) (node (lf 62127843385361) (lf 900819985864540214) (lf 62127843385361) (lf 62127843385361)) (node (lf 2056419) (lf 128651317035084) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 1026920777309929479) (lf 76968229961736) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 8486367050803601473564) (lf 7231979454286396899370) (lf 11437512780695877238806)) (node (lf 14362935448) (lf 1035927977907241014) (lf 14362935448) (lf 14362935448)) (node (lf 3547567) (lf 8855491123045232099428) (lf 3547567) (lf 3547567))) (node (node (lf 819738705199775878) (lf 9060679756) (lf 114354578391048) (lf 819738705199775878)) (node (lf 5033730115) (lf 94563637608492) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 1080992560946430010) (lf 6913040483) (lf 6913040483)) (node (lf 3326257) (lf 1103490769752735756) (lf 3326257) (lf 3326257))) (node (node (lf 2080595991) (lf 8412417942723020161048) (lf 7674521155976508391444) (lf 2080595991)) (node (lf 14027399367) (lf 819754093328646196) (lf 14027399367) (lf 14027399367)) (node (lf 131407411962027) (lf 981894675969966152) (lf 131407411962027) (lf 131407411962027)) (node (lf 3514795) (lf 1130512368456482842) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 85767544340487) (lf 138002265882672) (lf 79791760533807327459983364)) (node (lf 1062952877763674252) (lf 1053925883742339096) (lf 882793492458536992) (lf 1062952877763674252)) (node (lf 1728595) (lf 8043645207327418089526) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 1026943867054456916) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570256915) (lf 119855827861562) (lf 891794094777597960) (lf 5570256915)) (node (lf 1482905) (lf 981870486714220572) (lf 7674728344649111994430) (lf 1482905)) (node (lf 1126021967331803290) (lf 1053947873035026490) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244303) (lf 134699569741832) (lf 3244303) (lf 3244303))) (node (node (lf 10268893333) (lf 131948912214027) (lf 999907975236206600) (lf 10268893333)) (node (lf 46734143692867) (lf 864785694911365164) (lf 46734143692867) (lf 46734143692867)) (node (lf 195719848542276) (lf 1008911876090331200) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244351) (lf 1130496974890811412) (lf 3244351) (lf 3244351))) (node (node (lf 87046201075363972919787536) (lf 810731500911099928) (lf 7305766418486741418004) (lf 87046201075363972919787536)) (node (lf 129207314768067) (lf 98964502691892) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 109959619182664) (lf 69826572574827) (lf 69826572574827)) (node (lf 3285391) (lf 1130512368859136032) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 138001997414436) (lf 286731)) (node (lf 3422904355) (lf 981868287690752024) (lf 7010483406417541988374) (lf 3422904355)) (node (lf 7449747535) (lf 1035926877187440692) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317913600174) (lf 1026938369496236108) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 6346382602072256233604) (lf 94567329103916) (lf 1130517868833275972) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 8855247889082935050268) (lf 7453376406470775062560) (lf 3959873587)) (node (lf 52232641470535) (lf 100064014467126) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007229) (lf 8456699988) (lf 2007229) (lf 2007229))) (node (node (lf 46732801155093) (lf 1080969471201902599) (lf 87963480621064) (lf 46732801155093)) (node (lf 69823350956091) (lf 8855491083462813499420) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451359) (lf 125351037141050) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293467) (lf 134703328296968) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 123153356161031) (lf 5903633720499123699724) (lf 1286173)) (node (lf 56630687899719) (lf 94566053740588) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007367) (lf 8265123235300205346880) (lf 15504007367) (lf 15504007367)) (node (lf 3424585) (lf 134700241043478) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597587) (lf 125353386082315) (lf 134703462531110) (lf 1597587)) (node (lf 1324087979878400006) (lf 8412616101106624823320) (lf 8781415873493153955862) (lf 1324087979878400006)) (node (lf 16040845519) (lf 8486484157588052852788) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 123153356161100) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 100064618299446) (lf 1130525565817438282) (lf 1433735)) (node (lf 169328347742228) (lf 1008892084880883740) (lf 882809985133166630) (lf 169328347742228)) (node (lf 16577650839) (lf 8855419040162426601526) (lf 16577650839) (lf 16577650839)) (node (lf 3227907) (lf 1053962167626055770) (lf 3227907) (lf 3227907))) (node (node (lf 30238247673875) (lf 9328820300) (lf 107756703236104) (lf 30238247673875)) (node (lf 1581121) (lf 819749694074175532) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 1080987063388209210) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 1103469879031496716) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638229) (lf 128652189614186) (lf 999876089398738956) (lf 103914654638229)) (node (lf 1646665) (lf 1026915281496997932) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 1026926276613275712) (lf 1925227) (lf 1925227)) (node (lf 3391829) (lf 1103512760656707606) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 1008889888475185176) (lf 1130514568553513002) (lf 13221666949)) (node (lf 1053936882281627786) (lf 1080947480969510936) (lf 8191291199919214952470) (lf 1053936882281627786)) (node (lf 101553901350691461298454544) (lf 981884780365168694) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 1026938369496236116) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 1053942377423388726) (lf 882782497342062600) (lf 14026940557)) (node (lf 12819292311) (lf 900805692481929244) (lf 7674737340853250474026) (lf 12819292311)) (node (lf 6376087627) (lf 1053942376819408950) (lf 6376087627) (lf 6376087627)) (node (lf 3227913) (lf 1080989263351119972) (lf 3227913) (lf 3227913))) (node (node (lf 963870385950048390) (lf 117656804573268) (lf 891817184522125320) (lf 963870385950048390)) (node (lf 6644359235) (lf 1053936877918699564) (lf 6644359235) (lf 6644359235)) (node (lf 7181492323) (lf 8456699962) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 1103503963892465676) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 702645113209454616) (lf 7010483405318030360596) (lf 6375596055)) (node (lf 1646789) (lf 8633895980591412068404) (lf 1646789) (lf 1646789)) (node (lf 9224444023324234301610) (lf 1053952271081635912) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457381) (lf 1130534358689366042) (lf 3457381) (lf 3457381)))) (node (node (node (lf 221195) (lf 1008892087498440732) (lf 138003608223792) (lf 221195)) (node (lf 16040452267) (lf 83571340410904) (lf 891800691847512096) (lf 16040452267)) (node (lf 5704933395) (lf 8633941017687197483062) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 123153356161108) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 126452897726522) (lf 1071938082556772360) (lf 10403111059)) (node (lf 34638576050203) (lf 1053928081825890332) (lf 8781541996272953114686) (lf 34638576050203)) (node (lf 745557) (lf 109956263641146) (lf 745557) (lf 745557)) (node (lf 3195157) (lf 134700240912392) (lf 3195157) (lf 3195157))) (node (node (lf 10805780629) (lf 981902375571374166) (lf 1071971067906097160) (lf 10805780629)) (node (lf 55530505183301) (lf 900814491527741484) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848296484) (lf 1080969471202000960) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375425) (lf 1130507970007253012) (lf 3375425) (lf 3375425))) (node (node (lf 123705863938193) (lf 8486313005409049673752) (lf 8191237155624174780436) (lf 123705863938193)) (node (lf 1053962173398212746) (lf 8043645206227906461748) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826438324327) (lf 981894678385999944) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408241) (lf 1130517866417356832) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548899) (lf 3441023) (lf 138002668584996) (lf 548899)) (node (lf 29140078338083) (lf 83570937249816) (lf 8191075027137100775446) (lf 29140078338083)) (node (lf 6375989319) (lf 98964502839348) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 117655797940300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 774704907278172292) (lf 98965106671668) (lf 1130534361507938372) (lf 774704907278172292)) (node (lf 3959840787) (lf 7084369465202851627036) (lf 104457765781540) (lf 3959840787)) (node (lf 65426780905495) (lf 1026920777310175286) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884563640414) (lf 1035945570495938646) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 83418980840616371454885892) (lf 109960223162440) (lf 891800691847462920) (lf 83418980840616371454885892)) (node (lf 34638576148511) (lf 85770363666460) (lf 34638576148511) (lf 34638576148511)) (node (lf 105785658228184424395685918) (lf 8053751866) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244321) (lf 134703730999304) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 125353386246244) (lf 7231799293808627335180) (lf 15944730714125)) (node (lf 98531217785703672605851654) (lf 8412697176895033917484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 8855419045659984740416) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195211) (lf 134700241125398) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 774702707851493400) (lf 134704133701670) (lf 872488965)) (node (lf 1400875) (lf 1008889885857775640) (lf 7305766419586253045782) (lf 1400875)) (node (lf 62127843434573) (lf 8486529193584326639668) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056437) (lf 125352379449420) (lf 2056437) (lf 2056437))) (node (node (lf 1187857) (lf 100060658843655) (lf 1130525566220091472) (lf 1187857)) (node (lf 1098981675319574676) (lf 1080949679992553500) (lf 891820483057057830) (lf 1098981675319574676)) (node (lf 135804116066455) (lf 1008906380142968886) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293443) (lf 119855224127578) (lf 3293443) (lf 3293443))) (node (node (lf 47832447000599) (lf 123154362794060) (lf 122052099227656) (lf 47832447000599)) (node (lf 175926222913568) (lf 8486322023603420708908) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321377) (lf 1053967664244621370) (lf 15101321377) (lf 15101321377)) (node (lf 3260715) (lf 134699569954828) (lf 3260715) (lf 3260715))) (node (node (lf 846764701413228692) (lf 131949851967499) (lf 7231979437793722482700) (lf 846764701413228692)) (node (lf 44535120437257) (lf 1035922480751755308) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098538) (lf 1035933475868033088) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3490135) (lf 137999044345882) (lf 3490135) (lf 3490135)))) (node (node (node (lf 188423) (lf 83570936971271) (lf 1130534359763107882) (lf 188423)) (node (lf 26941055131661) (lf 1008889887468552216) (lf 891797393312628762) (lf 26941055131661)) (node (lf 132506252353737) (lf 1053942375476838454) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007221) (lf 117655797940308) (lf 2007221) (lf 2007221))) (node (node (lf 1543675923) (lf 109960223064122) (lf 675621309442588680) (lf 1543675923)) (node (lf 1107989974220161174) (lf 981870486714155036) (lf 1071961172301299760) (lf 1107989974220161174)) (node (lf 6107521051) (lf 900825483422728250) (lf 6107521051) (lf 6107521051)) (node (lf 3178765) (lf 1053968765098475622) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768329) (lf 123151745449995) (lf 1071961172301299720) (lf 18143619768329)) (node (lf 15235326147) (lf 7379562415175108132908) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 8043681241621995257920) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 1103464382010146836) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293663) (lf 7084324427007554584600) (lf 891794094777729044) (lf 53330676293663)) (node (lf 50032947060803) (lf 98961147248692) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906726117) (lf 963880277192114248) (lf 15906726117) (lf 15906726117)) (node (lf 3424615) (lf 137999447015456) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1269899) (lf 94567060308012) (lf 1130511271360757822) (lf 1269899)) (node (lf 62126769446957) (lf 774704903452196892) (lf 1071944679626686496) (lf 62126769446957)) (node (lf 102157552558725185994768402) (lf 900819986133090358) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 25233924214) (lf 1080989262411497556) (lf 25233924214) (lf 25233924214))) (node (node (lf 14161240211) (lf 131948912001031) (lf 82465922400264) (lf 14161240211)) (node (lf 1414162721943142426) (lf 8412679153700431380508) (lf 7674737355146901635140) (lf 1414162721943142426)) (node (lf 794701) (lf 109959619084346) (lf 794701) (lf 794701)) (node (lf 3211543) (lf 134700912082952) (lf 3211543) (lf 3211543))) (node (node (lf 32437673631771) (lf 117656804851798) (lf 5903624713299868942348) (lf 32437673631771)) (node (lf 97926090784102505085681668) (lf 1026915279751970860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260036) (lf 981890277923520576) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3522881) (lf 1130514567077117972) (lf 3522881) (lf 3522881))) (node (node (lf 123708011454609) (lf 819738698957897752) (lf 7674755343157132083220) (lf 123708011454609)) (node (lf 5436448843) (lf 8855301945472603127860) (lf 5436448843) (lf 5436448843)) (node (lf 13503521126143666995278) (lf 1035937873914544200) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3359091) (lf 1130534359092019232) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 83571943604235) (lf 138004682096676) (lf 1204357)) (node (lf 55528894341157) (lf 864774696976515096) (lf 936831191234150422) (lf 55528894341157)) (node (lf 14027448519) (lf 1026919677798547508) (lf 14027448519) (lf 14027448519)) (node (lf 16175194349) (lf 1053962166686400588) (lf 16175194349) (lf 16175194349))) (node (node (lf 647199) (lf 98965106884660) (lf 1130517868967493702) (lf 647199)) (node (lf 12282388643) (lf 8412535038512355262492) (lf 891820483057057828) (lf 12282388643)) (node (lf 14967038163) (lf 100063611879478) (lf 14967038163) (lf 14967038163)) (node (lf 17248952545) (lf 8412724223781565628506) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516339626117) (lf 1026930675263766600) (lf 1071944679626637320) (lf 99516339626117)) (node (lf 11732417495893935570974) (lf 810742496027377708) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 123710025162959) (lf 1008926169741606970) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227941) (lf 134705073340424) (lf 3227941) (lf 3227941))) (node (node (lf 2214830101) (lf 1080990363466727526) (lf 8781325796003048243212) (lf 2214830101)) (node (lf 127008023060679) (lf 981879284820557868) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 8486511185782886891584) (lf 1892581) (lf 1892581)) (node (lf 3391821) (lf 1130511268676403222) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 864774700399067160) (lf 134706147213350) (lf 1409392645)) (node (lf 10994736873683535806474) (lf 1080947480969445400) (lf 7453367393773962166294) (lf 10994736873683535806474)) (node (lf 62127843418185) (lf 1053941277307781172) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056439) (lf 126451891093580) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 963870384875814966) (lf 666609712007053320) (lf 5435957261)) (node (lf 65424633159703) (lf 7896071240443822080028) (lf 936857579513495590) (lf 65424633159703)) (node (lf 14430052505) (lf 1026920778652483638) (lf 14430052505) (lf 14430052505)) (node (lf 3416479) (lf 8855491120846208843872) (lf 3416479) (lf 3416479))) (node (node (lf 84023517546408279848181766) (lf 126450682920971) (lf 104457765781512) (lf 84023517546408279848181766)) (node (lf 17248559265) (lf 819749698637578284) (lf 17248559265) (lf 17248559265)) (node (lf 17248821409) (lf 1053968763756265530) (lf 17248821409) (lf 17248821409)) (node (lf 3211569) (lf 137998104920076) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 7084252369413516525592) (lf 675621310516346900) (lf 2214846491)) (node (lf 114912455614661) (lf 1080958476622889004) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407546245323) (lf 1080969471739166784) (lf 131407546245323) (lf 131407546245323)) (node (lf 3244383) (lf 134700509560858) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1630343) (lf 810733703893778460) (lf 138001863180336) (lf 1630343)) (node (lf 130303739125901) (lf 1026904285978066968) (lf 7305793443383040573466) (lf 130303739125901)) (node (lf 1008921229322158224) (lf 7379562420672666271798) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 1053962166686400596) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 5637619719) (lf 81366410756104) (lf 1812127763)) (node (lf 12953510041) (lf 1053928081825824796) (lf 909835981346619440) (lf 12953510041)) (node (lf 122610245001371) (lf 981890277923356730) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 1080992561483350122) (lf 3293453) (lf 3293453))) (node (node (lf 1261025489527685128) (lf 126450682986507) (lf 999906875724562440) (lf 1261025489527685128)) (node (lf 14161633475) (lf 8412580083304722071596) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 900825487046672448) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 1130491477332590612) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293657) (lf 8633850929201975492632) (lf 999880487445250068) (lf 53330676293657)) (node (lf 99739700883462732043010058) (lf 1026919677798334516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676909) (lf 1035937872303784008) (lf 15906676909) (lf 15906676909)) (node (lf 3441003) (lf 137999447097376) (lf 3441003) (lf 3441003)))) (node (node (node (lf 42334217805837) (lf 981879286095626284) (lf 1103496270666399806) (lf 42334217805837)) (node (lf 1369155863667154988) (lf 774704905868115996) (lf 7231979448788838760480) (lf 1369155863667154988)) (node (lf 14698569923) (lf 963870381587398710) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 1080990361923141716) (lf 2056411) (lf 2056411))) (node (node (lf 29138736029715) (lf 105558753935367) (lf 936831191234035720) (lf 29138736029715)) (node (lf 12953559197) (lf 981870488727535644) (lf 8191264204709729747014) (lf 12953559197)) (node (lf 630813) (lf 125351037075514) (lf 630813) (lf 630813)) (node (lf 3326231) (lf 16441982984) (lf 3326231) (lf 3326231))) (node (node (lf 85232590831888008332066826) (lf 119855223881735) (lf 666609713886167052) (lf 85232590831888008332066826)) (node (lf 109964384813188) (lf 94566053675052) (lf 109964384813188) (lf 109964384813188)) (node (lf 56631493189671) (lf 1053947873035190336) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342661) (lf 1130525562193559572) (lf 3342661) (lf 3342661))) (node (node (lf 1008911880453030032) (lf 8412535036313332006936) (lf 7010456384819777716246) (lf 1008911880453030032)) (node (lf 5436448837) (lf 8043681235024925491252) (lf 5436448837) (lf 5436448837)) (node (lf 132507192090855) (lf 119852807913548) (lf 132507192090855) (lf 132507192090855)) (node (lf 3408249) (lf 138000118136868) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 134703328296996) (lf 548869)) (node (lf 2886000675) (lf 900803493190123544) (lf 720658406167543830) (lf 2886000675)) (node (lf 5436465227) (lf 981883680853688372) (lf 5436465227) (lf 5436465227)) (node (lf 1080995317913796814) (lf 131948912214092) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 95117487743109) (lf 1035922481624170540) (lf 1103490773510832196) (lf 95117487743109)) (node (lf 3691421747) (lf 8264952078723155656732) (lf 7674728328156437577760) (lf 3691421747)) (node (lf 5704818709) (lf 1053942375476985910) (lf 5704818709) (lf 5704818709)) (node (lf 2105581) (lf 128651317035092) (lf 2105581) (lf 2105581))) (node (node (lf 46731190542357) (lf 1008911878707740736) (lf 891797393312530440) (lf 46731190542357)) (node (lf 1564735) (lf 8634112140179386712092) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 8456339514) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 16844718088) (lf 3195163) (lf 3195163))) (node (node (lf 119857237680266) (lf 1026943867054456843) (lf 7674512144379207122956) (lf 119857237680266)) (node (lf 1630279) (lf 1035922479140995116) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 8634040102376557953088) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293511) (lf 1130491477466808342) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597575) (lf 9060384779) (lf 134702925594662) (lf 1597575)) (node (lf 10773348927598900822020) (lf 864774699795087384) (lf 936831191234166806) (lf 10773348927598900822020)) (node (lf 16040714443) (lf 98964502904884) (lf 16040714443) (lf 16040714443)) (node (lf 1153054011731837136) (lf 1035951066443415628) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1695889) (lf 1026919677798285319) (lf 1103496271471706186) (lf 1695889)) (node (lf 169328347856932) (lf 85767007715356) (lf 999913472794427428) (lf 169328347856932)) (node (lf 14967038103) (lf 963870384271835190) (lf 14967038103) (lf 14967038103)) (node (lf 3187075) (lf 8855473103149164445786) (lf 3187075) (lf 3187075))) (node (node (lf 810733704834072708) (lf 109960223506504) (lf 108856349065224) (lf 810733704834072708)) (node (lf 12886466734) (lf 8855247897879028072492) (lf 12886466734) (lf 12886466734)) (node (lf 122610177982670) (lf 119855223881786) (lf 122610177982670) (lf 122610177982670)) (node (lf 3227943) (lf 1130484879725854732) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 128652189565034) (lf 855760899175383052) (lf 86322065875085)) (node (lf 8486466154191170060422) (lf 8634103141776224976940) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876169) (lf 8634103152771341254720) (lf 1876169) (lf 1876169)) (node (lf 3342673) (lf 1130517865746268182) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 83572212531224) (lf 1130511270018580522) (lf 4630814725)) (node (lf 783720904639398026) (lf 1026904284635758616) (lf 7674737329858134196246) (lf 783720904639398026)) (node (lf 101553310987325458780586000) (lf 100060658876470) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056403) (lf 131949449314380) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 1026920777309929483) (lf 76968364179464) (lf 5436088337)) (node (lf 11437512784544503480342) (lf 8855301932278463594524) (lf 8781505956480817807402) (lf 11437512784544503480342)) (node (lf 123159665246360) (lf 1035927978309894198) (lf 123159665246360) (lf 123159665246360)) (node (lf 3383707) (lf 1053967665184194660) (lf 3383707) (lf 3383707))) (node (node (lf 963853893275631750) (lf 8053686283) (lf 122052099309576) (lf 963853893275631750)) (node (lf 5570601027) (lf 981879282807029804) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 128651317035066) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 1130512367516958732) (lf 3375413) (lf 3375413))) (node (node (lf 4228112411) (lf 8486204919017992585240) (lf 8191029990041315360788) (lf 4228112411)) (node (lf 1646791) (lf 819754093865517108) (lf 1646791) (lf 1646791)) (node (lf 131407411765419) (lf 1008916274136842312) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375461) (lf 1130514567479771162) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740205138888510980100) (lf 85770967351324) (lf 134704133701680) (lf 9740205138888510980100)) (node (lf 1062952877763674252) (lf 1053925884144992280) (lf 891800691847495712) (lf 1062952877763674252)) (node (lf 5839167571) (lf 8265006136212335362102) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 1035951066443415636) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 119856096297018) (lf 909808493555515400) (lf 10134659219)) (node (lf 1581209) (lf 1008892084881096732) (lf 8781532989073698357310) (lf 1581209)) (node (lf 1126020317460381850) (lf 1080969471201902650) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260687) (lf 137998104625160) (lf 3260687) (lf 3260687))) (node (node (lf 10805780631) (lf 9060679764) (lf 1071965570347876360) (lf 10805780631)) (node (lf 55530236715075) (lf 900814488574951468) (lf 55530236715075) (lf 55530236715075)) (node (lf 195719848542244) (lf 1026926274868248640) (lf 195719848542244) (lf 195719848542244)) (node (lf 3277119) (lf 134700106907668) (lf 3277119) (lf 3277119))) (node (node (lf 87046201075363972785569808) (lf 810731501447970840) (lf 7674701299961603538964) (lf 87046201075363972785569808)) (node (lf 1053962173398212802) (lf 7379562419573154644020) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856929871) (lf 963880279876485192) (lf 62129856929871) (lf 62129856929871)) (node (lf 3309935) (lf 1103492970118201376) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 134703730999332) (lf 548875)) (node (lf 12013887651) (lf 1026904284635545624) (lf 7231844335302459260950) (lf 12013887651)) (node (lf 5302214727) (lf 1053941275965358132) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 1035945568885194828) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 702640716170477700) (lf 94566456066055) (lf 1103503967650562116) (lf 702640716170477700)) (node (lf 3691405347) (lf 810733702887145500) (lf 7674737335355692335136) (lf 3691405347)) (node (lf 47834326425623) (lf 963870381587464246) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941693) (lf 8634085150467459645526) (lf 1941693) (lf 1941693))) (node (node (lf 46732801187861) (lf 1080969471201902603) (lf 87964151709704) (lf 46732801187861)) (node (lf 35738356211743) (lf 1053928083168247836) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364418639) (lf 126450682986554) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326235) (lf 138001863180296) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236565) (lf 123154362990688) (lf 675616912335618060) (lf 18143888236565)) (node (lf 56630687883331) (lf 94566456393772) (lf 56630687883331) (lf 56630687883331)) (node (lf 16577847527) (lf 8412697187890150195264) (lf 16577847527) (lf 16577847527)) (node (lf 3457353) (lf 137998775926806) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597603) (lf 9060679691) (lf 138001997414438) (lf 1597603)) (node (lf 1324114368157466630) (lf 900803496814116888) (lf 891795194289455126) (lf 1324114368157466630)) (node (lf 8781650092566125297862) (lf 8634058110177997701172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 123153758814284) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 864791188308672519) (lf 1103512764146368586) (lf 1695879)) (node (lf 12685058227) (lf 1026906483658801180) (lf 891817184522125350) (lf 12685058227)) (node (lf 122609976631495) (lf 981884782781349942) (lf 122609976631495) (lf 122609976631495)) (node (lf 3252619) (lf 1053962168028708954) (lf 3252619) (lf 3252619))) (node (node (lf 47830433718291) (lf 117656804573260) (lf 108856349081608) (lf 47830433718291)) (node (lf 35738356162593) (lf 7084369473998944649260) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510223393) (lf 123153356161082) (lf 6510223393) (lf 6510223393)) (node (lf 3162411) (lf 1130491476795719692) (lf 3162411) (lf 3162411))) (node (node (lf 103914654638221) (lf 131949449314311) (lf 855760899175481356) (lf 103914654638221)) (node (lf 44535120453701) (lf 8634112148975479734316) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 8634112159970596012096) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490133) (lf 1130534358420930582) (lf 3490133) (lf 3490133)))) (node (node (node (lf 107762072780933) (lf 1026904284635267079) (lf 1130517867088445482) (lf 107762072780933)) (node (lf 1053937981793255562) (lf 83570937462808) (lf 7231844337501482516506) (lf 1053937981793255562)) (node (lf 101553901350691461164236816) (lf 1008906378532044854) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1728691) (lf 1035945568885194836) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 1053942375476805643) (lf 891789696731021320) (lf 14027071633)) (node (lf 16577454263) (lf 900805693018800156) (lf 882809985133166640) (lf 16577454263)) (node (lf 6376087579) (lf 1080963974181027894) (lf 6376087579) (lf 6376087579)) (node (lf 3260681) (lf 125352782266468) (lf 3260681) (lf 3260681))) (node (node (lf 1253401) (lf 117653516222475) (lf 909831583300042760) (lf 1253401)) (node (lf 13356277955) (lf 1080958476085575724) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 900825483691229248) (lf 6913024067) (lf 6913024067)) (node (lf 3522869) (lf 1130525561656688652) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 6641602569237720039448) (lf 7231844334202947633172) (lf 6375858207)) (node (lf 1712329) (lf 819754096281436212) (lf 1712329) (lf 1712329)) (node (lf 9224435015574619766954) (lf 1080973869248512072) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3539301) (lf 134700912115744) (lf 3539301) (lf 3539301)))) (node (node (node (lf 352267) (lf 819749693805658119) (lf 134706147213360) (lf 352267)) (node (lf 16040583343) (lf 6641602571436743295004) (lf 909815090625429536) (lf 16040583343)) (node (lf 6107619411) (lf 8855301946572114755638) (lf 6107619411) (lf 6107619411)) (node (lf 16577650871) (lf 123153758814292) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 128651921014842) (lf 693636807732150280) (lf 12013723795)) (node (lf 1414164371814629418) (lf 1080949679992766492) (lf 7674755366246876266558) (lf 1414164371814629418)) (node (lf 745549) (lf 109956800512058) (lf 745549) (lf 745549)) (node (lf 3227925) (lf 137998775795720) (lf 3227925) (lf 3227925))) (node (node (lf 1253525) (lf 1035945571099918422) (lf 1071978764487606280) (lf 1253525)) (node (lf 55531042054213) (lf 900814491930394668) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676963) (lf 105561169952832) (lf 15906676963) (lf 15906676963)) (node (lf 3408193) (lf 1103489670777962516) (lf 3408193) (lf 3408193))) (node (node (lf 123708011454621) (lf 8855247886883911794712) (lf 7453376399873705295892) (lf 123708011454621)) (node (lf 1053962173196812426) (lf 8412580087702768582708) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 61030076833871) (lf 1026930674257133640) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441009) (lf 1103503965234642976) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 134705073340452) (lf 77978150488493595035746308)) (node (lf 55528357404707) (lf 83571339903000) (lf 8781370837496880168982) (lf 55528357404707)) (node (lf 7449731143) (lf 963869282075836468) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713616) (lf 1008926169741606988) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 253969) (lf 98961147199495) (lf 1103492972668338246) (lf 253969)) (node (lf 12282405043) (lf 819740899189112860) (lf 882809985133166628) (lf 12282405043)) (node (lf 12618104422856248672326) (lf 1035927976699134006) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1720444884563640382) (lf 1080981566367072342) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99516339626131) (lf 109956800512011) (lf 909815090625380360) (lf 99516339626131)) (node (lf 69823216705591) (lf 810742494819418156) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658223678075989245982) (lf 8456405050) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277089) (lf 138002265882632) (lf 3277089) (lf 3277089))) (node (node (lf 1946378261) (lf 1053968763756265479) (lf 7305586270103599759372) (lf 1946378261)) (node (lf 98531217821732469624815622) (lf 8486484153190006341676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941383) (lf 981890279936835648) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244363) (lf 137998776008726) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 810731504870522904) (lf 138002668584998) (lf 1409359877)) (node (lf 58827831877675) (lf 1026904284635693080) (lf 7674701301061115166742) (lf 58827831877675)) (node (lf 53331750412361) (lf 8855464075059188760628) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 125352782102604) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 100064618446902) (lf 1130534362313244752) (lf 1140957193)) (node (lf 1499191) (lf 85770363158556) (lf 936856480001851430) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1008906380545622070) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 8634103170363527299168) (lf 3318163) (lf 3318163))) (node (node (lf 47832447049751) (lf 125351037075463) (lf 93461709930504) (lf 47832447049751)) (node (lf 12953575613) (lf 8633895976193365557292) (lf 12953575613) (lf 12953575613)) (node (lf 123710025113761) (lf 1080989262411497530) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 137998104838156) (lf 3309867) (lf 3309867))) (node (node (lf 846764701413228684) (lf 9329164408) (lf 7305793435686459179020) (lf 846764701413228684)) (node (lf 1477224663142154308) (lf 8855491092258906521644) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1630363545428901930) (lf 8855491103254022799424) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3178845) (lf 134700509478938) (lf 3178845) (lf 3178845)))) (node (node (node (lf 319495) (lf 83571944390680) (lf 134702925594672) (lf 319495)) (node (lf 24741897609229) (lf 8486529178191163850776) (lf 999883785980133402) (lf 24741897609229)) (node (lf 123709085524113) (lf 1080963973643714614) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 1008926169741606996) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 5100748807) (lf 693635708220506120) (lf 1812111379)) (node (lf 1499317) (lf 1008892084881031196) (lf 891820483057057840) (lf 1499317)) (node (lf 52232909905947) (lf 105558217064506) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195149) (lf 1080990362460094566) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 125351037140999) (lf 891820483057057800) (lf 18143619751945)) (node (lf 13624729795) (lf 864785691555921964) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 8265042170506912530496) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 1130485979774369812) (lf 3522871) (lf 3522871))) (node (node (lf 35736342732825) (lf 7379472332187444281368) (lf 936830091722522644) (lf 35736342732825)) (node (lf 58829979623499) (lf 98961684119604) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 981894675970031688) (lf 15906726061) (lf 15906726061)) (node (lf 3457383) (lf 1103475377931894816) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1400971) (lf 94567060373548) (lf 1103490773108179006) (lf 1400971)) (node (lf 62125695672337) (lf 8043555121041219354652) (lf 855771894291759136) (lf 62125695672337)) (node (lf 14698602707) (lf 900819986669961270) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 125352379449428) (lf 25233924214) (lf 25233924214))) (node (node (lf 7748434236364146507923) (lf 131948912001035) (lf 82466593488904) (lf 7748434236364146507923)) (node (lf 11584834533905444192282) (lf 8265123215508996046876) (lf 8191246189211708604484) (lf 11584834533905444192282)) (node (lf 794653) (lf 5637767226) (lf 794653) (lf 794653)) (node (lf 3227927) (lf 137999446966280) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 117656804900950) (lf 666609713080860684) (lf 50031738724379)) (node (lf 125907571876035) (lf 1035922479140929580) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1008911876090396736) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 1103496267847827476) (lf 3547567) (lf 3547567))) (node (node (lf 864779649611399312) (lf 7084369463003828371480) (lf 8781587009179482718228) (lf 864779649611399312)) (node (lf 44535388921869) (lf 864790092957876276) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503584177088541573198) (lf 1053952272424058952) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3391859) (lf 16441983012) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 100064618266635) (lf 134701583253542) (lf 1335429)) (node (lf 55528894275589) (lf 8265006119719660945432) (lf 999881586956861462) (lf 55528894275589)) (node (lf 14966989007) (lf 1035926877187506228) (lf 14966989007) (lf 14966989007)) (node (lf 17248952559) (lf 1080983764853276748) (lf 17248952559) (lf 17248952559))) (node (node (lf 9961593097067841011718) (lf 98961684070411) (lf 1103503967784779846) (lf 9961593097067841011718)) (node (lf 12282388627) (lf 8633895967397272535068) (lf 936856480001851428) (lf 12282388627)) (node (lf 14430134471) (lf 100064014532662) (lf 14430134471) (lf 14430134471)) (node (lf 17248952513) (lf 8634103167064992415834) (lf 17248952513) (lf 17248952513))) (node (node (lf 6641530511650192507012) (lf 1035937874518523976) (lf 93461307228168) (lf 6641530511650192507012)) (node (lf 11732696719070832541726) (lf 810742496564248620) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 122610245099727) (lf 1026940568519524410) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260709) (lf 138003608223752) (lf 3260709) (lf 3260709))) (node (node (lf 1946329101) (lf 126452897874022) (lf 7231817308207136849932) (lf 1946329101)) (node (lf 127008023044291) (lf 981879285223211052) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175128777) (lf 8855446067257749012544) (lf 16175128777) (lf 16175128777)) (node (lf 3178833) (lf 1103490770423824406) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 900803497418096664) (lf 138004682096678) (lf 2483134469)) (node (lf 10994736881380184383498) (lf 83570937397272) (lf 7674728322658879438870) (lf 10994736881380184383498)) (node (lf 62128917192781) (lf 1080962874669400116) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 126452293746764) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 981884783385329718) (lf 675616911396012040) (lf 2214731785)) (node (lf 11437260579116744491030) (lf 8043645193033766928412) (lf 999907975236206630) (lf 11437260579116744491030)) (node (lf 15101141145) (lf 1026920779055136822) (lf 15101141145) (lf 15101141145)) (node (lf 3449251) (lf 1080987063925211232) (lf 3449251) (lf 3449251))) (node (node (lf 84023517546408279781031942) (lf 131948912148487) (lf 107756703318024) (lf 84023517546408279781031942)) (node (lf 1153027620231151776) (lf 864785690750566444) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345375905) (lf 1080990361923141690) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244337) (lf 1103486371706159116) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 702645109854011416) (lf 675621311187435540) (lf 2214846487)) (node (lf 13490512069) (lf 1080958477025542188) (lf 13490512069) (lf 13490512069)) (node (lf 131407546245291) (lf 1080969472141819968) (lf 131407546245291) (lf 131407546245291)) (node (lf 3277151) (lf 137999044444186) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40133852209157) (lf 810733704162213916) (lf 134703462531120) (lf 40133852209157)) (node (lf 103365704237196) (lf 1026904286380720152) (lf 7674728324857902694426) (lf 103365704237196)) (node (lf 1080978823360086160) (lf 864791189114060854) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523800679) (lf 1080983764853276756) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422740499) (lf 9060384826) (lf 81367081844744) (lf 3422740499)) (node (lf 1499289) (lf 1080949679992700956) (lf 936857579513495600) (lf 1499289)) (node (lf 120410684874907) (lf 1008911876090232890) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 1080992561886003306) (lf 3326221) (lf 3326221))) (node (node (lf 1261025489527668744) (lf 128651921014868) (lf 1071964470836232200) (lf 1261025489527668744)) (node (lf 15235375299) (lf 8633941012189639344172) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 105558754033728) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 134700106809364) (lf 3473723) (lf 3473723))) (node (node (lf 87045020344130017658339344) (lf 8855211858086892765208) (lf 882786895388868628) (lf 87045020344130017658339344)) (node (lf 99740291179273090748661770) (lf 1035926877187293236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994218402152620) (lf 1053952271081701448) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3457387) (lf 1130507970812559392) (lf 3457387) (lf 3457387)))) (node (node (node (lf 80999653353768227677749252) (lf 1008900880973791239) (lf 1130517868430622782) (lf 80999653353768227677749252)) (node (lf 1369155862660481040) (lf 774704906270769180) (lf 7305766425083811184672) (lf 1369155862660481040)) (node (lf 14698569875) (lf 981884780365316150) (lf 14698569875) (lf 14698569875)) (node (lf 2105595) (lf 126451891093588) (lf 2105595) (lf 2105595))) (node (node (lf 46730922074131) (lf 105562176651328) (lf 999881586956746760) (lf 46730922074131)) (node (lf 12685058221) (lf 8412724189696705167388) (lf 8781560015069509140550) (lf 12685058221)) (node (lf 12839366270349736509468) (lf 126450682921018) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3375385) (lf 16844636168) (lf 3375385) (lf 3375385))) (node (node (lf 85232590957989897477251082) (lf 119855828156506) (lf 7010429357724455305228) (lf 85232590957989897477251082)) (node (lf 1026930679425286276) (lf 94566456328236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 65428391780391) (lf 1080969471202066496) (lf 65428391780391) (lf 65428391780391)) (node (lf 3162439) (lf 1103512760522489876) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 8855256894083166552088) (lf 7305604289999667413014) (lf 1335331)) (node (lf 44535388872717) (lf 8412616116499787612212) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090831) (lf 123151745450060) (lf 132507192090831) (lf 132507192090831)) (node (lf 3424633) (lf 16442064932) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p40414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15401c80bf02aa4eae031809f27134e2436453878fca1c2a804d0091df60ec4806409ba03a40fc1008057013609443418681270e025c838826104d60cac19382b7065a4eca9c3d071203a40fc10093ab00e6026c12886830d0219ec130826b049e00ac9bf8fcd00da4e1c9df80c5172a3fd29c3c26b0cf64eac039824f004a4e1c20280b2a77f015c04f938f0dca0cb435783250e4e0adc11653bd94ee0cb49ddc2b706494ee6039808e8d7f1afc39153b7838a04e29dac1a327014ece13d934904594ec64048722a75f202c38353ab81364e4e341868104d14e1e04d86830d0209a404d80a5064e41c419680a70142094433e867b019a032c1f690b71fea3c8c858939300a601c49c353a990121dfa9d0c17d2737027c383939990161b8a004c17d0e0e1c2c35586b30dc61e6404f800907b94e1638881e0a70319f45cec075030d2e5619c83268a07037404f86e10dc61b9435386ab0d5e1c4438386f703c205f4281813a8137026c9cb905520e2094c80e4b9181ce051243ec6f90fca1ca2389c13900c61bb637986bf90121b22237c71308af202c376409b88de0c94166867d08ae2e7c237809b272e41541838faf270219845ce869726264c3a237c32d272e415433e845710fa21ec04d806f275a02940589071270e4e1485b8ff5264642ec3f893a9271d115e04d939720aa01bc5c8888f1122115c19693ad014a02c4838938506723fd222bc325059a4e5c82a8b91064a19ec5dd8b5301361afc5ca8faf27020b5c2378bc11656196c987828908ae1fec40887f4a72f19ec03b939697234e6c196809b0cfa01bc5c890bb2742029405480b1207e41c402b9398a7430cb419582b7207e015c103822d0e461a9c39d9071275609ea5c8c06f1722026c3f893a106560adc81f8057040e08b439386af0dca027c9d5d0712753030479153a18cfa19ec05480b127224e829cdd39b1723026c33e8faf172242ec9d58327016209ac293905509164e069d480d301ba4e029d5cb9121763ebc02a809b0cfa0cb49d680a5015202c4135907120aa01bc9ccd385270e3fd499190b6a67301e499c4b919f5e015404d867d0fe2142c5c8807109b23f3403a818b2732034c82a93a9065a4eac9d6c2db06554eae03a867d030e026c05280b120e24e149c78ff50176068c7a953a980aa0c9415b813f207e4e9e37d8207045a4e9635b872a9723141428585010cfe19f433d86470c7a42c403c934b096e2e442678fcd030e062c01683f10162106c19393a383de15029d0cfcd09b20fb4858539f90261f6e40687daa73b1cac04f86b70dd14e6e1668324a72319f49c853998cf64e5e135824a81374e4c7fa809b1f9a07147d79395859a05d619c832481374e4c7fa809b012e19f403a8187034206340d18f811ea600f403f86d70d561cf404b8175064e0cb413d9070a72719f40de81bf1f9a3ebc03a939094ef081c11641758cfa02a4058826b272640fc83890552176081c2918175064a29dc7e6818b01da3ebc0df85351fe929de0e282cd1f5d05d604d80970cfa0cb49ca827b1f9a1cec0de86a71fea1cbc0f7823b02f205d453b53958cfa061c0c581ef01da3fd40df8faea72719f40e681c91f5e3f349c8c0ed03154e3e13d938d813e4e2e39d938990121b829c3c67d0cf6032413d873b0d4e1b8404f840708121fba9c2c67d018a09ec39d87410d4e1acc3708717013e1fc485d85230a52078c0c69385030e3f329c2c18d031e06447c08f532707012404647f18cfa19ec20a84110fdf42949a590b08d8f029419546bf8b4e1afa360c6c10fe11afe3f78bc10cf62ee41838b6d1e4616942ce8bbd1766153432f8697101e205436386bf0fd61f5430b83b30b091fbe18393150fde19649c147ef860e4c543f785a5177d1fbe33987ff0d7e1fbc18393150b4e2dbc30b843d16fd4e0e2ce8bb4a7033f349bfc67d26fb01d40c553158cae4c525cac67d172a13b45c2475784de0c9a362c6c50ead4d7e9af87588d871b0c402537ba6ca4de69b5880ea6ef196433953758cae1a629acd3590eb14dce14493718cee0aa49b7c7fd0e9320343a4536d8ffe1afc3b88330a6d71b1c3fd8676a6d30c0434853678cae19da3b6c6c70ed94d963318698a6c71b1c3b68332a6c30ccc161876d0ea320443a8535f90221d1a9aec28705514d6e09a82c28e031b0c380535990221fea9abc6bf0eaa0b0a3d8c8110f611d2e400874aa6ab08441368248a6a709ac123535184f2076c19a534f86ea005c3bc88090d49118e40788110fd5116e22d80a708c54d363318311058112be00e802d06f903de25884af01ed4c9e1ab9326a69701e4211835707e14d26391934790121cea9a2c2fb0d214d0e05381f8a6831f9437c533f8b1a164c328533d815602bc018533b80ba108c1d15339884a0fc299bc17109914cd621680b2a66703ac240533189964c8c99247b990121ee2997c537083e1182996c67b1a8d4cae3bf932990121e7a993c07908460fa229fc53f0d214c9678b84d91e3d4c8603c835126410ef620e805d077a0d3c1d253238a6e107c291532188360fa298fc2fd0d214c7633a856726371ff498cc80d0f91115e2a3863088a3114422b80b2a62f195c2cc85e1262b19d434b93138ff64c46408880ea61f196c33b530d8cba19da985c6770c560a9a984c2750c354c1e146830905dd) (ReplayFast.packedGroup 6 0x3ed2768d4210dca2c1e357872727223fe24bcc67b27923b4211cc6830d02064411a82610471221e2f28ea8847307d40c8806f0c7a19142cc93fb0d66026c340867f0cfa19ec5cb8b4b175e2ed4a0f82390b5e17c43138bb720663f1c0bc93bf018a03049988fe883eb064403794210c7a19142cc93fb01361acc341939303ea06dc5838f2f04aa02ec4bc80b1110d3cbe0378f371e563cbc9c880c5037a4e72443c67d0cf6221c5cb8b4b175e29e42d7817707da3f1a583c67d0cf61014a1e8afb80f20fb20fac6b3013619f4a1f81f5081a106420b909d264642820fad393032201bca10863d0c8a16649fd809b0d6619f458380a5014e0c9c4bc81f504aa148c57d4b07a726064431e86450b324fec359809b0d0219fc58386272846507c12a8f471e960ecc773541f8cf62ebc5da85e511212c1e037942127f619f49918afb04aa51344bc4afb80de3cdc7958f4f28724e424bcc67d0cf62e5c5a58baf176a1794a0f4191a84218f4322859927f6026c359867d286240847dd904b1e06105c06094331e7200d4a2183b30762413c8239321209a06440679323289a50ec82984d912f1064679c8fbb279e1a0c33e867b036e3f640c8944b160e0f5c57d544da7f6016c34181690a7607f40fc8321172206e2a25c1bd0322027c04094478dc2202436a5433a88e50c4781904b00e650cc1d983b1209e411c066944980960242a23d4310d061a0413054458cf6350c2f28d3ca88700d435b8067045e1b2400a86a70efe0e52a20c41b07d950fe06080bb1dcd2ede20d8bb6a87b104c20b9098a7a31e2435dc09f0d761baa35bc7230e561a9c35b86c90f0e4f42a19d43100e6508431e86450b324fec04d86b32042412c7818417018250cc066943b01622edc8268349072a1dfc3c386a70d6e1b243958067000a08baa1dd3fb1f764f3c02d832b01660adc20f823120a650e639381c9286f1abca1ac6e5013d50ce340867f0c4e50b2a18c26b285f0b34195542da79a19f49e78fbb2096413c78184170c2a3a9c69f81792857027c37086e50d4e1abc364878327a34f4403354298ff21e0aa0fd3fb064e0cac19682b705061cec35386e10e46027c118941ea84f1cac3e08786a84701bca10863d0c8a1664340867f0c4e5074a1193910e461c9c35386af0e761b94a128615213a3f2485a84170392027aa12c67b1da234fc11b827ea84701bc33d90371f7240ec206861503923b4469f809f046e1ba43a1827ea843015c02c902ea83b01bc33e867b283a103430a8ed11d4e34fc11b827f0e761a9c3708723013e4e44a0fc1791f71507633e9037213a4e4420b872b0d6e1e1c1ca83990692122c85484250a4d506e117941983fe093aa07d3951fe14e46103822e8d674e44a0786b2a82f16041a4839aa81f3c1c05f93951fb9502e25583a8a7e709440484bb780e619f433d83ec8d674e4405a8097176e409402b8f972826410c1038f07017e3f749da93fd1f7e08b406e87290d661be409c814f02a63da419c81ab03ed4f2611b8d3ea7232edc03990250136503ca099043282202b4058939127924fca9c8c207280a015c33e867b27f63efc9c8822f0aee1604830934b2816419404f85af0dc61aac3ca93f720da136475783e10bd20d0475594158b520e929fbc67d28114e469fd8fbf280a015c39386af0dca027c9c881c91fba4fdc836541384d650469d68326a81f19ec036806f1f7e410c9bf826b281b00ac12753f3a80a015c04f86e50d5e1c9ca0393fd27e5501e02b867b045a29dc0ff904304d6093a9fec2b702e94f26039939127924fe69da8fdc976f026ca02902500ae19f49c98f3d272e01ac8218bb7064a4ff4a03809f065602a405893911fba4fe47cb93c9039a4e0483681ef0a454fe610380570cfa4feca058fbf20c207242c0906d045e4c8c9fc9068a72306f40df8fbf27223e5aa05c67d27f63efc0e4906d281312c42935407840e01ac02b867d0cf61b8c37286ab0d5e1cc4393822f0b0241849a590650b5e08f4800c25720014ff65db83251e7a02e419c8fdc976f026c9fe9069204a4e4c9cb9043040e015c15b822d0e4e1abc3728f3d00d650145db809f016a02e47ee82df05b64ffaa02c67d0cf6104c20b9403a0ca4d2c8305401819e4ffe29d81fc976f19f45db93fb1f7e07240de906d26463f729fed02527264e5c821820700ae0adc11687270d5e1b9479e806b017a103404f8bb727f63efc0e481bd20da4fe47ee53fb80ea4e429fcc06b081a1c94355879527ee1094214906520c216bc1fb834907bd4fde33e93f58a6a148a5dbcf9705be0b6c0df81cd064e3f7483680a5176314d40fe48918cf62ec49fa8bb6910f19ec448888b0bda221a9fac5ed177d4fce7ee90011e0e4f047cb53f1a69642829f7c0d301ba4dfc7dd53ed9f8a4d2c7e353eb80c6000c09c53d5819210349ea42818502027a9ebd3d7081a3c6a9f4c07f04f61b5c9f3c80b0e794f9603c841b01654f8e9ef809ea7b74f6c04f53e18ff21bda9efc6f727bb1fe437253db8dce4f669a08138a7af4f3478d93d5813e1854140c6e905021d0e35b8742a7a707140e48faaa7a3001c1ca53cf80da01bc7dd53cd8192030478d53cb80e602429e2d3c5278e094c9e4cfbf038a3e5a9e3cfbb038a3e4a9e2cf8b038a3ed29c1c07303564e0a9e1c8090de5140e02a8502a783)) (q (ReplayFast.packedGroup 6 0x1acca1d806f032201f404d867d0cf64ef41298f8b20223f449a581bf201a105c2bf41918d6650cc06280c103220ce477b4191a86615e40c88207013616bc02b841300e21acc33d8325056e29dc39287270d561abc39887e1047a094c13982771b7236ec6db85f50cae16942bd931d1b4d50ce04d81910b5e50cc2bc841300e21acc2bf81bf038a4ef412982551fa23ed49da8f32a77b081c02b823d0e5e1cc435386ab0e761c949de827aa7df0b9c16f83248aff081c02b867b277e027c12986e10dca1a9c357873b0e4e4e4453b857f056e0ae4192832d05c20a0c2f48c3d1dc24e4e1538ed5a6de19d20c8d4330136104c0389393272e06447ec8f03037e4f047fe419181361acc03e8071082615e4a1993931daa06449cb93ef00ae2e5419c80a501620c9415b82df03ee0634a2593b51e7209647fe544b80e219f49e38fbb013e1b8c37286ab0d5e1c1c37b817d027e1364245852720a53b569cb8ed483234e5c0c881bf278e512c7ec419183224efaa25d39726fe03a47b29381031a015c33d8339276a0c9479c82b7007a01fc36a86d70d4e1aac391873d046209fc2f185e917754e4e341868104c24e4c0398251286615e404d841300e21acc33d826b049e2e5401581ff26fe50e49df943b818a030477b5439837e07147d854338af2026c209807100fa1acc33d94331f2601dc135824b049e2e54128802b03fe3e1c9bf80c51f0606f49df543380e21a0c340867b046a16bc1038eef1f1609840608253279208f45dd85e928631cc4a11d3e704fd4f761298f32964b00dc031457981361acc03e8579204216bc7c786830d0219ec9ee8fd506720c9416f82d71dfe09847fc825317762ee45a689dd164a195c0a99372a7bb026c03e8f8f082601c49c6c1bf1dfe4f047fc45799f1e104c038867b00ee09ac127802b26fe3fe47dc81c5172a3f549e08efe80fb50c403e427da066160484c407d80fa4fec04d86b30d0219fc33e867b279e4f742bc897b04fa40cc03c934b284240bc20b940b0f16178c2f6938d2882189aa0fc80b0dad4e3633e8eb31a9608dc0bc8979a71a09fa3c5c6b32816026c4bc878aa817032405d9037176e3cda3c5c6b327ee09fc39d86a70f154fde1298ff892f319ec30a85e9206e2edc9c98f3704aa2eea13ec09b27f601f42bc897b27ba4f3c359867d0cf609f49a589791e8f094c808427d8136160410380570d6642649fb940b047a1cbc39886a70d561cec3928a77056e0c94196827d04f6185405d909d176e3d1aa05c09b0b021acc33e85ef0bc617b4a0f8bb727263d1c5cf8b530176502aa0fc6b30d0219fc33e8627213a3acc6a580c9281705e49df53f781361604359825320193b4615b8a7692f719f433d8fb91f8e16049a58fc48af34f749fd93cf0d66026c2d785791f7225ec6f4c2531f69265e039899692f74fec1038057047a1cbc39886a70d561cec3928a77056e0c94196827b0d7b0304779457981364f7403e86b3060e1af49fd93cf0b5e25ec81d81f5205e15e42d784d50d061a0433e867b1bd2094c768497b882615dc02d86810cfe19f433d81c909b23abc2f48eab0c4e16a44bd902f083a502a4bdc67d0cf625ec1a483e10f2a1aac371809f01823bfa3c5c72f047a080c7fc46bd81364f742d793fb279e01f435983070af61af43c5825309aa37a633e867b1d5e17a475585a51d5a3a7c2b393750f8f4c443e347c9a13a07d485a478b840e015c2d786830d0219ec11e872f0e621a9c355873b0e4a29dc15b8325065a09f42f4826117751af603e809b0b0215ec2bf93dd0b5e104c9fd93cf0d661a0c340867f0cfa19ec0e484d91d5e17a475586270b4a16a42188ead1d3e37a49fb80c11da2094c2b387c90d7a1e2c1dc53f7840e4efc129931ca7bb4fec9e7807d01361acc33e867b20423eec02b858120964d2c0fa8ed5209a414c20981c909b2027c37086e50d4e1abc39d8727032208b415b8325065a0a0c11cc5e90bc63aba0c8c2011ff901f69fd809b0d6619f433d8191269607d411c94312042414c7dd904d083201c476a805703ea414c0e4807d013e4e3c372832d0d5e0c9439382b7046101f60fa905309b20724038805700fa027c76ac0c11e0501f6128807100ae1b8c37286ab0d5e1c1c3ca8727046208bc15b8011002a1b1c195817d07ba02a40c6807d01263ce211cc19103ea4fec04d86b3047225e42d793c91f723b5481d53c980de015c1039391266308f47a5c7251e5f202c3984ed581361acc0c8823912f216bc11a86830d0219f433d84d91da309845cc497980de07d433d867d26964fec7e39033215a07241038419277e030478b423980de07d433d867d26964fec129823904ee25e47e39033215a072402b939108324e72583d3dd0e4d25e633e867b0b5e4064583805712f225ea583c413203201bc58386e5013e07247da4997819a024211cc1f527f608e420985af0bea1f843578727132e40ec4d1c0572721265e33e867b134616844cb8ed11d49268e33e867b13463aac768d39112f313647dc423984a619ec33e934b202107d621493f683234fec04d86b30d0219fc322863d0b3206440fa823904a63b444bc8627176e3b542d790109dab50f4a10867d0cf63a942fa87e10d5e1c9c9c88fb909aa40ca768c25300de508433e867b288a09dc11b8ed51d4a17ac768809f02f2) (q (ReplayFast.packedGroup 6 0x9441258de91f75513e309860897e719842838698979b4f745e6905928aa2f347e0825128ae41145f9875910221d1c129944f28b70a241535455979a515415b8ccb04a2515c822900504a64162a2bc0750cf6515aa2ac2b7179a3f04665d44b06552f36128867b179a332c15b8317061226b44d48dbb28aa3eec126802b1f720aec17381451f05515633d89ad04a24feca2a9457849a00ac9bf54559f260aec8104ccb97e61d6440887fb28aa0c346655455979a0c1ca2b93fb28b551360ff824c999719ec66582db1b764d9c6dc4ccb8cf633349b38cca97e751541838bcd05ea0a34144945b27f6515c186867b289a19ec5f982d718d9516e128867b1f7601dc126824b003e02947da8fbf04b202447954bcd979a3ed41298fbe979b0c1c33d8bcd062e0c246dd90018d0619fc19f8235276a26648008f3c979b4fec175830728ae0c345e653938cae3b525e6c67b179a0b5c1708c6c979b4feca2b86830cfe19eca2c8bcd18da332c32b939304a6095c19f93b51e795166324863d05a9515e324863d0cf60b54666545585e20bcc1468289289f513c9ee8f0aa89f19f4a278fc100ea4fec7cc94571fbe062c9da80e91e823db405b815328a9515e9fd8f99017e0554a2ad45300a6018c36488090e4629dc814545180ea19f4a28545380ea19f401a80371e823db4a28c0e9034e0622a27d44b064e19eca26c2db05c22f32a25c26f00f9510e146831705e14e0e06593829ebb05540a98f5d276a3c9aa1cc67b04de1084a1bc6210c19203e408880f26e94dae14482f126d61d62a19cfbb0b5e3f1a992d3251de514362028427084210b4286938f019242d485484d91f9114360bc850d1f9550962c88610a82719ec9e25411884202caa05c42d0a451abe20a84110d5d4fbe074937ea7bb4f1c03e53d986560b7419353c784de50429e2c6110b4218329dfc05b277d0a0633d86090c22184c2028280a77f0b340a253bda8723e0c0de8f86a75b4f649c6c0570dce1ca404f85f30465423611e9009813e4e643984ffd90121cba4ccc99927ba3ce27eac67d0cf641349a5904a9f3b01dc135867b0496093c12881ff277d3cce02b8a77046216048254df3813e2ebe5838a76964b1fe43934a619f263d9478189b582a604e24ccc25904aa3ff2448c7150d9b1fe436647e180ae2c923c5c5af20651ace0aa81de8d5f40cc9a5902e8af3015404f93df027d064633e889080fb026c33e867b0d6601f40c8857920663e3ca05807926960154817841728264084037878b064a0adc3f08fd5172a02c41f8802d26fe3ee40e280dd013e1b9435786f7027e224624584930a4e40ea3f0c06f082e4e323c5c579032240cc04d807d28264084037867b0cfa4d2c81784171f1e0ce49c68fd48d57032404f46a790221d622bcd3ef00ae15e40c8807d01361acc33e867b0d564d2c7d190111e2e080406080390f161f84448827f04f6178c196822f0e461a9c364806302aa50047f4489180ae1cec39f86a70d5e1c8c366822d00c60adc0aa832506723fa23f0c0c100ae1a0433f86272152103430a827f0e761cfc35386af0dc21c8c366822f045a018c2f68131136a027a3c5c25104a64e5c82646ab80ae064403e809b0d661a0433f86450c7a1664355878b2022403477d8999082e16043f08627202a18541d98df30d6e169c11782311d863b5c10582bd26391f8677d900d00ae19f45db93211e664024a21478b81361acc03e81910d564fbc02b82010f163c5c13e943d2132030401c822f0e461adc35383b30d9242a403181551fd20ce4a00478b81361acc03e81910d5618f4322859927de15e4340867f0fc216042f185ed1e2622443c5862691231a0c3408a6b02aa3f945ca826b04c2412c12988908fc31acc4cc8079040218f4322859900ae19f433d822f0e461a9c36487e11e2600e403181551fca2e5405883ec9333030405d93cd176e3b9a3f0c09b082e1c8c353873b00f219f433d87e12882026c35986810cfe189c78d861504fe509412893971e051f8639186a70d9201e433e867b00721adc03183b3076205543c58fed211a2e541a880b107e11e2e03c867d0cf65102355c0570cfa3e8c7c58eef1f42080406084170b0208bc35b83b307623e9c9908f9c8af3064403e809b0d6619f433d8a610fc215e47c78fa326963e847c585810aff094c9e445798d6601f40c88a610fc208d4037863d064a0adc34186810cfa19ec322805513324d2c2cc857904c23fe4129878b175d15e633d867d01361acc0c88a61064a0adc03e87e100aa26649a5823500de081c53b87250d561cc411e825304aa15e4799900d1df64ed420b80c1278a15fa4ccc06f2066081c53b87250d561cc47a3823c8fc34eb43f08cc120991f8602a8325056e026c33e867b0c8a18f403c934b0b320c9c058826b07e24084825802d082e16049bf8daf133208c49e387270d5e1b943f0809f04f217d29d6cf93198309ac1934a6180fa4ef453093ad1f2529869de81910d66026c33e867b0c8a18f4a19934b0b3229849d6902094c319ec33e934b00f201549f782db06720cac058826b07e2412c7ec802d0682105c2c080c5037e4dfc6608a61026a0e6c3c193cf286d50ce82693ad84d64eb29dec3390af13f4633e867b15f515e6037819100fa026c33e867b0af240cc7c78fd526964e3420b902e8af3) (ReplayFast.packedGroup 6 0x525e0298155027550ce11f94331f9952562d783e0a92700ec1d880668dd71bac04f4a678a5a299a1edc2ed002600540c083db048150ae029942aa9231354691548f892615e2478c15511e150f6a1e90a5081e42c2a46c6e1013d522e103947aa7db19f433d8411082a4fb29c5d38b050552262c89060a90f19f433d8411082a41ec9a59078a7e34fc48565485865e3662a41c67d208a413434984d91d5152062c09390a8ff16bc691547d878e0e92a3dd39d045d3fa633e867b0826105c7f4547984624d241415477901a1fde3fb8630a7ab19f49ea83090622349aa3ac67d18ca366418b8cdca8bf014ca2f547385da0c72a38c6cd0e7d51be2519078a8db14a422e546b8a6241faa34c155017e519e0298068a8cb122c2948520a8c305bc0da545f8072018aa2cc155017e1c4aa28c5770c21511e02993aa9e6f00d401b8f3728a23d8a357c67d0cf61abaa11c32f05055066296844c8e27014c9f587c10e5608b400880050e254fae02986d10df64faa3f8c4190fe12c1e5838230a7ab19f46579399861a31327f4cfe926963f923b3c7e50ecd4e2633e867b082210547d1934b1f414d8e82c82bb1f2d4d1e9f08708a663005c04f93990d514cb63e087369ebb3d747e6532980b6129c0a34f5d85da41523bdc7f90ef53a3e07393be99571dac3c44c3d8f821c325f0d447013d2f36371809e94cf027c22693290dc126b682182ed20b126ae4678334935322440ef49998d9a1b62485c06f04752426186833091e7204c3adc80d0eb523c602980bf037e077c09c93e10e29061e3f2873480f71a0c03a867d030e4dfc07481bb00f64fec7ae8f5702ae3e1a477c7a70ed61b7a467c7ff0ee11aee35d87a6919b1f0435a4819813e4e2403246c38d861eba3acd3630eb11ffe40087fe8f5b1ba404f472f9f824fec7cc46bd8f6a1f1440c450d901a1eb21eac289055108fe4cc93dd047e4fec1ea8f990e5e3f7c0df805520b2143433e867b031600ac01688cd208a233c47790850d7a101420983f120f51af603780c5013e1b8c40587310d7923be7ef8f990c7a19fc33d864728261084216842b20fe42042a09079096e14b42498e8e919f4164822806f018a19ec058827120524f241038577047a181c3988613284523369fd8f99037e19f433d824f016209b480283ed210a41ec038841327823c2a397c50d07aa4fec7cc805520b219f433d818b030e4ed4015802d01d206347a08f6d00d602ec01e807f0dae1b5440588090dc61cf439788cd049e02c413683f104fe421483d8615082641fc04f9323039a4202466cf4100d6411435ec23d040e40a21ead3fb0d0619fc34088cd28b20f5435e833f276a09a2466c6490c7a0b54445c32d0cf6233211fd3dd0cf63f04445823f065a2336a2f8bcd265908fe4cc93dd1f82222c1ea86830d0208fc13046ff8e5e4d1c13d423f8cfe1a0c9ee8fc111161af419f81d105ce0b8411f8fbf133219f433d823504da3ee47e6805711de23344d58c3d14ce3334144831505760bd49ea87591f92204499186ff1f9610649c780c102b9233633e867b062e0c6434988cf1f964f549918fc88d7b19ec35e488b847e3efc9ee8fc11332192431e867b056e3ee416a805705b60b5c16f888b046a09b47e688cd1f62070419780c5121236ec9c78693082e3f2c0fa8fc4919b3f347df867d0cf623bc4668dbb06321a4c7e593231f9224249ea48ef9f9a3efc33e867f0d0219ec99686931f964c8c7e486270c2a3512466c67b061a30f4533828905ea1d64408874705520434743488b80ae3eec9e78207266229da11fc23f1f711af6a2f8ce487ab19eca308b4c847f266428693dd0d0619fc11f832d067e0b6c17383d48a1b1a0c340867b00ee01cc132888a87ab015c7df93dd1f82266433e867b0d7a0f544668ccd119e32aca0c872310121cec13d80b5019202cc7e4850d26463f343498fca87ab1af49ee8fc113321a0c340867b062e0aec5dd89a907a91af69ee8fc113321a0c340867b169a23bc62a82bb07ab3e0c0a2802b049e098211fcfb900ae4f747e089990d0619f4340867b28ce3ec435e932d1a462d3447988f119ca0c4462a94190e561c9c16b82df0f821fe45f08a110d6a1ccc11f8fbb049e00bc0ff8269019607dc0d58f5907de340408480fd1f8e0f5400b46bda8ce3ec49ee946500b63ee47df8fc113321af4a2f82b700ae19ec485830d061626b4a0c872b0e461f0440486e90e7609fc30994691356027aa34c67b080a02cc30680cf1f9a10347e4541980ae19eca0c490b80ae19ec485827b0e7e1fe4393941994ee08b4a0c8fbaa8cf4f747dc80571f7e3f044cc867b03820cbc0628ce5121236ec13d938f062e1cfc20287f90e4e08c4a0985f31f9951967dc8fc10c9218f433d8f8305aa0aeca2f8c54a897512c193546197760c5c59b545f8cf6517c18483171b75517e33d8ccd061a31b2800ccab09da32626f4c3310edb1db43ac4bcd862231524cccbcd265a192431e867b27ba37a49fd899920b24004a308ce4a0030944a2b90012085266612894570cf61a0c33f945f19ca0cfc9da8998a8c74dbc153545fa7f64cb4324863d0cf6517ca30c31105aa3152a2fc25128ae4114a2ec253200937a67df8bcd0cf623cc1288de9014a3ed412982591f763cac126801f0121515614186130c0d37a633d8bcd11e6)))) (q (q (ReplayFast.packedGroup 6 0x181a995c4090cf6183430886130aee4caaa6ec417070e19f4293848b0a46014ca6e8341069253dc13e94e7073153de33e867b29eb01e41f854dd882e19f4293848b0a46014c1cd858129b9519620b944526570e64995844c87cf105c1c3867d0cf61b943fc878307260e641a083e704f950761e99397085210b4a0e807d20f150761e99397085a107ca0e807d20fd50769cb842d083e19fc340862707a64214a7a83b3084a10a4202806d02e6014c322863d0cf61664a0e85af0a42027c0bc94f31a8e17a46a2541d80a6419413e941c8a431b943fc87830dc220243cf83b300a619f41a494bd0726160424590250a421854a3254f5a72e10b420f867f0d02189c1d983d3210a10942148405016202ac0b986450c7a19ec2cc942d04960944a6f817929e6533e2c094cf204953cea228d3ea9bf01b402994df20ca18544bc542d80a6410c8108581285953c66808d070bda33fa1e9d39707a653be05f80c10186222a7a3c41f08524272445c67d1fba4c8c83443d3a72e19f433d94cd272e19f47a384050a4e53941e984a321310f4e4458f4705da19ec1e983d91a0153b61978ce4a9cb19f42028523081e1024a724f47a72e19f47a384d529ae4262a74c67d29d2149c25190a4a9d71f247d354ad80a652b2a07c1c700da503aa74c429085a4292a73c3b329cb14c485454e380a6522e0038066a8cb14a42264f479e8e0e1c445806d038e014c26a90331fdb09f4a454f47911601b40e38053013e1b8c405873105da3fb48199065040e3d1c11d4fed911601b40e38053013e1b943fc87830dc6202c39887070dc220243cf873b05da08d418393970cfa19ec1ed946529b2538c293852304e2122c1cd85770c0e184c29890690a6a508c7f6546580a619f41d9946507260f5c24582410a4e081c216903ea9c7014c33e867b29b2149c291848b073615dc3088531216d536620f842d216d5196029867d07660e4ca32844691174e5c33e867b1116533603c94cca9a701e433e867b299b10941f6488ba72e510444594d92879222e445806d038e4e5c33e88f1299a538426a909903ea10a4a698fa2a9c319f4a6b902ea01b01dc37287f90e4e1b84404873b0d92014c33d906129c20944126802b03fe08b480682b70576517c7d0814f0289538633e827b04fe0cbc30a8fe526464272a66c07700da071c029809f0dca1fe439387830dc22024364867b070e537c819827d045e08c40ff8015000a0adc15d824f0736018c7d180ad09165332a6fc06d00a6027c37287f90f0619f41a494db1ff202c4293852309160e4c1d994dd8a6240da7fcc0770dc6202c35486e110121c64364806d00a619ec125824f04a2007c01581ff1ff200e400b80630442035c0a782a3024a3d8aa6dc34900ee014c04f86e50ff21e0c33e867b0b020e6c24585270162093c0ff947aa9b319f4a6bc42929ab128c29348f180da071c029809f0dca1fe43c1867d209a4084478904b03ea10a4a698f9291e3014c33e83490b020e6ca5e848b209e107c293488ba72e5104183867d0c9218f433d90b1207e5354a1e840707b207d485b82d51f5e4c8c44580dd05763fd462a817711e1535681f81c700da014c33e809f0dc22024364901d214a07d42148faf29a7149c06e82bb091615e280ec67d203a0ecc85b841f29a314c4291501d80a6019c01c901ca88319f421685272882128ca5454c385761c4aa54d4a32132412c20394ab2139528e2078409209a52ac8545441885a071c03680530cf6027c37287f90f061c9ca2094a32096506c1369450a94719f421685270916071c03681f5284a4084a078f92a84b19ec1369424a837014c33d902f209601dc136941aa88319f421685270916148c029867b28560d241cd83930aee0ecc308826d0a62413aa15d04d29564042a07c0dd27a70aec2bc53978cfa19eca5484cf29864d2c850939728564244840944127a606f4a075441a17640ec20b806d00a6081c2c0947aa12350ac03681c705da4242a15c0b70186528a848d0bb212219ec33e934b2142105c03c906d2856533ca2090b4a99f19fc340867b086218543138d4b0bda3512a66c14f02954e5ea5484cf217619ec33e94c32696428420b806d20a640ec2c094cf272e42040e394cca99f133c060906ca99b424433d867d269650ac85050918cf619f49a590a107620ecc848932121694e5e029867b00ee09ac9cb903b049e0cac193825103fe0adc196822d0e46202439d827b20d9532603c867d0cf65324a5f54cb856e0caaa64c34107dd421604d9084a927014c85294932129531e0298a76a95319f433d94a9298553163668732a987133c26a90aca9830a0c9a48a76a97b101c0298349297952fe02994bd87660e52a5dca770e461adca5ac8090aee1ceca5a8608a8930944a24501980a6526c80c4f3d818202dc79e54b98f3e1122a58c67b00ee093c01286830d0219ec03b824b296202caa5bc48b029e051aa5ac613050552ce57d907aa963033413454af80ee19ec136824f005e19f421383f0a95b15dca3d501180a642a40619010a9571084a1bc67b04da50daa54c079084e0fb2808c3b32022526e04f80392935529e29d845ca94b42ec2498faea9473d3c5db90b4a9433ebc84280dd05da0602a4fcf991f460f6ca4a47ef8cfa19ec3f7549d813e526e37088090d92019aa4cc1530275) (q (ReplayFast.packedGroup 6 0x16c42bb86090c2625e4141825127aa092c15b8a77209516c681780532722506a248c5e107a601b4029867d0cf6416483081c7269610aca129065208626b481282071a46349ca56809f0b623484371865f1016161438387d30302203407280e30fed01a621883d30cfa191431e867f0d0219ec1c384910c4e01a404d85991bd6401481285810a0f221c7524069886219fc34084910c4e141c1c383d300da014c322863d0b3201a404f81c7210a37ac82c4069870e18f43228599086219fc3408627076619f437086e510121fe436487830e4e507424585270efe37aca52805b00d137ae30a900480d3122c029903f294a019c0348005029e08b415b814a8eff0e1c31e86450b3219f482c902520e241b42cfc6930b023aa2248c50707660f4c33e867b0bc21244183826f0c1a18442cf8ded262a37aa248c5070cfa12440e394fd0a4e148c24585290efd124628383b300da014c33d8491013e1b8437186e51012202c3fc86c90e0e1e0c393901d05da40a4a158a7700ce01a42bb82b7000e053c3088393015a122c09a814b1f314e5e0368053013e1b943fc87830dc6202c38386e110121b2411a83d30cfa26b4472818101a6004c00180dd07260194a5b8f968923124428383b300da014c33d809f278e52bc1369451272d4f1e0368053013e1b943fc87270dc6202c38386e110121cec36483d30cf64084822942b00ce15dc00180050c0e0604116861306120a0a248d059208652bc1369441092241b29d9d07b0b5e3aaa80ec3d300da014ca7f47d98cfa19ec4d690711a46349c2f28d248a4341b42498f968a0f0ecc1c3843107a6191431e867f0d02141c31385990a42071c84290050c2a1f6482c50058cfa19ec7598eab0bda3a9a3ecc053204a40142c086b68a43141c03e85070fb208d40368053013e0e1c31e86450b3210c433f86810c4e0ecc9d9901d207640a481f842505da148413e94f2a76708d41e9901d2052542c81f501d80da014c04f86e310161c1c37088090d920f4c0b9942b00ce160400190851eba060280cd0592a1641c23ecc67b016202ac0b984310766141c3ec824b049e0944017838700da014c04f86e110121b2480c842f29be407280cc67d0cf60fba3ecc3870c7a19142cc867f0d02189ca1690548a0f02c41d980530cf610b428381c929fa40ec836832706560cb415b87d92976414a3ecc0b1015619ec127824b03fe09449d94507885a02c403680530a0e0cac15b90192076027c5d787d8a0334064058850706560adc193832d084e0ecc0368053013e1b943fc87830e4e4f1ca0394c72065501e0368053013e1b943fc87830dc6202c3ca86e110121e7c1d983d30cf60d24a5e83e1072615dc24586090502184c11b844d0a5254029e3c0b100a641941a48393092650bc7cb50198a0e01b43ec50118aee513a3ecc67b016202ac1d98327065a1f64125825100a6027c37287f90e4e4e3c802c0b106560adc055940720491f66029867b2086408404f942b296a1b82283c42d076601b480c842701620ecc036805328921244a4d9004892317841d9843107a601b4029867d0cf6404404f83490dc21b8c9cb93c71012202c2bb84910f3e1e5430483e10c26153422685b50a0e1f6440887fb0ce63ad2a24c427014e02c405583b300da014c33d809f0dc24e5c40485770f3e1824309844d089253ec83d905907ee0fcc4bc8f41289241d27a3cf472a0a541ca84950d2a1651faa86d07f083a41e2a85c67d05da1a4c6935509aa0a42dc20e90a4aa0f413c20e904aaa0b1084215909ca8ff19f433d90a120a642ec9a582ed28fe42b2848c3d300da42ec8299091215a540e1a49494aa0319f46938d1d0a0e3462a7fc1810006019aa7ec1c703924202a7dc3d30cfa4f1c17685071a4d4e5e37287f90f061b8c4058707297a52fc9cb907a960f2c1c04f54f98cfa101433d8afb287953be34985171d520e341e78deca9c70bb4a67c3db02fe13f41ee548b8f0252264058794a83b014c1d9941ca8f3538c1ee546f8cfa19ec205840727e151ae2558146a857014c04f86e110121b24033800528f5145e3498516a83b0e1c1c9839906820d24a7b827d21614f1e02986e30dca202c3fc87070f060e4c9cbc1c707a601b4009834903020bb4a1543d3a72e53bc1e943e7a78e42121e9c3e700fa0f4a995c09f27be04ea1f3d41d07ce0f4c1f6c0530cf609bc193832b0c1a184419682b70c2615dc2c8948928f240ba1e9c3e7272e19f4a0e852707a651ba1f3c3e7283a0f4c9cb806d00a60fb4842841729ba1e0c3fc86e5013e06f403e87898cfa4caa1f6c67d272e5074291946b081e0fb47e894e687db50741f3946b081e4e5c33e852709160f4c33d8789015209bc1f6907a8f13014c33d860d0c22184c2bb862120fe41a4a458327072e0cb43c4546b87ce4e5c33e941d0a4e122c29183d300a619eca35826f064e1834308832d0c2615dc310948b20d20e6c3c4c78905061dac3a2548b86820d24a7b90a8a8cb027c37086e510121fe4364878329160e4a995d07f26463f7a1f3c3b3081219f49cb941d0a4614a4293848b07a601b4029877f210a4cac0bc809f0a420f9a995c63d070e19142cc94cf28c91dfe1d9840900a64cac137826d208a40a4103877f07260d041a494f720f51dfe33d877f0f0e20243e0879f0e56113411786130aee) (ReplayFast.packedGroup 6 0x59c0fe409582ca01b4029809f0dc2202436490a5012a019c1d68f990751239e28385f902ca01a41e986830cfa19fc13890551faa412c7a383d100ba23c4a3f8693130202cc067833f290a3f6211cc67d0cfe1a0433d904f0c4e42dc3fb8577047240123fbc077013e1b84404873b0cf62c1ca3d82b703fe4f54126825104f50fb603b81650cf60fb2283c0690fa601b402985f9013e1b943fc87270dc6202c39887070dc22024364816507a60e1c3fb850711ce0bb481494812109239e31e86450b320f4c036867d0cf6348c69388e7030205fc690801101ae06342f6823b1f02524c1288255009a3d4c066808c8a0f18f42fc8645070e166403487d302ca0f4c03680530cfa19ec2839029208a421403b85811d4a51ec75481ff0bca221e126825112f1141e1e980690bf21fdc31e8645070e16643e9806d00a6027c37387e50f7e1b943fc87830cfa141c81f9021110e5374a77903a910f02c420d8ff9069240ca283c3d300d217e43fb863d0c8a0e1c2cc87d300da014c04f86e50ff21c9c37088090e76059433d8887175e01dca5880a50a0e184c4bc828304a24f5412682b703fe08b2283c63d0c8a0e1c2cc83d30cfa19ec6f585810a0e40126f5c3d300d21fdc1c3806d00a6027c37088090d92524c1e5c3cb08bd2ebe1c3867d20aa3ccc2c08d21062e3aa2443c3d300d217e43fb863d0c8a0e1c2cc87d300da014c04f86e310161e540b2867b015602c420f841b110e0fb612783ed0495221e82a90910b02520a3fbc63d0c8a0e1c2cc867d0cfe1a0433d90370c4e42dc2c085071d4d1fbe029809f0dca1fe439386e110121cec33d8a77295a0c44a2a45f980d217e43e9c1c7037a1e24a7e45f98bf21f4c0b283d300da014c04f86e310161c1c39887ef20520bb40c0801127ee08ea3f7c6e50ff21c9c21080530cf64e442bb87d98c42181a3e9c16500d240dc83f8207038e221c12990148bf3059433d85f9084252ac82281c7278e0eb4310860d014a117a2fcc16500d219ec81b904f20fe01dc136824f0496071c1f6c1ff04a2221a0b2c16500fa0594034943920d10596034906900da014c82c81c702ca027c37386e90fca1f043df87e707da418420e805d20b241c40e383d3175e41b480c85170d26410c2458513296214a405285b18b62184c2fc83c50aee0ea22d8c41d078a11821f6d059038e01b40298165013e1b943fc878300d20f4c83890690efe107ca6e416580d241a42109059038e0f4c0368053013e1b8c40587070e621e540b2906107b6509482189ad299d059682c81c700d241a41e9806d2956410c4d69397030205fc1d880d301ae03740c6905d1ed23e5c0b2804d024101a61e9867d0c9218f433d8069080a1024206840728de1fbc1f687d3269607d483d90330b6251023e9c409080e51bca6990988b630b547d1849185da0aec62643db8cfa19eca014069892201f43ec85b1086219fc34084910c4e01a41e9867d0fa60f6c0e381c50fee53f21edc4910b6210c433f86810c4e01a41e9806d00a619ec1ed908520523d7430a8deb00ee15dc4bc947b04a251321edc49100da014c04f86e110121cec2d884310cfe1a0431383d30cfa0f6c30a8eb31a4a3e76186828287b70f6c03b849100da014c04f86e110121b241e98069086219fc34086270b621f4c02e87d9207e025403383ad076a42541a783a31f33122c255940f1f5d02560368053013e1b8c405870707a600cc0018005006a05f44438f53031a094404a43db892201b4029809f0dc6202c3ca87310e0e19ec33e83d300d210c433f86810c4e16c43e9934b0fb20f6c29394e129d223c4258848b281e527a7aec67d0cf6421483c90450c2a4d2c9d947d98b6210c433f86810922189c03483d30fa610a4a7e867b0cfa0f4c0348491086219fc34086270b621f4c9a580b1015601b402987d9210a41ec30a8eab12f216bc128824b20891f661e98069092210c433f86810c4e1f4c21480b1015619ec1ed824f049607fc1288887207e1f6481d488780da014c04f86e50ff21c9c1e9938f045a0adc9ea43db80da014c04f86e310161e5439887070dc2202436484310cfe1a04248862700d20f4c0b9867d28fe1f643f790551eba0f6c80e8d25087a0f723ecc67d0c2a1a4c75947d38c8a18f485285991bd516c6218867f0d021244313806907a619f433d905920c241c43ec934b20ca1f4c5d7906d0d2616c44434baf8cfa5352443c1c700da014c04f86e90f821f9c37387e50f7e1b8c40587950dc2202436483d30d26144c2fc8441087e51e23e9c077204a071c1e9806d00a619f433d80b10852093c83681ff0d2651ec2d8ceaf0bc63aca248c069092216c41f6826f06560adc0368053085a10ac81790a103923e7404f8baf209516c6830842b07d9124603484910cfa16c43e981c7038a53f483c87f7a8123e623e9c069092216c403680530cf61f4c83c9029284a411410394ad0c0e184ca2e89788fa701a42f083d300da014c33e867b013e1b8c40587070fee0bb46918d270302004407280e3110e34842a6865f0b0a51dc3e948878b2252b481747f780da014c0348491013e1b943fc87270b621fdc82593c700ba16441d683b5074a0d3c82347f78cf609b4a1286110aee506a2d8c3d300da014c33d80ab016210b421594fd205e41e404f86e10dca20243fc873b0e4e))) (q (ReplayFast.packedGroup 6 0x124c19688f11f0534860298faf20aa40fc0e582bb274e20625dbc67d00ea062c07480d327f601a411f805300e2104c2d790211eca3e4c0a982bb02721be43f286e7013e02fc05b8fd9276a3ce23f8c0690a0e19f403a818b01d2034c9fd805320aa42ec40c806f0fe21be43f286e7176e027a503c9f9145e0c5c5034d1d8cfa01d40c580d327f601a42838faf294a40fc15d8579176f02fc05b8bb69a3301a4a194baf80de15e2506c0b1015601a411f867d0cf6107ca6c84251f9242a40c585af0056093c82749a18c7a19141c3859920a628344d04a61880a01a411f80530fa601bc04f86e50ff21bdc40c85af20663e8c4da8f749033014c7d78f81136a40fa3e9c405016202ac02987d320423e4c03882bb013e4f7c53045b18766030c20280b10156014c0f987d31f463dd4037803702a62062217c0b10cf602ac33e818b0056093c07480d327f601a411f86490c7a0b5421784250b62072c7d78fa30b5e3e4a2d8c0c3080a01a411f8053175e2834037809f0dca1fe437b85b100a616047d78f81136b0aec4da4baf870e18f432285990186101405880ab00a607cc85890330fa63e8c7ba820700de2eba217c3870cf602ac33e818b005a10c41f7842e976f3fd49da8f52975f0aec0a993ad198d283682a85812041268682a90211f261a4c15d8cc691cf01a47e68fb90b020e1c31e86450b32030c218840500a6141c2178fcb0d26268404f86e50ff21e0ca6448e582a6018a3bfc069085a141c2138405015619f43bf8fc7215a40cc9fd818b1f46034c15d948e91174ea4364478180ea1e023e9c0690cfa19ec7e3904d0f0350340c5477f80d208fc1eb83d28a0f072c0e78fab27f63f2a1e9c0710766014c33d81f3013e15dc37086091012184ca5c41f380a601c49e894bc80d301a405f80c103e63f7403e826f172907ce1e980690182030c0f99069017e19f433d888b20b241c483686930efe3abc8308507077a3aa482e85e31d660f142d28ded1d4617e61b78e628a0f01a406081f3018602fc44583d320d21dfc830841d016a0f141f3c5a108bd07ce03480c301820f4c33e81f308420f9c82c82ed11ca40942fc90610a0e1ba46268baf26c517e60f9842100d2030479e867d07a6030c1f3905905da23948128bb720ca026404b806d00a60d2428386e9189a4d8c173814b141a0514245806101a60e4c0c093af0f01141e0f9842100d2030c06083e720b20bb41e980b5204a02fc7ee809700da014c324863d056e0b5453b82db02ce239c39541f380d2025606180c120d101a6034809500f905fe02994c0812b0254034867b080a09bc9e24069812a101433e87d300d2521c84094d520f101a63e980690bf2141c1e986830cfa192431e867f05da05fc991833f0dd2337416a832f03ea3f920bfc1f30cfa0f4c28382ed11ca1f4c03485f9012a40ec850817f189a1ba415d8fab175f0b9c4c0c4ab029505fe17683d30cfa40ec04e806d00a60adc53b82db05be1cac66e87c1065e1c347f8817f019e14260c681f683e7025420287d31fa2141c17683d30cfa349c04a85091a3a143c68c84110d5e2394341867f2132260462686e905760cfc0f781f305c24e245558a0d17b2051408280e71ee92606324863d09560b52473c7c103ee1c340c6817e8fa701a42fc8507012a101433e867b081e52cc04a8415081e0f4c17687d329a653923e9c2350d0619f434090ad176e09947a787c984aa2d1a034c507012a01a41e9867d0c9218f433d907f05da40dc3e9909d269642a420894eb0f920aec16a8c4c8fa70254034840f082a42a4a6990b48bf341640349069012a0f4c341867d0c9218f433f85f920c20f6c208906d264607d419f82d50dd34f54a3a45f9812a103c20a906529a641b2283c095080a0f4c341867d0c9218f433f867b0a0e1fc42fc86e90f16105c20987d3264653e419f8fe9269607d416a907b065e51d23e9c67d0cf64fc23c5c67d29a242ea374c09500d219f433d90b7082653e49a590a88bf350148384507812a0fb482285071faa0f44208944120a5141e20a94a329a6414a1f6c405295e5094a5443e7a0d250dc8214095812a01f404a81658bc20c1c1f3409580d21f4c0b283d300da014c33e867b0bf2027c37086e30dca202440587f90d921cec38387950e4e141c04a83ed20fe41e48149085269641ec9c894950aee0d141de907487db0f4c03482351e8e19f433d82ed1a463f441f685b18f1640fa1f6c0690fa601b41e982ed0302000c069867d11ca349c0298a772722018c15b8baf029e0514a5040958a0e01a43e9806d00a6027c37387e50f7e1b8440486c902ca0f4c04a907f20f25434814904500ba52c405283ed077a41d401d8067075a0ea422e848b094614a4288908087db01dc33d857728f60f140ff824d04a225e411cc61308bd025628380690fa601b402985f9013e1ba43e087e70dce1f943df83d3012a40fc817902129c240dc02e841d207652c428b86930a26029424585290b61025628380690fa601b402985f9013e1b84404873b02ca0f4c33e867b0472239c03b83ed0fee02b405280b10aee02544c08baf1d5e178c75989790b5209441d2802f04992ebe33e867b0bda17a47ce8d2293031b9c3f287bf0dc2202439d867d0c9218f433d900d21421a4c75785130bc614a41419423065a4f547f282d511e3) (q (ReplayFast.packedGroup 6 0x202c36b8091039a06fc8408fdf0f124ed47a083f70101024603d80690e5e3f0433e8075031603a47b6815305021f8436488090de61b8403880d300a6027c09d84050822122c293908080f719f403d80690122141c2128527094e16c2048c67b0cfa01ec9a5807907a201a404883db1f8a40bc06093fb031603a4389409180f6024433d867d269601e4324863d0c8e07cc9fd818b05aa00b41f8842f083610947d39037216e42d425b82bb0d26124c65341f381220f4403480531f9a3efc7dc897b082e03040f994f706a23f0c1d8942b0d6e003411741f380d2106c21288e71f91024633d867d269601a40298427295e53dc016835126fe3f0c7df8fc51f724f3c7dd803b0762030403386c910121b84391809f272210242bb87d91f9101ee03d809100d219f40f993fb047e072c28394d71f4108fe048807b03e619f403a818b01d20a049fd87d3012201ec0f9807527f60a0433e818b0056034c074831904fa08fc2088413080e1e2c85b423fa8ae01c433e8075031603a4069828127f6014c04f86e10dca20243fc86c90dee20641e9823f1e6e3e3c4728f62847f01c4029809f0dca1fe439386e110121cec1288069047e09fc2f1947b0462080415d8f8a87a7014c7cb8f69136a409213ec67d00ea062c07480d327f62edc69041f380d23f3468c8fbf1f8e3f147dc8071082607cc0e5850703ea3e0a0f9c0c100ee01a411f80530cf6027c37086e510121fe4364873b0e4e07cc7c182bb160e08b42f181ff110d07ce060807700d219ec0f9802b01ce09341278f5904a202943f0827f04f6053c0ab8615065a3ec49ff8fc883e701a40f9945f1f6907ce02e814f28d5064619781de812b419482185af20e101ee0488069012a4fec03d85070b6210bc506407b8122025433e8075031603a4069802b0c9218f49fd82d505020e1ca1e83190322149c2918535097214c425d807b140e0ecca7390b7206e01c4a6d8bb68323024404a807527f60a0433e818b0056034c0748319070e50f4029827d013e1b943fc86f70322024404a93fb04fa19f403a818b01a6192431e82d505020e1ca1e81f307a6515c12883d884fb191c31e8387096e19142cc807121623e8c856827d092625c21ecc3870c7a19142cc80531a3a4e3c4bc8581288a0c2458343d3a0ca4d8c7cb852100e215e20f9c09500ea4fec140867d031600ac06980e906320e1ca1e805303e626843f8806f1fd90c6633d80b1049e298204ac3870c7a19142cc943d00d219f433f86811f9a3efc7e38fb90b0202540e085071f624c8c3138fc929e6185418c8ed8812b160403880691f7e0304029947b04023ed2048c095012213349fd85b101220254266807527f60a0433e818b01d223c413680d300a61abc293848b07b240847c78f63206601bc0a9813b0de61be440487e50d921b9c1e9809e87b3024433e8095099a01d49fd82810316008c074802d0cf60f6430394150e250f66048867d0d5e149c2458095099a01d49fd8281031603a4478826d01a6014c2bb87ef272201bc103872b295a1f0436886fb07a63e8c15d813e87a7192431e82d500d208fc341867d0cfe101c1ec83d30dd24c8c19f46af81220254266807527f60a0433e818b01d223c413680530efe408479b8f8f1ec640ec03781530d5e4eaa3bfc091012a133403a93fb050219f40c5802301d223c4136802d0fde1c4ca3e877f040e01bc0298577295a4e44208872b1f563df43e082bb02a64faa478c67b0c22164481785b10e273e843898f728fdf3d943898f92899b01a433e8fc71f8a3ee4a6a80691f8a50947dd8207047e01c47df80c100a619f433d85071f964fb4a5687ef0c0e184c4bc8237099a349a04ac091012a4fec2d882810cfa01d40c580e9282609b40f987d3a0661dfe7d18f750e270aec0a987128b6301a433e81cb0382141c9fa8f86850302fc06093f91e7907ce1a4840f00e219f403a818b01d2034c9fd8053013e1b8437186e51012202c3fc86c90d521bdc39381f3050206467c78f6303225262140c67d00ea062c07480d327f6014c1038017006e3d5c15d8a7683e719f403a818b01d24fec7b28f930502408204ac09100d23f1c0348fbf0d0619f4324863d0cfe3ee404a85270a46129c29884b90a6a3e0c16a8fc9067e3ec415d83b3065e317204ac0691f72504c1368fbb040e103c03880c1047e014c33e867b0a0e027ca3d86e10dca15dc40487f90c0e1cec3cf87270c26188413f8283045a3f2411b8311076611241eb8d26812301a4029867d01561014210842d08560254283809127f6062c07481f321323e847b98071006e054c9d541f3816219ec055867d0122062c015824f01d2034c9fd8069085a141c2108095080a014c3e9806f013e1b8440486c907a607cc8198fa305023dd21e9c095206e3e9c7bc828182a61f820f9c349080a01a421685070842025402980b10cf602ac33e8091031600ac12793fb01a603a43e9806f013e1b943fc87830c9218f416a8647085612dc9c0823f0d0619fc1d985b10efe0f4c1c9857727aa1ba41fb852105020cfc11b93b503de54047a7409180d210b42838421012a10ac20280a7016202ac029867b1f7e3f1c7e48fcb1f8a01c41e981f307660d2404f83f307ee15dc37086e51f863cac30488090ff2012c04886130f3e1e0c128844d28320e4c14085291f62) (ReplayFast.packedGroup 6 0x4ee02a813a827b015409e413980aa04e21eec07107b902060358080848301bc12043e180e20f823dbc8010fa91e36400878c8eab20043aa47b590021f2a3cec80d0f391ce640687388d5b1fe4356471d8ff21c72377c7f90ddd1e4e404948c8d4b2024352477790121e4a3bac7770ee91d863bb87608e9f1ddc3a747038eee1c0a3d7c7c50f691eae3e287ae8f231f143c847a98fe61f7a3d3c7f30fad1e3e3f9878e8f371fcc3e64631902218c23b5c8110fa111d63b584748f2b1dac3f4478b8ed61f0a3c4c76b0f4d1df63b5877c8f071f043f347218f821c8235cc7e50d711dfe3f287be8e2f1f9438b46a990161aa238dc80b0e3518c63fa863089ff1edc27f44758f5611d235cc7a908e9005e35c80168d6b1ad400b46b18d62005a356c6ad002d1aa635480168d4b1a9400b46e7817e014c373476985da071c18e476580a606f40608157006e063c373476380ae29da39bc0dd00aa4eda398c07726a91cbe03b93528e57033c99743e980f20fa215ac65505690fae03c83ea87df01e41f745cb8cf6172a127c077049d091e03b8246849301dc124424b80ee092a126c0770499138e33e84e28b9f19ec2e744e58cfa1392273c67d09cd138633e84e0874b01741d2414b80b6052a0a6c05b02990236039808c812701cc049414980b605220a3c05b028d15d632985748b9b19ec2e645d18cf617422e4c67b0b91061603a8184831301d40c444e98cfa13a21d3c05d074d0ea602e83a8874701741d1416382c63a3a393c35726751c8e0348f1e8e2701a478d470b80d23c5a383c0691e251c160348f0e8dff01a477f46f980d23bda37bc0691ddd1bce0348eea8de301a4773408f8356023a374c26f2821059e37f823c828b016c0b381448dcf26a4031416180b605845c846e58abe00c2371c0e70dc3016c0a246dd81821f8236bc2fb04c11abe062832f04f5142611e87310e6e202c3e0873d0dba09ec03f832d0a111aae9f38730811f01cc065808e8cff01cc9f9452180da14822d8c53b08c1167e29a81f883f714d40fd43ab80ba0eaa290c1810482061e0c3870a8a0f033c22f44cd8f821da2217c057038e51cc2178a76892330f4395442f8e4e1fe43b243f18ed61e6a1f6c8090e09027e9ce823280f701ec034809f1e2d0f6603580bb04b200fc03f4281802e2334395409f80d23c2c1ec8071270206840c693b527f601a433e8f071dde50fc7738eeb00aa072c01e83ed00fe1b5c40586e30502027c78d841126463c7a1f6c06904a20954a2b8f0287b34fec0348f0728763bbc77b81cb065e4fbc77580d502a201a49fd8eef00aa01c433e9381031a077c38a87170ff21f9437b86e70276027c24584050822149c78f427d81aa054409c4265805a0e0a0fac02f070507ce804824080f701ec04ac0691de501ee03d807d80d23c2a03dc0691e2e01a477f806d038e01ec03e867d012a4c8c33f86810c4e07d413e841307a607cc33e932300d2192431e8f1b0c2a099406583d905aa3bbc15d8c57061a33421ecc167176109960348f1b1dce0fdc681830d1c9107d633e9323038e01b4196827d08260f4c0f9c0691dfe4f3478d805702cb027c30a938a812b01a478b816500fa01ec034827d07a607cc78f8413038e192431e84d90d261ba416a816700da01a404a80cb03ee07f40c681ab0a523bac28980d70f8605f43b5870e812b19f44be8095287e029404f81fd0dce14a43f287bf0a2507ce03d827d00d23c0c992950b1e3d059603e807b03e60b6c0b2816700ba260203ec0691e2e01ec034807d07a6099477b80691dfe09f40e3806d018a015c209809f0dca1fe43c1832f00d219f41ec85270916503c77781f5282e3c4a1ecc07700d219ec058841f049609449eb427d80d23c8a132c67f0d060cfc03d80690cfa3c8c77b93251e3e0cbc3498d98845f015c117409580ee1a0c340867b04d2092a03ec67f0d060cfc03d807d00d219ec7918f031dee16bc17694ec80fb19f433d8095135a524203dc6810d0619ec03d807704da092c127826900fa032c0128235038e01b41f680b3084210b4215942107a609b433d8077049609440348eff264a4f343fb901112f101f603d867b00ee09b41258251046a0fb40e3806d00fa0f4a11dc0c5284501f60348eff1dee50ec02b832f271d01ee0348f170cfa09f41ec932307b60f4c13280cf0cfa4c8c0e3806d00d23bfc03e93251e3e015c103841100f6059c40587250ec608ec76886e88477016c03982ed038e01b41969473056e051400e80d303021c2c3f2873527e608ea132c2ed0d061a0413280690cfa4c943e48ee687b319fc341833f07b60bb41e980690cfa19ec77b832f19ca0f6466e43db80d23c0a1ecc3d719ad0f4e0348f0686331b9c04f4281880e1aaa13ec1c700da01a477f8f1b1e063c1c02b80c9080e0bb4103809f0dc6202c398823b04a63bea0b2c0690cfa3bfc7778f23264a3c7c15d8164847f107c05941f38c7a19142cc80690cfa3bfc7918f13264a167c78f418b97c2020a0b2c693195d01f6324863d05aa01a433e8eff1dde3c2c992849080f71e54398870709b201a4a718f0a80d301a403d807c81231f94378407b82ca01a6034867d0cf601ec7e08075031600b404883ef20f5024603d902900e201a403d872f1f8219f403a818b01d23db40a99381031a0a04a2987e10d96))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc78381b4870b151c1c285b286f3178c2a685b286ef0ddc1bc803084cb007413252fd86220cca768c07900ee3b42963c547252b159c7e0cfc10f9d496e03980770bba099a79bcf3700cd481621e8616a3fb01e403a84e4a38f471c8cd83f32329471e1fb83fb247d46ce1a49330a35f188423051a7a6221a5a85dc5d90d2142de2f08696a16b1ff43a483d4a16304349b850ad8f361d32854c287020a0aa2852c07300ea06e241cc2fd00e601d441c48a1862e4c52435c25704a646ba42fc7fd0e92516a423d1a704aa4a5241cc1ef036d20ce419885f1072043c423485f820e041445048339066217c086886a8b7319a49ad43d78a8e08dc1eb85b8a143162c328509d8d82185a84cc7a90ebd42562a38566a12305ac37050818cba4202842d357102941fe83f82c2a1030b0c33b907f8d8a201a17cc65505f141ee03c807508ee139a3f4c65d051a0aa43f482c2a0f319549b4507580e601d40f481b684231974146830926c1083e10782110ca141c603787aca0db265c18193b8a0d3103c1a4839b29160f82832c5350a49418602b82010d493c4e1a78f12a0bb104c1a485810735416606e8ff0a0ab04a4a7a505380e210443c9504f839e50d2826c0bb018a430a825c2010441411e32f8696a08b10ac1d4504386724b4281fc0dd038a01545e694350af21aa4592838f046540ee199876f0ee21d243ff930a901f203c3fd50378a8e4c72819c56d205f4c6c33a502989f2392a812c5470ad524e6812891106de24e2812c37106d62472810c4ef1c09388627c8e20a03b186480cc6c1100540567cb930c858f033c0659186857f0afc31582c6a02300d41fb80809333266403f500d80ee09ac05940f381e64df2804d3cb0bba0e0a802c3ad08b93fe635486ca9feb00dc0314ff180aa4caa355c27b0d56242a7f6c20304a608f27f4c61505053f96076814c9fbf128c21483a88f6b108c3da4fdda38e128c8e14fd9837e4f8c09e4fd584d60c8a3a5c74b0ee13f4611b85e5258d3f3618b937a9f97150425f845e9f9315142b3412988ee138a091c129003a048a7e3c5e50d2d3f162e986908f6b0d5c1d243858aca1ed43ee437b86f600841c24fc380960d441be4fc18e9e0a9a7dfc30d05e5096e035806f04b53eee33784b69f731a743484fb5850e0c4416142f985f21a427d8c75d0e960f527d7c50109c516de2f285b69f57154c2e44fa78ffa19da7d1c69f0d213e862ab855500613e76038806f0b6d3e6633b8f97919e0cca4aec1ed0165096e13a825a927b24f427c895c9f2718dc2e542f585120bd27c7c07100de3e1a7c5c7ff0fb93e1e2a385b89f0709ac1954f8180ae1e1ca1493a51efb50d4006822e9ef301c420987929eeb0d3c1df83a29ee7012c9dc4f6d9ee607147b64f739ee647f40e6925a9ee7072c0e381cf24093db60e481c724713da606180b7018246ca445c3951116019a11fc0cf047d3d962ac85c8863b0cbc3d684cd0639147e28f847709c13d8e07681849ebb03cc0c246e7865e07043734f5983960aec09c4f5788ee14642704deb8baa37aa5cec185173a03d4270488784a6080c4434f538162117a7a7c6c900cd3d1e02593ca9e8300e403346e58ac21b922cbc5970816105497d4597a60a102497e45958b2a165c328435986b60d643284f3d99560e4a0f9c06f05da07ca79cc7210d693cde35f822e9e6705c40fe4f2b87860e8a791c16b26513c7e100945f1e371afc1164f1788520eaa789c3c107493c3e20587929e1712ac61e4f0780924f2a781c035076a0ffc032899901013bfe30985f49df700649dc4ef7a7864e124bec20700de015ca1a8b2512f93bce02d80b282f70bb40e3817a9ddf0c0c775c5db04cd1f9e101823d0fce0892773c60f0c1a3b462ac85ce9d670d0c1c946e980b61ba2757c147005a0e8a753c35507013a962168a069d1f09bc99a4deb8aa6173a6ccc89103c1348627a81e09a3b0a241774d1987fe020261ec41d07452ede15387490ede0cc25d8c41d08b92e4631286230d212c1e273852694ef128c1d14a618f264e12506c7932971281e137860e936b04ec9a3817c935b129c0a549a98226024435849a1869e0eaa4c0c2b70af125f611682b706451426060806f04aa00d4284497b815a0c8a4b8c6cd00cd23c6215834f0749239e32a82e891cb14f434848cd865a07f2131c5d704c1097e131868f04bd221ea18823c90330f041c048118f3e111a406c32d0645202e00288098d9a018a400c34f07011fe6066845e82cf01bc129820302cd1fde37680628feb531403347f38eea0cca1aac35506a619423f8c1c90f251fbe13783288fd31d443a347e78e3a1cca3ecc0bb007e09643ec473782aa1cda047c049011d1f9625583a28fc319fc13f47dfa84e0e52281c1c90a05002603880088fb301ac9f4418b80d6062a3ebc05728f51f5602b8b068fa719749b546b780b21ada3e8c1bf27811f3620594188f9701c4a4a47c980e2540a28bc4190a2d09f60df827c8f8b06fca4b47c3837e51623e0c409297d1efe034932480cf014c033406380a6018a032c05300c905ee036817a845b015c116408380d6020a11ec06f047905f6036817c830301b40c0439780b20e5a1cac059072901fe035807e87bf01c41ef439380b20e4a1cdc05907350e6602c83988467015c119423180ae08c209fc055027d) (q (ReplayFast.packedGroup 6 0x1c040af90df21b608541008907045a0cbc15b87ef21c108564158051065a0b6c170827b1186229410a821b27e1027e415809f131150f606490dea1cf016c86a80a3039606fc870942121b1027e86e805b21aa3ba4379805128820d2c87682852141004e87583ad013e131c86e805b21aa02bc29a90d9037e14c487493f50812031c009838d288a50f4038806d21ce435c26e9388a88b437410090daa87b06fc3eb434d841608243184013a1ba016c86a8051105225d4a20943d057650d42bc94290026037c070839b0b0615f42b8434ba86a50a41cd8013069a0d2c2bc82bd0ae151062c0943528520e6c009834d069615e415e82b90ae319cc31887fa813f027c24ac17121b1027e86e90eb00b6435477486f3075a01740288027003206fc8d285310a6643a49fa8409075e031c1c093ed0ae2436c3488201288243b42c084950b3219b4a0890e10576207c04f544180b614c487493f5075a009c00c8381018e0ebc204814f21aa51041c6859d092951062f090dd00b64354028882912ea50b4a1ed31512ed12564cf895b12de123c24a84890d8619caa11c3ad015e028c2948443284650f422e90e8a87f016c86a81bf21ba01748728051235e437c87680c5082e1604a1f839b001e004c7f8543f8f0a50a49a09435001604eaa1ec529282550e69e6916285f3008c00c869f0d220be417e811ea0f3008c00c812520f204823c8c791100950de0288bcd0f5a1f5c35493a50b0615f406f80e1045a18c49f887fb0ce6215aa09c3ad282550ce79993d11f45508e1d69413284550c63a482aca847110c1d680af01460174a11845d23e1508e22183ad004e00641d893cd23d6508c1bf51f7a3b60304100805b238a3ccc8e99345037e1f0ca2f94c3056e1b248f393b10fde08bc2c091f69e67028c7995423a3b6028c2b191d700720804a118251044a1c7438d873f0d964784060827b00c60cb40ee814f03fa474aa11c0a300324f2c8c3942304b24782a11c4f510e9502601380190ca60e047b753f782e24f429d6d175037e45c2948c035275549fe1d693cca4a33e04007839a836306c40464efb81463bea221c443234b0eb426051a1a34249440ca91a4a343066c0c791a0a4bb055494251d5a5c6503c92e44438886053c7fac3ad099115ce2b986909fbb017402d921102a64742297c5470a474cd433c4443891614bc1da8523086e110c22083ad00ba016c0138019275a4fdc7ee83811fe93f767ee848b076a017402d8ff5a7ea48ec0b8803701aa3fd49424fdd8916502402e805b02e23f74912926d23b200dc06a8ff58fee1f127eec1710ae2194c2b1805d00b6008c0128ff51fba4844924921b006e129424e820128be194436586d10e361d0c11382a323aa48d416482a0a3ab017402d9423245d3fd6329848b24fe017494886c928be3fd48ea529180a24f0c09d800b0f2549fe0b8805d004600940e581bf24fe499c94884a5093a3c7c32882b7064a0b8c150542f8cae1a529d6c16f275950b615d8fd88a5f10ec291805d22ca209421b8443015e14bc0a7816f02e2439488a942d09161492a16c05d00b643ec0df80d51fe114be02e8523225e016c87d843708860eb405184c7091614bc88a81f903fa0ce48a681cb0576503c88381a30342433c872806b01aa15e2a12c2bb0665508619c81fca83b16ac2bb9125283708043eb45238882148c21d8940a833009c00c85d906fd504e0b784c8a7f70c349ba4523875e0ecc21b843b2826148c8ae49b5815e009c9fd4523875e016c1d990f9075a13242609337029e05bc245911327ea06fc06a813b0dea522429184cb136a441426e9159282f0d241ee4523815e148aa0ac02326f9504e0138019075a16941c05411815a503619b8328a81302bc33e85230e45501e3a482a6a80b15142b250b5a16a19e2a01c2bb27b5440ea0190c3032a440aa01c19b031e43029ffc21d0ad94fee2e983ea91170054002888aa7f30ed491d53f78876210a9fac05d27ea0ecc1da91e8a7eb01749f9d0e5075e438a9f8c131025a4cc29f7c6c927520e4a9f6c02700324fae2b98380a7d317743484bb7850e2eda9f3cfc11f914f8ea38827ea7bf008c00c8121060204929ebc23310fa04fa9ead0fd02a243a29e8c0a303fa0bf40fc53cd815e028c22e53c7972211829e2c05b21fe446c0a890eaa7830cc49dbc77510354ed63a482a8a68b05540ab91c4a6774cec9a253b3826a232a428c851107e0e3442453ad89e621128d7c0af014646ba35bc6b7045d4d860e281c726c14e9e100822ea72f111c4b8c9710f451dee20383f307ba0dd43bd8796a72310ac1d2538b8ab217429c4c35107d14e1601f820304ae1ab4399823ca70313640c0537b80aa07343d6435f88f20d7c328536b809a0e0a9b4c1cb027d26d60e280dd031e05444da42778b0201c42d782070fae08bc9e4872d04ee1e542fa536383ba4d5e7cb8678a6ab344c27c8d02a6a7109c2e1835f07d5397e72f84ef09da381a72fce5f1c3f13e470f49eb82e60bc24e2c9eb268e27140868ae8a68f04140878a4693d727ac544810718394d164188845021e20da99dd33b10ba0434433533b820e041444e53358ffa4c642b2532f8a8e1534718532b8cde1942992c6a126894c8e1b7931b8a8e1592985c47709c21ed425b530586da159204dc67b013609bc3044f078d1e) (ReplayFast.packedGroup 6 0x3da48ef83ad098e0ecc1d88013082a1bb40e6849302aa20a44ba91eb256e4a7c96c82010d7547ae05780a300a2117c310853b24d6510494551df875a004c37683b1076605bc8edc05b2382124c8ed4f6987660ec43768013075a122c8ed816f1ed1476e20a8069015e028c02d8051281247ac8e093cd08be18940e6853b218a473c8ef918102aa01ac97c4f6980d20eb44c284c907660ec4376805b247e4adc2458023003214a4090818d253e08047b4928702aa476a7b4c01307660ec4376805b247e073495b8415034206ac92f8f6925b201b435dc6bb07121f5a4c2d1c5015e028c4c25437925e0eb405780a308be25cc21e90e8a85b016c0e181cd21e11aee060805125f250d40a7805f285250dc1cd8011045615e2225c6bb0895508e100822ca833068c9dc5415846e4c1a9f6c5e90b091b0e3618678a7bb017402d864b0c7e12da9dec5e90622411a9cec791076d4c0605686a106514be606087931fe21b240018062a5ef02bc056802729ee2e5403d52a7a1360ed484352a58046006417f8303023d497610387d6a483087415690ada15a15b28fbc0af0146506422f516f846a4c1a89bc1cb2985447e0df805105760cbc11688212739203e4079366835b4fac348416d82da008c00c82b3035a047a869c185220d1cf638d873ca18b028c00c906d132e3b562ed86908363028c00c81b0893b02b40128251048e127486282532191229632e88819daa4d7224ec25504b2447a240c257226d09de01380190ca60e02009c88100260eb445282770a6214ec88d914700b643fc0df816f0e463c7405780a3018a120422f82f98c460be2240d13502de01748b287231e3a02bc051801908be2e4431082b320da45bc17490d3082e16041edc2b700d61f5213bc8a5075a120413b916b075e08548ae4277802622044528481075a14d4299849d075e05bc13b802700320df48964277815e009c1ed827720f253dc389d3dd00f509de00084090146016c00c821521f2444c0df80c70e2644e413b941d0bba4f2c892803f21990f6e02d83db042a43e488981bf018e1b5620480510e2644e403787930daa47cc8fb941d04ef18744da915f22b209dc89f51f7815e028c01380190bba4f2c1f59125219a456412b83f7010547ce2e985d528391c4e05680250e2609242e985d50b82507403891588e2717742ed825d283a01ac86643db815a009483c867b049e1c4c1ed51c58046006432a81248e271c4c103806f081202bc02d80270046032483c86f729ee1c2c9bf93bd069250da389c3d31e0a15be9ef8690893b220400988a502de3c643898533075a008c00c93df024a131434882b1094a127410a865122b615bc45fc93912560db44ac4481914a01748b28027004647148f988bf093a12028f9c01302de26561d6897f8916131245fc8a500ba22048b28533002605bc7888707075a008c00c88bf12ea12949ef812512ce1a4415882150ca2455c2b7836f132922fe8e288a500ba4594009912f00b643ec45f82bd057619cc3fd931126ea25fa8f6c8a323c30f54471497f92d613b44bf48bf80ba05bc0568023003222fc8a6812505ae0b8419448bf860e22fa8ebc5c7049d22fe0b780af00b6008c00c8527094a049415882d5117613b445f51c5914a0174009816f1102459428c88c3875a1312452c8810026508c46188a4931302bc05189078c46117a461c3b1076a01a41d680af014601744618531213e2622461c05d00b6008c00c9301248e05bc29a8121251e063405f8155037e230c95148a5802605bc00988812846241c2988535238a229405f83ad00ba016c01180190242063410a91db076648ec8eb929ca3b702fc02d923f253e475e0df88c2a38b0eb4873c05d004e00641be898fa50a0ecc9434907875a009c00c8907131e0ecc1be8fd9a5f214ec944498f80ba009c00c837d25ed241e452805d00b6008c00c80bf120e49240b781bf0242063446192a4920f22941d683b3120e01a405780a3042a423c4c4c16f130b4f7c24a4907817e016c0118019249a05bc0df8121254e0634461cd9928bd22961d6802700320df402e805b114a0ecc97b923b0a6a4972452c8a525f248fc29a8155250d2296298853b248205549444881a826004a379c3031101160e49a837f087a16944c54013802601742c191f127ea1bb61d682148b07017400991f30a62508c0098431075a02bc05184610b4a16844c28989131e196433988030f1e0edc1b78952843714c422e40138026508c1d6821b279a0ecc051805b238a476c2c1884d02aa474c0fe833905b6479c15d88c28b07475c17391f723c1086e1d68013076250241d986f32846016c0138019043614c48e291db23d614d429991d3017e06fc9a293ed0702475c348856300720804a2f86cb0d9e1c6c38b8227044a07840f282a304a206341968304892b2e4422f421ba3da0856013801906f9027e37687c48027508c8758013013e12ec415814f0916437402d90d5075a02b4028821521d2102499b90d9018e50b47ec94cb21c108560a7848b287e125204fc48b21ba016c86a8ee90de60eb424e84a5013e146429a85310a66436487481bf018e4fd420493ed282a1a4486b806d01ba503c2bc90e1056e504204fd0dd00b64354028882b109a263c93f90e90812439ca1e94410f5a43b43a193a5013e160c1c48673100a))) (q (ReplayFast.packedGroup 6 0x14240b89163222a031c02d90fb037e14a406a912f00a206740f0871527c209f47ac82b7057906760ce8012857b4c048a6420b8026017417c91150a120eb405180190a82140410a91570902004c022805d0a12458c063805b21f606fc17c852901aa44bc02881e10e2a1bbc9f0811304fa119c1b282b9057a125c3d987af28ee20141058679105e1ab22dfc05d00b643ec0df80d5225e02b402885bf03c21c549f0827d1eb20adca06914c8b7f0174011818d031e434a284c3ad015e028c22f801300ba016c87d82f90a764454294912f1e221c1c8a08509056e0aec8a694111721142602e805b21f6028c028801902a206fc062827d27c21c5424ec1e1090306340cd93b9219d0be624591a480270eb405780a30026117437682f91092004ca09432780ba06c68899119075e44520c5c3af226505b686883af2199049e89f83af2289004e17c86ed002602b402e805b00a200942948509064e20d4093870722ae445487d90e50a7605b40e69163011e102c867806b008202f41ff91410896062c30a825104aa459c89d85bf0491049e41a83ad00b618f409390e321f2444c0e6853b02da456c04790cd017a1b5401f9124824f120429d910f00b6120429d90f1092643640b7942d0a7218f420a88350a020eb424a8691036212748268126892b1404347849489030d0c1d7863d082a20d405780ad00a221244429119039a124c0b6808f21a245142408cab073615dc2c0916d0c3a183a240c06b01761baa193c50905f21bb400983ad00ba20d424090e502de4f7c02e83270e0e074428084c700ba433c8ab854122c61a1c350869d07fe250447d8269228209d443a432782de017402d90fb0e0e074428080ad036222fc2a091630d42102c06391272282080488f8327229922fe29c88bf0d2106c695281b0917f1a1c05780a3218a117a240c0130a02074437682f909021a1c2a088bf0f7e438a45fc16f002614040e884810d0e150431e83ad13091efe1d680af0146117c2ec88788903004c31e86ed05f2142424088350d2214e444284930f7d221602d90f910a70ebc87e47bf802614043df93dd0dda0be441a863d0a12120434885390aea1a7420a81c310f20eb48ad85ab018e214c2bb925090f30eb445f4853875a0ebc063941c8f7f1bb417c8835002618f428484810d221a74350897712ea241432b867710061b043df4849a7ea43a23dfc9731052004c20a81c305f20144a1b892f02de10f4424861703b6510231ec501015e017402d80270046191c31e867d0dee53dc9bf84b709261efc4b648358046006432a8ee902de049237fd0190c2d125605780a30d021a1c34584950a8115be1d680af0146016c37b8eed21f20ebc24a90fc8903016c24086ff21a91206249850103a21a242a084150386028c00c906d106a1a3c056802521be44fc89090cb02de4a942b78247090120d6062849d024e438c37fc16f27bd049e347805100460d0c2b7830305fe049c0c290db217a435c100804700d640fc9f890588adf21e49ee857510ee0dbc442450985f21bb41d6805d225e4374896816f075e44cc9ef8efd0dfe131e05780a309290be61d680af0146017402d806905f2131c1da850923b2489495e902d02de132429d926d02aa12540b7805d254a06c441a929323560964955450985f2004c284885311ca14ec29c856f03863662093c0230032049a6ccc0bf0a7201a4056805d00b636647b891c30d2205547b4833710b647927b4c7c329860adc19191e49b3301a40b790788adf01a402e91d11fc605bc2b748e5815e214c051900490a7142426383b505f21bb40098501075a017402d91f1248e4a9c0b781cd25be214c264485b85761f0a429c0c100b601749238069015a05b4947854102aa1f0c35094c3056e0ca4975416d82da2392428c155109b366403146259f7250ca284c4c7076a0be41d6805d0c4a142410089892545189602e898923e1165e36480628a1305bc00983ad015e028c28489070d0e14042a084c88a13131c1da82f9075a017441692df098e0ed402d82f900ba0eb441692470026140405780270182142431285770b3a08bc9d286bb26f6104420c8597260616f41f5408384b2020a416c53b27991aee416836d1049142605680a300ba006401286230ba6176c30e89b50a11189605780ad014601740138019004a16ac2ea85dd08be0fac305850984924f2c97d9303259a14248dc44c785f201a4376801300ba016c8f4908724764ad40e6862525ea030c20584c70d764a140b6853d0d222144426822d056e0aec0ba92e290a3017495a82012539213602e8051164a4e94a1a907100d64b248db825d270514262d785088d77017497a91e902de016c91d850103a2055442b85410d421a7441e885b10a64b5c30a832f2629131e02e92f50816030c0b7805b24760eb4263848b0d76263c296815510991aee02e92b500b648ec05181fd03f20ce40d091d48c4b0eb49e686ed05f2017402d923b0a764a140aa843123d205bc1db878f10ae0f9e401867887b714443c586fc85f30ecc1d886ed00260eb405780a300b63da48ef82f91092214424983e7247d0be61d680130dda0ec41d991db23be3da426391c5082a01a405780a300b6018435d923f2446117c31286210a760be45c890c52486483c15991950b02070c1ed82e8a3d70adc3ea46bb80c2) (q (ReplayFast.packedGroup 6 0x1c7605682df06450e2e38a871127c21e4c1c5813a8dbb45b41d7915e8317062c896421b82e2053c0308013075a01a41d887af0fc21c7436a927900d21b5493580d5015e028c36e86c92786089c10d92888e3b1f8403083b102e20eb438e821524d51c7637687e100c20ec4009803702e2053c06a91a30e3a49923f0c7af00c20ec4009814f075a02bc05180510fc21ecc22e80bf006e053c06a8027003214a429887f706fa20260df80d510124f8438a81e1033646c23fbc0bf00d21b543fb8809844e4b6a36ac2770da91f8605f87af00c20ec4009803700d2053c06a83ad279a14c43f08809044e40e436a92b8901302fc3fb47e18a6214a40df801301aa018437691a92572066c77b82268f5f01840098171029e1ebc3f083b307621bb495b47e187620ecc02887b30dda4b623d9c1bf017e035436e86c90d9a4f0c9d887c5071a0e2c7be47af875a0ec4873471d840201ac05b945f0d924ec48308389045d1bbe1b588428dab47dc05780a300321174221c45f20da3ee2113c1cd092604ea0cec8cf0cf10236267817c80c30eb42218013011a067401b805d00b620b4113815300c2491c917921b0daa48d438e91971df61bbc0d180d723fd1c7602d805d02a648940b880370146014403582590db20634082859f2096492438e840b209d1b6612c82010fb210cc19686d90e3a2c94825822d05460adc17446ef80b601741d68277105a491c051805100323bec0d186ef23fe1c349c3806d038e1d0c18c84390fc11bbe02d805d0e0e02bc0568051004a06340d191ff00da071c0bd817d2456132c9c48247248a094412e8407271e0cb421b46d580b601749128707243608040b882770146009c00c83390f5e07dc15b818d045a1c94a0f8433232e4fac21b443384b201fa113c08d0026067402e8171006e016c36a80c300c61b249e18433044e48bc06a8f5920864b4479987af0a6a0adc97081cd027110ce02e803700b6489406a805b00ba48940618171103a014403186c927861bbc95781cb0f2610cc42146ef80b6017491283390f5e3ccc15b85350272073495f42278186215c40e81d1006e017402d86dd0d921b2c36893c327621c6c3a186ef056e19743398803100e1e9c3ba87af0f6608041178227246a0354830854f0b0a0ccc7f44227a7620804117881d00ba016c02882bb101216142a7854520c2089411380d704b204048ff9197034620c2404cfe9081a0c3c3c947b380ba016c90d929901aa3d623d7c0ad0df70ce419146ef80ba016c41d8f1f045a0b6c16b921b002220f441b8f5920751b56046819d075a0174221882d02e2215c1b192bd25be0edc060878f100619cc951865d1e3d16fe0609136888706740468013088605c42df81530d77211427c88428c4b09d419a45bf80ba016c9fc924688af0b8499d4443875a20b221bc0a302e23ccc0fb853d035f06bc348419d80ba110c0ce927a86cb028c00c93ca833b004c02e8443011a008c1b2818d086e004c0468443033a0d9602e805b2422035407c8fdd24da1b7436486cb08ae00dc1d68113042a4a141b5836524ce20948304443811a0eb402e805b088616fc31281bf248e0ed410a923a8c4b02340098157017e00dc1d6805d00b61aec95e924725be035431286dc8d7702340098157017e00dc42682f98a520be2312c8510d9214a49e187c5091613022dfc013031a008c0c2818d00ba028c00c93b92341142617c886c893b06fc05f88508353008c0d481848887110c0df805b00ba070c924853124fd110e1d680af01461174046801302ae02fc01b84430903202438a44438a5202340098157017e017401181e1031a067421bc185234107e629c8690833b063477d408d80ba1c1c00983ad0146016c00c8f1121f603540ce81f9222a05440df813b27c21c54046843722c6110c05c90cf20da22fa221c52900ba016c87d81bf02a23c4438381e10b7e066c45f90ce886f14a402e805b21f606fc06a815102764f8438a80a30032031c24e408d80ba016c87d8013033a07e488a81bf01aa054409d93e10e2a0eb49e69163018e0be40f0818d0336023486742f98a5a110a046c0c700ba016c87d81bf01aa054409d86fb0e864d04028808d088210e44158318811b028c00c808d04a201748a080c504fd0af60cd80b9010107e602e805b21f603541d682bd28723ccc02e805b21f60ce48a681cb225e450415d81f901920be42bc940f00d6441c0d190ce85f305c49e8805d1e221c1c21b8407087245844c589b50c490af602e853b00b643ec29a9165039a458c20580d503f207bc89782bd220e01b48a080c9281e15e49dd914c857b01748b1818d075a01440d190cf00d600f405e821522ae2f8468c41f982e20174897805b21f6028c011859f03ee07e48b283390a7645048a691630192102ca0790d28417008c0d28184833b0174284916305f2004c02d90fb225e3c4438383ad015e009c00c819d029e04d40a88133222a14f429a91650816082c34882bd0bba176c2eb837f07d6455c8b086bb07e616ac4a08577088a1f5215ec40b057a120402e912f015a01440129435164a1d8c123913a890302b402e802500de01c489d91610b82092215ec0a300ba006405e93cb219d082e02e912f015a028c0288025067607dc0d78303219e091c03580bd1be644ea0cec99502e2082c009805d05f2) (ReplayFast.packedGroup 6 0xec41d9827708ba049c909837f043615ca009c18b008a01840098227075a055c05f83b3006e016c05780a3004e006422e8127244e0dfc2b1921d24620804a2f86cb283e1c6c10a82250cfe466a113c04500b606a40c58061044e049c87e82f9075a009c00c8582844f016c77686f7075a02bc05193c68353062c9fb805b008a018400983ad015e028c11390f10352117487e41a9808a016c00982f921e643dc19390bf03520d948778303031e21b2193c2f90026066c12c86f30a11089e9fb805b01f200dc1d9927f243a484c9a280bf28be1b24365941f24624ec402d9227040208bc1c48215233606a4901806d01ae418210ac19b0865062e022806100260eb40c582270762085413b853900b61bdc05780a3120e1a4213bc05b04ee3e6a10ac3b1006e14c429d83ad015a016c10a8097064e055c0e081c3247248a419b8323243e0adc78f4327812e016c37b80ad0046483c90492150daa07240e7918d2416481c8fc920d066e0c8c0c282b7031a3c7c0a786d8842b0ec401b85310a76016c37b83ad00a208549079209242a1b5420a918d241601ac05b8bcd0f26507c38d86c900c6481c100825908660414110421587620eb419380a300b60064836821523290c9e0ab80bf006e14a40cd884c844f062c02d80450dee0184776822703f21ebc3f090bf00b601140c580610a7614c487f942d082a43c4009803d0172066c02d805121ee2f34a0f843321e5089e1d6868f23ee15ba0c5c3ad00c2011410a812780b622141d883b3247d0116030805d0dda049c1d883b303160114193898f0a6a3f640e68226864f018409383b107661bb40c592b70026054c02887b325b101160228ff483170eb44168045075a13240228013024e054c40e8061076200dc37680d5075a01442948531031606fc05f822725721ecc3fb8808844f14a4009812702a6018402280d5082a124c11386fd108a1e2c263418b80a24a240e6841509264be493c4127808a004c06a806101f20eb4051801907b605443788ff5024e14ec29c853122363bd488784950d2241b429d8ef50ddd049e00980450dda0f6c0a88ff51186017402d83270a6a049c0b6c6390c6612da093c0610dda004c02283db02a23fd41938535024e45741d7916a824f004c03080450dda0f6c0a88ff5064e14f40c580d51186122c37880a300a2073420a84370696049c33786f902da01ac01e80bb179a15e4a0f82bb0dba115c0fb46dd817602b40c681ef08660ca48914437882a073405186910676049c0fb8437060205b4174806b017626021a5c061082a0734376818b075a049c37c816d00d602ec1a587150baa21e48f9434b80c21bb40c581cd0026035420a804507b605447fa88c3091615e415c83270a6a4f7402e80510dba16642c0834b133d1c5605780ad0c3a183237cc3ad014600649e585dd04ba176c43c85ab22b644e48928577019201bca0d46efa186413437c43db808a0eb4264804510ae01141d684c5008a1bb400980d500c2211437783af081213b42458529109614648ae81cd07b6089a377c0450cf2200c3c788450dde0eea37cd10d00d61bc40fc8531278a073420a84930af20adc15d941122211bd627194f48de34bdc37c44c789da14421c5d3790d290b3e392822c84370cf479940458dda086c0098061075a02bc0518715098e011422e42c9896e1302022c14f02e21bc41c58045004e02bca7b80d50a620b3c43c82c90ca61efc0fc42c98146006483682c8859f06fc89f915d018a124c20a8ff0859302bc01383eb07d20cdc34694f710f220842a9897b09be0b3c1648650871703541d680a300323bd4887838b279a14c488d81cd082a124c7f8906d20990e2e4c48027015e53dc05181f9278d011606a83ad00a21c741a18045013a026420b8415071620f442486f5223a20c488d4849a29220c48a3483da2aa454c418c531235d1bd605780a3065e1bd238ec0d5075a02bc0518051222644fc8a581bf018a0cbc1c586f5a8da0792263c06104361c543788171029e004c06a8051098e1c742078349008a44b4889913f229606fc0629402808b03540288045106244348888f590dea1aa4100910a9063011406a8051106244f48948f590dea1aa41009120906306fc02280d5075a0144062883122560cbc412838b0916079429484c0906303140df80d500a250d49ed86ad05760804891471d875a014488b91312286453c0df80c5065e0aec1c581e527b614a420b91af22d1131e38e84c6904b06fc0628ff08e3b0cdc38e482181f2440c0d9886706d6218a263c21b0e2a208441283ad098d209632988791e19208605693d900f51bc6057802700e21bc4a7b870a8de31bc43f083ad015e028c22e8825117e209c1b58f0c8de31f8403583ad015e028c77286f1172226240fc84608fc301b4035806f015a008c01287af21824324123830303091ebe051801920d91c56030821b024e05c419380c5037e053c00980d500a21c543d782f903ca0e2c17388208f5f05c419380c502e20c9c0a782e7037e0354028882107161f840ef4715843601840938171064e0cbc19680c5037e053c00980230f5e0ebc17c914b0e2a07840c6818f030a4412417c90b265a41c238ac1bf01aa014438a838b27c201bc13e913910570adc7ea47af82e20c9c19787af22a11f86011818d031e061488447af865a)))) (q (q (ReplayFast.packedGroup 6 0x13e471247eba34e1faa7acc3110bca3d628f9c3190efe14428f8c275278147a6143810d055147960b981b4a3bf0dbc70551db83ba297a3e4c7c923ab151c2da51c5850e087496351b984ea4c248d08330a36f1d2c15451b189ea38028d7c287043a4a528d4c1b5036e46960248124a3431b043b951958bca44428c6c04b037145b613a8618a07f05c4a304e6fa07e39ba715c4f91c5539b608682ac946b043451a4c1b89e613d46014c09983613e46044e2d9c5a13cc27a8e089c5b39b427c8e2ca2d710941f5516789ea381288bc5e5222d459640187a70b0d458614382c2a2bb1784280942ea2b7179430b4e17803e00bc1be4dff9c2e37fa8abcdc309ea37628a9c27521a1062e331818a8d871b0c244514f850e197416051498b021f5a41fc013107d27a64f484ed13cd451e32b865d0cb2331a8a1c5570ae944ee2a685e30b6944ae32e865b18c544a69a59104a24f06d40dc80cb03f9448613a833088df044c23781e0a23f0d441f5511d8bca50ba88dd3c10d2d4276401843d2139445e13a9110a227142ca175111a03a4d9a885c5e90c2d442647283112781441e1298618a067087432b9032976f09d410e8bb6930326041565033a6ce4c743fe862d280d18ae10e903327fe18ac7e051058dc212da881c4f509d6386287fc31117e543f627a8c8c9b1b43f46b284ef1b1943f627584f51ac543ce026837ea1df195c32c8e3ea1cf0a2c1544b018cd61942570d0e715c213d458050e789fa13dc71650e3818a506a86dc311261a25b43fd852b21af4c449b24aff95fe13d427b8ad89583435c6b284fd1581435e27a84f715712bfe71284fd15fd2c0e86b8e2f09fa2c0a86bc4f509ee2b8a540ca81150f302427e8a86950313d427b8a809513302c27e8a88a1ab17b476a939f208d434e2778ad29caf31ec2778c9095cf395c27584f115cd395e72b84f715c943469b68674a19f35d4866c4ef1abd432e2f086269cb7396c2778e02a193398c2778e0a9cb339642778e00a18b0c445db50c3a05e4c6a85fc4ef1c1137fe85f84ef09d637fa860ce0309ea399a85fcdfd09ea395a3d7c7af1da941e660c84ef1805365e2768d96958713ec5614af789f62bda836c4ed09f2386282cc4ed1d3d413e27684f91c392bde27684f315ed410e27690429c4713b427c8e22a09b17b432f86948ae30a1c2b8504389f2301a70bc4ed09f213cc70b503f89f238ba4f9c10713e540ee27e8b70a05b300c27e8a82a00b13e45704ff589f22b727f4c4fb14e52dd627c8b749fbb13e427d8a809fb313e46054fcd89f230327d5c4f918291dae3b587fa9efb08747b4c5450cb24c727acd3c111c93cce10e8995932a4c3278fc4fd1c013c0e27c8ad89df7087477bc287054d3b562a685ed0b6537ce0e8880895af2b5c6cc8ad309ea2b9a6ccc4f709fa37fa56bc4f909e613ec56b4d1995e213f47044be19abe13f455d4b95883225e256ac41b084e189a4d5c41b07d5267e1ab842307d526662f690468fe71fcc40d4995850e518a4c5c3d505520a1c62849898cd616624c2c2fb04d120c6418867693034dbc33c497b8f6e1d724bac309202925ce009892492db0c4480a494182ee0bd2497c02d00420492155c2870555241e23c8030920b26ac33b48e58cc60c4434b48c38a9a19642b848bfa6be3472445c30d26ce4d6468e4885a7260f52263c659098e0de243ac84b10db1edc40a486b8bd24c52430d4630cf1215e3fe867886bf0d7ca7a48518fb621363f686169097197c2f4869490933a0c2f48e7a908f17942f68e7c907b043c08689cc906350c43fe482d88f61942410c307101d207623d81431f75202634e85408fef178c74047e1871a16123e6c5e5066d1f2e2f293148f931ea440b86968f7f4c4c98647b78ffe4d9a3d9c5e9208d1ebe7c593768ef7004c430473180262452391c5e511411c7618b94430e2b23cc34b470b84da1832383c0c3272d1bf603593848df3198c7e641f3838e07ca37bc65f27d91bce1a2877a8de321ac42346ef81923fa21c5c057209d05fe060817e8107196c1c5403f807e020a376c1c927011b7601c904a8dab02f468c46b7817a3c0a31ec0c70f99145e20987ca87a7103c3e442f9839e145a15ec40705f1086e29e821a807b00f415e427d86224d9204ac05504f90096012867b015a093c011937f279e016c37b809501ba017438380270cfa02bca7a870b081e0f4c31e87230a4e122c0e2807b172a50ec4c0832a8c1317547d545c185fe496a2b9c5c50e6114e62e0825d0a7215cc9e546078b4216a41d2458382d24d0a2b9c01f0042092405883ea8adf16041ed455d80da01bc17a4539814a029c124802f07d51426216826d0165137e21484a31ee9131e7c58676892b03041ed445782ae00dc3734437819a024a219c42704da171c30543db91161ada1c4c4ed07110e2e233849a871313ec27c8ad486cb199432d86611db5089e01a82268697157401843378cae0e2a193c34f18790be61a283f307b909de2c89390844f02dc4cc806281eb03d426f937c842b03b49df41ad86061a7476a41a98c0e02c4304418b8bd21a5c40a87550f6e0b043168586824f1c6c39240618cb2151499a8674808b1604117401380b6011437b8061075a009c00c818b0352004c10a8eed21e220b410d81ad024d085602d86f7075a02bc05180270032) (q (ReplayFast.packedGroup 6 0x1a9400b877908ea13bc1ba43838ca61a341a89389070613748c654b795fa13b457854b58ca60deaa59c75b288520063298800a9630dec7864a8f95e20434547483381f21a3432a90a5106552be27a8e02a36346c473254ad821a29a20b2c0c902c952ae33682d4a953175ca52c5590b95528e4a99306a943128c393549f8182517aa4ec42d084a3d9290ac1c5037a072490a549b818203140649118a93307140de90f08e7b0304101803904a609ec39e82208fb30cbc3ec54978d1e06daa38d47128bd1af633e86908d33198435e869888df03540df846ea92b40bc9915493862e0a3417754918bca16d2a47c42d291900fe27e803ea76f1a340da4ce39b6a338c18b8c6a8adf105c2b7524f816e019a1d4c41d075137a698383091bd1468e9db92fca33f467c0ca818f2345467e8cf819b249d1f7e20b87dea033406430d548d84de18320f1c1e3290f1c5c3a0548581ba04eaa41c0dd02f9520617e81b68903083c12341e78902079a032c1bf02aa0192a38d47104f5447e20d911ea37f0f44270437f803a0dfa87bc28d05e1437e8df90f721bd1aae10182530d550dfe016837ea8ff00bc01682a106a951f60378253271d1df62bb93a68dbf1df436f547b81da051aa3cc42306ae0eaaa3acf81072a51ce007946f802a1f5aa20c5d5288151b620c85faa8d7015402b82c4a8c7185c15e92508daf176c36b5461a7c21ab4238931ca76b04349da53e381824f8c033545d880e1122a2cc4f316e1515e21283e88f7714440be93af0f7551562f488a095ab1794861925107e6185a2ffcad50bfe17229ced39d0ce5514e1f284e0a8a3073ca2747c78f661f1c7e4544f8192102c9c753f98f524fe2428c8510b6551362798d78a10b198c8429364a893014ca4e5445881e0d241c9470b8b8e1c2a8dfc15702aa46faa20c5530b9550dea1b876ea87f0304033543d8cb64dca4f5c28d13d550ee20b82010fbd50e62e383eaa86f1d6ca13543389ea218aa16c10f26b9509e14482f0912320149bb45bd815e02b42de860a83bf160419b4065817e077c4488064a83b24d427984f51255504e2798934a033406433a5411851218c27a7c03920c23d3aa06c4150a25502624584c29ff33fe4033540780ba124c0aa90e4a8070a3418482c0a7f347544a9c23504c124d649a84f912a50a06100828128454e8e0a893f89b331a849d14af789f63662573caf715cd00fe05d803e8db302dc36c53db80aa4f6a9b0c1bd26c10c760e0831c8a0701b428153ff8b024174a1382308fbf16043ef8044a7f306fc98e53f7876a00ec03253f58e521b3c0318005045d326602684af02411bfe37f9376990f326427c8c86a7e30bfc34853ed809a0df29f5c289020a4dc254fca9f09fa321a8dbd1b725b14f760448268a7b30c3488d53d180ea01e427353b9a772358c27c8d74926713b427c8932a79f0c345e950f782ae054487b53cd85fa07bc0dd53c7861a27d28abc51f0165371e8ab84f309f2371a9e2c04d02494b7e96f8dc09d2b11e41b0436586ca3a529e0c4f9184d4eee28c8128a77313b48664afb95f601ea9cfcb45272f13e45a1539397ae13e45ea538584a60cc29c1cbeb09f22fa29c0c2531a3920b6335882ca43f1a240dd4d979b2e3602737d21f1cdd4cd603c9334a6ff0c441868b2ca6f30c34178536f883e14929b6c4f309ea357a93fc18324fd4cae23b932aa6bf0c1c98a46d580821b529a1c0ed0dc14cd61a8803087df0fbc2aa83510ae94c7606a813a86bb0d741f444d78eb651dc26b82f08c2309bc30852f9a5f22f027dac6631f694b7e6a6830919a54b661868332a28b451496c83b125bd45ae23f8183263a45ac273531d89c2138c1f5818326792bee56a8afaa0ff195c83f9366a55f19b49648650a53f4a7c9575313861a3112981c3091a8d4c0667582371b754bee6c0830d1a294be677082371a994bde08b8030a5eb0a6414d8030a5930a7496452e189c24df296dc2cb0ca14b3625684a10ca14b2614f8030a58f107c22e52b980ae4be2957cce9062e31c294ecd7109ea368a23dc66f08f60a7c3284c4b861a0c446254d2791ca4a7434b4caf995e4c1c69352ab861a0bba952c309142d4a8e66c831718c14a7e188929d861a316294ccc9f1a2e4c1c6c15295814e07f245fd45b061a22fa949c289050e313a42fc85f26cd4a262eb9287860609820f9c20703e54a1618687b2a4ff11fc2714e958cb23a5293cc5d70cf64c92933c5e524cb0c4498a523ba6324c6a00dc029003542b685682a6a1f348fc87c83b324752ff65fe84ef17f1497e2a39304a4b7195c32e8cd0a4a3151c2d95245a28e19ca91cc7cb060e0cfa894c4ed09f231fa430c21d07cf218431683e6a0f30c441984c2186e244a2607cc0f09f23082821d04320f1006e00d812521491f862f187e0a46b2ef410e8c3e909b4c64426502189f2391a72ece1d09da408270ece1d09f23972864ce23219148be7118e62a45714049d15223a76e1a5a85fc0a70a4d388671084ed217d38867108e609be714046f9512986de3742649cc9309f23202812d4cd22512fce27984f518f5156e33586510697156c1a546bd8d7a12621f3c3e70acd21b64368bf29f833f0481247bf8f7e09f290fc4f309ea382a8d3d1a71cc9483627991b0a3f323bc22343e78f360f9a2b8c65d0ae147de20983dca34f) (ReplayFast.packedGroup 6 0xac7938f252312160c8c284d90dda0bb48bd824f0b8a16b432883e10692460c25a95268b0745cc37a845980ae16b42e381f383e645ea1e9cf271e4a0f4c8c484150822460c8c28451aa4e41544dc43d39e4e3c941e091830812461c1e9840f23090f4e307845926a619442598524878312c4a9342f983b207c40769173038e45e402b806d01e203bc0168f271e4a0c641e0918905f210242039183230a12c42ca947885f300b407780f103b203b48b981c700da45e402b81f1063200a4011840501661d04394802b058e45d48be832f0506184c17c9183081e461430785771346475c8bd42f99e4e3c9417c43c19e4e3c94205841523060be62ca951f272107c60118029016a54ec0598421230d07660769173038e45e40698023005200ac8c581f1016a54ec0599187083a107c20d9183231246142c0869309b207643f1879928da0f4c15ec5ad049e45ea0ecd53b230e107c8c4841b230a136404c93870efe05f4289818d0a5207642c1917483e3462c0769173038e45e402b806d03e2114418c94350efe50a415e848b05f2460c2c0946f07350be624580ed22e612c48c482f9099613649939184857b03b48b9806d038e45e402b84510dd60fc43d68783005a17448c4863f0b02460ca3c83a72a8246141e0918709b20af48c0463f8d2651b42d687348ba311440168f17230617440b5814a8ba345e42c080ed22e601b40e391ea88a303bc0768419082e104c8c49183230a03dca3c41f1a31645e402b80ed005a008c0148577269618fc335866d02961cd40f884050832103420b9189230e460c2928451187907c62d68577231645cc0e3806d00561eb418c8783270e1c5c2fd8693231207c4212949d0ba2175c12341f1829e071c0698023005202cc2938525099614a40f8818122ea0c340f2473581da45cc0e3917900ae00ac39a534b8aee462c0769173038e45e402b80f101de00ac7938f250ca2156439ac24f22f6081c1768735048216bc8c2925d005a10141f5473580da034c39a8f2f270e2f340c084170826132c8c1934b23095516a8e83e0a0ab109c2e19054aa87073ca7982cd22fd299e0e18a66aa830f1461e553f881a50d27efc5911fbd54f63c48446aa77030c85e5539875e3acaa9bc2bb284554d620a9183083210448c5918506ae09daa99c3c30f6954c606090bcaa5f12ac262552d882e10642068413230646248c3918507865282a95c3cf0b6154a60619448aa4f10ac1d5552585da06023f2d18b081a03242bb80b109160e743f2917122f208ce0e5805505764f5ca1a8579164a004411953d7801600349eb53498c2a0324135917922f645dc4d193492a091f961cf87e4aa47128c8c45521829e0554a38c6e122e12036129880d28e1299e2058a66aa3f0f0c8c3551d8b5a093aa8dc011045d54661d98531230d545e0c68184aa2b07043c955138866188406846bf8d7e08c2a88c4210a621492a87c409080e10348c1918523161644a3c550d845a1afca33532982d24ca27f2d50700b245f4064803900ce1b249d493b122f20804a7c822d23160adc2168427231246148299445039a072424591711fca45caa85c2c7217a541c01c95098186019aa83c3b321795416129827eaa071c9c8c1550180ae1bac3eb83f1002a0f8292ec06f24b953fe7ea917aa9fb070c0df918922e2107c29884a70a49165e11887d5276200042cb54fb802a0112a7cc0c9076615ba0ffc0570fae25e40ff820704a21cbc8bd4f378002003479b54f782d626b2a79d4f322ea05140769173038e05d48bf54f3837a45cca77c16b268542862c08343082e0e6a7d8cfb1284d078e19781c103c5163e2c790a0a9db0f0413b54eb860602240dd4e1989e23862a74c5db298d539e4e084ed138553966bc830d1a19338e6718d430612331aa71ccbf1b5a0c2469d545da8ba31a418b8ce0a8bb0c441868c508953338c188830d18a5127e254849f0ca14dfe96f8b2f167e0c5c5b252dfa6fe2cf41848b52a54b27cc9528a2693e727cc501529fa53e4b7a9e3d30d197d47d618b8cde9523404c80383ff1e611ace05f86b294df3c141978f08939f20f452849b9896a19424b8c971137229d40868a6e937304140838b1e92e327644dc810f139d0fee4b891f507f6461a4b8c3ff07e646120fac0c312e207d209ec15502792a2e06288868e3f024438f41f587e6517200fc653003e07d2477c8ef089127de29d84c89003012c40049c7938e2bac0868a8a93e74f1c4fb483d907a27cc548531386224c4aa70cc9f1a2e0c246c154df9a36329c1848d8aa9bb13e463a54db9bca536627c8dd29223004c39884f91221535e27d84fd1c05468e13a8de89ddf4c349ac930692a301cc03b8eee92670324355492d92662544277892c8d13468c13e426780e601dc343868904cd53562eb8ed0a71701e403b938a9dd701cc03b8eea9dcf3b9c2e651b7851246da8d9c40f2365534e3539426955b534c55684f31551534e27b84fb1a155346a6884f109da2aa2a68caab09f63422a67c67d1a45533627a84fd1559532603b80791bd5531e17f8260a4470c3491192d882030a2c08082a8a98b0c34a1b92d8a97b0dc498d54ada97a309261fc655187e52b474454c18766402aa5fc5990b5552f61b88c12a977030c06090668413080410482a6a97318b4153518d819a106c22f4779868e))) (q (ReplayFast.packedGroup 6 0x10748c49185230e0734038953b0af2122c0ec83c7074d076609f8429231203dc8b88405039a10748c3953b0846461403880550f5a4e942bb823122f104fe85e917d03b2461c01683c70746122c1d280f722e2034c2519189039a04fc9a082bd02aa45d416394a6857b54c42bb81f3a7ea45e20ecc02d078e0e8ca91953b005a0f1c1d285770746122c07b917101a60734205857927ae45e20bcd43f000a08b20a1c709164a081c0a0c2bb045903de069802d1e4e3c9407680ef01e245cc03680f7028605048c5826f04da45f48bf917b22f254c4176805703b205e48c183c1231211448c286ed08224e6a0bcc0f70282462c8bc817904da45ec8be826f22fe1d8c15b80ed22e60bb4a98917704be094c96f86aa82f303dc0a0918b22f2015c076917304de45fc136917b05da081c8be9531028602c403680d3005a1c945928f2f275e50d41208181081e16b40bc41d981ee05048c5917904da45ec103917d2a6209bc8bf80b101da45cc07880ef1e4e3c942bb8595230612cc248822e828305048be4179899653d48c24141a2f254c40bc9189083242f40a1805701da45cc036943528521eb49d281412306160402287d5002a001415b839b2756122c0a7814a8283050c02b80ed22e601b4a1a86cd01ee02c40a081d9075a12ac75741d9a85651242bb803b1e2646020a0c02d029e0504a3383ad074505e60168179081a105c8c382d3230505e6a9890bd028603b48b9806d01ee02c401681792306160425a417989620eac1d18577075a50aa0a1c0f701620294076917301e203bc01680230052025c0e481c7231245fc747918b217a45f48bc8143230615bca7c83ad2a324b1c8c341439e4e3c940a140f781da45cc07880ef005a3c9c79281f3057a460c07b81c92312050e258933f075503de014802303e602cc07b9175058e05e48c5917d0c2a103405a81d922fe45e4076917300da050c0ff40f7857a460c0bc918b005a03dc20c840d2312461c169c4b12a8103de0769173037a050c0bc918b0052008c0f980b3016a45e402b806d00561eb43c180f724ba0b4a0a1c2bd2306050c8c28577095651e207bc0ed22e606f40368029004607cc05980b522f2015c3758789057a460c0a1918502f2462c077802d05f215dc2f49479074a03dc1d683c5231218f48c342f9a2f203b48b9806d0052008c0f980b3016a076417c917e857b05e48c58029004607cc05980b503b245fc8bc80ed22e601b42c08417057a45d40de82f885a745eca8e85fa857b02d416395070ade42f20a1c1d922fe0af40a1832a857b0af48c181792316104c1e88029004607cc05980b503b245fc8bc80ed22e603c401683ab0aee11645839188857b05e48c591790b0213520bcc029004607cc05980b503b245fc8bc805701da45cc03680f101de00b47938f2509d216b429091850b060af41e986510b8a0cac8bd82b70286081c3b18725164a3cbca449435048205e416942bd83b20af48bf45839e4a3c9c07780f103b245fc2748521230a15dc2ca84d5230514862e182bd0ca113a60f981d922fe03c4077802d1e4e3c9430885770b2a460c26a83eb23091356014802303e602cc05a81d922fe45e40769173081e11648c484d5037a45d4163950707b642f226ac06d096b1f5415b94f688b301b40e482f9a9961f52169c5ad0ab20f84a93834923050af6169832a83e745e41ca82bd22f6081c20281d922fe015c076917300da03c409580d305f2460c21484230856462427491852316072426c85af0f5a07cc290897d274a1d8c1708c2f0fd23ab217cc459230e45e41ca82bd22f6101402b80ed22e601b406982f9231610b42139189230a072426c834906321bac9c383f102fa13f41ee42f9840e10140769173008a1604396925d1956072417c9189069210948c24459872a0af48bd8405014e07648bf917901da45cc014841d0dd2107c8c1918b231216040e4925c872b42f4060917c857b07648bf82bd059a53ca15ec40522f2015c076917300da1eb4a1a86eb274a50a41f881f123160af4211841b2306461c2c094fb05f31f0485e42bd81da45cc036840522f2015c37583f103e200ac12781f3a30a462c202806d00ae1bac1f8943528521eb43c185ad0c1207cc26c91890852107c8c191870b020d242fa8395087a0f7a0f9c405005a00741f08349068a460c40c918083e31014015842b085a109c8c19189230a13641a4954483b345e402b80ed22e601b4069802b038e07640f882f9270e07cc202842b085a109c3759183231246141f884d90dda0d2417682bd07c107ce17c938703b207c40769173038e45e403680f101de00ac7938f2503e615dc2ca9183096645ec12784590b5a171c8c49185082a1364a8044b3838e034c016820705da49744d18181081e1c9426591851e5e53d42d6824088b3093c2e285c70ca2139c25941f38052008c05982f9270e07640f880ed22e6071c8bc80f101de034c016802b07a612d40f9918508b2093c99c917b099654920f9c02d03b212d41e0918303e203b48b9806d038e45e402b80ef01e200a401180b307a61bac1f882f9270e034c015834903e6093c8bd82ed09aa06020f9c0571e4e3c942d683e1099612cc32885c503e512ce2598526896b07640f880ed22e601b40e3917900ae00b407780f10052008c05983d30dd60fc417c938701a6) (q (ReplayFast.packedGroup 6 0x14c0148793286a51943648b250916519c116814f026a1162228d179040e01bc20490bd076645f4a988053005211443c9943528ca1b24592848b28ce08b40a782bb08b3051c8b84451881242f41d9917d22f254c401481cb22e20fec116872d27621b24a1f9467000e053c0a3848b1e790fee0e59171056e53ca1f0c53b28020cb4141861308b50f7eaa181cd22e107d601d83b503e90f4e1d99508878310c41da83fb03ea0d14a8485e30d921ddc1ef43abaa4245d21cac7210da10d6e0a786e0863b460c8bb8fe5217908fe0e1917483f754c402985771e6e1e4c2068591231503de2a98574813f45f411f9179217a45dc01c80a503f645d4a988621084200a47938f25079e03dc1ad9183063a027c2bb80670c1616ac36485ad0aa63ff41a48fed22e245ec3e89513071b01c48c2435b8b223c4c13b860b0b560d6c2ea8574813f54c40148f271e4a0c742bb838d0c1616ac2a9834922e205543e8945f0016027a1a4c16b028e1b8425084ad25b50c761009531005208bc9d886c928be053c0aa952122e20b340a3917f0916070409f40f7805203dc8c480971e4645c217cc18522e508fe3108421079e117a0fdc0cf0c421084a9541f3869e53b20f8c169028d05d60e1905282870cbc0f240f7882a460c1e29534812f45d485e9179008a1f0c42d82b7065645fa022c26f22f2216c8bf4029805a025c8c1804522e600a42028415081e07ec8c4402981ee45c40698023005205d48c4814305f208fc8c581f1085a02cc0f982c722ea45f485e8155104907ce17c823f231607c40ba918903e6050c8bc8097230603dc8b880552a0e42f48be9465063a1e1c65593a50da605e40989466863b025c8c19507047e462c0ba9189028610b40229173005a51140fdc1fb230908fe8be8097230645e42c0817523120be40f9814301ee45c40118029027e06fc8ba823f217a53e48c342f9828645e404b918301ee45c417c8395063a462c2c0823322fe09ac8be917b2692268c8c3872d1956417485091852642460218ec14322f203dc8b880d304de09b48bf917b03960aec5d742f9828645e40ba9189008a45cc07b917101a613748c28071072a0be48c5826f22fe072c9e942f9872a01148b98175231213748c284cb028645e404b918301ee45c42c0823320d245fc2d7826b22f5050e1ca8097230603dc8b8848b22f205d48c480230052050c0df917505f242f48c5831d047e461ca7c917c863b02c48324143a2f2025c8c1831d22fe050c135826f22f6462c03782072291050e245834901ee45c40a18135012e460c02a94350d9a0eac8bc87d7040245da1d5c38d28ce42f20a1c31d22fe122c0ba9189004600a41d5814323150c7607b9171091645e402a82bb063a0eac8c581f1286a2c94a11917687570c748bc8097230616043ea834982ea46240229173004600a40389185084a137485f80b2863b05d48c4804522e602c418e8071230a1374293431da2f203dc8b88055286a2c9418e918b04da1d8c8bd431d812e460c2c0823085f310b483242d3884a07ee26e83e883e7008c01480b52a7602cc20f918682eb45e40ba917c83e300ac037807122f6475c8c2417582ea42f20c0c581027d05d6a9880f722e2073404b9183092600ac09f8581231605d4037807122f6461413691d682eb03dc8b881cd012e460c24980d31fe215e40aa82b7057607cc8ba413f9f0251cc1cd404581ee45c48bc8045057645fc15b917d027e0caa022d17d027e45e404b918301ee45c40118029008a101420480b302770b1c85e87c322e901168be813b22fe54c4022918b01ee45c40e2806d012e460c0698023005215e424584932312050e2168e8f2a224194068413b827e54c4022918b22f203dc8b881c500da025c8c18055004600a40158143179a503c09d94890916124c8bd918903e2093c05985ad0b8e46141a483e1099642fa0a1c097230603dc8b880230052101420480b3058e42f442d9174827f54c4022918b22f203dc8b881c5012e460c069826f04da45fc8bd82bb05da050c09d8181082a10242659189230e14c4a054045872a025c8c1841722f2160407b9171038a01b402a87ad0dd64e94655813f008a42f400a8005073604d49d5413f812e460c20b80f722e2071403691790b021f5209dc097230603dc8b8806d038a034c2bc849323124f6c0a780550f5a13345e693af02f60bb43b4818d063a0cb40fd9174812f45e485e81750aee04fc15b80f722e200b415d813b22fe025c0e681bf026246248ba842906723f548bd89a327621b24a3383ad14ed0af679b942a827704ec0ba857701ee45c409f82bb22fe0af4a65813e857b09ac8be917b2a62497209dd0bd027e0adc07b917102760554a969175231645e415d81f3a2fe09bc37d413b857a026404e840502ea15dc07b917101a600b4a3383ad0746122c09d934103e50af604e80f722e2034c36493c30276122c15e950f230d0af6016840501a6027407b91710d924f0c09d848b1e5507668bf900d22f505d60168175078e0e920bac13f056e03dc8b880d3080a10a4211841d231246148c39179039a01c4a9d82bb22fe07647f88175217a05548ba41d9883a461ca9d80f722e20154202842923120734211918500e21e4c364813f005a122c09a83a7077e46049fb90bc827f03dc8b880d3005a04fc20284290846) (ReplayFast.packedGroup 6 0x19bca07823305aa45cc2bb864f26fa005425184e126160d5c1df804f2591005685e8045058e003c8b880b523063eec1d9849109ba0e32007c075034a45e403a848b013a1b249d493b1001e051c228822f002a0e5a0a3c0750916027436493a9001e45e402293b10052461c06884090726005411682b70289003e04e86c922f201d424590bd0766461c22884a7001e462204ec029212245f48bc807509160adc04e84a72311027685e8045082a02740e19175058e541c1e98179000e3cf4396409d808a02d485e8053027e11448c383b328ca00041e9400f882a4ea402280b5217a014c1cc839b0766003c163823f0f2501d601483ca808b06048c18189008a10a41ef9188808b062404e91870302460c02e917922fa42f40229171039607140e681bf22fe45cc8c49175201a01d4747917b231618540a3814f083e05fc29a88cc828f06048c1917d031201148b881cb22fe07148b9807500ba07348c48e8f231602748c38615201a45eca9881fb0da21d0ca829176808b076404e9187008a06048c1805d22f242f4014814d028e0adc0a781fb0d924ec43b1822d046245ec002857700ee51e44d080b3230a460413683c1231507ee0ec809d230e06048c190bd22fa54c404f946723020eb41a783a283b306240c0918303b245c40e6952283b306040d2c4ab2305062604e9187008a06048c1805d22fa45e485e9531005206948bd8189230200ec1da809f28923cdc3648071001a15dc9d891850f6a51e41168423056e40348bf82bb22e212f43704189834a45ec03b809d230e01140c0918300ba45f48bc90bd2a62014c1a78189286a01c48c28423201a02cc8bf826d03b215dc3f28f37075a1c9a0ecc181230601c48c284231e2506260d2917b00ee02748c38181230601748be818903b20e9480680b3074645fc13687e483b3062404e9187008a06048c1917d22f254c421584232316461430a807103b20e9c2bb831d03fe45fa0ecd0bd00a645f4a9881812306108c8c284292312414c39d809d230e10ac8c5861505060cb40d2917b09160764660917e83b345f4a9890bd00a601140c091830846461403886eb0f1610a48c490530e7602748c3842b23161854141832d0d2608ec28a91750a5205c494a41a5813a461c0228181230645f48bc90bd2a62014c037820724ba41c4a1a8577265a1e0c366809f23020d3c0c487b527220e948c2918b016216bc30a8165048217dc196830d12fa45fa0c4d0bd013a461c366809f230206041df9182813f00ec1da9508813b027c0c09183083a017485e917d22f254c40ec820b201a45ec11c8577077a460401d809d0f2e1b345928063083e1d8a04ec1fb0302460c20e82390aee0e941a083a9013a46148c5805d03b2082c806917b00523c9c79285170996117c5d8862306b646240e181c922ea45cc29f81a503110d6e2588537275908e604e9185231606048c1841d00ba07ec0ec820b201a45ec2d79179008a268c3968795047217d20ecc09d230a01c40c09183083a011402e917d22f254c41ad925d063a07621add17d2a6202748c28071217a014c022918b1ef21cec0c0918303f615dc1de83a9230200ec25593ab22e2053c0aa83e122e90c76022917d22f242f4a98805300521f5c3ea8005056e0aec9d5835b22e1082e8bf841d0396073c0e09171231245d425885370a4907ee0c083c3230502760c091832a6615dc1e78181230645f404e917f008a45e4a988727091608cc2559170813b06048c18357083a011402e917d22f254c4806917b078a55043da857724ba12aca509171039a4622022c20b22e210140c0918300ba42f4a96918b013a46242058411230e46141e193e50f6a011430085b122e90276a96918b0302460c26f84a3230202748c383c30b22411204ed0bd007602740c0918322fa45e420383b52a12461436481fb28f1082e0c09183005205ac2558146830300a4105809d063a060424583cb82d6051a105c02908ba0f2c15b820b22e2053437084a702d208fc8c4420b88ba0f2c1fd917f217a45f48bc820b230e1144a9883db039a06fc8c491752a3205c4a10441f856e00a40a7813128e10f2e22e820b230e42f48be953122f2114404f918b07b60ec48c082310e5a1e5420f845927fe461420d911f079616b477f4459829e00a4245813308b1107e8bc820b230e114485e917d04624ec4364872d19561174a98802900c6001ca7e839b22ea122c0f89171039a462420f906488bb45e4105918708a245f485e953100520c740c0848b029a051c15b814f0b2d11462c084508303060420a845d23110606105918722fa45e4a98818108a111761059187083e42f425983ad2a321172259c20b230e45f48bc90bd2a6215bc228431d8416461c18e8451813e462a18ed17d22f245c410591872a62105c0c0848b09264624298936e84170e1c8be9179217a54c4a7c831d076610248c583db0aee11448bd807704da02cc02d9171041612440388823230a16a4219449180a61e4ca1a944928ca1b24592800528ce04d4116420b8396082c8bf4451a2f242f48be84092a620ecc1ed857729f2462c1c3831d005211448bf826f0922082c8b88ef300ea45cc0e481bd23124ca48ba420b84de3c9c79281c5039a06fc8b9918922ea01d475280b30c3e18741058690892345e4103806f081242f41d9917d2a62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc25c93bb1ec614647ab82fb08ee1a3434182e90cde3eec985887d0ca215644cf410789662a3c0838105184921f625883031eba4eea259ca4f1396043c4f844b190fa224425882fb06062b02258c4b106060bfc54044b1860612cc27b84b0896711dc25984e30a021fa418194cd19f512c627a84b1154d12ce18184b315c1233658a84fb1d1912ce18182ff05f605cc43e8aad158212cc4118a8691230c0c570487d86062c0a42dc30921ed213627d8a4890572c3c27d8e86904725ec3e2481990322aa408689ba9033043c0828a0a901b510c47993648fd7195c9f5418f831e4b623f4c30d101d1f960c293ba8fc7129c7b181288fab5174a7147c5861a509a3e0c4fb155d1eae267880e8f330c5c9b247958cba195c65345838cbe160a3c9c1dd0dd904f60df813c8d6706fc35945ff8ba617fa046c1c901191cd601587348eef0bf49ee440f881e505a3b4c4092a711d0601a924e8e17109c38545bd936a16f239bc67b299d1cd600e916a8e2319f499543658cae0d92387c0cb28311bee0e294848ddb4b64374c8cf26cd1b9e184863e85db04d417646df80de0bba36dc653217518fe14685b88c3f407433a461d81f247922e8c3af0ba11846099812f2661182e32993e88c031eac44845fb860e4d5a2fcc5db264917dea0193c9260d17462a2858483c703140f145b1843a4f9a2cbc5971dae17b476e45978bca17a476945959db63b8c2f18ee0816f01ac02980b7252100fe392941f007e0f622c1c54d0bda161a2bcc1c30382203a2a1d15707c602ca29fc4c308aa1312293c5e5109a4c6a292c5cf0b9209b430745238fd6185a037c06f2119148602684af0249145e5b484f916cd13a62a2832689cf17a488840f78baa03da26ac28d28ed1336407852b26ad0dd602083750dbe020225ec21d26321d24a5c8566896b150c31490b70b9512ce1869367101e201c29584b289630c34258880e89671dd496c44b18a0214ac09481732989124634f804488bb129ca3d41e383c608ea22cc01312e64c5449341e1837e0782228c289215910ae8e3923c87030134497838087470d641d1442997fe108e5fc837117f5107e08e81170695106e4e3841b020e043c4f6441b9492041460f43fb8196024a1f8c5e523a90f8618483171ab90f7e20d83e887bb0f4c20493ee87b706dc02481b4879701c48d943c1846e44ea075c0eb120d0efe2da909905dd0ef67d0818687571a741ad43a99896318a1d3c5cf084e4e221ccc5db04d10e5e184838d83ae40521adc67b1f890d0617f92f505690c9e1b88564863b075c9ab42f9860606d2163c6570cb23aa42d18657058e3a8c3148ded0bf2148a176c67902b21c0440242c78cae19642ce8ea8848313e46e2423f89f2375a11cc4f91c3508ce1198107021a2a32119caef020a308a105c1ff15ca041460c41ff820e043454241fb8bb6117a0ecc17305da139c1e890d483970bfc14d81170569069632a93f08313178c30b41878bba15d20c0c5e1288105fe9b394b30ff905e60628978829b524ca21823d030e05f20a3c317051a04d483f413ba8860c5c0b98faf101d034611b9492816b151c2b840a1850e4ed43fe930e813b102c0e78792812f0bf47d14075818a50d202fc9f3254a0c4418b8a0480970aec04a887d0461011617e833e800f102c05e83f709b205f4387938707e21b6c1ee8007010100a64cb8021135500560638f0e801f012c99a400b8352183c21385ce8007011400580292306000c163950f0816548a001c00b008a034400a918522ea00a48c1800f22e242f48bc80030d924f0c9d883c30e4e1ed424585772a361f1200ac00f22e2104c00a4003a2ea45e40079171217a055402280d100be002c0149183016a018c03a83c3000646041de83270aee122c9fa93410f89017e00582b722f2017c20591890052460c251950e80bf003c8b8813b008900a60079171008a102420b82c7002b025c8c5400ba2f2002c0079171217a00a48bb80150d9e1c5c02f832d067245d40df86b30fa2063403682f880bf42f48bb8201008a02d4052800b002a1b249d8822d056e017c8be880d29fd017e007917122ee080400a86c9276208b40058045016a42f40298155083e45d43c9833900bd00568bb8201217a00e4005800f22e2011405a80a700c6019c0aa9175058e027c1e99181230600547ba8f13091615dc3eb93fd27ad017e037800d22f620ac1164015808a003c8b881bf22ea0b1c0e69189217a0ed426f9180801745f402280b5217a014c007917122fe072c0059435164a4f843c987110d9200540538075230245e415d94c30faa05e40a0809d0aee017c00883d326d2460c24589a080eb42f401d80748017002c8bb4075808a02d485e8029013e018c16383aa801701c48c2800b001e45c48bf81cb008a02d485e80a122ea0b1c8bc82bb284601d439493b123024d0436483cd26d2542c2459502814342f403691730002003c8b8802902aa545c3734015802a45e204ec00f22e2072c02290bd00520b1c8ba917d0e6e0cbc8b995170d650056007917122fe072c02280b5217a530c15b800f22e245fc0e58045016a029c85e815522ea0b1c8be801500ea46047ba918307661244000800d1e3650fa03ac03b013e0ed4a2486c9001a4ec41164015a17a0114007917102aa45d48bf81cb016a028c05080290916) (ReplayFast.packedGroup 6 0x2b402e805b000243ec2c091010b52183a000c6db11f603640ee893503a6076c4a2805d00b6055c000806b0072486c25c806c80d71b6c49a84b9128a03ec0c6801300ce1b2ca0f871b035e01ac10d806d14ee017402d80230032470c092921b0546412a10dc0a3003219fa0d7c0810972017402d806d079e1004923406d882a0e440ef897680d7017402d919708120f3c8cd40018db6251447d86590cee200c3608a770026017402d80230032000403680670d961b4ca0f871b0f1206bc0358003232e04942c082a30dba0f3c8b6844d233506be4a288fb0cb219dc40186c101f6063436d801300ba016c90d918f0b0201fc0d7916d089901ae035944880db016c01c8035231d00064a286590cee1ff4286931900da15f410d8001007200ec2b486db00260144a3285a712b2119c244421b8db624d403685810972251447d86590cee1fec3d8801300ce1b249d887b928920034413882909da08b423392650a2612620d7c3cf243901b607d801300ba016c8e181a7243647fc01c806d289103664a288fb0cb219dc4038775100a1c0407d818d14ee004c051805d00b6014400c815902ba00dc06c921103fa500429a8529248e4924061840b2a121b2436586d3283e1e24226862500fe465c3f8870f23fd036653b80a3128a196433b88050e0205740ac80370b0215f439881fd0a6a50043fd87fd01f61b6c009805b00a20f340d7924d247e10541a19231287e030436493a90fe23acc901848d03460d34a3b919b01b201ac35241af94ee028c4a288fb0cb219dc402870102ba056401b85810e6207f4294853504365004403877501f6063422c801300b6006406184092a121c1c36486cb0da63ff4a0f8789089a184c312807f035e10ac38785fb0a7254a22fdc07100da480229cc94511f6016c2fd8f6c835f02bc01383eb035e16b44e341af804a016c0d78fad233a14e491641af804a016c2de843323263e440d747318db6116453b8013015e02b402d9217079e0f34909920f01861024a8483430da60f743c4848b098614a422686130c1d13de86f8ea5065e438207dc6db01f612e449a84f70db603ec25c9433126903ee07d81f790c6219a07dca7701f613ec42240fb814629dc0fb80230032048447d84590026017402d81d709f6256c4138967129a1964398920921e248448dd8a45071e03ec7a792068e6323ec98788050e0211644ad8659104e29dc01180190242028c0fb801300ba04d409788bb05ae227499d883113e643648e491d1071e3d3a36dca77002623ec41f873105ae22cc49286db0ef6075c80a830911a91b6e009873108b2247c180891b0026249453b802509921a7436d88791239246e0098459123e1cc449288fb05ae22cc98687fb2622248c9de89268e6311640098a7705d2016c39884c9098a13b4337891b12331464985445980262a3c48c85770b42267402e8a8d08b217842f289890ab2168c49044598b461162547c5a3151d116600988fb151a116418688d4951f122c53b84c4933b248c2d1899c951b168c49349198b4624621c2c3f507092a1e1849385260d21e643c8060950b19642f1861e95071774a51486389f2218a53bd41d097e2442522c0bf018224124a2c96709f22512502c69d034924e627c8706922b0aec80a4879927221e448a41a58bb6069247fc54522c923ee47f84f911f5173e2e485cf088309b4240443f81620caa21dc43b19da10fc678443b8876110468149f383b62414060815e93e3073c8f944398bce10e430b45b38bc614b62d9861682cb10340b2435d89b610941ae41758a5a05d23cac65b0f2911fe33e865108fb11fc23e49ef83d20be223ec47d006110ae8e3842b23320ffc92549e9825606fc90a81cd24a5273e27e8e0693971024206840725fd272620686150899082e2a9820b0a491aae32c85e326ee26ac7b4861f10061aac36080c90c2d271e103823c9387175c2b082450b9502de0a980b6884f109ca1c450980ee142229cc539035d204603693a08fe301b43f84175880e031c0ba8810937302940588fca936b372c701836f1c6116ce1f985b293574ddc7c5913a92fb25f468c459787c6165a4d1c2331392043c4f749a189fa382a4bec4fb2009165e28d84e480c700dc05f815700c516562cb859492e7103ca4594448fe71fcc3d949078a8a4c12448c2450ac2084a3acc3090eb2216a258d31319e905de0bb84b106062b9a41ed43706651ba63748332820b20f44e78af3020a309a43eca4f09f6272a411c4ed15f9206611a94a88fd7224427884fd1ac5082e3028f6482ef12ec0bb41ff80da136420891f283cb031413d948703c905de258830305fe1fac0ff817710fa52dca7394d10cae19dc3fe874907aa208c3f484cf041505de0ff87eb05fe12c4181817713d2075c40c890709da2f62483c1d709e21bb46194819984a1bb45eb417782ee075c08291b729a105de4838107021e206441181771489241e27d8a4f110a282a0ffc4b103fe13ec2788e6291e713c473048cf83ae3e5a0ffc4b106060bfc0ff887d950a13b454141ff85fe0c0c25881ff058f434c57241ff89da2bf44e18aab058e07fc9b947eb89620c0c17d87eb10fa22423f5c2fb05fe0c0c3f58891957e13b455d47eb89f628745f58cd90fd6360243ec4fb1b051a0e6c084fb159112ce57984f915c512c618184b10976)) (q (ReplayFast.packedGroup 6 0x3bec2a2887700c224ac2d9895f0bae098446f8235292625aa02dc4f90cba00041738843021a4dcc46c40518b4e2442013c65d0cee1ff43a481f7215250b400082e7108900960869372804704c40e790808033175c2e5401387624a3a006c17310b5001e2f1916c8003000453b86ba80031b6ca0e84b908b200644b7800701f6251447d80270ffa1d24012800102a2253427691ed05ae22f415c82bb025a19640aa81d303b6201c3ba875b031a004c056805d11c60c8c98382f1229a0cc40be85810afa1c24386912328ee50a43a1950508d6003437f4019800200940a88945026a0064028943d11bd00660008135003213e40354019928a196c233845911f61b6ca0e84b9004e1fec00387fd0a1a00040128151069a12240aa8a770026017402d802300320494872940706861f7c87590ed0b5213da035c2d7116d014645d82d71139009622c89450db6507425c8027100a1c043fe87490002009409a806b11760b5c44e80510212057c01c82ac80a3001c47d8459128a1b6ca0e84b9004e201c3ba806b0002009409a88bb05ae227419987fd0e9208240a093b10d921cb43c487290ece1c9419a882712b604bc099865b0ff61ec440187a70a5229dc009805d00a250fc3548471071e153c88a849728ee50041449163063e032420586f7089901ae0008025025e04d44a2865b00e2116447d86db283a12e401388070eea201438087fd0a1a1fec07d80070026014423380990216028c180806b01b20d340a0872502b21aa405782850569056616b881e81b3116436d941d097223ec4a28f97004d02be2a79476814723ec0098945000e116436d941d0972009c3fd87fd0a1a201438088070eea00940008135013204344a288fb112a1bb445540998cb602640af402588b2251436d941d0972009c3fe8749129a0094451810d23c101c622c894511f61b6ca0e84b9004e201c3ba8007000229dc0118019024a01c416b9425117901c64a2845900021b6ca0e84b9003229dc011812500d6196407c88fb004e2014380815f100e1dd43fe850d0ff6001c009813500e20266233834d091208b419a803b00db4ec4364943e80d725bc16b93b2804f19dc987865912dd00960038001128a23ec16b8915117900362048392800f29dc00988fb01460174003893503fa0774936910d001a49c4012926b00760d0ca0483dc804b0f3436d400d879e1b6a003c6db079e000400686db097214a44a28459002623ec02e800702a2074c0aa912f004a124c4b7894d0c0201b2012c001000e055453b802302a2437400c812527be44cc41a88fb03b6074400680fb0a52009405780a3004e44d4299869100d644c41f583e90bae1374783406b80ba44bc009806b088e1e8c3d0942929125114207813509da01c616b88ba80d7028c013801907e60fdc8969009218d001e000800d01f614a422c8a7700260094003809901b2054c0359271239249cc7e980c327be14cc34892630072542436486d327521e24226815924de5114099807082b316f493a861524d101c6038944880d714a40c680af004e14d496191dd034206ac92b91ad038a037401a87410e0e1b241fb83ed00d64b0206cd10d0a6a44d204cc001001a1b6c25c852911f6251422c8013039a124c4b7894d0cb219dc3fe87fb0a1a1d44036810d11460b5c45e940311c501b627685110f7a50a4759839308d61222003c18d015e017401392bd225e49b40a9853523b24afc0d081ab039a49548d580dd0e82001c36492bb07da01ae1f484cb02f9003602e800d00d61024205912f257e055429a926c80d7017489992bd02aa105493885352585003653b805d280214c4006815524da1054939400d80ba44d420a912e800323ec02e805b0002489403581dd126a003420a8409245214c4913400d80b6000487a801311f601ac0ed8a7700461b6c0ee8157237a486401c80670da61e24365871b0032049415181d3079e489c22694492442003413a822080d7251447d806b0cb219dc4038775100a1c0402d800121ea017491280fb031a29dc00980a300a20064904815903fa500429a80370a52489c91495090186102436486cb0da6507c3c4844d0c4a01fc8c887f10e1e47ea035c05b000243d402e922508b229dc00980a300d60364904880503fa50043808529244e05644ad8409006e24e2035c45900b6000487a805d244a23ec4a286db14ee004c011801903ba076c0e98157126a46f425c812512de256c90c82d7261e196c233803911961fec27680670ea21ec436482bf09321ee4188940c800323ec4a286db08b20004036806b03ba24d425c896f12b64c3c32d84670ff61ec40418415093101ae036809900d6116400088fb128a004c06c88050e02056401b80670d924ec4118821111d9036622c89450db629dc051805b00460064987930d12de232c25c82d712b607f409288a9021a46ea036c06b000229dc00980a300ba016c03680d903fa484424a920a81b30004035806d08b223ec4a286db002612e44b7895b261e196c3fd87b101061254482406d91f6004c0ed81d3057901ae00088fb128a1b6c22c805d00b643ec03681dd126a12e44b7895b261e196c23387fb0f62126420a806a80db251436d845914ee028c02d815d21e21c0c0fe880709724c3c4b7406b80b6017487d8001002623ec0ed81d328e9000636d8459015e) (q (ReplayFast.packedGroup 6 0xc443e447c1958612543e048cb9b5a3b245d68d3b118f08dc77748c58fd2325245ed30d100e1dd4932841912da41e40e181789147197445148bba6ba3ed40a8896c916f1aec6bc47e989f2320a281cc6913fa231c4628c9518a21fa43c986ed0a064c52459c4951a6922b664a88ab89f62a72454d3412639228e14390b0913b0c0c3054895932e525a449c4f91c9121e6350931e8fc3177499247df8fc21f7a398c73109e638aa43bc501237d219e2768e1e90c71774134485d86023ee223dc6530cf6154c23d481f903e3a02422d367100e1dd43fe875b061a217c9c0890890871c0c41fcf1f15d120ee27d8a46906f13e451c48359af620c627c8d68905313ec27c8ada904f535c575481f89f62c2a40ccc0d09f2307a3f0c4f3295d1f7e71384f91ccd1f4e00e93ca87b70f6c9e594808f7b02640dd452b8a56203a3dccfdd20591e867d58c268ef7360c27d8aca8d4b1a9473c476789ea35c23a5d44d1b351cc673584f51c0d146e28d80b28e5b308c393c4f918211c3e57c84ef15b11c2661c8e7914be009469d470389f63c0a37fd45b0e962422372c4f91c651b6e27c8a368d7713e46b346a589f238da33fd20d234d180618693148bf7369c7e38dac8b7b432c47240eb81d62c0223cc479085515f66ef84f91b9915a649986168a870b9c26445398bc24d7a27bd35d181d11be0a8846e8483057c108417f8eb6064c87b415f82b2371c0bf815f09ee14e40c082e70a860c5c1468529031a1be49b3931520fe14043fe8419039a36643ad853f09160b842b48a2b1b862fec0968241284d15a69b387fd0eb60c5c32e855b004a3ccc68e89d7046a1b5a2adc4f917f1153e1e88f568a87376c173865d145a00941708bfe8a7333d46f282e7145e13fc14682e118020284276810d1bce37b415493bb0e8e05cca6944f782fe13dc62244ff860e011227bcc7905ce195c27f82e117850b8e1f285c8848313bc3dd417f89ee197415e94db030205fc1208d570df219dc43685010a0a1ff46a98d550eb627ac0944241831a09041718dd8848306341204513846a14362ed928684830a3498686f924ca1bb484082410ffa10640e18793028e04b43ad84ed0f764de2171c793048105fe0c0815f057a13dca6d81fd02fe0ae46a8417f82fe0634174814f04830a3498686f924ca1bb484087fd100e10643ad877526f20b8c484417f8d3a14a4146818d047e05fc1208a191aa2051c98686f9262a420401187fd083204b4276875b0f7643da120c5290482245c4898ddf1456151c0a3828d0cba4c3437c92650dda008c3fe841903b6135c8f9417f860205fa284c4f914510906146930d0df21bb43fe850103a21d6c40493790a7e05cc9dd824082ff07a408d81b502e605fa281c1c30832076c27691f289ff31dc01289f889ef537463b44b1846e1f22171c0c50a05011635081ef0089057e0af821083ef08d425a415f82b20604171818d02be37946ed8c771bc22fec18b93670fa60f9c81988851142203c3fe81c9099e086406b85e50eb605320afc18105c607dca6e815f29b20c5c32b936709f2203c3fe87fb0a021d6c3a89443292605cc271846509aa15142a38bf91e660c8e9e4914e85c70b8c108c2111bc505660ac8322892b0c5c146865724ca4c344ba87fd0ff6201c37c81c30eb61d443ba841929260b0448480c524b90b8e0c0815f092a536c9b387fd0ff61d6c98884b118ee0c5ca21936502e614040948dd5028e0b8c51544b1a6ce1fec98887fd0eb613e463a831728864d940b9850102520b8c262449583020af409994db26ce1f2c98a886b0ffa1fec40385e10eb61d443ba84b109f231dc24a8ddf1bba2064a4944b18cae353c63a949320f2500c13a93c8892f204c7e344959bca37846a88b6904ea41e21f0c6030c0a02ca15ec2bd07c23172246c03909390f8615e83e119a90af62588309262631e2126c2bd1ec9083e107824c891307744ba447f814a3d4a0dcd37d037111f69be948080030004284446b800211fa22cc00108f911360008542868300041a043bd80020ef2075c00101d50d2e000834a885700042ad441f8002107a007c001001d103e00092ae880300047d043f780024cd21eec00125e90e4e00092c886ef00041bb438f800240321a6c00112b902ce00080b2806300040184323959e13f46e1431f86e228a2120c4ed04810afe17384c4857b1c9c2cc42b989f2353a0acc4fb02b108fe32a830106b508c65ce84e4826704cc6f0422d8906135210dc28d10b60c248409361066603740c9817d07da13fa108c4f91ba107f66ed81f789f237220d7c2350b95068614490c3090e4dc20c0cced09f233ba0afc15f1b8a13b46e1415f89de08fa0acc4f9159904ce27c8dce825f378c6108dee8217000423e9453006103ee00086e481b30dc46a840af8c4a46848b640ad846a0602051c5d70d210266000811d25ed01c684e867280d70ec495b405d8a9a1f8202dc3432875000600083cf1221009e28c90c88003009c1708000804f25144888001004e0b6c449865d0cee1fec3d882e7106e2274a0980010d42197425c889d1146119c27d813510ba48ac24c4027928a009c00082db11760004173883b021a42d445640518d4207bc1958044804f24444a280510cba19dc3fe80270b52000417e88030d821f6c3ad87490b46016c4ac896312b6) (ReplayFast.packedGroup 6 0xeb4895867310061b043d387fd0fb616a42618529062a35cc6c28d890a9a178c1bc8a85031216142039445019250a43d184f9088d0c562d4912b0b4e20d433987fd0a9a24b44e483151af2119c26a8ce0862b19cc40187a70a9a178c2c380570d82062454280c913560e443fd8751206e1aaca3e83150c7d27266bf84f91ad924b62a68a1d144a2884233892c90bb195442e49618ce6200c36087fd0fb632e46418cbb126b178c1bc83f50c2d15a62b48ba6925b135435545ef826a0bb40ad81d303b651221c8c54d0bde0e442c2452f8ffa1d243fd8ef70a5e4d7248eca571d221b9c69948d989fa317a15dc1d7063a0aec0ae45d18bc617440c4408785fe021a3ddc0c913911cd601687348c23015430840e181c251821d3c3a70b950a0602b82808db3014c7fc4665806a1b621e5c0590795079e05f81e68b8307243dd4425818a545200ac1c300290e0e2128382877b17041de405d8cca0172433cd7d276a288a323d25f292a300a2b4ca871a6914be0218751050e51ac51c436786ce15242b2449198722f2c61b926717dd085e6088be9178a499c60a40eb85ca0b8407541b98cd619342b483dc81d7085c2ce85a105ae168c56687c1064a19ac17f82510caa19e43fe87db03720ad408e8117085643249dc892d10ce107c0758647204a01ea075c66b01d6127c1099317046a1f5418883f1200106e63e0837b0cd6193c326829b056214bc0dc84c906833d5c4cf8490837319ac17f90250372022c1a0839f1d29219e4c9886712c2236464d48cb869a06d2093c127045d22b61b7836d1461085e2ce82168f832a3c46f452fa7a224b21aac35527d9085e2d082168a070dbc1b68cf6873b24d45ab421785ca0b5c2818577073a0b8492d86730ffa1f6c4c988070eea1fec988875b115a24743e08cc911a231bc59c8ca518ae3344297903711664fec10b89090dda0dcc1b482950a1e070c13993308f8319cc3fd87510f82232c6a284951b6d232e33988070eea1fec86188b306e60da4146828f0522339c47a86ad24ca25b483c85f10af201d2459c547218620ae24186308f8329ac6df8e990dce352a1cec2e10a060e722fdc4fb10560c44745439da4b619d43fe875b0cd61f0445684fb09da275c48e85fb08ee12441ce8241292a332476f813b1a8922b65148c9a8aa3011c2a8482b89f60c7452647c191da13cc37ccd7f19363a0c5c588c71a2517ee7558d95195a34944638b9a8a070b5c2814569873e1662215c67d20f611dc215450385ca2b3454d84bb153619ac2d182410aee0b8424585690df24d9c3fe880726321dd42fd85030f8231545658b368f834c8c5598b328a071f5428145fb8df24d9c403877510061e3c3fe875b0bf620ac56184ed06de1f049dd849102e60e1ca2183b7155a33923e0cd93092a348a2fdd3670ff64c4432b87d50bf61f2c45946f991961be464f8ccd06de14ba37cc65d0ce61ff4403882b0eea2eec5638dba8ad319e43fe93190ad24eec0b986f90f822a7c53888ad26462aca3e0c75b28861f0454e882b8eb64c649918aba8f831f0468646f9a632232c4158acf2646327a2b4c6790ffa1d6c54c94d1159e125448a86f9288615a42678d92959f19743ad8a2f119652544154a9b85ca168c2644a99953213ec2768a9a953332442788a98959b168c2624acb98da2b2613a8908958f09d4198907926052b0e7438d11092a35f255dca2f24ce220a55cc30d0f952ace6309117193d15a632e867310061b043fe87db206e151c3e585e5232a524418b8568955b41e430a9264955717948b64a9d956613ec6884a8f926623ec4a29267096529c659984fb14e117ee3ea85fa951b07bc9e680e9290129ee14385b894ef294c6cd86e71a5128e607e85518ea204d41628201045e1c94354855108e218c251bd1671cd128d627984f9146928be7438d171b0650545c748e391c6326a514ce831d162e2c0688d1294333b1476189271d99124628c8490934b10648f94993934a3e3c4c949f989e623b24f5c1832775275e5508b0d14f62b1ca0a8ab48e1f1c3c27e8e189107220c6c142c787120b1c27e84f11bf923ee47d8ff515d923ee27d84fd1c090b1e1c482c691bf237c47d49139226302a4e7ca5f13fa0c4451049a1884218321ccc30301160e62043c08704d112a62548ce2933b41b472c49779a1a25d627c8cfc905325bc68648279052209a4b7cc951ce62e14a0a8d78924b1964492496ba82a34c2465c8cb197d025e2ec8653012d259e60d8c0892c7323427c8c9e92bf31cc6c58ceb0c7e289a4aed4e109f232346b883091a0d256e63084f918bd25669808b64929b2fcc649449188ee49fc882409981320ad20f5c0a503d60cac24844b3896613ec4d0494597c213ec27c8ab8927313ec50e488392722d6243fc88310fe25e249cccd901a235f249accd701a235aa499c93318f613f454c493389f613e454b492b9c7613e473e49278bda4992492c65b0cba328a491ce39190a2ddc6b488c719fd156e2ad8bfa92431d6c3ba8a86923f35b427e8ac6923b3b1465d8ba91a6e231c6d4491b8cee4d64a494917981e2c9c5f180d1188124565ae8da701a233823c9cc69196232fc4fe879318a1244e2778c2a9223195c34b48fb939e2bba476cebd1b3e32cc5d088c71a59238e27c8c8891bf13ec27c8ade91b30c4445e880e91ab)))) (q (q (ReplayFast.packedGroup 6 0x26d208ac1151c7e499c71d4115a61a200c36087a70cba249c72480470bc626ac0c48585040604543b4446985da197427c949517f216a410b42eda61a1fec32e82ec8723020c148839101d6369432e86730ff64c446d685ed0faa411a1c8c65d0ce61ff43a48315944247a45f74291852203ac00b80830cba122c18a84f9292a353a18ac3ad0b52151c32e867309f21ff440187a71ada35a435585e3098e161426a846912e50a46148808285db0a1c45942918cba13e45f48a1b021a4dcc66b4083810603ac14882ed261a1ff43ad8315124e28ba18acb87282a343a176c65d0ce61ff43ad8882858b354492f8d5e8523020c07582c505220bb418a8e71124e39e218ad30d10061b043d387fd0eb64c6417f865d2186497c70185d11c0e176ca51850285db37744938de48523020c07582c5002e0bb4523829126c60c2468642ed875a4c3440186c101d6197400b90372186011c2d484b91bfe430439884cb098e1bcc0c442c58cba35e46bd85470ce61ff440193190fb61b0498d8d5f24be35442d485b31afd042658989271611020e32e80170ce61ff43a4875b01060424414865d0ce61fec3a887fd0fb61d6c3a4931909164c6c84a8221163e50545eb42219df60aea084cd7916b23bec5f540838cba19cc3fe8749002e04241108083183a4d744e28e0109ea267473283411eae19ac1e887090f5e39c2041c48b0cba19cc3fe9319212a4c6c12887fb0ea21f6c3ad874901060aee0238f8f0a8e1974143935d043215c4a35834701b61ad4358932d0d7213442698f8710b6242a110c221241a0a4625c8e6484430eb432e86730ff61d443fe87db0e924c6424585471f1e4c6c84a82210972259a110c0470cba0a1c9ae82190ae251ac06d87788213197433987fd263235e46af925f1aa212e427a8d76802f042400b8c86821304240aec5a70989056e9de8e868213005c0ae80eb124a19cc110810902b613e4708415b802e057407589250ce60884084815b002e057407589250ce6088408487fb0ea21b9c147c4f91a01042649286730ff61d4408442218ffa24946be8daf1b0e369c2a2846709aa33920aec017190e005c33c87fb0ea21ff4607828710ce04243a491e902b713e451d4109949639443738d10812308d4a634017802e1312041c64717f5005e00b85a901220c540758083075a169c492867310061b043d387fd0546042423384f309f222e4644932f190632144d5818928ee430c1b4837307220834383848713f6201c3ba88050e024d44308815a8213249433988030d821e9c3fe815d1941024600b80eb0106325c2a689250ce6200c36087fd0fb616a464d85a7192a31ec2d990c2802f020c00b8c8f09f231f200bc109010602442d381090b520c5404183ad0b46119c32d8679100a1c0440186c10f4e1ff43ed8961206e151c8618f8f09f20da41b99477178a322445a8c85054a081414584f3072206244f9953d002d042632d80830b52326c08485a71929042633c87fd0fb6430c63d83f924a202d62f28c9e812313e44fd40838106024452184f91465024618a930d0ffa4c643ed88030d82020c04880eb0b5204241d685a705464c3440186c10f4e1ff432e80b502bb1f6c81b8547218613e41b98e131c1e001c4d585e306f2080c2c29445022b088439087868213394c727854d000e26ac5c08235298e37ec2ee85b32636393205ac4f91c190246041930d0ffa1d240488083261a1ff43a48c171dee4d7408480fd016a169c72640b5929e252c32e8547218608642b88347002e37ec2778474812347a427c8c0481070c5498688030d821ff43ed9319016a03ac04185a90122119c2d3883705464c343fe865d0a9a230c26a8291051e283c98688030d821ff43ed865d206e430c7c784f906d20dcc08a8a13000e274a08ac2510442210479c4091949229342a680071356276411a94c7146217742d9931b148d020e2d48091016a0eb42d38315261a1fec3a880eb022a24f4041891c822b0c5498680eb0ffa1f6c0ae89931432020e32e8135261a1fec3d884670932020c20a88050e02430c1b984870bdd024618a80b501d60eb42d485a7261a200c36087fb0ea21b9c15d809102290aee17f8b451a26001c6874115a61a1fec3a886e71a1e197409a930d0ff61ec424c849b082a2014380815d1186259473a8285206e430c02382b501f217ba048c2a3261a1fec3a8865d0c5e11cca358091127a39c481b85512185024632e8135261a1fec3a8862f058a11c423988050e020574115809112ca39d415d90370072291436c409182ba39d432e8135261a1fec3a8862f058a08ac40187a7072251ac2388473100a1c043fe87db206e430c7c780470bde1ac40488114816b0bb4233852f159a169c24789ed016a295a247c54d091d14be2d482ed062a2b3498687fd0e9247a41d6872702ba3f32247c571079713e44f242ed959a0c5498688030f4e1ff43ed87490cba0eb42d482ed149229344f3854d0bc60de454282871dee4d742b885870b0a09e4100804308e6123c1e5830f21010bb698687fb0ea21974496815d127a14bc60f415d826a4c343fd87510dce201438088030d821e9c32e854d0722001c4d585e3150a06242c3827900ae08ac417890b03a61ccc176815d0d9a00dca84492d8dce344a18ac315098920d66bd8d7f00ba354218ac95b159a) (q (ReplayFast.packedGroup 6 0x80c112871f0225086e15c8017061e0e443dc814f0a52210c080c65d0cea1ff43a4935d132a010c3fd8751050e51ac40387750fb61d6c2a390c31f1e08848e2821905da15c427e810109e20aec238821b0d5a1ccc3cb890b23aa47dc7c3439187220f04239cfd918390f061c8830f002e12fc1e0442989f22c7a1e0c65d0cea1ff498c90c30c8e10a21c8c017061e197415c86750ffa1d249ae80f9029e063411080170cba0ae433a87fd0eb60e444f7800d12ed0e4632e82b90cea1ff43ad8977118e2dd44b7430f861e2a0418782b9002e053c57f8af704410c3e33f818d0572005c0a789670443197481b90c3008e19d43fe87db1f1e151c3fd87510eb61d24143935d043215c4176946b044211c423989a8826f0c3c09b82c2858b179490242b9928a005c172828f002e0ae4162865d0ce61ff41e084890eb613e41c844898eb627bc0b984f91ae2510c66b43c18cba19d407c83c0858b35cc32e84bf0b4a19cc40187a70b3a20d215cc2c5002e0a3c25f865d0ce61ff498c88b726460ae21e0c7fd0e924d749c142c5802e0a3c32e84bf205e0b146bc439d85ca005a147d36d1aee13e46b2415b8cfa2812041c30f14c1005e0418017190d03ae46c8a94802f020c499808305d203ac00b815b248a1ff440187fb0fb61b04988839d098e122426983c104ea0a3a269cb3d26fe1f2a263c4c718ad0e765978c6f18d60e74621415b802e0ba4075808302b5131e6618cd1061a26620adc251248a200c36087fb2622056c26384f91912311c64292851919131e64d8c9718924a1464f415b915e22c4637811518e5005e2d28083002e0ba40ad84c701d6134c27c84ed0a221f743ff9377190914465988c83188e31fc11b854f1f0d134e5998c97192a312433c82370ffa1f6c8ea85ed193d131e34e8655035a176c33e832515f512265968aab18b511a608690b4851f46546634177821a262a0adc083129904562f291950f964474a2886168107045404188fa822b0a3c0758115010605dc32e86730ff64c440ad84f91c8238e49de8e4482b73a0c0ad8e7a868328dc27c831589e638a2147c65d010619cc3fe8749022a303c9ae8177002e1fec988875b051e39749dd834102e619ac42d8d471a8a4ef469e428f946a28da0bbc5a5002e020c32e86730ffa1d6c0bb828f01d60c5423484891ce634d442d817327764162244c0eb091111a623484898cba19cc40387750ffa1d6c98c84c709f22de471c84891a01131e5c48e7b1a2212265438fc888d3296475b84891a690c5614780eb010636bc6be85a50cba19cc3fe93191b4e1514a02822d19c90a3e0bb865d010619cc40387750ffa1d6c3a48c0f050e0a9c1478315150e0de650891e91a210c564ee91e917110a3e6078a2323d235f20bbc115002e05dc2ed865d010619cc3fe875b2946077e1478d10822b020c084cd6b09f235f2041c65d03be0ba407581150ce6200c360808306f204249338315103e13ec0038a7e8107045417480eb03be020c2ee84690212499c40f8091135504262fd810888d3094432e81150ce61fec98888030d820ba407581df002e2b0448f846909f613b45628abf0933153c263437983be2512119c9a3046629320efc0830cba005c08a86730ffa200c3ad87db0d82077c17480eb0932134c933831509e613b4288852f1eae4eec1e8817306f2216c6a1452f973e001c754451192d62e8a269c083022a077c17480eb0932134c49384951a7d134e6a588c7177d1266180865d0ce6201c3ba87fb2622200c36087fd0eb617742d394a30932499c247849b89f2341a24cc2511a96124613e9265124e25b483c85f1038624f44cd8178891f3a046f285e3240a382a18acb8f000e3a02148ce8b124e39f20efc65d022a19cc3fe875b0106005c24582e901d60c5424785291106124414884ed10061b043d387fd0fb619742a685e3098e26ac0c485850b0e18647ce89590192101c02c81df13e21f2a248cb611b7e0344673448f8cba19cc3fe875b110627e4279929d1b3a515466f447596b235fc6bd83c119b10c5632e86730ff64c4440186c10ffa1f6c128831508d2072c2d385dd0602218ca63808b046a0ef47e184ed1eae365489d8d9088d3360c6bf88fd120235ec8ca87cb223a0c6ca278188862b169c26442919b6a12a43e541158b4a020e08a83150106197414886730ffa1d6c234847501d6126450c941524ce34ea23ac65d0ce61ff43a4849108ea47a49338a5a88d3197433987fd0eb6123a148c115062a020c32e8017052252540af930d10061b043fe865d2186151c23480eb097213cc476848309aa34ac0038b4888d34c343fe865d21860bb42a384f3090612e426a8bda873b08dc4d54315822a020c32e831501d60e7433987fd0eb611a42474499974a249c5d6448f922a36b21cec0170106045418a80eb0cba19cc3fe93192646057c25c865d09f219cc3fe875b0722248c49384f31c5d0e461ce8d70862b020c32e8017091619cc3fe87fb100e1d24988877507220c5427984ed09f211d413e92650be225b483c8579018a14443bf893712760c6223acc3923d2297a1c8c65d0ce61ff498c93230b52057a08ac2e901d604541c8808308d313e471b89271c6104561c88017010611a407582ed0cba430c81b84f9292a151c986880302ee094424581150bb616a49fc8dd30bda) (ReplayFast.packedGroup 6 0x13c04385ad01251206192850900fa131432a83a3090214c430886470b1d184633589890c96188a240c3250482142403e866b06c23a9c00e87e502410e5e262866b0482142419286ab0c9e0a6c1cb837b06c214c48824397898a142435580170b220e841cf938b07ba005c9c5864f0b5a0c94120850900fa131433585770caa0dec0278093010f175ca548243010e02ca049c509064a024c1cb80a5255a120430846ab802e1564192807d0cd619541d193170965044e2b082e105ca0ac432a8113098a0c94120850900fa0e8c1b084310a761aac00b85270a9e1b8c8a5927d02aa48ca355c66b056219542ac8651131211dc2f0897d0fd62a6493284b28c8f11dc090452794ca29a452e8a6d0a4e29741b78a4e8ac30b94264431f94560c7c51644c78ac2131a317c0171782005c7708d4d1b8250546694625802e04822f1c017015202ac2f14623896e1f8c090461f805a1bd2308d297258a15fc9674397872e1f541b78568872f153c42188ad06da140c1b786111abe0e5c5694611952e322c4fd831d18bd183e30783170622335a307cc47061a317a263c0fb098e01dc12d42038406335a306c1bf14c117ee9be85fa8c17146408545fb8a762252258ca65142a297453684b113c1178e30685e28bdf35fc6c0886b1af5178e03b8325134e223447c89b713664a7c7e845c59cde1f7c2f683408b6716cc42388488b7739c473c85e91ce908a68f390e1076a478a0c7c64f031d088e11180050451131e0d480fb0b8a16ec05484c68ba315a4737894d09e60c448fa43a98752537a2e6c0171c590ea61d483171896336a2d9ce8b0fee3a1a2c6d15525ce0ed497945519d121794746454f8a9e154473b458591be1424259886b104d15a6a7092a3061a0c44624455f802e165476d8db311ca33122a8c36b06de38d22a7c36d06de3822297c9d313be278c4ea89d10a3f515424a451194ca285453489e11fa229b2284c94512ba0c4449944f7802e25f2278c4a50ce1134e93b92830c2a4a02123cecf0bca3b1a005c2470015026e2ca809a898f157c12d933d0c1d127e1f1851e892340a4746448f9db23f247664489a0423a2223cca3f09f2293a238c3c7096d10ee1b6836f16e10d2e335834b0b310f0666580448747163424f436187460d841d883b525d50e8e972914b07664b8a148c291042d0e5633d855907450a4614881b102a20e521d1c82d08f200c21c8d3890a490a460a9829107210e761da83b325ad0e569f990e88723473c1d891d08523055c0aa91c10762470a125c62303f1084e32a8117023a0ac41d182910162092c1094361a29a0ebc8a84217a1f2085c42990fa86b7142451543598bae261218ac69f06b50bb61ca86dc8017002c2e540a7814e1492162c26d048d096e2e585cd00f203ea035c06b04b50aee363845e8573177c0fc429186b24cf41d1425ba26644b41d7912e80d701ac1da83b3256901ae03592bc844344fc1d79140843744e48af85af22b1085e1da83b1248d00fe100803f045d063e32683608243048427d8822824323cc5784113809a43cc0168120821319f430541018ed619d205ad03b14e9020e76a8877209901763e2818f07a9005e00b8083190d005e08080170976020c49981130202020c00b895b00ba169405a84f919122cc413a919512c502d600b80830202044c4ad805d191e326c599865b04ea02d430f405d823619f432981ad0f2a258c33a88030f4e1b0408484f918fa32242d3859d18ea0174642410998f6326c16281088227044c04188c48227005c08084bb0225046e8948e56822704040418017022613e463e865b292a12fc63a411398f6323c32d90c306da042625f8c7682032534041c1010226020c32e8017021219d43fe875b11f607a408d830103be00340da41018106303c08085630212077c32e86750ffa1d2477b88070eea1d6c543821a82030e7400b814f0106085c0808c0f132a197433a88070eea1ff43ad85690cba19d43fe875b0ff61d441439371132a010ca358861043222245a6830910b64c1ca0182c326c208f49e487330a8a0384a08421b8cba19d43fe875b132a0a1c9b880430fce4c1a10bc217010623ea10bc0830436005c08981010cba19d43fe8749042e27bc3ad817310b6340210dc1010cba19d43fe80170226020c3a4821713de197433a87fd0eb605cc42d808309f2344210bc0f9023613da089c11301060c5427c8113810628da080c10901070404089808281b30db406c41138976005a080cad7002e0b9400b818d051e053c08085a50e62499c7374101822613e4279896702023892089c967044246c2041c01705ca020c15d87c081070ae410d80830b4a085c08992672781044e27c8c2281070bb400b818d0a52086c2b182b9029e1694148839124ce020c08984f916fd020e32e86750ff61d44143946b100e1dd440186c10ffa1ce412d862522da09d498480c70bce020c8684113831a044a1c8c6f909f22dec4638d028523197433a87fd0e924d7425f8287100e1dd43fd931110061b043ad82510bba0c0ca51859d0522499c247848509f2230c67f42918522124444942ed85da1302187c4f916e50bb62d3821a8227044c5a242bb8b4a086a112c4f519ed080e67d8d03168610ec9844113932a197433a87fd0e924d7402182870ff61d443ad88c70612216c77782c301ba))) (q (ReplayFast.packedGroup 6 0x1ecc5a593071669029e13a916d121241e42f48c528127154c2ea809305fe029c4314093a28e19d440387750ff64c4404982750a120cc2049d37f0a5e1ecc18e8a7880bf017c1708d8309f235c202fc2e1009e16748a386750ff64c442d380f70aa6175404382e50caa024c0fc8301056a193c32182990536038c4318fc30c1214942f0842d262a1b8425b84e1057a017c1d440e38aa6175433d85cf0016003c05883910d7a06ec29e86a2814f3f0c0538f7281270b84027859d01ee169c172804d1932045c70b94c90aa617541fb80310c1214941a9842d09c24ee2027c2e101e6038c00b8595253e013c76e8ed71d9636f46678ee31a92153486a865f208e1f24409875b09aa216c23284d103b23ac2027c2e101c6005c94f832501e616540d4804f075a0a8c0498251253608b41578dc0845b03cc17080e3002e1654192929f0352013c049929b04a20eb4151822d055f4b54959915504f200e41768066845b0b841518db91b6636ac32f87c925aa1cf48aa4093802e4a7c2ca8093023a0abc11682b917663b4c11b8cc51da6198c46a40af872a28040578b3a872b0c449de87f3102e075c360916d13c10bde27d8b8d149e02be0eb80ae857335045a885e90f66118c8b642af9b6636ac6388b6319d217a43d987c7051a204c40b875b0d82441c17742479426075c55a422986620ccc13a89e303ae29fa071c0f305c2091c071829109224a7c2eb82ff0912197c3d988130eb60abc11494a30563327427c8c8a855f4c646d5854505625012114d3191a7234542a283271a09038e12385d705fe03cc170914701c619d43fe87fb26321d6c11482af04e2528c4b142af9b5a360c15c854510565012138c49b1a2d08a66da8d432946331a071c0f3228e091c17082af01c617a4138931481c70b84079824705fe175c8a382af127a12a433a880f262a1ff440385eb0eb61dd411486e9066203140e18085046a0bdca518fbf25562324267819301c64e8217bcd0f09f233fa157c2e1055e27241b086750ffa201c3ad877505ed0d86186831118ad0bde2eb82ff04a20b9498a85f305ee528c48492d911a2234c4ff81db03a625e217bc80f04a2315c47b88f511790abe69f8cc3092a36c2123c0f305c2091c248929f05221224116c65f0f6617a440988170d824c6430c82af0a8a5014158827516a22e341168b3a85633604638822d19d10abe5d5916d1b550a4673f84f91c79091e07982e1228e091c33a87fd0ff6201c98c875b0eea0a44158895d055d0ac62478bbf1a9636fc5438cd0855f1d6c1578f690a8a018415884830c620ae41988275167a13545a942b999d60a3463942b19a2e2e3c64f8a871b050abe6d6912117590a466da8bb51db212a48904247848e09c62b484f90c1d091e8a386750ff64c443fe9315048e1ecc1388f690a8a018414884f90906340c26a8c888523201c3ba87fd0eb6344c6bf8c9b150e2e2a138c6e50b75091e4958675100e1dd4114833104ea2cd424a8b4a845320c42f74213904e17a446f420f8c1619c20fcd1470cea1fec988882711be25149de8932837310b42708e20831f39dc27c8e34824f005c6dc8c7116c60344674411d802e2f046a68ee31b82334c97c91a28127005c04982471d962eac65e8ecf1b5647c447241139c2a13e472a40f38b46013e02785aa810f1ed447885c8810b175ca63405f8c1e444c0388113062e3492027c37b05c2013c02f8241064a021c18082b5214a09442bb82a301e6005c04240f386020b942eb8269298e022c26283dd03720e7c385818e80bf021c170804f00be005c128857705460c941208085a53e153c8a59297255a1b74100812680bf53542eb811d05620b9432a94c7048a0e54262404f810e0c042b0805f05c2013c1728655056a192415c865506020ad432786490c86083c00b929f04820c941b085910a224a7c12083250bbe153c348853d086d017e04382e1009e005c2b083010caa017c192929f00fa0ae202fc2b1002e195419282410bc64a7c03e841f06c2164c1d18212809f07e42ac80870602158417282e1056a190c02f804f0c0610742cc404f8602013c4cb85070375013e3fc804e80bf13141928301214a09042ac808513120d84302860300be0d344659343052102161928301056a42941208591073e0e840dc8033009e021425184ab01e64a7c2a7858d04524b948a59233055e054c53440f381e607fe2b484f90c1e2572079c6790ffa1d6c2458285064a0634294858d01e64eec2268173034609c411a82f726aa0abc2699151093a48da079c3250b1a0fa40798f6d1cbe0abc958915125a6496497792f100ae03040ff42af8c2a4b3c1da913c83f30abc0438117023a0ac4180856105ca1954262867b085617ec0fc42af856203e417082e50caa090426283250ab219ec335865108ca0abc1b0929f0faa15a41b786c2855f19ec1d142479b5632f41888ece82274e64632408785c2044c12083250ac20b9432a850900fa0e5c24082af010e10c40fc853b048e149c2a7837b086f478c8a5815724f9091e2eb837b0a9e10dc8f192ad22964b3c94b8f5d236a467c332408785c209042848325010e0dec1b0408785c20b942b08113072e120414d84c50b22021c3f286248127091c7654087898a0e7c14d82990c9e09049c5803106f64e2c1d083250a1201f433585770caa) (q (ReplayFast.packedGroup 6 0x24011804f002e174c33d885d0b42017c8a38529051a029c4bd814721ee0e34056849526ee15143fe88a1101e135426b841901ca1702056c17315ea4eec38740a7814e26fc27c89c0814f2134049d3770ffa05fc80a405f80be27d454981d70dd1017e00b85d30d3a017c049901503ae2ac49bb87fd0ff64c6498885bd08aa2a9c483824081270e34557405f937613f4504404f80460024170804f00be056c6cb405f80460024049867b0ba6217402f409385c2013c6d58b6318e233a41468dc1001236e42a38237077e17b42d08db280bf013c1708682809f008c00482e1002e19ec2e9885d0ef60b840048023009e056c9dc404f8012008c17080170cf6174c42e80eb05c2002401182e5002e19ec2e9885d009e017c4bd814721ee05cc0498abd27761eac55f409385c2002401180170cf6174c027885d12f643dc19286550326065c0cc83ab05664734048c3fb0005017e49c89bc809f217455284fb19b1008e17085cd05c21744004802329d208d412882e10c260b94027805f1d8234bc65a898d1b4229544c88663260e0a346f4875d0ec21d6c3aa881b0ede0b0c9b288e5066604c4042c41902f1017e0278009004653a411a82e100be02146988eef196d02161708009004653a411a804f00be0944309880f262a4d9c20c87fd100e1d6c3ba83330662031413f873b010a3bbc17988c10fe1021662788e911d622f202fcda319be319c32b891a809f38b4011800929d2091411a82ff05c20b94775804f099a43f480a8eef03ba285a027c767101e14045608d8d073249fc085402385c217447168ad7031a0b841728023228e19dc3fe87fb100e1d6c3a88775010a017c04880931d7634c45d1804f196d024e17282e1031a451c33b87fd0ff61d4402f8091100e1dd41998331018a00243ad8613101e4c5420c81c310fe024c27c87df1a163da4543894c812733ec640804f1c4d02468a38677100e1dd419987fd0eb6077429589e3142e280c0278a6280bf1d6c02f8d651b46337c50f8c6709de203c98a8147051a43dc20c907f010f03742e0405f8eb6017c3b38d8d09ea11dc62f813b19ad02168a38677100e1dd43fd87510f261d2c1998331018a021453b8a531306261c75c8e2503a6203c98a84ef1349021686d91da80bf257c43684f51ac1013e5438f68802706c44c783b50025008e2d0800985ca0b840278023002e002476e8a691b7a333c77186631a9216742ca88e52446204c0eb875b162203441808a831779002602785a705c2008c00b929f009e017c2ca80091a9a3b8408e8cd31db60a342a685dd01220efa004c2e1064a013c0118017253e017c2ca81a92536024c180818d0ac60b94151800904a2072c11187190e36218c959915527621b2c045942300720ef4331837d0a460d3c1e992ec8013005c94f8087010a197c3d987f31026205c40d875b0d821dd4198827904ea2db45dc8b5113c22cec5c6854d21aa135487b81d309f213b421c846d0011024e01182e109ed021e00b8db918e2049c2f286630e29021600b8cc50abe2ecc18891f080bf16740274023809e0b84172859d01ee169c192805f00463b5c53489b11b7a333c771929f135e352432f828d010e075c58883011d12024c5de8863010a3f0c11a8609255617843b0881b208d024e04381dd03a6076c04982350de23f0c6f54093851a4aac3ae87610eaa206c37384ed1a4e26949b24087a5b2488c3b785e10eb645bca20402380be0b84192804f0b3a16b417291470cea1ff4403875b0eea008c5358d4b1b7e33441849015260e0a3419881db2102221c0aa912280470b84027859d228e19d43fe875b00be0c942d380f70aa61754043836329920b940118361262a1784a208609046a0d4404983011f861ba40e88e170f79024e1b086e9048e4c1c4ff831d1541008e33a87fb0ea24c44401878f1ab236c46378ce7121a289448788a1062e4d941468023058216041db816525a1017e1708325009e169c2ce80f70aa61754043836305ca017c94f80931bf2353476d8a6d1b82334c1468667015a2f04042823505de1d743ad87550f1a1dbc161833302aa0eec21e8e4a81270b8402f804f0b4e167407b82e501264a7c19285530baa021c2d680a7031a0c0405788631f86022c1be86090a4a0d4c0dc40af815a2d445d989e116762e34146865f0f661fcc0c58813102a074c115875b0eaa13b4161812d029902b613a91b906624aa489e92d10ee6030c1d986c10ade45b2053c093253e0c942a985d5010e029c17f88631f861824292842d04620482053c0a704ea46e4954913d25a2030c1d98ad10ade0bda053cbb314fa17a40574093a53e356c6d985e90f66205c36092051add017e170804f0b4e167407b85530baa0b9402f8093014e0c0405688631f86022c1be86090a4a0d4c21684e1219102b68a38675100e1dd4056827512ba0cc2056c6750ff61d443fe875b16a6278c59e8b8f26fe1b9c14682f126c613b45c9817317464eec5cf40a78126017c170804f0b3a451c33a88070eea1ff43ad85530baa169c07b82e5014e0bfc43180851f8608d43048525253210b411884ed195d029e28482288127017c170804f0b3a451c33a88070eea1fec98888030d821ff43ad85a701ee0b940498301014e02b44318fc30c12178498a82bd240a183a056d37f01c602b498a40e3a6fe) (ReplayFast.packedGroup 6 0x23ec46f882709320b1a0c5cad70bb2194c004804d058e0c1409a418595ae169c2a980f70baa01342d284af1c2e03ec0c293bb02cb0d9433988030d82251446f81590966209c8858213087a45b453984fb016904be27c80251479025e9be87d3012d04660f782fd07b501ee1f7807a812f07bc546847c809b0b6c007c00f129a003c0b2804d002e0bf435081ef0b4a238c4b19239190d0136007894d001e046c33d81650ca603dca648009009a2274944815b0486169c2ce84af02324f140ed404d801205942d280f70b4e385c25785d50b3a154c0d9800b009a02c41fb820a809f093c2d38e172285003e0c98dff0b4e013c0b280970e6a005c181810904ce072c0c386530bba002470b8985001e0a84045812f08b213842ce84f0812f07640278193012e059418185a50d46042204bc165009e03dca64867b0bba002432981b90b4e0d642ce8e17095e074a027c1d90012064c02781650b3a005c33e80970cba19d43fe88030e921f6c36089671dee1cc41a087df150a26ac0c582530241062e54289ab126a062a027c65d0362064c2d28675100e1dd43fe875b0e9216b400485630b4e259c4408ef70086013c14781d7260d013e40186c1009e080a0d8c1b103b3064c6ff41b182ca169417e85d50ca61af42ea859d0b4e0bf42a980f71c2e002c05280b104163d1c1a893ed067a06ea08cc2a10cf607a40ec8119041e0d520c9c653032617740f281b1002e0fbc9928ccb00f506c60f281930bba194c0b283030b4a19ec07b8553074e21e444e82350b4e06c445280f90a7a0be4257937c83cb064c0b285a5060617743298131002e4a2411a81b1048603dc084826702b6197433987fd0e9200249ae80f90b3a076e29e81d98cfa0c0ca7582f9037611340c181d3811619c4a3f80308363177432e86730ff64c443fe875b001206c42ce81d329462fdca2a8bf083632fd47778be2832700242d2865d0ce6064c0b2801705fa1a840f787fd03b206c43ad874926ba03e40da817303b613fca1341db82ca005c0f786a105fa200c36087fd0fb61d242ce82e706f248e468389351a8507663ad89170eb61d249ae80f9036a05cc9aa944305ea3b7c11b8bbe8363303c0d892391f55064e2ea81650ca619ec43c85a50326397c32e86730ff64c449dc90c9277a167406e41d7950e1f9a0c9c1650b4a197433987fd0e9200240c9935d01f206ce32985d501ee19ec43c85530b4e167470b800b014a02c41058f4705d207a490f81b309ba26e20e9cbe517be4ef45e84193801216942ea81650ca619ec43c872d0cba19cc3fd93110012074c27c859d0325074e5eb8c2717d64a1424a41cb8bba1004045898483731ddc181844d048609820d8cc232472309a0d2cdfd19ee2504569417f9c16524c67b416595ae05fc0b285dd0ca60bec09882c6832730545e28bd528aa30320bfc5a515ae237c0cc852903260eb40bf8165001212cc49988fb0cae4d9c8ca87cd0f9617941438995114a1ff440187fb06361f6c360875105ce3e7430b946b12e2032420586eb04a61e242db83f5088d066600487b883272b5c46f81650a5205fc00482c709961ee4259893311f6056432b93670f9a1f2c2f282870ffa200c3fd831b0fb61b043a882e71f3a10e430b946b088a25fc8f9418b84a62dca0bfcad70316169c07b84af0fca05fa0c5cad702ca1a842ce86710b4e16942ea80f70aa619ec00486531c2e12bc0bf813100160a8405280b10ca2117c10584db067615020bfc5a50baa154c2d380f71c2e167407d4179865e07920b2c5a50b3a16120adc24525110536044808b01c70f84071414782d60b2209dc691037607a435140ad879e3662003cb7f1ae238fc0038e44814f335c5a194f122d9024e33c87fb2622200c36087fd0fb6029c04980ac826b1a7435e41318d421af2097c40108d504b63b18f4b138d049e2ac824c824313d4a2c411da28a0e7411041178a9e04ba07dc00b01620e42079d34527a903ae86f91cb221e054c90540e5a89601ea071c25b00ee03ec171803081bb396c2768238818710b429240af8bd245b2056ce8b0b66180468940a788ea35f2049c5b322da2d145c39285171d002616b800880bf017c03ecaa909fa33da02fc4fb09f22a9a027c4f5004713e4685400980121694170804f0012008c94f80170ba619ec42e8508809f008c17083250012017c02785db02b601f4090404f80be0024011869d05c20b940278d4d14da3b3c6698bc1119a08fc97c862f1dc2392c3ae875f0eaa1ea431f8f8707ae3a6c1e88f571d69013e02f82b100120b841928023014e01f4340805f0caa0c040c68093009e14a4056828d015e074471080c30a02146484281350225030e1258808815f0a3433183330eb21a249118771099e10643aa863f058604b42e040ad80be341427c8d1480fb01f442e40a780be25f2049c04f00be008c294800905ca195450a89e110b2280442a828d0cc6024c0c683010756299425880d1046e17c43ae875b1bd21d543b7827305861834199409385ca21f402fc00900461a7417080170cf60694004802305c2005c2e9867b10ba013c17285a100be024c5018cc71546233c9bb4093814e024c056838d14fe2c2c9bb8f690ffa248440340ad871a2c12049c9cd0126298a053ca17071a2ada02fc00900460b8400b85d30cf6217449982e105ca))))) (q (q (q (ReplayFast.packedGroup 6 0x8c716800912ce218410941cb846e009e2f282ef077e1d84314881b1f8d008e0118e2d05b603941094023804e08843fe828f1c5a2b5c18180231cde0c3437681d101ee072a027c5a3009d088633c8e2c8427001c33f41bb9026074407b40238376008c67d41658bae0c0c134826301160592107c3cd06f5082e13a90c4840f02fc53042038012303a0fcc0090ab507de32c88ff26ed07ae2a28c15064e309a0f2ced107c1002e667800b1975077e18686ed10c24c5440790d1018a070c2f48b9483b719d49b386591be907669e78be683a7039400b41cb8012259a0ddc4f30449056e316815b096906e60e892d8836708741448fc0836337c40278dd2834b474c88c81532425068613489708333081c0374193860609a2061c5d707ca030c0494187853a22420c2c36f180504be2b189b506e204ba0bfc68f0b9505961228092814719ec051412186de0db46af40f78e921d6c02640c381861722072c0090015024e93f80e4809b0f5430e94268017002c73780f70126013400582e726ce1fec3a887fd0eb6094419681210e62253427a84f302fe33dc18b872328aa0c8a090d3670ff61d4498888030d821ff43ad87490cae324c949946b0e624d7451a89551a16045418b94550646524a07bc00b12cd024e005896710c2009e090830f1705002e04982e7009a009c02f8045060e07bc17e80f70a02203c19587a104d609bc0b281850b46002a0c2c501101e1cd428c91a90f2a05cc33987fd0ff61d6c3a8942718b6285c53d8d1a82cb175c7c9927881ef009c056805e804f017c02282e7004d03760b182150369036e33584b70c962622013c04d060e017c06d8501101e009c262409381ba017c02680f70a02017c0228821012503de06d804481bb017c02283070126203c28080ac81b710fc15d8d98809b16a42a1804d00be01140f5843f008a0e3c36b404d8b52013205ac8611689013605a804d0126158c0af894d01b622842d085c481b7195c0ef85032185013602685a1228e0372026c05f008a0c1c05a82e7101e13142808d9903d610fc0268f5707d600a449793cc816b16a405a409381261e8205ac05f05ce16848a380dd0992011429c82fd0ba619ec7dc8637008a3e0c2e54085851222ca02ec7fd100e1d243ad877500b9017e07b8009096602d4042805f0f72251447d9367100e1dd43fe875b0e92195c0b28aa703422b4a05ac08500be1ee44a28861016a175c2599367100e1dd43fe875b0e92036c0b2c4fb00ba33da06dd3670ff64c4432b8aa715a60a244428187090a18c2042c0090f72036c02f894510c213f427c88fb09662aa443288690cae0c34376880f262a43440e185e50109036e3dc816507ce086406d82510b5a13f427c818483171784a54418791160c340fb418589662aa443288690cae222c18686ed21a208f44079315018a3cbc20c81c31799059602f894482bb2fac4308b5882b708d49554131818a11ba02fc05f15ad04be1b68ddc821722b418f40f7800e210a06dc0db0f71037607b8fa680bf0b6c173805e81b7218405ac0b509f23fa202fc00701ba017c42180090f720f9c10c821f126623ec32e82870a8e19d444082c721861ff440187fb09961f6ca3b86c10ea23e3c06d834728d61ab43cb94630bca12ca02fc0071086066443080091266197433a88810ffa25c43ad82fb04c608d402f94930965037646f80dd058d042660e935d192903762d080dc81c3015407040fb818e299a072d1fd021503768a386730ffa1d2406e85a905ce176c17d82510c260024003813102460dec07d80e5020a3ba47b38f6f0076013c8ef93e281f7037436b8235228e19cc3fe875b1266524c02f40f7a63203ec25e80f681f7305461d8907180103de5da8b6f120e2dfa072ca5f160a30e48548cbe81bb16a4003815f0012210c3dc882710c210ec03040a78cba327a04bc5e50a59024e430807c810f17a490240838832021a03ecb7f09f22e3a027c37106da3792026c0970231003e1818108800f16742d3800703161322005d0c901ba21d472f40078b4e001c0c584c4800f003c2d2800b00fa013400480070bba0c0c04181870c8a155c2aa84bb04d2227400d808b006214cc40e83a50162013c13040838bba020c1f784af09764f149be82f90a7a039444e40838606177439a907b1eae042425d853d0106061c200808b04d1020e2908fc30375001e04984f909da001c72f93b92192413c55c8cf8800f13e487786790ff64c4440186c10ffa1f6c23b84bb000e340c0978c10800f001c053816501064a146b5400b80fa002c07b867b0a7a227207bc5a701ee154c2d285d5031619ec00786531c2e12bc07d84c50cde0d2448c400b8012003c03e80f7031616940ae85530baa11ec9e2815b0972385c07d800b093e3d5c28c80a508be3f0c90f854082b753240ad83770309062e16f800e830b12bc18185530baa06ec0da808b1f860df4304852506a610b4970416596ee33fc60688451ad101f60c2804d02ca0d942d286750ff64c44259894511be209c942807c830b059402685a506ca19d43fd9311128a12cc46f882709f213ec9428aa682cb16940c98ad7001e11ec3f281650bba03dc2a983a7046a002402686790ffa201c3a4875b0eea25143dc838929a212cc0d284ef00ba2b920b2c04d030a062c2d38164830b06140c5819395ae) (q (ReplayFast.packedGroup 6 0x1d6c3a4931906c601341b8cd4f06cb13e406c4363830a2f9c0ec815b0ac90136186804c86c319e43fe800903fa12f42ad4359a77a0d4a12cc663062e03dc24b40bb8176096413d401ba0ea006a0ebc1d71ddd0d5e06a82fe86ab03944ce42e3839a0b8a1a9c8e504fa106418882870eea1d3c362833106663bdc9a680c503860c0208ac3551af6167406cc945004635e46af8d810cf2200c36087fd0fb60d4c1aa8d7b1afe03646b9865b001204546be90c315aa013a08acbeb05660c0c6c086790ffa1d6c3a48903219a35d466c83d501f2098c11a824305ea05cc2cb88ca81b335e400483531afe357c6c086790ff64c4440186c10ffa1e743ad874926320acc12888fd17d6433c25d93bb1eae12e46c18cd9143a05cc1e88d5101b2217c1ea80fd022a0bd421e83670dfa100a159c3591af22d646c0886105650d566c083551b0604841a98d7f1b0204062f48545056e19e4080887509ce3da498a880328461e9c3608b250dee442c20480c905c90d560038d7882430d546a88d8106b235e4090835716b218ac15943579b02318432e805f1b0619d43fd9311002e0d5c280816527710d660038d8086ab3604003835486af15a49ba43559b0235e46c183550b4635ea1aac3531afe318432e86750ff64c4440186c111fa442c42587b309ce102c06481cf0012076c7be8bea86a716a46a88d810b4a35e42d08d7b024201820aec00902ba35e20c8c1c103221c5c163435185be51eca554349816a34321a3c347168102d605a8bd6868f002467981fd19ea40cc5e942cf85960b3a126c6370ca652fa114c24d0451081e126820683bf09340ef4341849a4d3a127c24d049d04561268114867b093445e433b849a2982195c24d21c501d61268074802b093400a409d849a0272191c24d288d0c7e12691f2863b0934a9f40fb849a03ea070c24d01c10c661269330861f0934a244305849a513a180c24d28350bfe126882485ef093495c42ef849a112a176c24d26f50ba6126906085cb09341c542e3849a3fc216bc24d14190b4612686b08597093435442c9849a1baa163c24d06310b161268bcc857b0934a1a42bb849a1eb215cc24d0d690a0612686ac84af09343eb4255849a4e32124c24d12f107e612687d083b709349c7412f84921a74097867b0b42076c3fe87490eb607e410e805f0a2e06b418189510a1a18dc11a82430bfe06041ea82f501f205cc465412f8b42158c00481db0ffa200c98c87a70ab615f498d81b10492087c10c821d0fb64c642a3931b025e093415b85ed1daa160c2da834528460a0439280fd1e5e221448542498012156c124936710be1ff4a18810d19dd09266f281f1821a26020dbd4a5052101ee2ee867b00f50616211814b86da06120a4c531004503be2d28c2a817316944ce407998622e6c4308ea080d30024821402f805e095c12c9040805f3fec12a8ffe8057104420a82510a02052c05c802f0056412482f8253201500ae20a85010822052c03c82cb02d601a401585c3259a0f3c2624079882a1404208814b017205ac0348251005e00ac2e1807901de1b82078c6850d1a0cfc47340ef84a2007407780f1132e06dc328407982d6190416884ad29de052401684e307bd00ae20a8501080a10440a5816b0056190416884ad29de187c0a4402b8a02101403484150822052c05c8251005e00a40db86210056162c0d4402b80f20d24015801d005a03bc23594f4836f3d14824825520bd00be13685c7049200bc213414b82d60ae496e81b701de03c40f882d1095a052a0f8d09700d209443288573057906de03482b925ba425c0b58251277e4ba415d82c528f606dc0f8814924c24a3415b82d125761d9421791ef259615cc32884e526650b1615c92dd04a20b1415ec2bd25950b1625684a100d20ae484b8440857700bc15c825105760af612992a085770b1496542b982d60f0ca97419b8b2216aa01ec157007902e61ab83c31e1500f605c819b0386018c36586cf283e1c5c01e40ed81da05ac1a4947b0956417a15ac6630e3906ee0dd9222849b0ad433c87fd00121d6c12688e10aba227a126c75b09f222642ae88da81c71db448440c38bae060c126802f01c6030a15ac96909f2251a159c00917d506960048c02815714040b240a99eee3d9c30a8f7e80ef01dc03c80a901563b9a079c0f303490ac631f80f70ea50abe1ea935d16590a862ac8591264e172212fcf8304bd049e33681268537490c8af815525150a660048c1e81470c0c051428f80120ba213fca0909f2282a133c5290045096e32e9160832307040c840bd817a40420dbc0ef036d08b6067822c838b0714a41414d8bae05320a3c1470991093e01c9446849b156426341378cd204da112c0410449092e186815a80db00e40369422848f001c1084199818a06620e5c317039508fe4f08b29021a2e3211ec05f020d024e4e18092847308e488a80c5228108e606080bf24f506de1658148835f001c71041a78ab206ba08fc6530fc103a678381b7019a1502024c04901d2069c08f42378796279a080c6590202161a118c0c11fda00e43fa422d8a6e4b1a0fdc41d03f6110c5d841fb83f6265a114c23b084a1cea112c40907fe0ebc0404191818a0642111c4d902f902ce21680b2810302f4477808084430ffc8fc86d4807b348401e42138cce0c442f4911a8047) (ReplayFast.packedGroup 6 0x3be41298efd11ce0adc052812c816f3be400f812f0002000c78c85a30c2a3c842198f0101920cb40528166807f007c1e6812e803f194c1d6801f2962000c00f8f19075e3c4432983ad0b561644790840d0aee00040648efd1df20d1c1808eed039a06fc78e8ef50a6a4cda00fc3ad0002000c32986552976007c81a814321160ec484d85ab0aee0d1c8098fa5274e00fc9d88f490d92517c0a7815302aa033c7bb402b8356048a00fc3ad0ca60ed400f837b2055007e1da83ad0006194c2d5801f0056401c1a7880103e6137c1a390f31e62406c80b8f891ebe10340e680b6803f15dc1d983b529760eb49d393b1274a1b24a2f814f296a4a9c2c884c5068e424c2518f9b081a0bb484740018006194c8338f05204652ec0b486c9276200041d685ab0efa3ffa000c00320ce3c14a5d81690d96507c3649023025e000400f818d02de3ffc01c8655079a0f1c82d905f0daa0d0c79d82e901a6469200fc0010caa05bc09140018006419c7829023297604bc0bc86530d1a1a2c32a8f670002007c07689c5020e08dc43081a0803f3cec0b486cb283e1b340c682270d6e02f4128905b20c6007c1c1906b005e102c172872f20ad000600190671e0a408ca5d812f000203b60c0812e80033d9c0bc865508f20004119810509ce168c20d40019ece05a436787170d920fb49e186cd00a600047ca913720ae03b437d93a31f7a068c7ed40ed831a11e4245865b098614a40f08fdb120a068c19c8535144e3ef4835850b03890006076818d1ece0fb47de93b701ae032c9ca9057038e02740bd831d20d64104000906e82f305a4365941f0d9a1b24029868d029e05e47b3815702a63f6c7ca80ed032a032c9ca9057013a41ac4d6859f0a6a0b6c89341959f7a3d9c79d81950daa0f3482d40ed8c6e18d410a80ed08ba415c20482e520d505e60a786530caa24bc091818d02f23cec36a936b20b505e60a78655024646940d580e71fb605547ca41698ca6195404f905b02d2019ca338037029e3d9c497936a82d3027c82d81438ca60842067c12303563faa052c5ad035100aea60901280070f3c32985ab000602940a18577019e06ec1a3802b1ffe3f6c8378f95083207e2015c053018200ac7e7901b1fee3e240e1841900ea095c0aa880a805700ac20c8411207a42bc01f918d1ea100ae060802b1fa63e140e68300805703040e1830103f23e32001c02b0842281c345826f13423b442bb80cf0d1a19540cd816902f205ac3718ef301ba033411e8f6700063d7a0bcc13f05ce0c920b4c2df059a04fa052c02b028605e40528168837718cc12640b1a13e0ec41bd908e814b00ac32980a5016209bc13584610a6216ac80b906b207242e48288577007e15fc7a685af231a42aa0bcc0cf056e0b7c16684c90a623fbc81c87c31f5105a6067865302d2405c8358fef0b5615dc81c93a727621b24a4f806302aa3dec0b18fa882d314c42a183288287033c77a81430a623c740e186530b5615dc77c8f051dfa00fc1958ee50822463478a41439dea194c2d585771df21324260814f091605ac77681bf1dfa05bc9d38ee911521ca2015c3cf0056033e29d80cf02d21322015c02b079e3be47848f05037615dc77a81c11dfa00fc1958ee5080a03348c684611e2a14c42088f1c80570f3c015404b8a764cda015c35b037615dc01580cf08b614a4298868d0d0a0cfc319863b05aa239c0a781fd00960304a4f86c90d9e4ec438b93a720723f4c81381cf0285012e82b8fdb2046012c7ca40cf819e1cac29d8461098210740b6413f89921314298816c8057194c097835b037615dc32a816b0992131429d84ab00560e040738123234a063409f83b105ba416a09fd05f20ee3f8c3ec8f44805705ac26284ab099214ec2988529025e0d6c319813f0762417c83b82391fc63dc484f81c1065e055c0bc824d0056093a09fc16b098a12ac24584c90a7614c40dd8577296a421c839905b1fc2423c81580c10382105409f435b8ca6400c1e7812f06b6402c1d8837b200d0d6e1e78fff01823fdc1a38f89226e05540a789f71f9d0d1e0b5952e80073d8401f800285bb40ac01f8f42848f1544742405b9e1a3c4477c805b1df906ee32983cf0b55011e0dd8f0d008e3be2108c3ad06f507f60a7816f02d63ba47b38f611ed616fc7aa41d98d7e50fa0cdc653078a066a0ddc03b0072401a0d8c0150d91060625f802282ff3bf478885811e41057e330831726b504de18887530ede204c2dc8137066209f4062850f067504ce2f4865f0265056613a93d882670c340dd9284825f08440978009048e07f433c87fd263204cc6078185263504ce108812f048e07f40ac805f10c2145c32b81fd0cf2200c36087fd0fb64c642be931b02be370c56a83f90266144c7c3415f8cf2195c3fd88b3051206020acc1fd0cf21ff498c8df703624c6a097c211048e057c16d8211025e19e44038775026600240ac817f18022f9c0ec880f2242140458d816517f905fea6d8211048e07f433c87fd10c205643ad874906b60d1c5aa82dd111618041208559046a17840bf435b86e20c0c33c87fd0eb61d240c082418dda0744026412f848e0904097815885bb00240fe821110e62c6c5b78b6b068e2d5432b81de825f0844123802306c219e43fd93110ffa00242e981fd025e0d6c0f4851706060b74a6d81fd0302))) (q (ReplayFast.packedGroup 6 0x3c12001c5a9025d000600f812f03020014001803f003e04bc00086550056002c01b85a3002a40d47f5901302ae01b415b828f047a008c196818d0a52079a00ad4bb006e019c36887430d0a185400a8fd31f9e3fcc03682b701e23a942a08022802b1854329865502ae11e411b86790ffa4c6400a8a5f268e115c98a401588f2195411b88610d5e4c545288a6309d22902005c02b000a000c01f94bb003e04bc00086550b46002c7e980331fee3d8403381230d921b2c0c683ed283e0f6479a91a50092039c7db8f8d038a13ac246400b805e52ec02986550016048c0548f5b1ebe3d0403686c9056e00540788ea51ef5002e01786152976194c319863b0d1a1a1432a80351f9e406c7af8039067e03c480182d5065e039c8d293c51522002c6b38f691add00e67e780530d1a03747528f89202e06c4a344035831a014c34686551e8201b433286c90d9e1b4415b87170e860a3c078832d01ba09ec12980350d663fcc7968fd708663a947f38fef20a63d6c02489e8806b3e147d680151d4a3ea2017c68d0caa40d47f58f772026048c01c806d031a0adc14780f1065a03740328fa4805700fc00080030caa00ac81a802f1eee048c0c681ab202619947a4402f8002000c0159035007e007c32a901300da0adc147805b047900ae00f812f0b4600040028615000600fca5d8053003e00d403386c9276200ac81e901b00da0adc147833921060274a9b90b9135a3eb2015d4bb00ce1b2ca0f86c907da19540178ff7008e00ac7b083d9031a048a023cff71066011c0c683d91e6a032c0d18fb701ae015c80f80a50461015e1368433016640c481c81c90445011e3298655138a041c0fb841a805f52ec03386d10e861b2402986530caa011c01780571e623d7c03989c5020e3da420d4073819601cc9d883ed031a068c7d980d700fe3fec13684330166403c80b81c920a501fe3b1817b056e400c19c828e80af52ec03682b7051e0cb413d825100ae016e0f7802280af195411e8090805f019c36887430d96507c017806d01760adc196828e805f3d7c0cf802e808f019c365941f0d924ec432a8123031a011c332802f80fe00bc05e8433201d011e32a812303563cc4100806d056e0a3c19c80568017194c32a829117e20f9c6d24005808e19543968003007e52ec00f80010ca61a34342805b01020cb416d833f0506002c183873f050e1b345928f4100ce001401b822f0556199c3a38751058651a47e740818002000c00f803f008e016c32a872d019e239c15b806d20263f3c0408dbd022a07c451240818caa1cb415b806d00a604bc32980fb0f860cbc040880f07ce3b32040ce8908f2077475f84b91d2e119c34c8ee280b752ec81a8fd300b6020401b803302de3d82040c0670d921b4436993c30e861e2411d902701020b7c3f7903d081a1eec37781d5061d020632a872d11ce0adc1668f8d037e055404a813d08f204e432d80df26e1016e7e9812f0d1a1a1419682e7067e00cc03386d10da61d0c3c486ef0c7a40f481c85a31d4900ce3298655006600dc01d8f61205609940924047800600fca5d801f0002011c19682db05ce0ce402d82830e7e1b343a08067006e00aa02dc2830e7e1b345928f410e82019c00280371ebe015e32a812302c206ac79481411e7d00ae32a8f3500563d82023c1d1000600fc00f8001008e4f8c01ac037006a00e47af808f1e61011ea5d86530caa094402b805b1d9648d4023405b8caa1cb4329867910c21ff44038e751b523b343a4877504124bf40368e6d2a19015e32a872d2976194c81a8ff71e8208743698e750f1213cc27c844e808f195439686531d96011c02b943f03b21b248d793b10a9608ba02bc03700764902023c6531d96195439685451f9246bc3e78ccf0e9e0b7c61f82ac807f00fc02d804182de3ba201fc05b1dd2011c01f8f0d00023bf402b80031e32032400f8655125e048c0c680411e3a02dc790840d01020fcc1ff8f151dca515c16991a50356132c77880d301ce526440840b7816e007c0018f191dfa015c000803f1e1a011c02d8ee90caa048c0208f1d031a04bc78885a3081208947528ee51e1206ac1148ef4816f007c1e3812e8103011c0008efd00063c64064801f08921e8c3d28b250e863be41419423065a0adc4734041831a102c07d8ef503563b941ff80410101016e32a80470e5a00fc78680011dfa015c0018f190192007c0678c3f016e03b4205805b262a073c1fe82d680b700fc00f805b025d03b602386550e5a033c61f80b7007e007c097833700b70f1c02d40b794d604347454047807e3c340008efd00ae000c78c80c9003e04bc34686850caa185479085a3016e3c5420383f3008e053c0768ee901fa3bd40ba8f1d1d4a3c2419f8a6f032204540878be881fb05c402340ed82de011e0018f19007e3c3405b8f1507e60d14203801f025e00042d186151e423bf402b80c90ca61a343428655008e3be407e8ee901da3bd40ba8f1d1d4a3c2419f8a6f038235a46b38d6f17d23df40ed40fd8402015c329865501fa300c6058237295a303407f82cf0632305418d886a81fb03f42438a3081fb043407e834081db000c78c803f1e1a3c541f98345080e0004064801f0caa048c047818d1dca0dd42798220816f02dc067c01f01d902de05b801f025e00040018f190b46185479084331e02) (q (ReplayFast.packedGroup 6 0xf601b8241277100ee0d780390bb6388433c87fb26221ff43ad9319006e30ac5f68c0f18320c340ad8327180d00e67108007007600e40048c2a807338849178657007619e440186c10ffa1f6c01c800918622b546034039807600e4101403b9cbe00e470e80371c4248bc01e8cdd232a09e44ce803b1c4248bc32b86790ff64c447e388030d82456c88e81cf081609443fe87db07ce086456a83f1126220ba01ece21245e195c01b800500760c0c01c867910061b043fe87db0eb61d241208d8f1b262b546b1403b9c4200dc01c803b007e06bc01e8b5b173248bc2f28601168d00f6710803710c2363c01e8e9e807f00ec7108037007200245f68c0f164200f613a9195245d00ee01d8009186100ee71082a3000e01e201cc009007230c401b8d951c4216b433c87fd1a4a1d2414482a7003e48ba01cc1af006e00e41b28d628073388401d803d10c248bc2d68039043200fc43d8b4726ce201c3ba87fb26221ff43ad87c511161bb49fd89090c020724062841900dd00fe710922f007a4d9c3fe875b0e9200141818241006500f6710922f26ce1ff43ad8009006e00145f6803d0606175c01f8bc929462f6201fc03b245e00f42eb8009006e2fb4710810117b230b418685590cda0a8498b403d806e00245f68e2126ce201c3ba8b2104ea24245ec403ba45e06bc0048c2b006e363c2d68e211a3e000e1868003111500e671081af07ce19e43fe874928b6347a01bc1af006e00e474e8037035e00ec16d8ca8807700140f781af006e347c0048c2b1c4248bc32b82fd062e03dc7d34039835e00dc881400ba6ce1ff43ad88a10016524a01bce21006b0b6c072403399f213e4684402f85fa0c52016c663062e1e640af94430d2e020c161402b8bc217a40db4021887a04ba00fc8070eea1ff43ad92d912122a2c95540159a3e1694692400b8bc2069a002c3891bfa13f457240038cae221442f90d10086094c3f34001800616a40004003800a000c0058f11025e52d478683af1e3214c426084a71dda00043108f21082e3c14264814f0916012c0b78ef506ae3ba2002c0050017000c00584a30a621302005c00300021a143458fdf0c4d00160978003000a0ed41d8814921350016097865306f6000c000800b20b6421c11685310c423f8426084c92126122c253814f082e3e6c17f80d502de3dba001c0150ca60dec0018015009600ac09780050002195401683b1003e114c0108fe31fb60d1c06086211f0a3fcc0e684191f9e093c0a781530c0e24bc7ad4021807604bc1d886530a9e00bc22985290096184c32a8621006600840a7815700be06340f18035068e181c4978f54806b1a347cf80dd20ed00860e18653025e14a41d880530042428c7cf841902d6081c085883a8067188409783b1038602fc0aa802121461064127900a804300ec0198419082200848574033838602fc191402f838602fc82f8621068e41bc7ca841902aa0c8a00fc015000a0004001802b009618cc31c8147098213241a3848b029e05bc00f80531fb63e147ad80c10c42073498e8ff327c2106415e401f802a13240b7814f000a0004001802b005a00ec05f81c3003e18847bf84190645007e01581c3002a13240a784c1091618e43198147068e0014000800300a6018c36486cd27864c747ca8621003e3eb2016c04b1fc218cc31c802d028e13245d8816f019a3dbc01e8f42805b14a4016802f0832104484990890f6a17f44cf402f80963f84294802d068e3e6c0aa81c320b603041279006805b012c7f081c320b6030402990870c421054849807527c20b243c5802d1f3604fc249815502de4c747b7402d9fc2070c346865502d614fc24585150d2641cc0b180dd047a3dba015c015025e001400180010ca600ac7d48347016100ae0258fef02aa06fc83586212172030409794b5211e00ec1d88323213e104c85580218b421ed200ac0030002115401140059e3a005477681cd00060004015853f029e00141d683c307923c447868493082a3acc3c29341263a0102002ceed09820084788849300090086329837b1e1a045c0978431070e0082015c015000610c4329816d070e0f0c097837b1e1a045c010c6790f220ee200fc41900e9005678e8003000205ac29f848b095600141e784c8800b3c4420a80591e0a000432984550a760dec77a8f0d03860d0c3108075285205fc1cd4003803e00540028eed09563c4478c800100423c341d780028043194c107401f802a001400086850d16189c329801f005600b400183ad076a0dec010402d8956426c00190b3082a52ec3298685075a0ec4264908b0a820dfc9df8145206a41f415b82e5164a508c809402b80021a143458627000a00540b5801e804312ac005401f8c6618e47d2847102da04bc0f983b51f3500160028015800216a434284c5098205c42a0400ba10e422c1d98f0c800b00042d085a90256184c0b687b50016005400281cd21663c740fa90aa802b000430990671e0a07d483140058d1600042d485a1025605b43da86850c4e002c13b8021005a122c09780550c26005478c8f1d1e2a00141f9840b04ce0bba00ac655076a42cc8538411206a0bdc0a78153024a3dda005c0010b521a143458627025605b413b8021005a07cc245908b1e1a416c847840b039a002c17b902a801719540a78153024a3dba002d4bb0192) (ReplayFast.packedGroup 6 0x165426284a3094a01ac2bb89890696047410b80130c9a05544f5805300dd019e1bd81170e0a131428e8d9900ce108406d85aa80e702b42808045060e0b6c00482e700e6203c0728cbf1cf2297c61c80a109723a4a039c1ef05b60bf417380090b52011412f80ad006e523c1d680dd0a52094419684791c421cd48d491a509ba03ac298949b01e609ec1e685a3078e272c39f87450b2a1b343c4829b013e111c1f9916880e3038c3e2406fa272086c2bf912480db1f6c98c8547012e4c6a034c4f90229000600080a280cf00040fd4065800217e2031c0010269016e000813a80b300040d640578002103a02ac0010e21014e000835e809b0004992404b80022e42024c0010ca100b69b380a70ce90036004800d005a0a3a023c3110cae3bdc9ae821f1f6a43440988f98801b00ec097800d005a053c02380f900a6012402680568093008c294805f031a4d9c3fd880726221dd4024805520f222943df831111ca2c7c44d8333083209cc0e1833a8093008c294805f031a13e402492650f7e10640254053805a005c006812f0076011c12880f90b5a014c32b93670ffa1fec98c87490eb61d4402c935d029601842fb939280b301645e38c7b055218b498240538076013402c8c9e809b197433a87fd0e924d743d040478002008c02f81e9029e005c02980a305f2487c0b9808b009a197433a87fd0ff6201c3ad93110ea2216c02d84f917aa011c683405b8002017c01180170cf606b468b865d0cea1fec98888070f7e239402d85010bc2024a02dd04306b2397a026c05f060601645e38c9f26ce1ff43a4875b009a312202cc05f060619e427c89630ffa2f143a4875b0482311a029c05300af0154024c4f90092215a02acbc7193e40cc5994053802e16b432e86750ffa1fec40393190eb61d443ba805306da0184982856d0c5a13e42b4834906620b042bf930680a7197433a88070eea1fec98887fd0eb64c64029836f00c215b402a8b1d150e2f5202ac4bd06a62dfa029cc03097a2dc2025c3110cba19d440387750ff61d449888047112e4bf41988579018a0cea024cbc5097a2cc201dc12f001a00b408a836f0076017c00b867309f21ff462f8d7126321d6c14794051ad2335ca21800b02e61a3c81f403b8cae1974639400d805a00ec004805f116e06340a78049114e2f2c61c8311261a405440793150ffa1fec4038501038610643ad93110eea41e4062833b21fe14146148005025200345ee4049829e00e43fd880726221d4446286a5008f22944ca8043050e1974a35877512da4994188880f20fe0d4c83c934d0832070c2bd822b018a0af4070857080830ccc19880c50cba096ca3581bf03ae34ec86d9265101e106419d403b805a00bc0048472805f00e43fd87510ffa1d24020802f04a200ec01e8c951176045201dc039100e1fec98889fd109e288413e8359067900be02082a300721ff43a4803b031a201c3ba87fb262200bc4fe884f139e291c4ed8a2104fa0cc498a9015038609cc20c84f3067500be01c88070eea1fec3a887fd0e9200f41598c951f6a4bf40a8935c805b0b8401782e701ca00b4020ccbf14be228c73c402d81ca00b401fc6db148d00b61aa80e500721ff43a4803b031a1fec3a893110eb6132c0118529007e3254143802d1a1900fe072803d80721ff43a4817680772714084935d115500e69b393c6806f000493c403389da0012017c02305c200bc0728bcb0cba04bc61b86730ff61d4440186c118721a8401982fd03de302c21e808700e230d42f082e7067e08dc18380dd101e140401b8c2901b630741c3836b273900de31f8bdc80670b840728a88805f000417080e5005e2c8c5e58023006619ec2e98879151100ce1708c39181e4d9c3fe875b01a22f72017c2e100021a7c07282fb0bb61af44894015800200ba008c28d039500169178039006e388400880170b5a00142d2803f26cd001600080391c4200dc00880170ba619ec32b8005004606b442e801516b621ec5a38b2103be16845cb4015802a001401c8e21006e004400b867b0ba6008c42e803317920a345f685ad0c2616846169377003e3da2019c8611c41005671080370022005c01c8005004619ec2e9885d189a3ccc5ec40119c42004400a903300d1005605c8038802300e43098011002a0044002803b0606388433c87fd0eb61d2401b8033000e09046c7403380220024077803880230024002803b0606004471086790ffa4c64019803d180e52f460c403d9c4219e43fe875b0e9200f4002403b968e00dc5ad8e210dda19e440387751212031443d87fb26224fec0e180390c26180400885f1049100467108679100e1dd43fd931110061e9c3fe875b056e195c01c8613006e00140c6803b008e2d6c43d8b470dda242430093fb0386031420c8041058a01bc9d78011041a05f49bc40479c4219e40028039008e169401f85d30cf6008c819885d2085011e01d8e210cf2201c3ba87fb2622200c3d387fd0eb61d2415b86570072184c01b8005031a364c6918b990dda242430093fb038609cc20c80090082303c129945a807f1ff43a480390c2600dc6c780091a3e30aca2d8289003d00ee0008005007200ec39b81ad004500ee01f80090075010618692ab05e618b414a829302fa1c349c3878304aa0b1c2fa80590b1100fe00283031c4219e43fe875b0e92)))) (q (q (ReplayFast.packedGroup 6 0x7a460a83d501f253ac0da921f030e022c0184061803613e403180530032175c03b801b0cf21fec98887fd0eb61d2401184ed000a01844a28d6d060604046b4826300d608d41218245285e17847b283e507c60d340368be907aa187417a406d852e0262035c50100cb059400c4061803219e43fd931127f614040b2805e80a7006c0318019006a018427c80530cf21ff498c931b06d20dcc84a86570ff64c443ed88b3040a0a540328d6d1f8e0bac1f840658cf2201c3ba87fb26224fec96c89090c022ae420c80c5038624fc18c405389f62b74181800900a5018600d806109f23912030c6790ffa4c6400d8749263652f424383d5009f002460a401b80c619e43fd931110061b0400c82510036381c4948e0b0cae33dc0308e05232a1f348ad85e51f8e1804027406180ca178403040658036018c7038e0b0202380c00c8cf70cf21ff43ad94a9046a019468e81a480cb006400d8cf71c160c3408a806f00bd018600c801b00c6381c67b8e0b125219e43fd931110061b041288601262a50bc30b9111009f073c182401b8032017c18180630cf2201c3ba87fb2622200c36087fd0fb61d6c128800909de0014011800f0036045403683e700ca086402788dd1a2e019c0358d10809f19e43fe87490eb6017c00480190046003c08a806d0606006c277800500c2090403586790ffa4c64743804f263501ae181806a80db006402f86790ffa018c011800f022a13bc00280090ff64c4440186c11846309c5eb806d27f602ac607406180be0064030806f801e008a030c01900be0c0c33c87fd0eb61d2408a80611a1e3a04120829880c3017c0048019060619e43fe80630046006c2778005100e1dd43fd931110061b043ad931900c23f241fe806502020624743806b8bae09a413181650112090c28d40658e5a344c01b8e8a80c70b6c33c87fd00c6001427681150012006402f83030eb61d242778c031c16090467b40638032017c18185db00c6008a029c6790ffa1d6c3a48d01181e35ac1208e44803f13840024019806a0064430801f00c90066037801f00ca19e4403877510061b0400f8019177e014c13c8335018e186a029c01f001219e43fe875b100e1dd400c8b53051201d43a483d500d64c6403983e7043e08644478bbf0502200c360831900f2014c30b843516fd014e00f800900be19e43fe874916a60f54035888f07ce087c10c931900e60ae499682d1270e2efc3ad818d0bce3fb417a817d09da014a03cc619063a186a03ac30b066606f417840738a921594243805280d7040c0294019803e00641f38219043e19e440387750ff64c443fe875b0e924c64011852900be063432b8037169e21c40808b4b00d6434419a911120320c4c2f580c700e901ae00f805f003219e43fe87490eb61fec98888070eea0f9c01b8219169e21c40808b4b0cae087c98c827900e64dd434a83130bd6168c09782df06ce09fc18c806b21cd01ce00f80230a52017c00c86790ffa1d243ad87fb2622201c3ba83e7006e2d3c13c821910e204045a5821f263206340399315066617ac0e180758676168c035812f05520d9c145831880e7007c011852900be006433c87fd0e921d6c3fd9311100e1dd41f38037169e09e44388219043e200c360931906261a4c30b809d08161e7c16282df04fe01ac154862d0516159416583fd06ce111a035c10d1689019e32b91950f9a456c7e383f104f2073c205882e806f063418686ed110a222ca1393fb1212031406b808d0e1a4cb43a18fed1572541200cc037003e01940e985ad26fe0f9c10c86751f3243443fe87fb100e03143a4875b26220abc152807d101e4c540e1841900322cb443786de80330d6400c8b4e806f195c32e8b3c803f017c035939f10ae01ac03980230cf21fec00480790e924c6400f8075006e0f545dd8b8f090e4c6a00fc8570cf21fec039806b001201e498c8455025e019c21d931b003d01e65b28b3f16322d7c08a8657010901d658b8075165501ae42b8023097a01aa039c073004501d601b8b1880e719ec2e9885d0b5a19e442b8067097a01bc00f93970169007e3a486130512516c00f807c80df2d5c2b184f902b901ae004806780ce2fa45ea8c1500d6061403085a11031019e9e08069033a019c214406b88aa00de186803680cf184c33c87fd0ff613e498c9311016a226c18693fb121218043768037083209cc0e18455057604bc3c1890724be17d2032c679100e1dd4004872d00ca13e46138115016a2b2458f4065963a2fa45ea8ac91829003625f800c80a72e3c4308c26806f1ba46f9880e8063060c061803080331edc188875d102a006487b9375099e001200cc2b7065a005c188875d0ee2205487b949306664dd44888173046a074428085e109c6008c325805f0032172c343868f01d1004e009851f0026197433a87fb100e4c441ac80092725004e15b80170b5a19741388309002600248a986751f3201f43fe87fb03a20c0c98c875b0ea203dc0f585f68027001c352400f8026047c32285dd0aea014c17386a1001e011417082fd006e07bc1e0826106421e0429081b480a71a84009800f023e169401b859b000e026c03d403b9c2a341464582b11825004e17e82e703de011406e82db006e20e41968073025e00ec1bd8479022e1c14032804d04be0224045825d00ce523422f829b1b32) (q (ReplayFast.packedGroup 6 0x1d543b78fb508de4b62009cf591bd2084c884802f046a062c02f4011804a09d45db8020800f0074003801d008a00a400d8015006e0a8c01e866309f20104009801123460564033802f046a1754015401b806e07fc00e8029008a01b400380150606063401184f309f2006c01a803b01f20434081806303d227bc07b81730ea6204c0378071056a3ed413e82790bd60b8a01dc663060609441ea91b70e8e074498887510d4e096494285f68043019c109803a803b008c00e8021004a012c02a4021803a002401885a500ce017410e845100190076004807500d2017400e874d0e8e1e6c98886a70042169403384f900aa13b403f80590036010410e81b30ad600bc2e9824a803b008402a85a500ce516c10e84ed00fe016400e405d8b52169402e404b809a008c277807f00b100e601c8761103601ea023c547008e185c42887ed07f248ea023c3fd070901160048078807b13e400d403789f200e2001c2e7000500ce2ce80af00bd004e01b8039007e00f41058046801f13e4012400380aa004c00182db008a3664363843f08be12e4007401385b601140018d9905fa332c02540038012140416d80550006011418386c700fa05cc00987a1006620349c9401380c23ec43a3827121ae004a030c06d0551014600d84f9003100a6006802189f2005a00ec4f90081005627c8046800f13e401b400380aa1a840f780030a82001c00a84b908fe0b6c028401580060b9c007c0ad0989000e0f782fd0d420b6c19f82e70012001c07c81ef05fa06d49a180630a6203cc00184b9001e043402680210015003e3968021007d000e17381ef00c6003c0048061098a0bf418380090006169c2d1806700be13e4018806d0b61001e17e80f903de06d400a8007010a020c2d482be800f03e49e6800f008a0074003401583de202407c93cd001e005401482fd0e26012a042c4cb26f900161f2800481071464002408188ee001203fc67d000901f6007811880f74a1401d4079806201d627c803e80e7168c093406f86221dbc09b833280d301a401c406d85120a1c009403d807e0874020402f805e13e401e403b8b3a017a001c003007501ae001824680cf000c0c7402b800600aa032c0030911018e001847880c3000c11f405f80060a4202ec003022d016e001811280ab000c4be405380064bea027c003129101360018e08808f000c645404180062df201fc003182500f60018e428073000c6b740378006391a01ac003128500ce0018bce8063000c612402f80063a12016c003193900960018b8c8037000c725401980063a3200bc0031a09004e0018c58801b000c68a400b80063a22003d3cb05b61b1a001c0070006002c01f800b0d4a00c432b800d004a004a006c02d001a00c40058115002e0c0c68694e50cf21ff440380f70eea06e200bc02d0012006c33c4003800e000a009c00b12ed000e16f80030062004c00589950fd1004e00680130606008c0f482e7002e16b40c68003029e00c400580390ffa1fec40387490eb61d443ba87d5131603dc08882a518a2010467040138006002c3814003800e002c73c895705ce35e4001861329ca195c0068251262a203c7cc90d10832070c0094003801639d46bc8e7929ca19e43fd9311001639e432b80311f8e000c686400d800e0034005883f0cf2201c3ba87fb26221ff43ad8749001a002c0168d79006239e40048019069100b616d8023001600346868e790cae00c464a831726e64d9c3fe875b2886065c57482fd03de03da006c02d0062002c019802f004600b40064033805a0b9c0058031007a1b6a016c2db006a00b40058974805b00c4019802d0cf21ff43a488070eea1fec988875b003100d600586ba8067002c4214031800e00240058472805b002c352401b801639e406c8c1d15d201746864019806e516a009c0c50491002e009801b00be00640e980230cf601642d680e504a2002c92d8c891c9224fc6b6867506221ff43fd8807262a203c3ad87510eea1064681885b28064b649838909037a0662005c013003603940168c5f1ae200640e985d719ae51540058d68805b004c00d805f0032074c2eb8303005a323432e86750ffa1d6ca518d06805b4d9c40387fb0ea24c443fe875b0026006c02f801903a60394307880f0a0200b40b2811a805b006c07280130c1e21ac32b801903a616b412883590bee0132009c4f90062006c072812100be00640e980230cf6016401687fb262213bc0028033193e004c745403380be00640e980ab27f500c600d805f0046063429480e509f204846248d170cba19d43fe87fb0e921d44023800917ad006e00d84f9009e018c00c85d700ee19ec01a8031003619e43fe874900a6340c08084fb19fe2a9c1818033050a0a5c14e829f17aa13b4154810d000a03e4504814d00b500ce27d8aa7006619ec681810119fe156433680490032175c33c87fb26220154030835d00c901867b2915d09c901562ac80550cf619b402480f51eca1d5c1a840538062341a027c01b0cf21ff498c8063006200d40278565090600642b384f90ff64c4440186c10fb6094468386570c6208146808d0311ae019c66b404f89f2151c680404d80122f52018c01900a619ec2eb8031009a008a018c0530036018c33c87fd0e92006403084b31c4613e40118031148211a40274031860600042eb807705b2) (ReplayFast.packedGroup 3 0x44005800d00ce004c00a803f002e0104276830d0606008c2798019003720f48db817301f204344f7806280330c3401a85470bca074407b876f102624247e3869b04f219840e1831f08161044428401589f2004e006806700161794023804c801b0044005801300620034012805305120c0c2ee8953004d004e0058069002213e401f8017008200e414483030bba254c955401180d2002c13a804500522b2437f8773043a1b040198066801700740324007808a063400e806d005207fc003800b003204540168663004614a400883030076004c13c8015046a098c017806b04b207449114015a55622fc3ae875b0086))) (q (ReplayFast.packedGroup 2 0x7b411a81e5295100162ac830d0bae19ec00a819301060204045801f000a015a009c00d005e19ec0348011003a002c003804d007e005c0278041061a0c0c2eb80010d4613b400981d101ee204c942805f0cda156400a80830102064c00f8049011600141c9401580b601cc33090b680270c3400d400d80d2) (q (ReplayFast.packedGroup 1 0x240088013001e00a400e800d005e000435185d700ee01e4181801300d2002c00384ef0266017c1868079002a204c00240158bae0c0c3ad80f71a3a) (ReplayFast.packedGroup 0 0x8c001805500a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40414 : (runProg 6 (evenMask 217) (s40414,get4 s40414 0) p40414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h64 h79 h84 h92 h93 h102 h106 h108 h116 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u124 := (R u116 (R u108 (R u92 Z3117 92) 108) 116)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s40414 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R (R Z6360 u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R Z4811 u124 124),Z7182,(R u1 Z814 1)⟩,⟨(R u46 Z1939 46),(R Z5362 u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2858,(R (R Z5711 u102 102) u106 106),Z2858,Z2858⟩⟩,⟨⟨Z269,Z4226,Z6592,Z269⟩,⟨(R Z1206 u23 23),(R Z4941 u102 102),Z7456,(R Z1206 u23 23)⟩,⟨(R Z2131 u106 106),(R Z5457 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3197 126),(R (R Z5782 u106 106) u127 127),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z446,(R Z4431 u106 106),(R Z6763 u68 68),Z446⟩,⟨(R u126 Z1545 126),(R Z5040 u124 124),Z7824,(R u126 Z1545 126)⟩,⟨Z2401,(R (R Z5538 u93 93) u102 102),Z2401,Z2401⟩,⟨Z3437,(R Z5982 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z625,(R Z4648 u127 127),Z6893,Z625⟩,⟨(R Z1762 u106 106),(R Z5268 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2632,(R (R Z5615 u106 106) u124 124),Z2632,Z2632⟩,⟨Z3644,Z6168,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3923,(R Z6404 u83 83),(R u65 Z23 65)⟩,⟨(R Z885 u20 20),Z4832,(R (R Z7216 u83 83) u88 88),(R Z885 u20 20)⟩,⟨(R u71 Z2013 71),(R Z5378 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2910 116),(R (R Z5730 u102 102) u124 124),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4276 u106 106),Z6644,(R u71 Z318 71)⟩,⟨(R Z1282 u93 93),Z4963,(R Z7546 u82 82),(R Z1282 u93 93)⟩,⟨(R u108 Z2219 108),Z5475,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3306 126),Z5825,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z488 u106 106),Z4498,(R (R (R Z6795 u68 68) u82 82) u88 88),(R Z488 u106 106)⟩,⟨Z1584,Z5200,Z1584,Z1584⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5561 u93 93),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3495,(R Z6026 u68 68),Z3495,Z3495⟩⟩,⟨⟨Z679,(R Z4707 u127 127),Z6925,Z679⟩,⟨Z1808,Z5295,Z1808,Z1808⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5636 u124 124),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3690,Z6208,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4005 u102 102),(R Z6450 u88 88),(R u1 Z42 1)⟩,⟨(R Z1049 u23 23),(R (R Z4858 u102 102) u127 127),Z7269,(R Z1049 u23 23)⟩,⟨Z2047,(R Z5416 u127 127),Z2047,Z2047⟩,⟨(R u121 Z2956 121),(R Z5747 u102 102),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4341,(R Z6715 u68 68),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z4984,(R Z7620 u83 83),(R Z1363 u28 28)⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u124 124),Z5499,(R (R u108 (R Z2289 u106 106) 108) u124 124),(R (R u108 (R Z2289 u106 106) 108) u124 124)⟩,⟨Z3335,(R (R Z5852 u124 124) u127 127),Z3335,Z3335⟩⟩,⟨⟨Z523,(R Z4542 u102 102),(R (R Z6832 u68 68) u88 88),Z523⟩,⟨Z1659,(R Z5223 u93 93),Z1659,Z1659⟩,⟨(R Z2504 u110 110),(R (R Z5579 u93 93) u124 124),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3548,Z6068,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z713 7),(R Z4741 u106 106),Z7045,(R u7 Z713 7)⟩,⟨(R u116 Z1847 116),(R (R Z5312 u124 124) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2755,(R (R Z5652 u124 124) u127 127),Z2755,Z2755⟩,⟨Z3756,Z6260,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z159,Z4074,(R Z6508 u88 88),Z159⟩,⟨(R (R Z1124 u82 82) u88 88),Z4894,Z7377,(R (R Z1124 u82 82) u88 88)⟩,⟨Z2081,(R Z5433 u106 106),Z2081,Z2081⟩,⟨(R u57 Z3030 57),(R (R Z5766 u106 106) u124 124),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4383 u93 93) u106 106),(R Z6739 u68 68),(R u1 Z402 1)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5010 u102 102) u124 124),(R Z7715 u88 88),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2342 u110 110),(R Z5515 u93 93),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3382,(R (R Z5871 u124 124) u127 127),Z3382,Z3382⟩⟩,⟨⟨Z573,(R Z4577 u106 106),(R Z6863 u68 68),Z573⟩,⟨Z1706,Z5244,Z1706,Z1706⟩,⟨(R u121 Z2551 121),(R Z5599 u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3596,(R Z6118 u83 83),Z3596,Z3596⟩⟩,⟨⟨Z780,(R Z4782 u124 124),(R Z7123 u88 88),Z780⟩,⟨Z1897,(R Z5336 u93 93),Z1897,Z1897⟩,⟨Z2825,(R Z5669 u106 106),Z2825,Z2825⟩,⟨Z3821,Z6318,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R Z6372 u82 82),(R u1 Z11 1)⟩,⟨(R u1 Z825 1),(R (R Z4815 u93 93) u102 102),(R Z7189 u83 83),(R u1 Z825 1)⟩,⟨(R u7 Z1984 7),(R Z5366 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2873 u127 127),(R (R (R Z5715 u102 102) u106 106) u124 124),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z287,Z4239,Z6606,Z287⟩,⟨(R u57 Z1242 57),Z4946,Z7465,(R u57 Z1242 57)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5461 u102 102),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3203 126),(R (R Z5786 u106 106) u124 124),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z454,Z4455,(R Z6774 u68 68),Z454⟩,⟨Z1554,Z5048,Z1554,Z1554⟩,⟨Z2409,(R (R Z5543 u93 93) u106 106),Z2409,Z2409⟩,⟨Z3445,(R Z5994 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R Z650 u93 93),Z4654,Z6898,(R Z650 u93 93)⟩,⟨Z1768,(R Z5273 u106 106),Z1768,Z1768⟩,⟨(R Z2637 u52 52),Z5622,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3651,(R Z6178 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3939,(R Z6416 u83 83),(R u65 Z28 65)⟩,⟨(R Z890 u20 20),(R Z4838 u102 102),(R Z7224 u83 83),(R Z890 u20 20)⟩,⟨(R u71 Z2021 71),Z5384,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),(R Z5734 u102 102),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4294,Z6656,(R u71 Z325 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4969 u93 93) u106 106),(R (R Z7579 u83 83) u88 88),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2223 108),Z5482,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3319,(R Z5831 u127 127),Z3319,Z3319⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4513 u102 102) u106 106),(R (R (R Z6807 u68 68) u83 83) u88 88),(R Z492 u106 106)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5206 u124 124),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2454,(R Z5566 u93 93),Z2454,Z2454⟩,⟨Z3503,Z6034,Z3503,Z3503⟩⟩,⟨⟨Z686,(R Z4718 u127 127),(R Z6963 u83 83),Z686⟩,⟨Z1816,Z5300,Z1816,Z1816⟩,⟨(R u116 (R u84 Z2711 84) 116),Z5640,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3703,Z6222,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4014,Z6466,(R u65 Z66 65)⟩,⟨Z1072,(R Z4863 u106 106),Z7275,Z1072⟩,⟨Z2053,(R (R Z5421 u93 93) u106 106),Z2053,Z2053⟩,⟨(R u121 Z2960 121),(R (R Z5751 u102 102) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4349,(R Z6719 u68 68),(R u7 Z344 7)⟩,⟨(R u92 Z1368 92),(R Z4989 u124 124),Z7660,(R u92 Z1368 92)⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u124 124),Z5503,(R (R u108 (R Z2294 u106 106) 108) u124 124),(R (R u108 (R Z2294 u106 106) 108) u124 124)⟩,⟨Z3351,(R Z5859 u127 127),Z3351,Z3351⟩⟩,⟨⟨Z543,(R (R Z4548 u102 102) u124 124),(R (R Z6838 u68 68) u88 88),Z543⟩,⟨(R u1 Z1672 1),(R Z5228 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),(R (R Z5584 u93 93) u124 124),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3564,Z6082,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),Z4748,(R Z7069 u83 83),(R u7 Z720 7)⟩,⟨(R u108 Z1855 108),Z5319,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2766,(R Z5657 u102 102),Z2766,Z2766⟩,⟨Z3776,Z6276,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4083 u106 106),(R Z6516 u88 88),(R Z166 u20 20)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4901 u124 124),(R (R Z7412 u83 83) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u57 Z2089 57),Z5437,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z5770 u106 106),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4393 u93 93),(R Z6743 u68 68),(R u65 Z418 65)⟩,⟨(R (R u92 Z1443 92) u124 124),(R Z5015 u106 106),Z7776,(R (R u92 Z1443 92) u124 124)⟩,⟨Z2347,(R (R Z5519 u93 93) u124 124),Z2347,Z2347⟩,⟨Z3388,(R Z5958 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4583 u106 106) u124 124),(R Z6873 u68 68),(R u108 Z579 108)⟩,⟨Z1720,(R Z5248 u106 106),Z1720,Z1720⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5603 u102 102),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3611,(R Z6128 u88 88),Z3611,Z3611⟩⟩,⟨⟨Z797,Z4791,Z7145,Z797⟩,⟨(R Z1919 u102 102),(R Z5341 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2830,Z5683,Z2830,Z2830⟩,⟨Z3825,Z6328,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z6380 u82 82),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4822 u93 93),Z7195,(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),(R Z5370 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2877 u127 127),(R Z5721 u102 102),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4252 u127 127),Z6620,(R Z296 u102 102)⟩,⟨(R u57 Z1251 57),(R Z4951 u127 127),Z7471,(R u57 Z1251 57)⟩,⟨Z2206,(R Z5465 u106 106),Z2206,Z2206⟩,⟨(R u126 (R Z3210 u110 110) 126),Z5802,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z460,(R Z4470 u102 102),(R Z6784 u68 68),Z460⟩,⟨Z1560,(R Z5054 u124 124),Z1560,Z1560⟩,⟨Z2423,(R (R Z5547 u93 93) u106 106),Z2423,Z2423⟩,⟨Z3469,(R Z6002 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z654,(R Z4667 u124 124),(R Z6904 u83 83),Z654⟩,⟨Z1782,Z5278,Z1782,Z1782⟩,⟨(R u116 Z2645 116),Z5627,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3658,Z6186,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3974,(R Z6426 u83 83),(R u65 Z34 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z4849 u102 102) u106 106),(R Z7243 u88 88),(R (R Z942 u20 20) u23 23)⟩,⟨Z2030,Z5394,Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5738 u102 102),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4319,Z6672,(R u71 Z332 71)⟩,⟨(R u92 Z1317 92),(R Z4974 u93 93),(R Z7600 u83 83),(R u92 Z1317 92)⟩,⟨Z2233,Z5488,Z2233,Z2233⟩,⟨Z3323,(R Z5835 u124 124),Z3323,Z3323⟩⟩,⟨⟨Z499,(R Z4521 u102 102),(R (R Z6812 u68 68) u83 83),Z499⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5211 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2485 108),(R (R Z5571 u93 93) u127 127),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3519,(R Z6046 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z695,(R Z4723 u124 124),(R Z6984 u88 88),Z695⟩,⟨Z1822,Z5304,Z1822,Z1822⟩,⟨Z2738,Z5644,Z2738,Z2738⟩,⟨Z3716,Z6236,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,Z4030,Z6482,Z88⟩,⟨Z1076,(R (R Z4867 u106 106) u127 127),Z7300,Z1076⟩,⟨Z2061,(R Z5425 u93 93),Z2061,Z2061⟩,⟨(R u121 Z2964 121),(R Z5757 u106 106),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),Z4357,(R Z6726 u68 68),(R (R Z386 u68 68) u88 88)⟩,⟨(R u92 Z1377 92),(R Z5000 u124 124),(R Z7698 u88 88),(R u92 Z1377 92)⟩,⟨(R u46 Z2300 46),(R Z5507 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3357,Z5863,Z3357,Z3357⟩⟩,⟨⟨Z547,(R Z4560 u106 106),(R Z6851 u68 68),Z547⟩,⟨(R u65 Z1692 65),(R (R Z5233 u93 93) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),(R Z5588 u106 106),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3572,Z6098,Z3572,Z3572⟩⟩,⟨⟨Z758,Z4769,Z7075,Z758⟩,⟨Z1871,(R Z5327 u93 93),Z1871,Z1871⟩,⟨Z2771,(R (R Z5661 u102 102) u124 124),Z2771,Z2771⟩,⟨Z3784,(R Z6296 u82 82),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4197 u93 93),(R Z6532 u88 88),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1177 u83 83) u88 88),Z4922,(R Z7418 u83 83),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u57 Z2097 57),(R Z5441 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3069 u124 124) u127 127),(R Z5774 u106 106),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4407 u93 93),(R Z6749 u68 68),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5019 u106 106) u124 124),Z7788,(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5529 u93 93),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3417,(R Z5966 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),Z4603,Z6884,(R u108 (R u92 Z591 92) 108)⟩,⟨Z1729,(R (R Z5258 u102 102) u106 106),Z1729,Z1729⟩,⟨(R u116 Z2589 116),(R (R Z5607 u102 102) u127 127),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3616,Z6142,Z3616,Z3616⟩⟩,⟨⟨Z802,(R Z4797 u124 124),Z7153,Z802⟩,⟨Z1923,Z5347,Z1923,Z1923⟩,⟨Z2839,(R Z5697 u127 127),Z2839,Z2839⟩,⟨Z3829,Z6340,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R Z6392 u82 82),(R u65 Z19 65)⟩,⟨Z873,Z4826,(R (R Z7202 u82 82) u83 83),Z873⟩,⟨(R u7 Z1997 7),(R Z5374 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5726 u102 102),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4271 u102 102),Z6632,(R u7 Z306 7)⟩,⟨(R u121 Z1270 121),(R Z4956 u106 106),(R Z7532 u82 82),(R u121 Z1270 121)⟩,⟨(R Z2212 u44 44),(R Z5469 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5815 u127 127),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z477,Z4478,(R Z6788 u68 68),Z477⟩,⟨Z1569,Z5195,Z1569,Z1569⟩,⟨Z2428,(R Z5551 u93 93),Z2428,Z2428⟩,⟨Z3488,(R Z6010 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u46 Z661 46),Z4695,Z6911,(R u46 Z661 46)⟩,⟨Z1790,Z5288,Z1790,Z1790⟩,⟨(R Z2665 u83 83),(R Z5631 u127 127),(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3666,Z6200,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3988,(R Z6438 u83 83),(R u1 Z38 1)⟩,⟨Z1041,(R Z4854 u102 102),Z7262,Z1041⟩,⟨Z2036,(R Z5407 u127 127),Z2036,Z2036⟩,⟨(R u121 Z2952 121),(R Z5743 u102 102),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4327 u102 102),Z6706,(R u7 Z336 7)⟩,⟨Z1355,(R Z4980 u102 102),(R Z7609 u83 83),Z1355⟩,⟨(R u108 Z2273 108),Z5494,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3327,(R Z5842 u127 127),Z3327,Z3327⟩⟩,⟨⟨Z514,(R Z4530 u102 102),(R Z6821 u68 68),Z514⟩,⟨(R u92 Z1638 92),Z5219,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u108 Z2497 108),(R (R Z5575 u93 93) u124 124),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3528,Z6056,Z3528,Z3528⟩⟩,⟨⟨(R Z703 u110 110),Z4734,Z7017,(R Z703 u110 110)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5308 u124 124),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5648 u124 124),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3750,(R Z6244 u83 83),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4043 u124 124),(R Z6500 u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z4890,Z7365,Z1088⟩,⟨Z2076,(R (R Z5429 u93 93) u124 124),Z2076,Z2076⟩,⟨(R u57 Z3020 57),(R Z5762 u106 106),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4378 u93 93) u102 102),(R Z6733 u68 68),(R u1 Z395 1)⟩,⟨(R u92 Z1423 92),(R Z5006 u102 102),(R Z7707 u88 88),(R u92 Z1423 92)⟩,⟨Z2310,(R (R Z5511 u93 93) u106 106),Z2310,Z2310⟩,⟨Z3375,(R Z5867 u127 127),Z3375,Z3375⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4566 u106 106),(R Z6857 u68 68),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),(R Z5237 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2544 121),Z5595,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,Z6108,Z3589,Z3589⟩⟩,⟨⟨Z773,(R Z4774 u106 106),(R Z7100 u83 83),Z773⟩,⟨Z1885,(R Z5332 u93 93),Z1885,Z1885⟩,⟨(R u126 Z2809 126),(R Z5665 u106 106),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3801,Z6304,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4218,Z6576,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1202,Z4932,(R Z7436 u88 88),Z1202⟩,⟨(R u121 Z2123 121),(R Z5453 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z5778 u106 106) u127 127),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4416 u93 93) u124 124),(R Z6756 u68 68),Z440⟩,⟨(R u126 Z1539 126),Z5030,Z7809,(R u126 Z1539 126)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5534 u93 93) u102 102),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3427,(R (R Z5974 u68 68) u82 82),Z3427,Z3427⟩⟩,⟨⟨Z615,Z4632,(R Z6888 u83 83),Z615⟩,⟨Z1754,(R Z5264 u102 102),Z1754,Z1754⟩,⟨Z2625,(R Z5611 u106 106),Z2625,Z2625⟩,⟨Z3632,Z6152,Z3632,Z3632⟩⟩,⟨⟨(R Z806 u79 79),Z4801,Z7173,(R Z806 u79 79)⟩,⟨(R u46 Z1929 46),(R Z5352 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2850 u23 23),(R (R Z5707 u124 124) u127 127),(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨Z3854,(R (R Z6352 u82 82) u83 83),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R Z6366 u82 82),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z4812 u127 127),Z7183,(R u1 Z817 1)⟩,⟨(R Z1947 u54 54),(R (R Z5363 u102 102) u106 106),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2863,(R (R Z5712 u102 102) u106 106),Z2863,Z2863⟩⟩,⟨⟨Z270,Z4227,Z6598,Z270⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z4942 u106 106),Z7460,(R (R Z1207 u20 20) u23 23)⟩,⟨(R u46 Z2141 46),(R Z5458 u102 102),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3199 126),(R Z5783 u106 106),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z450,(R Z4432 u106 106),(R Z6764 u68 68),Z450⟩,⟨(R u126 Z1546 126),(R Z5041 u127 127),Z7826,(R u126 Z1546 126)⟩,⟨Z2402,(R (R Z5539 u93 93) u102 102),Z2402,Z2402⟩,⟨Z3439,(R Z5984 u68 68),Z3439,Z3439⟩⟩,⟨⟨Z632,Z4649,Z6894,Z632⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5270 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2633,(R (R Z5616 u106 106) u127 127),Z2633,Z2633⟩,⟨Z3645,Z6172,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3927,(R (R Z6406 u83 83) u88 88),(R u65 Z25 65)⟩,⟨(R Z886 u20 20),Z4834,(R Z7219 u83 83),(R Z886 u20 20)⟩,⟨(R u71 Z2016 71),(R Z5379 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2916 116),(R (R Z5731 u102 102) u127 127),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4278,Z6650,(R u71 Z319 71)⟩,⟨Z1288,(R Z4965 u127 127),(R Z7547 u82 82),Z1288⟩,⟨(R u108 Z2220 108),Z5476,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z5827 u127 127),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z489 u106 106),Z4502,(R (R Z6797 u68 68) u82 82),(R Z489 u106 106)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5202,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5562 u93 93),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3498,(R Z6028 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z680,Z4709,Z6938,Z680⟩,⟨Z1813,(R Z5297 u127 127),Z1813,Z1813⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5637 u127 127),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3691,Z6212,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4006 u102 102),(R Z6452 u88 88),(R u1 Z43 1)⟩,⟨Z1053,(R Z4859 u106 106),Z7271,Z1053⟩,⟨Z2048,(R Z5418 u93 93),Z2048,Z2048⟩,⟨(R u121 Z2957 121),(R (R Z5748 u102 102) u124 124),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4342,(R Z6716 u68 68),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),Z4985,(R Z7624 u83 83),(R Z1364 u28 28)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u124 124),Z5500,(R (R u108 (R Z2291 u106 106) 108) u124 124),(R (R u108 (R Z2291 u106 106) 108) u124 124)⟩,⟨Z3337,Z5854,Z3337,Z3337⟩⟩,⟨⟨Z535,(R (R Z4545 u102 102) u124 124),(R (R Z6833 u68 68) u88 88),Z535⟩,⟨(R u1 Z1663 1),(R (R Z5224 u93 93) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R (R Z5580 u93 93) u127 127),Z2507,Z2507⟩,⟨Z3550,Z6070,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),Z4743,Z7046,(R u7 Z714 7)⟩,⟨(R u108 Z1849 108),Z5315,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2757,(R (R Z5653 u102 102) u106 106),Z2757,Z2757⟩,⟨Z3757,Z6264,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4078 u102 102),(R Z6510 u88 88),(R Z162 u20 20)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4897 u127 127),(R (R Z7398 u82 82) u83 83),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2082 u102 102),Z5434,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z3031 57),(R (R Z5767 u106 106) u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4386 u93 93),(R Z6740 u68 68),(R u1 Z404 1)⟩,⟨(R u92 Z1432 92),(R (R Z5011 u102 102) u127 127),Z7769,(R u92 Z1432 92)⟩,⟨(R Z2344 u110 110),(R Z5516 u93 93),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3384,(R (R Z5872 u124 124) u127 127),Z3384,Z3384⟩⟩,⟨⟨(R u92 Z575 92),(R Z4578 u106 106),(R Z6864 u68 68),(R u92 Z575 92)⟩,⟨Z1712,(R Z5245 u124 124),Z1712,Z1712⟩,⟨Z2560,(R Z5600 u102 102),Z2560,Z2560⟩,⟨Z3608,(R Z6120 u83 83),Z3608,Z3608⟩⟩,⟨⟨Z782,(R Z4783 u127 127),Z7137,Z782⟩,⟨Z1911,(R Z5337 u93 93),Z1911,Z1911⟩,⟨Z2826,(R (R Z5670 u106 106) u124 124),Z2826,Z2826⟩,⟨Z3822,Z6322,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R Z6374 u82 82),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),(R (R Z4816 u93 93) u106 106),(R Z7191 u88 88),(R u1 Z827 1)⟩,⟨(R u7 Z1986 7),(R Z5367 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2874,(R (R (R Z5716 u102 102) u106 106) u127 127),Z2874,Z2874⟩⟩,⟨⟨Z290,Z4240,Z6610,Z290⟩,⟨(R u57 Z1245 57),Z4947,Z7467,(R u57 Z1245 57)⟩,⟨Z2189,(R (R Z5462 u102 102) u124 124),Z2189,Z2189⟩,⟨(R u126 Z3204 126),(R (R Z5787 u106 106) u127 127),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z455,Z4456,(R (R Z6779 u68 68) u82 82),Z455⟩,⟨Z1556,(R Z5050 u127 127),Z1556,Z1556⟩,⟨Z2413,(R (R Z5544 u93 93) u106 106),Z2413,Z2413⟩,⟨Z3446,(R Z5996 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4662,Z6900,(R (R Z651 u79 79) u93 93)⟩,⟨Z1770,(R Z5274 u106 106),Z1770,Z1770⟩,⟨(R u116 Z2640 116),(R Z5624 u127 127),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3653,(R Z6180 u82 82),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3947,(R Z6418 u83 83),(R u65 Z31 65)⟩,⟨Z932,(R Z4839 u106 106),Z7231,Z932⟩,⟨(R u71 Z2022 71),Z5391,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),(R Z5735 u102 102),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4310 u127 127),Z6662,(R u71 Z326 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4971 u93 93),(R (R Z7581 u83 83) u88 88),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2224 108),Z5484,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3320,Z5832,Z3320,Z3320⟩⟩,⟨⟨Z493,(R (R Z4514 u102 102) u106 106),(R (R Z6809 u68 68) u83 83),Z493⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5207 u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u46 Z2458 46),(R Z5567 u93 93),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3505,Z6040,Z3505,Z3505⟩⟩,⟨⟨Z689,(R Z4719 u127 127),(R Z6964 u83 83),Z689⟩,⟨Z1817,(R Z5301 u124 124),Z1817,Z1817⟩,⟨(R (R u116 Z2713 116) u124 124),(R Z5641 u124 124),(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩,⟨Z3706,Z6224,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,Z6468,(R u65 Z68 65)⟩,⟨(R Z1073 u93 93),(R Z4864 u106 106),Z7278,(R Z1073 u93 93)⟩,⟨Z2054,(R Z5422 u93 93),Z2054,Z2054⟩,⟨(R u121 Z2961 121),(R (R (R Z5752 u102 102) u124 124) u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4350,(R (R Z6720 u68 68) u88 88),(R u71 Z362 71)⟩,⟨(R u92 Z1370 92),(R Z4990 u127 127),Z7667,(R u92 Z1370 92)⟩,⟨Z2295,(R Z5504 u124 124),Z2295,Z2295⟩,⟨Z3352,(R Z5860 u124 124),Z3352,Z3352⟩⟩,⟨⟨(R Z544 u79 79),(R Z4553 u106 106),(R Z6848 u68 68),(R Z544 u79 79)⟩,⟨(R u1 Z1674 1),(R Z5230 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2516 57),(R (R Z5585 u93 93) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3566,Z6084,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),(R Z4749 u124 124),(R Z7071 u88 88),(R u7 Z722 7)⟩,⟨(R u116 Z1856 116),Z5321,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2767,(R Z5658 u102 102),Z2767,Z2767⟩,⟨Z3778,Z6284,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4084 u106 106),(R Z6522 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R Z4902 u127 127),(R Z7415 u83 83),(R u71 Z1169 71)⟩,⟨(R u57 Z2091 57),Z5438,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3058 121),(R Z5771 u106 106),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4395 u93 93),(R Z6745 u68 68),(R u65 Z422 65)⟩,⟨Z1458,(R Z5016 u106 106),Z7777,Z1458⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5520 u93 93) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3390,(R Z5960 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R (R Z4586 u106 106) u127 127),(R Z6875 u68 68),(R u108 (R u92 Z582 92) 108)⟩,⟨Z1723,Z5253,Z1723,Z1723⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5604 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,Z6134,Z3613,Z3613⟩⟩,⟨⟨Z798,Z4793,Z7147,Z798⟩,⟨(R Z1920 u102 102),(R Z5342 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2833,(R Z5685 u124 124),Z2833,Z2833⟩,⟨Z3826,Z6330,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R Z6382 u82 82),(R u1 Z16 1)⟩,⟨(R (R Z859 u82 82) u83 83),(R Z4823 u93 93),Z7197,(R (R Z859 u82 82) u83 83)⟩,⟨(R u7 Z1993 7),(R (R Z5371 u102 102) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,(R Z5722 u102 102),Z2878,Z2878⟩⟩,⟨⟨(R Z297 u102 102),Z4254,Z6626,(R Z297 u102 102)⟩,⟨(R u57 Z1253 57),(R Z4952 u93 93),(R (R Z7494 u82 82) u83 83),(R u57 Z1253 57)⟩,⟨Z2207,(R Z5466 u106 106),Z2207,Z2207⟩,⟨Z3231,(R Z5806 u127 127),Z3231,Z3231⟩⟩,⟨⟨Z462,(R Z4473 u106 106),(R Z6785 u68 68),Z462⟩,⟨Z1563,(R Z5055 u127 127),Z1563,Z1563⟩,⟨Z2425,(R (R Z5548 u93 93) u106 106),Z2425,Z2425⟩,⟨Z3470,(R Z6004 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R u46 Z656 46),Z4683,Z6905,(R u46 Z656 46)⟩,⟨Z1787,(R Z5284 u127 127),Z1787,Z1787⟩,⟨(R u116 Z2647 116),Z5628,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3661,Z6188,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,Z3976,(R Z6428 u83 83),Z35⟩,⟨(R Z943 u23 23),(R Z4850 u102 102),Z7257,(R Z943 u23 23)⟩,⟨Z2031,(R Z5395 u124 124),Z2031,Z2031⟩,⟨(R u121 Z2949 121),(R Z5740 u102 102),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4322,Z6678,(R (R u71 Z333 71) u79 79)⟩,⟨(R u92 Z1326 92),(R Z4975 u93 93),(R Z7604 u83 83),(R u92 Z1326 92)⟩,⟨Z2234,Z5491,Z2234,Z2234⟩,⟨Z3324,(R Z5836 u127 127),Z3324,Z3324⟩⟩,⟨⟨Z500,(R Z4524 u102 102),(R (R Z6813 u68 68) u83 83),Z500⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5212 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2486 108),(R Z5572 u93 93),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3521,(R Z6048 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R Z700 u110 110),(R Z4724 u124 124),(R Z6987 u88 88),(R Z700 u110 110)⟩,⟨Z1825,(R Z5305 u124 124),Z1825,Z1825⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5645 u124 124),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3718,(R Z6238 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4038,Z6484,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z4883,Z7304,Z1077⟩,⟨Z2064,(R Z5426 u93 93),Z2064,Z2064⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5758 u106 106),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,Z4359,(R Z6728 u68 68),Z387⟩,⟨Z1386,(R (R Z5002 u102 102) u106 106),(R Z7700 u88 88),Z1386⟩,⟨(R u46 Z2302 46),(R (R Z5508 u124 124) u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3359,(R Z5864 u124 124),Z3359,Z3359⟩⟩,⟨⟨Z548,(R Z4562 u106 106),(R Z6853 u68 68),Z548⟩,⟨(R u65 Z1694 65),(R (R Z5234 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2538 121),Z5589,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,Z6100,Z3574,Z3574⟩⟩,⟨⟨Z764,(R Z4770 u93 93),Z7077,Z764⟩,⟨Z1873,(R Z5328 u93 93),Z1873,Z1873⟩,⟨(R u126 Z2800 126),(R (R Z5662 u102 102) u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3786,(R Z6298 u83 83),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4205,Z6570,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1196,(R Z4926 u102 102),(R Z7420 u83 83),Z1196⟩,⟨(R u57 Z2099 57),(R Z5442 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z5775 u106 106),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4408 u93 93),(R (R Z6750 u68 68) u82 82),(R u65 Z430 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5020 u106 106) u127 127),Z7790,(R (R Z1471 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5530 u93 93) u124 124),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3422,(R Z5968 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z599,Z4610,Z6885,Z599⟩,⟨Z1732,(R Z5261 u102 102),Z1732,Z1732⟩,⟨(R u116 Z2598 116),(R Z5608 u106 106),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3617,Z6144,Z3617,Z3617⟩⟩,⟨⟨Z803,(R Z4798 u127 127),Z7155,Z803⟩,⟨Z1925,Z5348,Z1925,Z1925⟩,⟨Z2842,Z5699,Z2842,Z2842⟩,⟨Z3830,Z6346,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R Z6398 u82 82),(R u65 Z20 65)⟩,⟨Z881,(R Z4827 u102 102),(R Z7208 u82 82),Z881⟩,⟨(R u71 Z2007 71),(R Z5375 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5727 u102 102),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4273 u106 106),Z6634,(R u7 Z308 7)⟩,⟨(R u121 Z1271 121),Z4958,(R Z7538 u82 82),(R u121 Z1271 121)⟩,⟨(R Z2213 u44 44),(R Z5470 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z5816 u124 124) u127 127),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z478,Z4482,(R Z6790 u68 68),Z478⟩,⟨Z1572,Z5196,Z1572,Z1572⟩,⟨Z2429,(R (R Z5558 u93 93) u127 127),Z2429,Z2429⟩,⟨Z3489,(R Z6012 u68 68),Z3489,Z3489⟩⟩,⟨⟨Z663,Z4697,Z6912,Z663⟩,⟨Z1791,Z5289,Z1791,Z1791⟩,⟨(R u116 Z2695 116),Z5632,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3670,Z6202,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R Z6440 u83 83),(R u1 Z39 1)⟩,⟨(R Z1044 u23 23),(R Z4855 u102 102),Z7265,(R Z1044 u23 23)⟩,⟨Z2041,(R Z5411 u127 127),Z2041,Z2041⟩,⟨(R u121 Z2953 121),(R Z5744 u102 102),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4330 u106 106),Z6708,(R u7 Z337 7)⟩,⟨Z1358,(R Z4981 u106 106),(R Z7612 u83 83),Z1358⟩,⟨(R u108 Z2275 108),Z5496,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3328,(R Z5846 u127 127),Z3328,Z3328⟩⟩,⟨⟨Z515,(R Z4531 u102 102),(R Z6822 u68 68),Z515⟩,⟨(R u92 Z1644 92),(R Z5220 u124 124),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u108 Z2498 108),(R (R Z5576 u93 93) u127 127),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3545,(R Z6058 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R Z704 u110 110),(R Z4737 u93 93),Z7038,(R Z704 u110 110)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5309 u127 127),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2746,(R Z5649 u127 127),Z2746,Z2746⟩,⟨Z3752,Z6248,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4046 u127 127),(R Z6502 u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4891,Z7367,(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2077 u102 102),(R (R Z5430 u93 93) u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z3021 57),(R Z5763 u106 106),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4379 u93 93) u102 102),(R (R Z6734 u68 68) u82 82),(R u1 Z396 1)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5007 u102 102),(R Z7709 u88 88),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2332,(R Z5512 u93 93),Z2332,Z2332⟩,⟨Z3376,(R (R Z5868 u124 124) u127 127),Z3376,Z3376⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4570 u106 106),(R Z6858 u68 68),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),Z5239,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z5596 u124 124),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z6110,Z3591,Z3591⟩⟩,⟨⟨Z775,Z4778,(R Z7102 u83 83),Z775⟩,⟨Z1888,(R Z5333 u93 93),Z1888,Z1888⟩,⟨(R u126 Z2813 126),(R Z5666 u106 106),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3803,(R Z6306 u88 88),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z247,Z4221,Z6580,Z247⟩,⟨(R (R Z1203 u20 20) u23 23),Z4934,(R Z7437 u88 88),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u121 Z2125 121),(R (R Z5454 u102 102) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z5779 u106 106),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z441,(R Z4426 u102 102),(R Z6757 u68 68),Z441⟩,⟨(R u126 Z1541 126),Z5031,Z7818,(R u126 Z1541 126)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z5535 u93 93) u102 102),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3428,(R (R Z5976 u68 68) u82 82),Z3428,Z3428⟩⟩,⟨⟨Z620,Z4633,Z6889,Z620⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5265 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2626,(R Z5612 u106 106),Z2626,Z2626⟩,⟨Z3635,Z6158,Z3635,Z3635⟩⟩,⟨⟨(R Z807 u79 79),(R Z4802 u102 102),(R Z7175 u83 83),(R Z807 u79 79)⟩,⟨Z1931,(R Z5353 u106 106),Z1931,Z1931⟩,⟨(R Z2851 u23 23),(R (R Z5708 u102 102) u106 106),(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨Z3858,(R Z6354 u82 82),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3863,(R Z6368 u82 82),(R u1 Z6 1)⟩,⟨(R u1 Z819 1),(R Z4813 u93 93),Z7185,(R u1 Z819 1)⟩,⟨Z1977,(R Z5364 u102 102),Z1977,Z1977⟩,⟨Z2864,(R (R Z5713 u102 102) u106 106),Z2864,Z2864⟩⟩,⟨⟨Z284,Z4230,Z6600,Z284⟩,⟨Z1235,Z4944,Z7461,Z1235⟩,⟨(R u46 Z2143 46),(R Z5459 u102 102),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3200 126),(R (R Z5784 u106 106) u124 124),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z452,Z4434,(R Z6771 u68 68),Z452⟩,⟨(R Z1547 u93 93),(R Z5046 u127 127),Z7834,(R Z1547 u93 93)⟩,⟨Z2404,(R (R (R Z5540 u93 93) u102 102) u124 124),Z2404,Z2404⟩,⟨Z3441,(R (R Z5986 u68 68) u88 88),Z3441,Z3441⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4650,Z6895,(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5271 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2634 u52 52),Z5620,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3647,Z6174,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3931 u102 102),(R (R Z6408 u83 83) u88 88),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z4835,(R Z7220 u83 83),(R Z887 u20 20)⟩,⟨(R u71 Z2018 71),(R (R Z5380 u106 106) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2921 116),(R Z5732 u102 102),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4286,Z6652,(R u71 Z321 71)⟩,⟨Z1296,(R Z4966 u93 93),(R Z7549 u82 82),Z1296⟩,⟨(R u108 Z2221 108),Z5478,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3317,Z5828,Z3317,Z3317⟩⟩,⟨⟨(R Z490 u106 106),(R Z4506 u124 124),(R (R Z6798 u68 68) u82 82),(R Z490 u106 106)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5204,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5563 u93 93),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3500,Z6030,Z3500,Z3500⟩⟩,⟨⟨Z681,Z4711,Z6939,Z681⟩,⟨Z1814,Z5298,Z1814,Z1814⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5638,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3694,Z6214,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4010 u106 106),Z6460,(R u1 Z44 1)⟩,⟨Z1056,(R Z4860 u106 106),Z7272,Z1056⟩,⟨Z2049,(R Z5419 u93 93),Z2049,Z2049⟩,⟨(R u121 Z2958 121),(R (R Z5749 u102 102) u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4345,(R (R Z6717 u68 68) u82 82),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),Z4986,Z7652,(R Z1365 u28 28)⟩,⟨(R (R u108 (R Z2292 u106 106) 108) u124 124),(R Z5501 u124 124),(R (R u108 (R Z2292 u106 106) 108) u124 124),(R (R u108 (R Z2292 u106 106) 108) u124 124)⟩,⟨Z3339,Z5857,Z3339,Z3339⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4546 u102 102) u124 124),(R (R Z6834 u68 68) u88 88),(R Z540 u79 79)⟩,⟨(R u1 Z1666 1),(R (R Z5225 u93 93) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z5581 u93 93),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3551,Z6074,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z716 7),Z4745,Z7048,(R u7 Z716 7)⟩,⟨(R u116 Z1850 116),(R Z5316 u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2758,(R Z5655 u102 102),Z2758,Z2758⟩,⟨Z3763,Z6268,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z163,(R Z4081 u106 106),(R Z6512 u88 88),Z163⟩,⟨(R Z1126 u88 88),(R Z4899 u124 124),(R Z7403 u82 82),(R Z1126 u88 88)⟩,⟨Z2083,Z5435,Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z5768 u106 106),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4390 u93 93),(R Z6741 u68 68),(R u1 Z405 1)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5013 u106 106),Z7771,(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2345 u110 110),(R Z5517 u93 93),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3385,(R Z5954 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u108 Z576 108),(R Z4579 u106 106),(R Z6866 u68 68),(R u108 Z576 108)⟩,⟨Z1714,(R Z5246 u127 127),Z1714,Z1714⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5601 u102 102),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3609,Z6124,Z3609,Z3609⟩⟩,⟨⟨Z783,(R Z4788 u102 102),Z7138,Z783⟩,⟨Z1914,(R (R Z5339 u93 93) u127 127),Z1914,Z1914⟩,⟨Z2827,(R (R Z5671 u106 106) u127 127),Z2827,Z2827⟩,⟨Z3823,Z6324,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R Z6376 u82 82),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),(R Z4818 u93 93),Z7193,(R u1 Z828 1)⟩,⟨(R u7 Z1987 7),(R Z5368 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2875 u127 127),(R Z5719 u102 102),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z294,(R Z4248 u124 124),Z6612,Z294⟩,⟨(R u57 Z1248 57),Z4949,Z7468,(R u57 Z1248 57)⟩,⟨Z2200,(R (R Z5463 u102 102) u127 127),Z2200,Z2200⟩,⟨(R u126 Z3206 126),(R (R (R Z5788 u106 106) u124 124) u127 127),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z456,Z4457,(R (R Z6780 u68 68) u83 83),Z456⟩,⟨Z1557,Z5051,Z1557,Z1557⟩,⟨Z2417,(R (R Z5545 u93 93) u106 106),Z2417,Z2417⟩,⟨Z3447,(R Z5998 u68 68),Z3447,Z3447⟩⟩,⟨⟨Z652,(R Z4665 u124 124),Z6902,Z652⟩,⟨Z1773,(R (R Z5275 u106 106) u124 124),Z1773,Z1773⟩,⟨(R u116 Z2642 116),Z5625,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3654,(R Z6182 u83 83),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3951,(R Z6422 u83 83),(R u65 Z32 65)⟩,⟨(R (R Z938 u20 20) u23 23),Z4843,Z7237,(R (R Z938 u20 20) u23 23)⟩,⟨(R u71 Z2023 71),Z5392,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R (R Z5736 u102 102) u124 124),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4314 u93 93),Z6664,(R u71 Z328 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4972 u93 93),(R Z7597 u83 83),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2225 108),Z5485,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3321,(R Z5833 u124 124),Z3321,Z3321⟩⟩,⟨⟨Z496,(R (R Z4516 u102 102) u106 106),(R (R Z6810 u68 68) u83 83),Z496⟩,⟨Z1606,(R Z5208 u93 93),Z1606,Z1606⟩,⟨Z2463,(R Z5569 u93 93),Z2463,Z2463⟩,⟨Z3506,Z6042,Z3506,Z3506⟩⟩,⟨⟨Z690,(R Z4720 u127 127),(R Z6968 u83 83),Z690⟩,⟨Z1818,(R Z5302 u127 127),Z1818,Z1818⟩,⟨Z2719,(R Z5642 u127 127),Z2719,Z2719⟩,⟨Z3708,Z6230,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,Z6472,(R u65 Z70 65)⟩,⟨(R Z1074 u93 93),(R Z4865 u106 106),Z7284,(R Z1074 u93 93)⟩,⟨Z2055,(R Z5423 u93 93),Z2055,Z2055⟩,⟨(R u121 Z2962 121),(R Z5755 u106 106),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4354,(R Z6723 u68 68),(R u71 Z364 71)⟩,⟨(R u92 Z1373 92),(R Z4991 u102 102),Z7668,(R u92 Z1373 92)⟩,⟨(R u46 Z2297 46),(R Z5505 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3353,(R Z5861 u127 127),Z3353,Z3353⟩⟩,⟨⟨(R Z545 u79 79),(R Z4554 u106 106),(R Z6849 u68 68),(R Z545 u79 79)⟩,⟨(R u1 Z1675 1),(R Z5231 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2518 57),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z6090,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),(R Z4750 u127 127),Z7073,(R u7 Z723 7)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5323,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2769,(R Z5659 u102 102),Z2769,Z2769⟩,⟨Z3780,Z6292,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4094,(R Z6524 u88 88),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z4903 u124 124) u127 127),(R Z7416 u83 83),(R u71 Z1171 71)⟩,⟨(R u57 Z2093 57),Z5439,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),(R (R Z5772 u106 106) u124 124),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4402 u93 93),(R Z6747 u68 68),(R u65 Z424 65)⟩,⟨Z1461,(R Z5017 u106 106),Z7781,Z1461⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5521 u93 93) u102 102),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3413,(R Z5962 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u92 Z584 92),Z4590,(R Z6877 u68 68),(R u92 Z584 92)⟩,⟨Z1724,(R Z5256 u124 124),Z1724,Z1724⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5605 u102 102),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3614,Z6136,Z3614,Z3614⟩⟩,⟨⟨Z799,Z4794,Z7149,Z799⟩,⟨(R Z1921 u102 102),Z5344,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2836,(R Z5686 u127 127),Z2836,Z2836⟩,⟨Z3827,Z6332,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R Z6384 u82 82),(R u1 Z17 1)⟩,⟨Z869,(R (R Z4824 u93 93) u124 124),Z7199,Z869⟩,⟨(R u7 Z1995 7),(R (R Z5372 u102 102) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,(R (R Z5723 u102 102) u124 124),Z2888,Z2888⟩⟩,⟨⟨(R Z298 u102 102),(R Z4258 u93 93),Z6628,(R Z298 u102 102)⟩,⟨(R u57 Z1254 57),Z4953,(R (R Z7513 u82 82) u88 88),(R u57 Z1254 57)⟩,⟨Z2209,(R Z5467 u106 106),Z2209,Z2209⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z5810 u127 127),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z465,(R Z4474 u106 106),(R Z6786 u68 68),Z465⟩,⟨Z1565,(R (R Z5056 u124 124) u127 127),Z1565,Z1565⟩,⟨Z2426,(R (R (R Z5549 u93 93) u106 106) u124 124),Z2426,Z2426⟩,⟨Z3471,(R Z6006 u68 68),Z3471,Z3471⟩⟩,⟨⟨Z657,(R Z4686 u124 124),Z6909,Z657⟩,⟨Z1788,Z5286,Z1788,Z1788⟩,⟨Z2651,Z5629,Z2651,Z2651⟩,⟨Z3663,(R Z6190 u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3982,(R Z6430 u83 83),(R u1 Z36 1)⟩,⟨Z1023,(R Z4852 u102 102),Z7258,Z1023⟩,⟨Z2033,Z5403,Z2033,Z2033⟩,⟨(R u121 Z2950 121),(R (R Z5741 u102 102) u124 124),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z334,(R Z4325 u102 102),Z6680,Z334⟩,⟨(R Z1339 u82 82),(R Z4976 u93 93),(R Z7605 u83 83),(R Z1339 u82 82)⟩,⟨Z2235,(R Z5492 u124 124),Z2235,Z2235⟩,⟨Z3325,(R (R Z5837 u124 124) u127 127),Z3325,Z3325⟩⟩,⟨⟨Z503,(R Z4526 u102 102),(R (R Z6815 u68 68) u83 83),Z503⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5217,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2487 108),(R Z5573 u93 93),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3522,(R Z6050 u83 83),Z3522,Z3522⟩⟩,⟨⟨(R Z701 u110 110),(R Z4727 u127 127),Z7001,(R Z701 u110 110)⟩,⟨Z1831,(R Z5306 u127 127),Z1831,Z1831⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5646 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3722,(R Z6240 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4041 u124 124),Z6492,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z4887 u124 124),(R Z7325 u83 83),Z1079⟩,⟨Z2073,(R Z5427 u93 93),Z2073,Z2073⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z5759 u106 106) u124 124),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4374 u93 93),(R Z6731 u68 68),(R u1 Z389 1)⟩,⟨(R Z1393 u83 83),(R Z5004 u102 102),(R Z7704 u88 88),(R Z1393 u83 83)⟩,⟨(R u46 Z2304 46),(R Z5509 u93 93),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3372,(R Z5865 u127 127),Z3372,Z3372⟩⟩,⟨⟨Z551,(R Z4563 u106 106),(R Z6855 u68 68),Z551⟩,⟨(R u65 Z1695 65),Z5235,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z5590,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,Z6102,Z3575,Z3575⟩⟩,⟨⟨Z768,Z4771,(R Z7088 u82 82),Z768⟩,⟨Z1876,(R (R Z5329 u93 93) u102 102),Z1876,Z1876⟩,⟨(R u126 Z2803 126),(R Z5663 u106 106),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3787,(R Z6300 u83 83),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4210 u102 102),Z6572,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1197,(R Z4927 u106 106),(R Z7422 u83 83),Z1197⟩,⟨Z2105,(R Z5443 u102 102),Z2105,Z2105⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5776 u106 106),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4409 u93 93),(R (R Z6751 u68 68) u83 83),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5023,Z7798,(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5531 u93 93) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3424,(R Z5970 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z602,(R Z4614 u124 124),Z6886,Z602⟩,⟨Z1734,(R Z5262 u102 102),Z1734,Z1734⟩,⟨(R Z2611 u82 82),(R Z5609 u106 106),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3619,Z6148,Z3619,Z3619⟩⟩,⟨⟨Z804,(R Z4799 u93 93),Z7158,Z804⟩,⟨(R u46 Z1926 46),Z5349,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2848 u23 23),(R Z5701 u127 127),(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3833,Z6348,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R Z6400 u82 82),(R u65 Z21 65)⟩,⟨Z882,(R Z4828 u106 106),(R Z7210 u82 82),Z882⟩,⟨(R u71 Z2010 71),(R Z5376 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2905 116),(R Z5728 u102 102),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4274 u106 106),Z6636,(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),Z4960,(R Z7539 u82 82),(R u121 Z1276 121)⟩,⟨(R u108 Z2216 108),(R (R Z5471 u106 106) u124 124),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3304 126),Z5817,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z483,Z4490,(R Z6792 u68 68),Z483⟩,⟨(R Z1574 u23 23),(R Z5197 u102 102),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2432,(R Z5559 u93 93),Z2432,Z2432⟩,⟨Z3491,(R Z6018 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u46 Z665 46),Z4698,Z6916,(R u46 Z665 46)⟩,⟨Z1799,(R Z5290 u124 124),Z1799,Z1799⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5633,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3672,Z6204,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3998,(R Z6446 u83 83),(R u1 Z40 1)⟩,⟨(R Z1046 u23 23),(R Z4856 u102 102),Z7266,(R Z1046 u23 23)⟩,⟨Z2042,(R Z5414 u127 127),Z2042,Z2042⟩,⟨(R u121 Z2954 121),(R (R Z5745 u102 102) u124 124),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4334,(R Z6713 u68 68),(R u7 Z338 7)⟩,⟨Z1361,Z4982,(R Z7613 u83 83),Z1361⟩,⟨(R u108 Z2277 108),(R Z5497 u124 124),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3331,Z5847,Z3331,Z3331⟩⟩,⟨⟨Z518,(R Z4535 u102 102),(R (R Z6830 u68 68) u88 88),Z518⟩,⟨(R u92 Z1651 92),(R Z5221 u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u108 Z2499 108),(R Z5577 u93 93),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3546,(R Z6060 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),Z4738,(R Z7040 u83 83),(R u7 Z707 7)⟩,⟨Z1845,(R Z5310 u124 124),Z1845,Z1845⟩,⟨Z2748,(R Z5650 u124 124),Z2748,Z2748⟩,⟨Z3753,(R Z6250 u88 88),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4058,(R Z6504 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R Z4892 u124 124),Z7370,Z1112⟩,⟨(R Z2078 u102 102),Z5431,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3022 57),(R Z5764 u106 106),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4381 u93 93) u106 106),(R (R Z6735 u68 68) u83 83),(R u1 Z398 1)⟩,⟨(R u92 Z1426 92),(R Z5008 u102 102),(R Z7712 u88 88),(R u92 Z1426 92)⟩,⟨Z2336,(R Z5513 u93 93),Z2336,Z2336⟩,⟨Z3378,(R Z5869 u124 124),Z3378,Z3378⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4571 u106 106),(R Z6860 u68 68),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),Z5241,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R Z5597 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,Z6112,Z3593,Z3593⟩⟩,⟨⟨Z777,Z4780,(R Z7104 u83 83),Z777⟩,⟨Z1893,(R Z5334 u93 93),Z1893,Z1893⟩,⟨(R u126 Z2816 126),(R Z5667 u106 106),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3805,(R Z6308 u88 88),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z267,Z4224,Z6582,Z267⟩,⟨(R (R Z1204 u20 20) u23 23),(R Z4935 u124 124),Z7453,(R (R Z1204 u20 20) u23 23)⟩,⟨(R u121 Z2126 121),(R Z5455 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z5780 u106 106),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z443,(R Z4429 u106 106),(R Z6759 u68 68),Z443⟩,⟨(R u126 Z1542 126),(R Z5034 u124 124),Z7820,(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5536 u93 93) u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3430,(R (R Z5978 u68 68) u83 83),Z3430,Z3430⟩⟩,⟨⟨Z621,(R Z4645 u127 127),(R Z6890 u88 88),Z621⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5266 u102 102) u124 124),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2629,(R Z5613 u106 106),Z2629,Z2629⟩,⟨Z3641,Z6160,Z3641,Z3641⟩⟩,⟨⟨(R Z809 u79 79),Z4807,Z7179,(R Z809 u79 79)⟩,⟨(R u46 Z1935 46),Z5355,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2852,(R (R Z5709 u102 102) u106 106),Z2852,Z2852⟩,⟨Z3859,(R Z6356 u82 82),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R Z6370 u82 82),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z4814 u93 93),(R Z7188 u82 82),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),(R Z5365 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2872 u127 127),(R (R Z5714 u102 102) u106 106),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z285,Z4236,Z6602,Z285⟩,⟨(R u57 Z1239 57),Z4945,Z7463,(R u57 Z1239 57)⟩,⟨(R u46 Z2154 46),(R Z5460 u102 102),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3201 126),(R (R Z5785 u106 106) u127 127),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z453,Z4442,(R Z6772 u68 68),Z453⟩,⟨Z1553,Z5047,Z1553,Z1553⟩,⟨Z2407,(R (R (R Z5541 u93 93) u102 102) u127 127),Z2407,Z2407⟩,⟨Z3443,(R (R Z5988 u68 68) u88 88),Z3443,Z3443⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4651,Z6896,(R (R Z649 u79 79) u93 93)⟩,⟨Z1765,(R Z5272 u106 106),Z1765,Z1765⟩,⟨(R Z2635 u52 52),Z5621,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3649,Z6176,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3935 u106 106),(R Z6414 u83 83),(R u65 Z27 65)⟩,⟨(R Z888 u20 20),(R Z4837 u127 127),(R Z7222 u83 83),(R Z888 u20 20)⟩,⟨(R u71 Z2019 71),(R (R Z5381 u106 106) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2928 u88 88),(R Z5733 u102 102),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R u71 Z322 71),Z4289,Z6654,(R u71 Z322 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z4968 u93 93) u102 102),(R Z7558 u82 82),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2222 108),(R Z5480 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3318,Z5829,Z3318,Z3318⟩⟩,⟨⟨(R Z491 u106 106),(R Z4510 u127 127),(R (R Z6799 u68 68) u82 82),(R Z491 u106 106)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5205,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z5565 u93 93) u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3501,Z6032,Z3501,Z3501⟩⟩,⟨⟨Z683,(R Z4716 u124 124),(R Z6950 u82 82),Z683⟩,⟨Z1815,Z5299,Z1815,Z1815⟩,⟨(R u116 (R u84 Z2708 84) 116),Z5639,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3696,Z6216,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4012 u106 106),Z6464,(R u1 Z45 1)⟩,⟨(R Z1070 u93 93),(R Z4862 u106 106),Z7273,(R Z1070 u93 93)⟩,⟨Z2052,(R (R Z5420 u93 93) u102 102),Z2052,Z2052⟩,⟨(R u121 Z2959 121),(R (R Z5750 u102 102) u124 124),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4347,(R (R Z6718 u68 68) u83 83),(R u7 Z343 7)⟩,⟨(R Z1366 u28 28),Z4988,Z7659,(R Z1366 u28 28)⟩,⟨(R (R u108 Z2293 108) u124 124),(R Z5502 u127 127),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨Z3341,(R Z5858 u124 124),Z3341,Z3341⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4547 u102 102) u124 124),(R (R Z6836 u68 68) u88 88),(R Z541 u79 79)⟩,⟨(R u1 Z1668 1),(R Z5227 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),(R (R Z5583 u93 93) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,Z6076,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z719 7),Z4746,Z7050,(R u7 Z719 7)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5317 u106 106),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2761,(R Z5656 u102 102),Z2761,Z2761⟩,⟨Z3775,Z6272,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4082 u106 106),(R Z6514 u88 88),(R Z164 u20 20)⟩,⟨(R Z1127 u82 82),(R Z4900 u127 127),(R Z7404 u82 82),(R Z1127 u82 82)⟩,⟨(R u57 Z2086 57),Z5436,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z5769 u106 106),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4392 u93 93),(R Z6742 u68 68),(R u65 Z415 65)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5014 u106 106),Z7775,(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2346 u110 110),(R Z5518 u93 93),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3386,(R Z5956 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4582 u106 106) u124 124),(R Z6868 u68 68),(R u92 Z578 92)⟩,⟨Z1715,(R Z5247 u102 102),Z1715,Z1715⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5602 u102 102),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3610,(R Z6126 u88 88),Z3610,Z3610⟩⟩,⟨⟨Z784,(R Z4789 u106 106),Z7140,Z784⟩,⟨(R Z1918 u102 102),Z5340,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2828,(R Z5679 u127 127),Z2828,Z2828⟩,⟨Z3824,Z6326,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R Z6378 u82 82),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4820 u93 93),Z7194,(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),(R Z5369 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2876 u127 127),(R Z5720 u102 102),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4249 u127 127),Z6618,(R Z295 u102 102)⟩,⟨(R u57 Z1250 57),(R Z4950 u124 124),Z7469,(R u57 Z1250 57)⟩,⟨Z2204,(R Z5464 u106 106),Z2204,Z2204⟩,⟨(R u126 Z3208 126),Z5798,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z459,Z4459,(R (R Z6782 u68 68) u88 88),Z459⟩,⟨Z1559,(R Z5053 u127 127),Z1559,Z1559⟩,⟨Z2418,(R (R Z5546 u93 93) u106 106),Z2418,Z2418⟩,⟨Z3449,(R Z6000 u68 68),Z3449,Z3449⟩⟩,⟨⟨Z653,(R Z4666 u124 124),(R Z6903 u82 82),Z653⟩,⟨Z1779,(R (R Z5276 u106 106) u127 127),Z1779,Z1779⟩,⟨(R u116 Z2644 116),Z5626,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3656,(R Z6184 u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3967 u124 124),(R Z6424 u83 83),(R u65 Z33 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z4848 u127 127),(R Z7241 u88 88),(R (R Z940 u20 20) u23 23)⟩,⟨Z2024,Z5393,Z2024,Z2024⟩,⟨(R u57 Z2947 57),(R (R Z5737 u102 102) u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4317,Z6670,(R u71 Z329 71)⟩,⟨(R u92 Z1315 92),(R Z4973 u93 93),(R Z7598 u83 83),(R u92 Z1315 92)⟩,⟨Z2226,(R Z5487 u127 127),Z2226,Z2226⟩,⟨Z3322,(R Z5834 u127 127),Z3322,Z3322⟩⟩,⟨⟨Z497,(R Z4518 u102 102),(R (R Z6811 u68 68) u83 83),Z497⟩,⟨Z1614,Z5209,Z1614,Z1614⟩,⟨(R u46 Z2469 46),(R (R Z5570 u93 93) u124 124),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3517,Z6044,Z3517,Z3517⟩⟩,⟨⟨Z692,(R Z4721 u124 124),(R Z6983 u88 88),Z692⟩,⟨Z1819,Z5303,Z1819,Z1819⟩,⟨Z2735,Z5643,Z2735,Z2735⟩,⟨Z3713,Z6232,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4025,Z6476,(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1075 u93 93),(R (R Z4866 u106 106) u124 124),Z7299,(R Z1075 u93 93)⟩,⟨Z2056,(R Z5424 u93 93),Z2056,Z2056⟩,⟨(R u121 Z2963 121),(R Z5756 u106 106),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4355,(R Z6724 u68 68),(R u71 Z369 71)⟩,⟨(R u92 Z1374 92),(R Z4992 u106 106),(R Z7697 u88 88),(R u92 Z1374 92)⟩,⟨(R u46 Z2299 46),(R Z5506 u124 124),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3355,(R (R Z5862 u124 124) u127 127),Z3355,Z3355⟩⟩,⟨⟨Z546,(R Z4555 u106 106),(R Z6850 u68 68),Z546⟩,⟨(R u65 Z1689 65),(R Z5232 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),(R Z5587 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3570,Z6092,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),Z4768,Z7074,(R u7 Z725 7)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5325 u124 124),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2770,(R Z5660 u102 102),Z2770,Z2770⟩,⟨Z3783,(R Z6294 u82 82),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4193,(R Z6530 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z4921,(R Z7417 u83 83),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z5440,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3060 121),(R (R Z5773 u106 106) u127 127),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4406 u93 93),(R Z6748 u68 68),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5018 u106 106),Z7782,(R (R Z1469 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5522 u93 93) u106 106),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3415,(R Z5964 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),Z4602,(R Z6882 u68 68),(R u108 (R u92 Z588 92) 108)⟩,⟨Z1726,(R Z5257 u127 127),Z1726,Z1726⟩,⟨(R u116 Z2587 116),(R (R Z5606 u102 102) u124 124),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3615,Z6138,Z3615,Z3615⟩⟩,⟨⟨Z800,Z4796,Z7152,Z800⟩,⟨(R Z1922 u102 102),Z5346,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2837,(R Z5696 u124 124),Z2837,Z2837⟩,⟨Z3828,Z6338,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R Z6390 u82 82),(R u1 Z18 1)⟩,⟨Z871,(R (R Z4825 u93 93) u127 127),Z7201,Z871⟩,⟨(R u7 Z1996 7),(R Z5373 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5725 u102 102),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4269 u102 102),Z6630,(R u7 Z304 7)⟩,⟨(R u121 Z1265 121),(R Z4955 u102 102),(R Z7531 u82 82),(R u121 Z1265 121)⟩,⟨(R Z2210 u44 44),(R Z5468 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z5814 u124 124),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z472,(R Z4475 u106 106),(R Z6787 u68 68),Z472⟩,⟨Z1566,(R Z5194 u93 93),Z1566,Z1566⟩,⟨Z2427,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2427,Z2427⟩,⟨Z3472,(R Z6008 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u46 Z659 46),Z4693,Z6910,(R u46 Z659 46)⟩,⟨Z1789,Z5287,Z1789,Z1789⟩,⟨Z2656,(R Z5630 u124 124),Z2656,Z2656⟩,⟨Z3665,(R Z6192 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3986,(R Z6432 u83 83),(R u1 Z37 1)⟩,⟨Z1032,(R Z4853 u102 102),Z7260,Z1032⟩,⟨Z2035,Z5405,Z2035,Z2035⟩,⟨(R u121 Z2951 121),(R (R Z5742 u102 102) u127 127),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4326 u102 102),Z6688,(R u7 Z335 7)⟩,⟨Z1341,(R (R Z4978 u93 93) u127 127),(R Z7607 u83 83),Z1341⟩,⟨Z2241,(R Z5493 u127 127),Z2241,Z2241⟩,⟨Z3326,Z5839,Z3326,Z3326⟩⟩,⟨⟨Z512,(R Z4529 u102 102),(R (R Z6818 u68 68) u88 88),Z512⟩,⟨(R u92 Z1633 92),Z5218,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2489,(R Z5574 u93 93),Z2489,Z2489⟩,⟨Z3524,(R Z6052 u83 83),Z3524,Z3524⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4732 u124 124) u127 127),Z7009,(R Z702 u110 110)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5307,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5647,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3742,(R Z6242 u83 83),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4042 u124 124),(R Z6498 u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z4889,(R Z7329 u83 83),Z1082⟩,⟨Z2074,(R Z5428 u93 93),Z2074,Z2074⟩,⟨(R u57 Z3019 57),(R Z5761 u106 106),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4377 u93 93) u102 102),(R Z6732 u68 68),(R u1 Z392 1)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5005 u102 102),(R Z7705 u88 88),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2308,(R (R Z5510 u93 93) u102 102),Z2308,Z2308⟩,⟨Z3373,(R Z5866 u124 124),Z3373,Z3373⟩⟩,⟨⟨Z557,(R Z4565 u106 106),(R Z6856 u68 68),Z557⟩,⟨(R u65 Z1698 65),(R Z5236 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z5591,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,Z6104,Z3579,Z3579⟩⟩,⟨⟨Z770,Z4772,(R Z7090 u82 82),Z770⟩,⟨Z1879,(R (R Z5330 u93 93) u106 106),Z1879,Z1879⟩,⟨(R u126 Z2807 126),(R Z5664 u106 106),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3789,Z6302,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4214 u106 106),Z6574,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1198,Z4929,(R Z7435 u88 88),Z1198⟩,⟨(R u121 Z2121 121),(R Z5444 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5777 u106 106) u124 124),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R Z4411 u93 93),(R (R Z6753 u68 68) u88 88),Z436⟩,⟨(R Z1473 u61 61),Z5029,Z7800,(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3425,(R Z5972 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z609,(R Z4618 u127 127),(R Z6887 u82 82),Z609⟩,⟨Z1741,(R Z5263 u102 102),Z1741,Z1741⟩,⟨Z2613,(R Z5610 u106 106),Z2613,Z2613⟩,⟨Z3620,Z6150,Z3620,Z3620⟩⟩,⟨⟨(R Z805 u79 79),Z4800,Z7166,(R Z805 u79 79)⟩,⟨Z1928,(R Z5351 u127 127),Z1928,Z1928⟩,⟨(R Z2849 u23 23),(R Z5704 u127 127),(R Z2849 u23 23),(R Z2849 u23 23)⟩,⟨Z3835,(R (R Z6350 u82 82) u83 83),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3915,(R Z6402 u83 83),(R u65 Z22 65)⟩,⟨Z884,Z4831,(R Z7212 u82 82),Z884⟩,⟨(R u71 Z2012 71),(R Z5377 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2909 116),(R Z5729 u102 102),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4275 u106 106),Z6642,(R (R u7 Z317 7) u23 23)⟩,⟨(R u121 Z1277 121),Z4962,(R Z7541 u82 82),(R u121 Z1277 121)⟩,⟨(R u108 Z2217 108),(R (R Z5472 u106 106) u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3305 126),Z5824,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z487,Z4494,(R (R Z6794 u68 68) u82 82),Z487⟩,⟨(R Z1579 u23 23),(R Z5198 u106 106),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2438,(R Z5560 u93 93),Z2438,Z2438⟩,⟨Z3493,(R Z6020 u68 68),Z3493,Z3493⟩⟩,⟨⟨(R u46 Z670 46),(R Z4702 u124 124),Z6924,(R u46 Z670 46)⟩,⟨Z1805,(R Z5291 u127 127),Z1805,Z1805⟩,⟨(R u116 Z2698 116),Z5635,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3689,Z6206,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4002,(R Z6448 u83 83),(R u1 Z41 1)⟩,⟨(R Z1047 u23 23),(R (R Z4857 u102 102) u124 124),Z7267,(R Z1047 u23 23)⟩,⟨Z2044,(R Z5415 u124 124),Z2044,Z2044⟩,⟨(R u121 Z2955 121),(R (R Z5746 u102 102) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4338,(R Z6714 u68 68),(R u7 Z339 7)⟩,⟨(R Z1362 u28 28),Z4983,(R Z7615 u83 83),(R Z1362 u28 28)⟩,⟨(R u108 Z2286 108),(R Z5498 u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3333,(R Z5850 u124 124),Z3333,Z3333⟩⟩,⟨⟨Z519,(R Z4541 u102 102),(R (R Z6831 u68 68) u88 88),Z519⟩,⟨(R Z1656 u88 88),(R Z5222 u93 93),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2500,(R Z5578 u93 93),Z2500,Z2500⟩,⟨Z3547,Z6066,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),(R Z4740 u102 102),(R Z7042 u88 88),(R u7 Z710 7)⟩,⟨(R u108 Z1846 108),(R Z5311 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2749,(R Z5651 u127 127),Z2749,Z2749⟩,⟨Z3754,(R Z6252 u88 88),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z156,Z4060,(R Z6506 u88 88),Z156⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4893 u127 127),Z7372,(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2079 u102 102),(R Z5432 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z3029 57),(R Z5765 u106 106),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4382 u93 93) u106 106),(R (R Z6737 u68 68) u88 88),(R u1 Z401 1)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5009 u102 102),(R Z7713 u88 88),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2339,(R Z5514 u93 93),Z2339,Z2339⟩,⟨Z3380,(R Z5870 u127 127),Z3380,Z3380⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4574 u106 106),(R Z6862 u68 68),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1704 65),Z5243,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),(R (R Z5598 u102 102) u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,(R Z6114 u82 82),Z3594,Z3594⟩⟩,⟨⟨Z779,Z4781,(R Z7120 u88 88),Z779⟩,⟨Z1894,(R Z5335 u93 93),Z1894,Z1894⟩,⟨(R Z2821 u102 102),(R Z5668 u106 106),(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3806,Z6316,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z268,Z4225,Z6584,Z268⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z4936 u127 127),Z7454,(R (R Z1205 u20 20) u23 23)⟩,⟨(R u121 Z2128 121),(R Z5456 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3195 126),(R (R Z5781 u106 106) u124 124),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z444,(R Z4430 u106 106),(R Z6761 u68 68),Z444⟩,⟨(R u126 Z1544 126),Z5036,Z7822,(R u126 Z1544 126)⟩,⟨(R u46 Z2370 46),(R (R Z5537 u93 93) u102 102),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3432,(R (R Z5980 u68 68) u83 83),Z3432,Z3432⟩⟩,⟨⟨Z623,(R Z4646 u127 127),Z6892,Z623⟩,⟨(R Z1761 u102 102),(R (R Z5267 u102 102) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2631,(R Z5614 u106 106),Z2631,Z2631⟩,⟨Z3642,Z6166,Z3642,Z3642⟩⟩,⟨⟨Z811,Z4810,Z7181,Z811⟩,⟨Z1937,Z5357,Z1937,Z1937⟩,⟨Z2854,(R (R Z5710 u102 102) u106 106),Z2854,Z2854⟩,⟨Z3860,(R (R Z6358 u82 82) u88 88),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40414 ok40414)
