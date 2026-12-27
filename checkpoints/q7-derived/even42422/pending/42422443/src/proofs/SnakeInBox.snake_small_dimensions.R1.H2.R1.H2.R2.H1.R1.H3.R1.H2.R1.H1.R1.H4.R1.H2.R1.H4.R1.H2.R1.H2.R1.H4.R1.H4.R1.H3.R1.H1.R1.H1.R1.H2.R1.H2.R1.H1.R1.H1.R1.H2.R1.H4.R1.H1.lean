import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s41455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 1062937480238071840) (lf 57349)) (node (lf 123705863954577) (lf 1144050654458658936) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723570860077) (lf 1080980471687053376) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676933) (lf 8117206978352254140424) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205152082650513412) (lf 3514795) (lf 15838740588) (lf 9740205152082650513412)) (node (lf 15503581351) (lf 8486285986010308657180) (lf 15503581351) (lf 15503581351)) (node (lf 35738221944865) (lf 1112510063367127048) (lf 35738221944865) (lf 35738221944865)) (node (lf 8855504637150434525356) (lf 639588121490604044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403111059) (lf 15032975371) (lf 10403111059) (lf 10403111059)) (node (lf 11142112670088899641358) (lf 9150611968144450551838) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1695823) (lf 98416626106394) (lf 1695823) (lf 1695823)) (node (lf 16980549813) (lf 6936669404126758780942) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569883) (lf 131952939237420) (lf 51131384569883) (lf 51131384569883)) (node (lf 846777897163571364) (lf 1144008871808401452) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16846135515) (lf 15972810803) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711704186634747966) (lf 7231862351899992031258) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1204357) (lf 3522871) (lf 7231916400593078714404) (lf 1204357)) (node (lf 8265006124671624741008) (lf 6862963498122637312024) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557187765) (lf 138553498501192) (lf 106115557187765) (lf 106115557187765)) (node (lf 1958119) (lf 8707583853505326350344) (lf 1958119) (lf 1958119))) (node (node (lf 122891) (lf 3309933) (lf 990899676335702084) (lf 122891)) (node (lf 97318121824393) (lf 864776895194464284) (lf 97318121824393) (lf 97318121824393)) (node (lf 869299194305118384) (lf 12013633548) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140203773452463) (lf 720652911562194956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080579607) (lf 756690508969213980) (lf 2080579607) (lf 2080579607)) (node (lf 26941189365801) (lf 7084360464600666636328) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 1112492472791433248) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583224) (lf 720654014295048206) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 121508719730843) (lf 864790094165835828) (lf 121508719730843) (lf 121508719730843)) (node (lf 1466519) (lf 1117024660526923820) (lf 1466519) (lf 1466519)) (node (lf 139103322218709) (lf 1062946277069520944) (lf 139103322218709) (lf 139103322218709)) (node (lf 3252619) (lf 8707655920994969059354) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 8707854084876131860516) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 1135039057694261272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905906333) (lf 1135032465456332900) (lf 139100905906333) (lf 139100905906333)) (node (lf 131956832239784) (lf 130851011411976) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 7527046286980976582794) (lf 3424633) (lf 1071977666184069212) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 1026943870812586012) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276964839556) (lf 1071933685114978316) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 811091) (lf 107761535320076) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 756691608480841758) (lf 10805780631) (lf 10805780631)) (node (lf 132503030849681) (lf 1144046258022760488) (lf 132503030849681) (lf 132503030849681)) (node (lf 121510330785989) (lf 846766897885577252) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114816731) (lf 130851414065166) (lf 17114816731) (lf 17114816731))) (node (node (lf 2080595983) (lf 131954281414720) (lf 2080595983) (lf 2080595983)) (node (lf 8120639513) (lf 1135030263077634094) (lf 8120639513) (lf 8120639513)) (node (lf 1576329144852660254) (lf 135804450734160) (lf 1576329144852660254) (lf 1576329144852660254)) (node (lf 3211535) (lf 1062934183045595162) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 129754989428796) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 9297915703657241051164) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341855) (lf 806221308240166920) (lf 8523341855) (lf 8523341855)) (node (lf 59930565189677) (lf 8781641045777941495816) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 97316511015053) (lf 85771570872331) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915460010125) (lf 9297915704756752678942) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794253) (lf 720660606197432346) (lf 1794253) (lf 1794253)) (node (lf 1859763) (lf 8117450174931155845132) (lf 1859763) (lf 1859763))) (node (node (lf 120407194820755) (lf 954855489643642920) (lf 120407194820755) (lf 120407194820755)) (node (lf 434227) (lf 7822257251347178405932) (lf 434227) (lf 434227)) (node (lf 16711950549) (lf 12617932860) (lf 16711950549) (lf 16711950549)) (node (lf 139105067180253) (lf 1071934784022380558) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1318945) (lf 131955757809750) (lf 1318945) (lf 1318945)) (node (lf 138001528627387) (lf 131956429193268) (lf 138001528627387) (lf 138001528627387)) (node (lf 59930162520133) (lf 5682227753418909384712) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244315) (lf 130852622024736) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548869) (lf 3359023) (lf 8781641058972081029152) (lf 548869)) (node (lf 123705863938201) (lf 6346382606463792283672) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311925) (lf 1117015865776078912) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369543845) (lf 6051225685288554807304) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325703) (lf 3457381) (lf 8117450194722365145136) (lf 92919001325703)) (node (lf 26940786663433) (lf 9371729701549977747484) (lf 26940786663433) (lf 26940786663433)) (node (lf 70922862534689) (lf 74775381041160) (lf 70922862534689) (lf 70922862534689)) (node (lf 1957999) (lf 6936669403027247153164) (lf 1957999) (lf 1957999))) (node (node (lf 1946361875) (lf 16107962435) (lf 1946361875) (lf 1946361875)) (node (lf 105015240155279) (lf 9372080983420424912926) (lf 105015240155279) (lf 105015240155279)) (node (lf 909391) (lf 1071955127940530202) (lf 909391) (lf 909391)) (node (lf 9298276040562678857908) (lf 8707556835206096961550) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537319477261) (lf 810743600102408238) (lf 33537319477261) (lf 33537319477261)) (node (lf 1098981675319574692) (lf 9150539918246993887276) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1126020867820241050) (lf 1466496) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 140204511772862) (lf 8781388854094412939290) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 1335431) (lf 3473723) (lf 8781442902787499622436) (lf 1335431)) (node (lf 15235063971) (lf 1080958478769815576) (lf 15235063971) (lf 15235063971)) (node (lf 103916399665309) (lf 139654083887176) (lf 103916399665309) (lf 103916399665309)) (node (lf 16175128805) (lf 6936714436824497684488) (lf 16175128805) (lf 16175128805))) (node (node (lf 1269899) (lf 3260783) (lf 8707854102468317904964) (lf 1269899)) (node (lf 97318121808009) (lf 1080969474154692636) (lf 97318121808009) (lf 97318121808009)) (node (lf 869298094524989600) (lf 846753699786547212) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9372026984762365821102) (lf 720652914783420428) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893319) (lf 837755302262030364) (lf 10268893319) (lf 10268893319)) (node (lf 11215908654132681343016) (lf 1008911880922071080) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698602707) (lf 990879885126164512) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 7231862345302922264590) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730829) (lf 1026919680751468596) (lf 121508719730829) (lf 121508719730829)) (node (lf 1368215) (lf 9372062976718496792620) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 990895284127760444) (lf 139103053717661) (lf 139103053717661)) (node (lf 3178761) (lf 8781496940485470027802) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 1062939680603734052) (lf 9463472261)) (node (lf 125905424130211) (lf 1008893188418813980) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401632412) (lf 1135043460572610680) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1925227) (lf 8117360100739585015816) (lf 1925227) (lf 1925227))) (node (node (lf 9961593097067773902854) (lf 3187075) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 59926672416781) (lf 1144037461124431900) (lf 59926672416781) (lf 59926672416781)) (node (lf 15436791942) (lf 1112473779885522958) (lf 15436791942) (lf 15436791942)) (node (lf 2023669) (lf 130851279847436) (lf 2023669) (lf 2023669))) (node (node (lf 12416458905) (lf 864777999537930270) (lf 12416458905) (lf 12416458905)) (node (lf 132504104607917) (lf 9297942734051098345516) (lf 132504104607917) (lf 132504104607917)) (node (lf 134705007206597) (lf 90167940087844) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372081034554964132026) (lf 8117360104038119899150) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521357615247) (lf 15033565256) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622837) (lf 7084387492795500675124) (lf 16711622837) (lf 16711622837)) (node (lf 15101296800) (lf 135805524607056) (lf 15101296800) (lf 15101296800)) (node (lf 3326223) (lf 7231862355198526914592) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 120959433146436) (lf 11208302727)) (node (lf 8412526040113757855876) (lf 7084324429206577840156) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114341567) (lf 806234502379896840) (lf 17114341567) (lf 17114341567)) (node (lf 1639370194860933164) (lf 1071931486695702536) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 88520417976457) (lf 92368640958504) (lf 88520417976457) (lf 88520417976457)) (node (lf 846773498580074636) (lf 7822194193255813709854) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925327) (lf 10335182874) (lf 1925327) (lf 1925327)) (node (lf 8389599349) (lf 1062926485121794060) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618171440365453450) (lf 1116985076229275688) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1482931) (lf 9297996777246626889772) (lf 1482931) (lf 1482931)) (node (lf 136354475983060) (lf 16577495108) (lf 136354475983060) (lf 136354475983060)) (node (lf 139104664527037) (lf 990869991937769486) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 35736342732825) (lf 136354475409528) (lf 35736342732825) (lf 35736342732825)) (node (lf 1126004373065261234) (lf 1135039059573309492) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 13134604257418382426180) (lf 6936606350433440595976) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178785) (lf 8117360113933724549152) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548871) (lf 3244337) (lf 96768029491236) (lf 548871)) (node (lf 106113677861009) (lf 1080949682676662296) (lf 106113677861009) (lf 106113677861009)) (node (lf 33538661785629) (lf 1117024661869101120) (lf 33538661785629) (lf 33538661785629)) (node (lf 134705543946405) (lf 8707556831907562078216) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 92919001391241) (lf 3424615) (lf 1062946276331094064) (lf 92919001391241)) (node (lf 10920724719606218145828) (lf 1080962877084827676) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691421873) (lf 1112467182681440268) (lf 106115691421873) (lf 106115691421873)) (node (lf 13503516619794991923246) (lf 8707556834106585333772) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5704491033) (lf 139654083887171) (lf 5704491033) (lf 5704491033)) (node (lf 131404458745999) (lf 7822194198753371848744) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695887) (lf 738678307805233184) (lf 1695887) (lf 1695887)) (node (lf 974935) (lf 87970459942926) (lf 974935) (lf 974935))) (node (node (lf 6241361933) (lf 963865987433283630) (lf 6241361933) (lf 6241361933)) (node (lf 93696104730989123072213014) (lf 9150548925446248644652) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846287716436) (lf 98418102501424) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 70927023808577) (lf 10335420442) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 729663413244969092) (lf 3350935) (lf 8117450188125295378468) (lf 729663413244969092)) (node (lf 55528088969251) (lf 1008911879848329240) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557138589) (lf 9298185950421209350228) (lf 106115557138589) (lf 106115557138589)) (node (lf 16175128745) (lf 8781388844198808289288) (lf 16175128745) (lf 16175128745))) (node (node (lf 1206988891270258698) (lf 3482023) (lf 1071964472044535876) (lf 1206988891270258698)) (node (lf 11342749833) (lf 123155771883548) (lf 11342749833) (lf 11342749833)) (node (lf 11953868501719538221060) (lf 135799081926668) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132507192107185) (lf 7231862344203410636812) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429708439) (lf 963856091828633628) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526761) (lf 1026943871617892392) (lf 97318524526761) (lf 97318524526761)) (node (lf 51132995625029) (lf 87969520574496) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523833451) (lf 8781388847497343172622) (lf 8523833451) (lf 8523833451))) (node (node (lf 990895282651873420) (lf 864793392700719162) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1515577) (lf 1008911881324724270) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811278492) (lf 107764152664132) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3326217) (lf 8781532969282489057306) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 11811815472) (lf 13221601413)) (node (lf 125905692598437) (lf 6346436651858344083484) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592315) (lf 9298276031209849946212) (lf 4362592315) (lf 4362592315)) (node (lf 16040960235) (lf 8781496930589865377800) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124972175) (lf 3416479) (lf 113810124972175) (lf 113810124972175)) (node (lf 59927477723149) (lf 9371972895929856196636) (lf 59927477723149) (lf 59927477723149)) (node (lf 1477224663142137864) (lf 9529876494) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2007219) (lf 8117360102938608271372) (lf 2007219) (lf 2007219))) (node (node (lf 32437673631771) (lf 1116979578671136798) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607889) (lf 1008905284120641580) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761491) (lf 1071955128611618852) (lf 1761491) (lf 1761491)) (node (lf 70926889492573) (lf 8117414147233648443406) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 87421577519247) (lf 139647641436232) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416524441) (lf 864790089333997620) (lf 12416524441) (lf 12416524441)) (node (lf 7181492323) (lf 12013535312) (lf 7181492323) (lf 7181492323)) (node (lf 3277077) (lf 8781388857392947822624) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1171591) (lf 3277149) (lf 14764703824) (lf 1171591)) (node (lf 6912548903) (lf 1080958479038251036) (lf 6912548903) (lf 6912548903)) (node (lf 12819226783) (lf 16577003528) (lf 12819226783) (lf 12819226783)) (node (lf 139104127639781) (lf 78074720927756) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 720655664502898824) (lf 16107307075) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1062952877763625100) (lf 9297933719155262193694) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053962173398220938) (lf 806241100657721370) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 8389566565) (lf 8781641047976964751372) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236557) (lf 810742500590780460) (lf 18143888236557) (lf 18143888236557)) (node (lf 1482805) (lf 1008911881190506540) (lf 1482805) (lf 1482805)) (node (lf 136354475966616) (lf 2023504) (lf 136354475966616) (lf 136354475966616)) (node (lf 1139548161054703804) (lf 6493974574551758274586) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1297071879269629976) (lf 1117018061578109028) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 35738222026805) (lf 9298023806540972556346) (lf 35738222026805) (lf 35738222026805)) (node (lf 13134604257418382180388) (lf 8781280757807751200776) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3326241) (lf 8117414157129253093408) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548899) (lf 3359031) (lf 120957285662756) (lf 548899)) (node (lf 7084274890716363292816) (lf 6346436649659320827928) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 95507501207548606221221916) (lf 131955623100488) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13208400242012121219110) (lf 6493974564656153624584) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 756688309476966532) (lf 3178861) (lf 8781713125362212110384) (lf 756688309476966532)) (node (lf 10920724719606218129416) (lf 1080966175619760156) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 106115557171361) (lf 738667308125552652) (lf 106115557171361) (lf 106115557171361)) (node (lf 132507192090799) (lf 87970325725196) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981046451145162756) (lf 83572547977240) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1071961176731410574) (lf 1080958479843557416) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 184723389923400) (lf 16577200160) (lf 184723389923400) (lf 184723389923400)) (node (lf 2023639) (lf 720654011073822734) (lf 2023639) (lf 2023639))) (node (node (lf 103914654638235) (lf 1116988374764159022) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515671) (lf 1144037462198173740) (lf 1515671) (lf 1515671)) (node (lf 1567320846287667228) (lf 990888683031461936) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1729453183866961984) (lf 6936768489915630878746) (lf 1729453183866961984) (lf 1729453183866961984)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 990882084149657636) (lf 2483101701)) (node (lf 55528894308389) (lf 131956428963864) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472861) (lf 131956429471830) (lf 139101174472861) (lf 139101174472861)) (node (lf 16711983273) (lf 107761266884616) (lf 16711983273) (lf 16711983273))) (node (node (lf 95118293049477) (lf 3539315) (lf 1071986461069115472) (lf 95118293049477)) (node (lf 12416524425) (lf 1008922875233206300) (lf 12416524425) (lf 12416524425)) (node (lf 125358554316997) (lf 1062947927746248716) (lf 125358554316997) (lf 125358554316997)) (node (lf 958563) (lf 8781388846397831544844) (lf 958563) (lf 958563))) (node (node (lf 3825475609) (lf 131951865495580) (lf 3825475609) (lf 3825475609)) (node (lf 106114751783081) (lf 1144037461929738280) (lf 106114751783081) (lf 106114751783081)) (node (lf 7852433477) (lf 806241101328810020) (lf 7852433477) (lf 7852433477)) (node (lf 16980599019) (lf 107761669537806) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214846491) (lf 1116994971833925690) (lf 2214846491) (lf 2214846491)) (node (lf 4362543129) (lf 9298113871936450363438) (lf 4362543129) (lf 4362543129)) (node (lf 8523571231) (lf 107764153057348) (lf 8523571231) (lf 8523571231)) (node (lf 3260685) (lf 84670985928730) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 11812208688) (lf 1006706695)) (node (lf 99517413499013) (lf 1008898685977034780) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228341791) (lf 135800021213210) (lf 4228341791) (lf 4228341791)) (node (lf 16846282987) (lf 1062924286098538504) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842271574581174410) (lf 3441023) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 130304007577765) (lf 9298275991627431346204) (lf 130304007577765) (lf 130304007577765)) (node (lf 745539) (lf 98415820800014) (lf 745539) (lf 745539)) (node (lf 2056419) (lf 8117414146134136815628) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957989897477251082) (lf 810740301567524904) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8855301943827497320592) (lf 9297969755648862617644) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430150809) (lf 90168544387108) (lf 14430150809) (lf 14430150809)) (node (lf 114852675792889672658419804) (lf 8781532962685419290638) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 855771900802187414) (lf 1135023663994601556) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11585104751533025091634) (lf 9371810779537410097204) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15504007331) (lf 120954869743667) (lf 15504007331) (lf 15504007331)) (node (lf 3424537) (lf 107762877497376) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666164743) (lf 3211615) (lf 129757136912476) (lf 22541666164743)) (node (lf 15503532199) (lf 6862972507520915324956) (lf 15503532199) (lf 15503532199)) (node (lf 1581121) (lf 846751504722788360) (lf 1581121) (lf 1581121)) (node (lf 139104396091565) (lf 639588118269378572) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 792721505079361672) (lf 123155772432412) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 34637904994319) (lf 1080969474288910366) (lf 34637904994319) (lf 34637904994319)) (node (lf 15906611405) (lf 846761400327438362) (lf 15906611405) (lf 15906611405)) (node (lf 16980582645) (lf 1071933685718958092) (lf 16980582645) (lf 16980582645))) (node (node (lf 4093878299) (lf 954857688666898476) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447589) (lf 9371810775139363586092) (lf 103916265447589) (lf 103916265447589)) (node (lf 745555) (lf 16577691740) (lf 745555) (lf 745555)) (node (lf 1139544861982818492) (lf 8707583863400931000346) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 123705863954589) (lf 136355549151352) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064504365) (lf 1117024661466447930) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307497681093) (lf 6051171642093026263048) (lf 130307497681093) (lf 130307497681093)) (node (lf 3309861) (lf 8707745996286051516448) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3506473) (lf 1071944679627030560) (lf 90117)) (node (lf 123708011454623) (lf 1144052853481914492) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723570860061) (lf 9371900858127027437632) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906676901) (lf 8707502788712033533960) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205152083657170950) (lf 3375461) (lf 15972958318) (lf 9740205152083657170950)) (node (lf 8486285992611741450374) (lf 1080959578549895196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 70922862567473) (lf 1062947927477813256) (lf 70922862567473) (lf 70922862567473)) (node (lf 9298240007368015970476) (lf 5903651734897633214476) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161207443) (lf 16106717195) (lf 14161207443) (lf 14161207443)) (node (lf 11142328850567662002214) (lf 9298185920734395400222) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 663631) (lf 135800021450778) (lf 663631) (lf 663631)) (node (lf 16443547861) (lf 7231817309306648477710) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214830093) (lf 1116987275252531244) (lf 2214830093) (lf 2214830093)) (node (lf 9002857885867424759972) (lf 7896161321232462676012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853147) (lf 15973376110) (lf 14832853147) (lf 14832853147)) (node (lf 140204578824383) (lf 738675006653104154) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1335429) (lf 3359035) (lf 792723699739787300) (lf 1335429)) (node (lf 8265006124671490523280) (lf 7084324427007554584600) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557187757) (lf 139653010145352) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911015) (lf 8781370829800298774536) (lf 16040911015) (lf 16040911015))) (node (node (lf 221195) (lf 3342701) (lf 1062957271447371844) (lf 221195)) (node (lf 11879653543) (lf 7822284264148849655836) (lf 11879653543) (lf 11879653543)) (node (lf 869299194305118368) (lf 9396215820) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9372026984762366017742) (lf 8117288045344570212364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5838725143) (lf 774704907478728732) (lf 5838725143) (lf 5838725143)) (node (lf 35737416622125) (lf 9297969753449839362088) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 1112496870838009888) (lf 14430150867) (lf 14430150867)) (node (lf 1693423836756623416) (lf 90169483231246) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 103914654638221) (lf 98965710766132) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564839) (lf 1135039059036438572) (lf 1564839) (lf 1564839)) (node (lf 123709890928797) (lf 1112519961656279088) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326211) (lf 8781442897289941483546) (lf 3326211) (lf 3326211)))) (node (node (node (lf 303109) (lf 3342661) (lf 8781641061171104284708) (lf 303109)) (node (lf 88255274414894044026257412) (lf 1144046256949018648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7084401006900703232156) (lf 136355549806712) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136354878750888) (lf 9127854088) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 1071986462277091436) (lf 7527046286980775231620)) (node (lf 59926672416805) (lf 131956428996636) (lf 59926672416805) (lf 59926672416805)) (node (lf 15436792014) (lf 1112519959240359948) (lf 15436792014) (lf 15436792014)) (node (lf 811059) (lf 9395896332) (lf 811059) (lf 811059))) (node (node (lf 10268893321) (lf 774706006990356510) (lf 10268893321) (lf 10268893321)) (node (lf 106114751766697) (lf 9298275998224501112872) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804037) (lf 882803944261713956) (lf 14832804037) (lf 14832804037)) (node (lf 17114816699) (lf 9530507278) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080563215) (lf 1116998270368809024) (lf 2080563215) (lf 2080563215)) (node (lf 12953526453) (lf 9298185929530488422446) (lf 12953526453) (lf 12953526453)) (node (lf 1576329144584224798) (lf 129749620490291) (lf 1576329144584224798) (lf 1576329144584224798)) (node (lf 3244303) (lf 1071941382300352538) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9666265043505212620807) (lf 3424597) (lf 130854501072956) (lf 9666265043505212620807)) (node (lf 8412490009117514285188) (lf 9371702679952213475356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575611) (lf 1112466082901360648) (lf 12953575611) (lf 12953575611)) (node (lf 68726792478765) (lf 990866693402886152) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 88520417992841) (lf 85771571191836) (lf 88520417992841) (lf 88520417992841)) (node (lf 130304812884133) (lf 9371702681051725103134) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925325) (lf 806232304564568090) (lf 1925325) (lf 1925325)) (node (lf 1728691) (lf 8707745985290935238668) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 123156577779752) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 483379) (lf 1008908582655574060) (lf 483379) (lf 483379)) (node (lf 15101239449) (lf 12617441340) (lf 15101239449) (lf 15101239449)) (node (lf 139105067180221) (lf 78073916162062) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 18144022470681) (lf 125359359131748) (lf 18144022470681) (lf 18144022470681)) (node (lf 138001394393243) (lf 1135030263480287284) (lf 138001394393243) (lf 138001394393243)) (node (lf 64328745918533) (lf 5903588682303826657288) (lf 64328745918533) (lf 64328745918533)) (node (lf 3277083) (lf 10738466848) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 90119) (lf 3457327) (lf 8781713116566119088160) (lf 90119)) (node (lf 106113677893777) (lf 6641530511643681980440) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738221912093) (lf 1135030264285593664) (lf 35738221912093) (lf 35738221912093)) (node (lf 134706081079493) (lf 84671522357256) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 84122371432581) (lf 3506533) (lf 8707746005082144538672) (lf 84122371432581)) (node (lf 31339370061861) (lf 6862999529118679597084) (lf 31339370061861) (lf 31339370061861)) (node (lf 70922862469153) (lf 98415418540040) (lf 70922862469153) (lf 70922862469153)) (node (lf 69826438324271) (lf 7231817308207136849932) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5704458259) (lf 139653010145347) (lf 5704458259) (lf 5704458259)) (node (lf 131404458762415) (lf 6862963506918730334248) (lf 131404458762415) (lf 131404458762415)) (node (lf 647183) (lf 1112519960179884058) (lf 647183) (lf 647183)) (node (lf 991351) (lf 8781343811501069385742) (lf 991351) (lf 991351))) (node (node (lf 51129505521677) (lf 837765197866680366) (lf 51129505521677) (lf 51129505521677)) (node (lf 466995) (lf 9298113870836938735660) (lf 466995) (lf 466995)) (node (lf 1810525) (lf 846773490995847216) (lf 1810525) (lf 1810525)) (node (lf 140204243271870) (lf 96767358402586) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1204363) (lf 3277117) (lf 7231970443788607258660) (lf 1204363)) (node (lf 1017911383462019235) (lf 9297933715856727310360) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 139100906021045) (lf 1135043453861691464) (lf 139100906021045) (lf 139100906021045)) (node (lf 16711999717) (lf 7231862342004387381256) (lf 16711999717) (lf 16711999717))) (node (node (lf 1155085) (lf 3285391) (lf 8781641078763290329156) (lf 1155085)) (node (lf 11879653541) (lf 9150449837458353291292) (lf 11879653541) (lf 11879653541)) (node (lf 565315) (lf 846775145632071692) (lf 565315) (lf 565315)) (node (lf 9372026984762097385646) (lf 90169349013516) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671546515) (lf 864776900026302492) (lf 10671546515) (lf 10671546515)) (node (lf 1369121227842879528) (lf 1080969474959999016) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430134419) (lf 990890335050367008) (lf 14430134419) (lf 14430134419)) (node (lf 8523849851) (lf 738668409583337486) (lf 8523849851) (lf 8523849851))) (node (node (lf 846764701413228684) (lf 131953476108340) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 2023591) (lf 9372080991117006307372) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344076) (lf 1112510066856788028) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3211529) (lf 882790194729222170) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3195211) (lf 1071946879858491428) (lf 11074084997)) (node (lf 99517413499043) (lf 8412426952121298173980) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298010295745849426076) (lf 1144050659827368056) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7449976939) (lf 8781442887394336833544) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593105863866925062) (lf 3219847) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 33538124849165) (lf 1080989265364287516) (lf 33538124849165) (lf 33538124849165)) (node (lf 126458200178822) (lf 806232303759261710) (lf 126458200178822) (lf 126458200178822)) (node (lf 2056437) (lf 9396289548) (lf 2056437) (lf 2056437))) (node (node (lf 12416393353) (lf 86871082860574) (lf 12416393353) (lf 12416393353)) (node (lf 132503030833297) (lf 6862999537914772619308) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098999269653364932) (lf 135800692539428) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072701) (lf 8707655914397899292686) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282395) (lf 126453501706312) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526441) (lf 1008908583192444980) (lf 12953526441) (lf 12953526441)) (node (lf 6913040483) (lf 130853897093200) (lf 6913040483) (lf 6913040483)) (node (lf 3178773) (lf 738678305187987488) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122439) (lf 3178845) (lf 129755526299716) (lf 1122439)) (node (lf 1368103) (lf 774704902646890524) (lf 1368103) (lf 1368103)) (node (lf 12819325103) (lf 1112479277041090568) (lf 12819325103) (lf 12819325103)) (node (lf 1639378441399517228) (lf 5682236762817187397644) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 97316510998665) (lf 15033565195) (lf 97316510998665) (lf 97316510998665)) (node (lf 1062952877965025444) (lf 1008900885134540830) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1925339) (lf 12013748250) (lf 1925339) (lf 1925339)) (node (lf 8121131109) (lf 1071933684510752780) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618172539877081226) (lf 1134999474738790440) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1532083) (lf 9371783753541599313964) (lf 1532083) (lf 1532083)) (node (lf 123159665344664) (lf 655411) (lf 123159665344664) (lf 123159665344664)) (node (lf 139104664395965) (lf 1062927585975828494) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10625612834976808796184) (lf 138553498665084) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1126003273486450842) (lf 1144046258828066868) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13134604257418382426148) (lf 630578719991365640) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211553) (lf 8707655924293503942688) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 103365099356196) (lf 155659)) (node (lf 123705863905425) (lf 6346391613663047041048) (lf 123705863905425) (lf 123705863905425)) (node (lf 68723570810925) (lf 1135039060378615872) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074083391570215076) (lf 8781343808202534502408) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6198790635083801870468) (lf 3457383) (lf 1071953475720052784) (lf 6198790635083801870468)) (node (lf 10920688686960707141640) (lf 9297969746852769595420) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115691421857) (lf 806229005090111500) (lf 106115691421857) (lf 106115691421857)) (node (lf 13503584176538449985582) (lf 8781343810401557757964) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5704687641) (lf 702645114417414168) (lf 5704687641) (lf 5704687641)) (node (lf 855780697969049742) (lf 7895981175048344272936) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040714383) (lf 10737836064) (lf 16040714383) (lf 16040714383)) (node (lf 2040055) (lf 6493974567954688507918) (lf 2040055) (lf 2040055))) (node (node (lf 6241624093) (lf 1026916382216585262) (lf 6241624093) (lf 6241624093)) (node (lf 1515699) (lf 131956429127724) (lf 1515699) (lf 1515699)) (node (lf 1567303803656110108) (lf 135801497845808) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 70926889590849) (lf 120956614574106) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1089541) (lf 3375425) (lf 8707745998485074772004) (lf 1089541)) (node (lf 55528357404707) (lf 9371810764144247308312) (lf 55528357404707) (lf 55528357404707)) (node (lf 139101174472885) (lf 1135039061720793172) (lf 139101174472885) (lf 139101174472885)) (node (lf 16711999657) (lf 738665114269679624) (lf 16711999657) (lf 16711999657))) (node (node (lf 9887652997285959254020) (lf 3359091) (lf 1062970465587003472) (lf 9887652997285959254020)) (node (lf 101716705222793) (lf 131951864905756) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940559313576148996) (lf 990868890009886732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194289) (lf 738667310071709708) (lf 16175194289) (lf 16175194289))) (node (node (lf 7895918115861830975622) (lf 123155772473372) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 131956429094952) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933445) (lf 11006271524) (lf 5704933445) (lf 5704933445)) (node (lf 8523833435) (lf 738668412804562958) (lf 8523833435) (lf 8523833435))) (node (node (lf 990895282853224588) (lf 123157785739322) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 3825639465) (lf 1080969475362652206) (lf 3825639465) (lf 3825639465)) (node (lf 9298154428528259072156) (lf 990899682174271556) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3178765) (lf 990876586591518746) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 120958090969136) (lf 13221798021)) (node (lf 99517145063557) (lf 6420223628153316507676) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 1135043461646352504) (lf 4362592303) (lf 4362592303)) (node (lf 15906726115) (lf 882780299124572168) (lf 15906726115) (lf 15906726115))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11068316686594672459788) (lf 1117024659453181980) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 745551) (lf 12013649934) (lf 745551) (lf 745551)) (node (lf 2056439) (lf 8707655913298387664908) (lf 2056439) (lf 2056439))) (node (node (lf 50029859676187) (lf 1134993977180651550) (lf 50029859676187) (lf 50029859676187)) (node (lf 7084346957107568115856) (lf 8412526040109193527340) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1761431) (lf 1071946879254511652) (lf 1761431) (lf 1761431)) (node (lf 70926889492541) (lf 8781496933888400261134) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105014032031887) (lf 123159530569812) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711622825) (lf 1008911881727377460) (lf 16711622825) (lf 16711622825)) (node (lf 15504023779) (lf 8590909520) (lf 15504023779) (lf 15504023779)) (node (lf 3293461) (lf 738678308409212960) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1237127) (lf 3293533) (lf 15838576720) (lf 1237127)) (node (lf 11342766243) (lf 9150359765465805717532) (lf 11342766243) (lf 11342766243)) (node (lf 17114325167) (lf 806241099449761800) (lf 17114325167) (lf 17114325167)) (node (lf 130307900350637) (lf 6493893502061884063756) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 792713258540826760) (lf 131951596077067) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8707709976289488437388) (lf 9371720695450234617886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832738501) (lf 792718204798894106) (lf 14832738501) (lf 14832738501)) (node (lf 8389566549) (lf 990868892426141708) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537319477275) (lf 837764098355052588) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094107701) (lf 1080969475228434476) (lf 4094107701) (lf 4094107701)) (node (lf 1794139) (lf 14764703795) (lf 1794139) (lf 1794139)) (node (lf 1139548161054572732) (lf 7231844337501482516506) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1297071879269613592) (lf 1135032460087623780) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 35738222026797) (lf 131956429242426) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906676963) (lf 630578723212591112) (lf 15906676963) (lf 15906676963)) (node (lf 3522851) (lf 8781496943784004911136) (lf 3522851) (lf 3522851))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 129753378816036) (lf 77978150488493595035746308)) (node (lf 8264866511433774596240) (lf 8412471985918548705304) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 95509714830349899919687724) (lf 125359358771272) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1612353544697692198) (lf 6936696422425988169736) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 756688309946753158) (lf 3195245) (lf 8707746011679214305340) (lf 756688309946753158)) (node (lf 97318121824421) (lf 9150422815860589019164) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557105825) (lf 806234502648332300) (lf 106115557105825) (lf 106115557105825)) (node (lf 140203907735783) (lf 6493974566855176880140) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981059645553180690) (lf 123155504037912) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 8781505959783715618958) (lf 9297933724652820332584) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 22549241934) (lf 792721498770374688) (lf 22549241934) (lf 22549241934)) (node (lf 2039929) (lf 8117288046444081840142) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682651) (lf 1135002773273673774) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023609) (lf 9150611975841031946284) (lf 2023609) (lf 2023609)) (node (lf 139103322218715) (lf 1112510066051481648) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162371) (lf 7231916395095520575514) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 1062939679261327396) (lf 4630585349)) (node (lf 55528894341157) (lf 1135030261601239064) (lf 55528894341157) (lf 55528894341157)) (node (lf 103915996946589) (lf 1144046261109768278) (lf 103915996946589) (lf 103915996946589)) (node (lf 16712081577) (lf 9127460872) (lf 16712081577) (lf 16712081577))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 129750962896976) (lf 6346382602072256233604)) (node (lf 6789194545579406164104) (lf 9298113862040845713436) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 116561924366468) (lf 1112518859728715788) (lf 116561924366468) (lf 116561924366468)) (node (lf 958515) (lf 738667313292935180) (lf 958515) (lf 958515))) (node (node (lf 3825410057) (lf 1116978479159509020) (lf 3825410057) (lf 3825410057)) (node (lf 97318524493969) (lf 9298185926231953539112) (lf 97318524493969) (lf 97318524493969)) (node (lf 12544308438262509879364) (lf 792723702357032996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599003) (lf 9530114062) (lf 16980599003) (lf 16980599003))) (node (node (lf 18144022421519) (lf 1135009370343440442) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120705081) (lf 1026943872020545582) (lf 8120705081) (lf 8120705081)) (node (lf 8523538463) (lf 120952453726259) (lf 8523538463) (lf 8523538463)) (node (lf 3293453) (lf 8707854079378573721626) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3260753) (lf 107764756545596) (lf 1543577607)) (node (lf 125906229502117) (lf 8412471988117571960860) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341883) (lf 135800423866400) (lf 8523341883) (lf 8523341883)) (node (lf 1126030764565946594) (lf 1071931485487497224) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7600842271574514024582) (lf 3211649) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915728511117) (lf 9372062967922403770396) (lf 103915728511117) (lf 103915728511117)) (node (lf 876635) (lf 990890333842407438) (lf 876635) (lf 876635)) (node (lf 2056403) (lf 8707709956493916209164) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957988797898440714) (lf 837761899331797032) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8855301943827497287824) (lf 9371756731943835041836) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711950551) (lf 11811577904) (lf 16711950551) (lf 16711950551)) (node (lf 114852675792889672658419772) (lf 882783600880680974) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 855771900802187406) (lf 1144030863249358932) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 94905178124558541550665754) (lf 123157382496308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772442787) (lf 129754385612908) (lf 15772442787) (lf 15772442787)) (node (lf 3522841) (lf 10738073632) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926082057) (lf 3277151) (lf 130856648556636) (lf 40134926082057)) (node (lf 11745419427) (lf 7084333436405832597532) (lf 11745419427) (lf 11745419427)) (node (lf 35738356162593) (lf 882803942382665736) (lf 35738356162593) (lf 35738356162593)) (node (lf 139104127590573) (lf 8117206980551277395980) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 131952669949963) (lf 1204243) (lf 1204243)) (node (lf 61026184060943) (lf 8412670147600688250910) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738445) (lf 1112492472388780058) (lf 14832738445) (lf 14832738445)) (node (lf 16712114357) (lf 6051225688587089690638) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241361947) (lf 963864887921655852) (lf 6241361947) (lf 6241361947)) (node (lf 134702859493557) (lf 123156845625388) (lf 134702859493557) (lf 134702859493557)) (node (lf 1007707) (lf 15838576691) (lf 1007707) (lf 1007707)) (node (lf 2089087) (lf 90170288537626) (lf 2089087) (lf 2089087))) (node (node (lf 88521357598865) (lf 138554572406908) (lf 88521357598865) (lf 88521357598865)) (node (lf 33539064504349) (lf 1144046259230720058) (lf 33539064504349) (lf 33539064504349)) (node (lf 130307497681061) (lf 78074452492296) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375401) (lf 8781532972581023940640) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 87969520812064) (lf 155653)) (node (lf 88521223381137) (lf 5829873772398985314328) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738221977645) (lf 1080981571198697536) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547845) (lf 8781289765007005958152) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205152083657170948) (lf 3391845) (lf 7231970450385677025328) (lf 9740205152083657170948)) (node (lf 1384489) (lf 9150368772665060474908) (lf 1384489) (lf 1384489)) (node (lf 70922862567457) (lf 1071955126732570632) (lf 70922862567457) (lf 70922862567457)) (node (lf 9298226494919463764140) (lf 84671790792716) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161240211) (lf 16107962379) (lf 14161240211) (lf 14161240211)) (node (lf 97318524477583) (lf 9371972897029367824414) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747535) (lf 990890334647713818) (lf 7449747535) (lf 7449747535)) (node (lf 16443547829) (lf 693632413309550606) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093911069) (lf 1135001673762045996) (lf 4093911069) (lf 4093911069)) (node (lf 1098981675520925874) (lf 1008922876306948140) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14698569883) (lf 16577839214) (lf 14698569883) (lf 14698569883)) (node (lf 140204511772910) (lf 8117306067439661121562) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1138823) (lf 3391803) (lf 8117360116132747804708) (lf 1138823)) (node (lf 10699552943005363372067) (lf 774702703623634968) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557187741) (lf 136355548954696) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892519) (lf 720650715760164872) (lf 1892519) (lf 1892519))) (node (node (lf 1155211) (lf 3162479) (lf 1071964470836330564) (lf 1155211)) (node (lf 11342766217) (lf 1008911880116764700) (lf 11342766217) (lf 11342766217)) (node (lf 869299194305052832) (lf 16577036300) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9372026984762366017710) (lf 8707583855704349605900) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268893331) (lf 783712106733486108) (lf 10268893331) (lf 10268893331)) (node (lf 35737416622121) (lf 7084387486198430908456) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 87966299349024) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 6493992582353198022670) (lf 2040053) (lf 2040053))) (node (node (lf 121506840682637) (lf 954862086713409588) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564823) (lf 1144046258291195948) (lf 1564823) (lf 1564823)) (node (lf 139103322218701) (lf 882808893070671932) (lf 139103322218701) (lf 139103322218701)) (node (lf 3383707) (lf 7231970438291049119770) (lf 3383707) (lf 3383707)))) (node (node (node (lf 565253) (lf 3490121) (lf 990882086565675044) (lf 565253)) (node (lf 88255274414894044227608580) (lf 6420178592157042720796) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298023808194401697964) (lf 138554573062268) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136355549855912) (lf 7231916385199915925512) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 33538393350157) (lf 1117015863360159772) (lf 33538393350157) (lf 33538393350157)) (node (lf 14362984582) (lf 98415686975500) (lf 14362984582) (lf 14362984582)) (node (lf 679987) (lf 120955675049996) (lf 679987) (lf 679987))) (node (node (lf 101715631349897) (lf 783713206245113886) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318390276241) (lf 7084333445201925619756) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443482325) (lf 90165322604580) (lf 16443482325) (lf 16443482325)) (node (lf 16846250171) (lf 7231916388498450808846) (lf 16846250171) (lf 16846250171))) (node (node (lf 4228112399) (lf 1135012668878323776) (lf 4228112399) (lf 4228112399)) (node (lf 12416622761) (lf 1144046258425413678) (lf 12416622761) (lf 12416622761)) (node (lf 12913288354633530064926) (lf 129754385449040) (lf 12913288354633530064926) (lf 12913288354633530064926)) (node (lf 3260687) (lf 90170691190816) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 12617515068) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 6641602571436743295004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 806222407751811080) (lf 12953575599) (lf 12953575599)) (node (lf 68726792429613) (lf 8781713103371979554824) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 97316511015049) (lf 86871083409438) (lf 97316511015049) (lf 97316511015049)) (node (lf 130303739076749) (lf 6420241643651337650206) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679499) (lf 1112477079225761818) (lf 1679499) (lf 1679499)) (node (lf 9224480056518695862450) (lf 8781532961585907662860) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043492070650799079562) (lf 1026913083681701928) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 417827) (lf 8412553061706957799468) (lf 417827) (lf 417827)) (node (lf 16711852185) (lf 16577429564) (lf 16711852185) (lf 16711852185)) (node (lf 139105067049149) (lf 8707854072781503954958) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 35736342749213) (lf 126458870759526) (lf 35736342749213) (lf 35736342749213)) (node (lf 138001528610971) (lf 1144037462735044660) (lf 138001528610971) (lf 138001528610971)) (node (lf 59930162274341) (lf 6051162634893771505672) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293467) (lf 7231916398394055458848) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 155655) (lf 3178801) (lf 1062937481580478496) (lf 155655)) (node (lf 123705863938193) (lf 702645109585575960) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723839311917) (lf 1144037463540351040) (lf 68723839311917) (lf 68723839311917)) (node (lf 134706081079461) (lf 6936669400828223897608) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 92918464454789) (lf 3359079) (lf 8781532981377116962864) (lf 92918464454789)) (node (lf 26940786647049) (lf 7084360458003596869660) (lf 26940786647049) (lf 26940786647049)) (node (lf 96716463925156082222497824) (lf 74775381598216) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 69826438291503) (lf 693631313797922828) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5704491027) (lf 136355548954635) (lf 5704491027) (lf 5704491027)) (node (lf 131403519221903) (lf 7084324435803647606824) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 84670985691162) (lf 7449731087) (lf 7449731087)) (node (lf 1040503) (lf 693632416530776078) (lf 1040503) (lf 1040503))) (node (node (lf 51131384602653) (lf 864786795630952494) (lf 51131384602653) (lf 51131384602653)) (node (lf 417831) (lf 9371900847131911159852) (lf 417831) (lf 417831)) (node (lf 51133398294557) (lf 1112496871911751728) (lf 51133398294557) (lf 51133398294557)) (node (lf 70927023841401) (lf 103364428267546) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1335435) (lf 3309885) (lf 8781496945983028166692) (lf 1335435)) (node (lf 1351717) (lf 9371720692151699734552) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 1026943874570682452) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504023721) (lf 738665111048454152) (lf 15504023721) (lf 15504023721))) (node (node (lf 1206980094170578948) (lf 3309935) (lf 8781713136357328388164) (lf 1206980094170578948)) (node (lf 101716168319113) (lf 9298023790048298139676) (lf 101716168319113) (lf 101716168319113)) (node (lf 1613893) (lf 882803942651101196) (lf 1613893) (lf 1613893)) (node (lf 9372022478413690945710) (lf 6493992581253686394892) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429642899) (lf 85771571232796) (lf 14429642899) (lf 14429642899)) (node (lf 1369129474381430828) (lf 123156577189928) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 981902380739747986) (lf 1112510064977739808) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8389615707) (lf 8117306060842591354894) (lf 8389615707) (lf 8389615707))) (node (node (lf 990879889489084556) (lf 1135006071808557108) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 2023575) (lf 1080962878292787246) (lf 2023575) (lf 2023575)) (node (lf 8265136760400524181660) (lf 1071960077420576828) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227913) (lf 8117450182627737239578) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 103365904662576) (lf 13221568645)) (node (lf 125906229436579) (lf 1080950782456741916) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808193998979228) (lf 1144052858850623612) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7449960547) (lf 7231970428395444469768) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593105864873598986) (lf 3375485) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 59927477723173) (lf 9150611967044938924060) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 738668407637180430) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 7231916387398939181068) (lf 2007267) (lf 2007267))) (node (node (lf 828750302635278472) (lf 123155906691102) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751733905) (lf 7084360466799689891884) (lf 106114751733905) (lf 106114751733905)) (node (lf 1761367) (lf 990890335318802468) (lf 1761367) (lf 1761367)) (node (lf 70926889607277) (lf 8781442890692871716878) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 88521357582479) (lf 16107307080) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526425) (lf 1080966177230372916) (lf 12953526425) (lf 12953526425)) (node (lf 7181475939) (lf 135805658841168) (lf 7181475939) (lf 7181475939)) (node (lf 3195157) (lf 8117306070738196004896) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134610055) (lf 3195229) (lf 130855037943876) (lf 10134610055)) (node (lf 2751782947) (lf 7822194192156302082076) (lf 2751782947) (lf 2751782947)) (node (lf 12819325087) (lf 9127223304) (lf 12819325087) (lf 12819325087)) (node (lf 1639378441399468076) (lf 5903597691702104670220) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 97317584773261) (lf 16107307019) (lf 97317584773261) (lf 97317584773261)) (node (lf 1062946280693858444) (lf 1080958479172468766) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794187) (lf 16577151002) (lf 1794187) (lf 1794187)) (node (lf 8121131093) (lf 76974404534284) (lf 8121131093) (lf 8121131093))) (node (node (lf 1286173) (lf 1144006673993547816) (lf 1286173) (lf 1286173)) (node (lf 1466531) (lf 864785691287486508) (lf 1466531) (lf 1466531)) (node (lf 136353804877976) (lf 1466448) (lf 136353804877976) (lf 136353804877976)) (node (lf 139104127525053) (lf 1071934785230585870) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1297054836638056472) (lf 139653010292862) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1126004372998078618) (lf 1008911882130030650) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134568224772871192612) (lf 8117197971152999383048) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3244321) (lf 8781442900588476366880) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3326257) (lf 107763145932836) (lf 286739)) (node (lf 123708011454617) (lf 6641539518842936737816) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570810909) (lf 1144046259633373248) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 6051252706886319079432) (lf 1892455) (lf 1892455))) (node (node (lf 684626317392527492) (lf 3506535) (lf 8707854091473201627184) (lf 684626317392527492)) (node (lf 10920724715757726105608) (lf 9371756723147742019612) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115691323553) (lf 1112473779751305228) (lf 106115691323553) (lf 106115691323553)) (node (lf 13503584176538181550126) (lf 693631317019148300) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5704687645) (lf 756688309945958424) (lf 5704687645) (lf 5704687645)) (node (lf 1071961176731410598) (lf 1008900885805629480) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184723389923400) (lf 12013797408) (lf 184723389923400) (lf 184723389923400)) (node (lf 2089207) (lf 6936696425724523053070) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569869) (lf 1035923581471342638) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564857) (lf 1117015864433901612) (lf 1564857) (lf 1564857)) (node (lf 1567320846287716380) (lf 990888681219186736) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1729453183866994808) (lf 129752707727386) (lf 1729453183866994808) (lf 1729453183866994808)))) (node (node (node (lf 872488965) (lf 3440961) (lf 8781532974780047196196) (lf 872488965)) (node (lf 29140078370853) (lf 131951596470296) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557073053) (lf 1144046260975550548) (lf 106115557073053) (lf 106115557073053)) (node (lf 16712081637) (lf 96766150443016) (lf 16712081637) (lf 16712081637))) (node (node (lf 95117487743109) (lf 3391859) (lf 1071977664975962192) (lf 95117487743109)) (node (lf 12416589993) (lf 1116978477548503068) (lf 12416589993) (lf 12416589993)) (node (lf 11953940565910645915652) (lf 990890333708189708) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177905) (lf 8117306059743079727116) (lf 16175177905) (lf 16175177905))) (node (node (lf 1253401) (lf 1026906486611935260) (lf 1253401) (lf 1253401)) (node (lf 97318524526737) (lf 1117015864165466152) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327672045637) (lf 12013830180) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523833403) (lf 96766553096206) (lf 8523833403) (lf 8523833403))) (node (node (lf 1302559) (lf 1026922979286351930) (lf 1302559) (lf 1302559)) (node (lf 8120639541) (lf 1135002771931070510) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 1062957276212330564) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3195149) (lf 1062934181703188506) (lf 3195149) (lf 3195149)))) (node (node (node (lf 882795696314450053) (lf 3178833) (lf 129754184122416) (lf 882795696314450053)) (node (lf 125906229469349) (lf 6862945485923151052828) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 1144050660901109880) (lf 4362592287) (lf 4362592287)) (node (lf 16846266603) (lf 8781532959386884407304) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915728511141) (lf 1135039057962696732) (lf 103915728511141) (lf 103915728511141)) (node (lf 876623) (lf 1112485874513608718) (lf 876623) (lf 876623)) (node (lf 2023651) (lf 8781442889593360089100) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 774711504548495400) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8855301943827497320616) (lf 1080962878158569516) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255893) (lf 90168543830052) (lf 15101255893) (lf 15101255893)) (node (lf 70926889361469) (lf 8117450176030667472910) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7010483411371519295630) (lf 131955623592020) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9150449853405299277976) (lf 1080969475765305396) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15369789603) (lf 1062970470351863900) (lf 15369789603) (lf 15369789603)) (node (lf 3326229) (lf 96767761055776) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1368199) (lf 3342685) (lf 15972810832) (lf 1368199)) (node (lf 11745435815) (lf 9297933718055750565916) (lf 11745435815) (lf 11745435815)) (node (lf 17114325151) (lf 846751500763291656) (lf 17114325151) (lf 17114325151)) (node (lf 139104127639725) (lf 6936615359831718608908) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 792721505079378060) (lf 131951596429336) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1433647) (lf 9371783745845017919518) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 846761396367941658) (lf 15906480325) (lf 15906480325)) (node (lf 7852564565) (lf 8781713105571002810380) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521691) (lf 864785696119324716) (lf 51129505521691) (lf 51129505521691)) (node (lf 4094074917) (lf 9150449846254446313516) (lf 4094074917) (lf 4094074917)) (node (lf 761947) (lf 14765416540) (lf 761947) (lf 761947)) (node (lf 1139548160517701820) (lf 720660608143589402) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88521357631633) (lf 1144039659342381156) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738222026781) (lf 1135030263882940474) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369789637) (lf 5682236760618164142088) (lf 15369789637) (lf 15369789637)) (node (lf 3195173) (lf 882793493264105504) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 130852890460196) (lf 1106053)) (node (lf 8265006124671624773784) (lf 1080956279746527256) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 95509714816837451367415836) (lf 126458870415432) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040911075) (lf 7231844327605877866504) (lf 16040911075) (lf 16040911075))) (node (node (lf 756688309946753156) (lf 3244397) (lf 8781532987974186729532) (lf 756688309946753156)) (node (lf 92919941079177) (lf 9297996768450533867548) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115288670369) (lf 738667312688955404) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507192058031) (lf 6936696424625011425292) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981059645553131524) (lf 131951597060120) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1071961176664227982) (lf 9371720700947792756776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 22549241928) (lf 792721503333777440) (lf 22549241928) (lf 22549241928)) (node (lf 1693423836756623476) (lf 8707583856803861233678) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 103914386186381) (lf 1144009972528431150) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564851) (lf 9298185928430976794668) (lf 1564851) (lf 1564851)) (node (lf 121510733455517) (lf 1062946276330856496) (lf 121510733455517) (lf 121510733455517)) (node (lf 3195139) (lf 792718202181648410) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3227973) (lf 1071946878650286116) (lf 106501)) (node (lf 88253503491431971867082756) (lf 1144037460855996440) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905971885) (lf 131956697989220) (lf 139100905971885) (lf 139100905971885)) (node (lf 136355549855972) (lf 120955406614536) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 7526974222789667537028) (lf 3375481) (lf 130850474541136) (lf 7526974222789667537028)) (node (lf 1417261) (lf 9371900838335818137628) (lf 1417261) (lf 1417261)) (node (lf 125358017388676) (lf 1071933684510515212) (lf 125358017388676) (lf 125358017388676)) (node (lf 974947) (lf 96766418878476) (lf 974947) (lf 974947))) (node (node (lf 10330428900450345598984) (lf 1134992877669023772) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783057) (lf 1117024660258488360) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804051) (lf 846766893926080548) (lf 14832804051) (lf 14832804051)) (node (lf 16980598971) (lf 120955809267726) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214846479) (lf 105562780532800) (lf 2214846479) (lf 2214846479)) (node (lf 3825541145) (lf 131956429144110) (lf 3825541145) (lf 3825541145)) (node (lf 1576329144852725838) (lf 120958292295760) (lf 1576329144852725838) (lf 1576329144852725838)) (node (lf 3326221) (lf 8781641055673546145818) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3293521) (lf 12617121852) (lf 2617319431)) (node (lf 125906229436549) (lf 1080956280014962716) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 2023475) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 74775381278728) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3277185) (lf 79724190736521) (lf 79724190736521)) (node (lf 130304812916909) (lf 9372080982320913285148) (lf 130304812916909) (lf 130304812916909)) (node (lf 12175328519692063621130) (lf 1062947927880466446) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056371) (lf 8781496932788888633356) (lf 2056371) (lf 2056371))) (node (node (lf 87421711769747) (lf 864783497096069160) (lf 87421711769747) (lf 87421711769747)) (node (lf 8855301943827363070096) (lf 7084387488397454164012) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101255833) (lf 12013928496) (lf 15101255833) (lf 15101255833)) (node (lf 114852675792889672658288700) (lf 990869989521752078) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 855771900802154638) (lf 123159664787542) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11585104750433446281242) (lf 131953475518516) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1053968771944571042) (lf 130850474614894) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3162395) (lf 120957017227296) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 14764998748) (lf 9740061028098481635332)) (node (lf 15503515811) (lf 1008901984511967260) (lf 15503515811) (lf 15503515811)) (node (lf 70922862583857) (lf 98415418146824) (lf 70922862583857) (lf 70922862583857)) (node (lf 9298240007368016167116) (lf 8707502790911056789516) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 221203) (lf 783720902490964012) (lf 221203) (lf 221203)) (node (lf 61026049777679) (lf 131956429013022) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480269) (lf 882803943590625306) (lf 15906480269) (lf 15906480269)) (node (lf 16980549861) (lf 84671925010446) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 123156846215212) (lf 33537051025421) (lf 33537051025421)) (node (lf 134702591025317) (lf 131952938647596) (lf 134702591025317) (lf 134702591025317)) (node (lf 745499) (lf 15839158380) (lf 745499) (lf 745499)) (node (lf 8658083951) (lf 6493992588950267789338) (lf 8658083951) (lf 8658083951))) (node (node (lf 106113677910169) (lf 139654084034686) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860085) (lf 123158187802688) (lf 68723570860085) (lf 68723570860085)) (node (lf 125909316706469) (lf 6493893499862860808200) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408169) (lf 882793496485330976) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 8707854082677108604960) (lf 286725)) (node (lf 106113677893785) (lf 6198808653873847435288) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977629) (lf 131956429291584) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443547813) (lf 639585922467348488) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432583) (lf 3424613) (lf 882802289357127728) (lf 84122371432583)) (node (lf 26940786663461) (lf 9297942725255005323292) (lf 26940786663461) (lf 26940786663461)) (node (lf 70922862534705) (lf 1112519958971924488) (lf 70922862534705) (lf 70922862534705)) (node (lf 9298240007367613317292) (lf 6493947545257412608012) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 945853788618670227) (lf 16107962507) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 131403519221927) (lf 1144046257351671838) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465167) (lf 1062947928685772826) (lf 5436465167) (lf 5436465167)) (node (lf 16443416757) (lf 8117261024846317568014) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241394717) (lf 1144008873016803372) (lf 6241394717) (lf 6241394717)) (node (lf 1098979476296319140) (lf 8412670155297269645356) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16846119067) (lf 1048627) (lf 16846119067) (lf 16846119067)) (node (lf 1148555360443678910) (lf 8707601877799440515098) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1204359) (lf 3440955) (lf 8707655926492527198244) (lf 1204359)) (node (lf 11208532131) (lf 1008900884731887640) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472891) (lf 138554572243016) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911015) (lf 90169080578056) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171595) (lf 3211631) (lf 107760730112068) (lf 1171595)) (node (lf 101716705222821) (lf 8412580074508629049372) (lf 101716705222821) (lf 101716705222821)) (node (lf 869299194036617376) (lf 806241099718197260) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8855513644349823500462) (lf 8781370831999322030092) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671562903) (lf 810733704497758236) (lf 10671562903) (lf 10671562903)) (node (lf 35737416605737) (lf 1080966176425066536) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 98417028759584) (lf 14295916691) (lf 14295916691)) (node (lf 2039993) (lf 6936714440123032567822) (lf 2039993) (lf 2039993))) (node (node (lf 121508719763613) (lf 123157383086132) (lf 121508719763613) (lf 121508719763613)) (node (lf 2023615) (lf 9298276000423524368428) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 990895278289027123) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490055) (lf 8117414153830718210074) (lf 3490055) (lf 3490055)))) (node (node (node (lf 4630814725) (lf 3539273) (lf 8781713118765142343716) (lf 4630814725)) (node (lf 99517145063587) (lf 6641539521041959993372) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401697948) (lf 139654084690046) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136355549839528) (lf 792708306576998408) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 9961448981879698046982) (lf 3506553) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59927477755949) (lf 1135030261869674524) (lf 59927477755949) (lf 59927477755949)) (node (lf 15436726406) (lf 806229005224329230) (lf 15436726406) (lf 15436726406)) (node (lf 111830139851395718072385586) (lf 129751768203276) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780617) (lf 810734804009386014) (lf 10805780617) (lf 10805780617)) (node (lf 106114751766673) (lf 1008901985585709100) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443416773) (lf 98417297195044) (lf 16443416773) (lf 16443416773)) (node (lf 16846119099) (lf 792711605111881742) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521357615255) (lf 1144019868133081152) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622745) (lf 9298276001523035996206) (lf 12416622745) (lf 12416622745)) (node (lf 15101304993) (lf 129750358917200) (lf 15101304993) (lf 15101304993)) (node (lf 3293455) (lf 6493992592248802672672) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134560903) (lf 3490135) (lf 13153992772) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 6862963500321660567580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 806229004821676040) (lf 12953575583) (lf 12953575583)) (node (lf 1639378441399517284) (lf 1062924287440945160) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 97317584773263) (lf 92368640737291) (lf 97317584773263) (lf 97317584773263)) (node (lf 130304812884109) (lf 6641602572536254922782) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794255) (lf 806234503587856410) (lf 1794255) (lf 1794255)) (node (lf 2007157) (lf 990868890010124300) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539944263818) (lf 131952670801960) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 417811) (lf 1080966176693501996) (lf 417811) (lf 417811)) (node (lf 16711950489) (lf 13154803780) (lf 16711950489) (lf 16711950489)) (node (lf 139104664527069) (lf 8781641049076476379150) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342749209) (lf 16107962512) (lf 35736342749209) (lf 35736342749209)) (node (lf 855787295844221082) (lf 9298185932829023305780) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 64328208785445) (lf 76974940848136) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326235) (lf 792721500716531744) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286727) (lf 3211569) (lf 1071944680835235872) (lf 286727)) (node (lf 123708011454621) (lf 1008892088638734360) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311901) (lf 1080989267780206656) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307497435301) (lf 8117261021547782684680) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 92919001325701) (lf 3408231) (lf 990888681219424304) (lf 92919001325701)) (node (lf 31339370061833) (lf 1008905283046899740) (lf 31339370061833) (lf 31339370061833)) (node (lf 96718788228421268288241696) (lf 806222408020246540) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13503584176538450182222) (lf 8117261023746805940236) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3557007385) (lf 139654083993726) (lf 3557007385) (lf 3557007385)) (node (lf 131403384938639) (lf 774711499716657192) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958095) (lf 806234503990509600) (lf 1958095) (lf 1958095)) (node (lf 974951) (lf 6051252710184853962766) (lf 974951) (lf 974951))) (node (node (lf 4093878285) (lf 95667175882798) (lf 4093878285) (lf 4093878285)) (node (lf 417815) (lf 1008923975818592300) (lf 417815) (lf 417815)) (node (lf 68725718556701) (lf 96762392371248) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023841345) (lf 107762474844186) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1335443) (lf 3326269) (lf 882795692287361060) (lf 1335443)) (node (lf 24741763391523) (lf 9371756720948718764056) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557138605) (lf 131956429455444) (lf 106115557138605) (lf 106115557138605)) (node (lf 16712081639) (lf 8117306057544056471560) (lf 16712081639) (lf 16712081639))) (node (node (lf 1206988890263601156) (lf 3342703) (lf 1062957272789778500) (lf 1206988890263601156)) (node (lf 12416524453) (lf 9371810766343270563868) (lf 12416524453) (lf 12416524453)) (node (lf 55531042054213) (lf 98415686582284) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194349) (lf 6936714439023520940044) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546503) (lf 954848892573876252) (lf 10671546503) (lf 10671546503)) (node (lf 1369129474381414440) (lf 1008922876038512680) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1744981) (lf 1062947929088426016) (lf 1744981) (lf 1744981)) (node (lf 8389615675) (lf 8707601871202370748430) (lf 8389615675) (lf 8389615675))) (node (node (lf 990895282853224602) (lf 1144013271063314484) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9076653869361316282518) (lf 9297969756748374245422) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344028) (lf 1071960073394044988) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3260681) (lf 8707745992987516633114) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3260747) (lf 107763951239216) (lf 11074117765)) (node (lf 99517413531813) (lf 9371657643955939688476) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 1144046262049292388) (lf 1564735) (lf 1564735)) (node (lf 8255299691) (lf 8117414143935113560072) (lf 8255299691) (lf 8255299691))) (node (node (lf 96217938927759) (lf 3391869) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926403915789) (lf 9298185919634883772444) (lf 59926403915789) (lf 59926403915789)) (node (lf 180324806459400) (lf 806234502782550030) (lf 180324806459400) (lf 180324806459400)) (node (lf 2007251) (lf 792710505600253964) (lf 2007251) (lf 2007251))) (node (node (lf 1269787) (lf 131951999713310) (lf 1269787) (lf 1269787)) (node (lf 132504104607913) (lf 810742495758942252) (lf 132504104607913) (lf 132504104607913)) (node (lf 1540295949585891350) (lf 1062947929356861476) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 70926889558077) (lf 7231970431693979353102) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 105014166282383) (lf 138548129792072) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711688377) (lf 9297996781644673400884) (lf 16711688377) (lf 16711688377)) (node (lf 6778806307) (lf 8590590003) (lf 6778806307) (lf 6778806307)) (node (lf 3227925) (lf 8707601881097975398432) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208351879) (lf 3244381) (lf 13154385988) (lf 11208351879)) (node (lf 3154452519) (lf 1008900885000323100) (lf 3154452519) (lf 3154452519)) (node (lf 17114325179) (lf 12013600776) (lf 17114325179) (lf 17114325179)) (node (lf 139104396091627) (lf 6051171644292049518604) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 97317584773257) (lf 16107307147) (lf 97317584773257) (lf 97317584773257)) (node (lf 1062952877965025420) (lf 9150359766565317345310) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925259) (lf 792718200235491354) (lf 1925259) (lf 1925259)) (node (lf 8121131061) (lf 8707854071681992327180) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214830107) (lf 783720902826508332) (lf 2214830107) (lf 2214830107)) (node (lf 1466515) (lf 7822284272944942678060) (lf 1466515) (lf 1466515)) (node (lf 136354475983000) (lf 974928) (lf 136354475983000) (lf 136354475983000)) (node (lf 1139548161054703836) (lf 87971265249306) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1297071879269629980) (lf 131956697333860) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1548349) (lf 1080969476167958586) (lf 1548349) (lf 1548349)) (node (lf 13134604253569890156580) (lf 8707493781512778776584) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277089) (lf 7231970441589584003104) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 11006509092) (lf 548883)) (node (lf 123708011454609) (lf 6862900447727854010392) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723570745373) (lf 9372081002112122585152) (lf 68723570745373) (lf 68723570745373)) (node (lf 1612353545167495266) (lf 87970057289736) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 756683911430455428) (lf 3539303) (lf 8781641067768174051376) (lf 756683911430455428)) (node (lf 10920724719606218145800) (lf 7084387479601361141788) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115557171377) (lf 1112477078286237708) (lf 106115557171377) (lf 106115557171377)) (node (lf 140203907735787) (lf 6051252709085342334988) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182836931263069306884) (lf 783709907710230552) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1071953480082833550) (lf 8412490009113151242280) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 184723389923400) (lf 10738393120) (lf 184723389923400) (lf 184723389923400)) (node (lf 2023655) (lf 7231844330904412749838) (lf 2023655) (lf 2023655))) (node (node (lf 88521223397517) (lf 131953073455150) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515687) (lf 1135030262943416364) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 990890336124108848) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1729453183866994752) (lf 130852219371546) (lf 1729453183866994752) (lf 1729453183866994752)))) (node (node (node (lf 73733) (lf 3547567) (lf 882795695508586532) (lf 73733)) (node (lf 55528357437477) (lf 1080980469002698776) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472877) (lf 9298276022413756923988) (lf 139101174472877) (lf 139101174472877)) (node (lf 16175112361) (lf 103363220307976) (lf 16175112361) (lf 16175112361))) (node (node (lf 95118293082253) (lf 3473779) (lf 120954869743696) (lf 95118293082253)) (node (lf 11879653513) (lf 1144000075715379228) (lf 11879653513) (lf 11879653513)) (node (lf 125908377247941) (lf 1112510063635562508) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507124990128) (lf 8707601870102859120652) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214797321) (lf 1035913685866692636) (lf 2214797321) (lf 2214797321)) (node (lf 132503030849709) (lf 1135030262674980904) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241820741) (lf 16577232932) (lf 6241820741) (lf 6241820741)) (node (lf 17114833147) (lf 103363622961166) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022454287) (lf 131953878761530) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543145) (lf 1008922876441165870) (lf 4362543145) (lf 4362543145)) (node (lf 8523571287) (lf 1071964475467087940) (lf 8523571287) (lf 8523571287)) (node (lf 3244301) (lf 1071941381092147226) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3211601) (lf 130853695766576) (lf 1105927)) (node (lf 125905424130181) (lf 7084306414808068325404) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228341807) (lf 1144052859924365436) (lf 4228341807) (lf 4228341807)) (node (lf 16040943843) (lf 990866690986868744) (lf 16040943843) (lf 16040943843))) (node (node (lf 7600842263877932630150) (lf 3408255) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318390243469) (lf 1144046257217454108) (lf 97318390243469) (lf 97318390243469)) (node (lf 647179) (lf 846754799298174990) (lf 647179) (lf 647179)) (node (lf 2023635) (lf 7231970430594467725324) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 783718703803252776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8855234388183685070992) (lf 9150395803058917769260) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711868629) (lf 98417297588260) (lf 16711868629) (lf 16711868629)) (node (lf 68726792364093) (lf 8707745986390446866446) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 720663361889681550) (lf 1117009265485086804) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11584834534455804051482) (lf 9298023803242437673012) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15772475619) (lf 1112519964609069148) (lf 15772475619) (lf 15772475619)) (node (lf 3408153) (lf 103364830920736) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3162463) (lf 1048656) (lf 1122313)) (node (lf 11342766215) (lf 9371720694350722990108) (lf 11342766215) (lf 11342766215)) (node (lf 9371810785588751483038) (lf 846775145363636232) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 132507057823917) (lf 7231763265011608305676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 792721505079378056) (lf 783712101566103580) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 61026184060967) (lf 1008911880250982430) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758931085) (lf 846775146571595802) (lf 13758931085) (lf 13758931085)) (node (lf 7852564533) (lf 1062926486464200716) (lf 7852564533) (lf 7852564533))) (node (node (lf 1946378253) (lf 94567664255020) (lf 1946378253) (lf 1946378253)) (node (lf 93091568025198314593337380) (lf 9298023798844391161900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869851) (lf 14764925020) (lf 6241869851) (lf 6241869851)) (node (lf 9335178535360133824700) (lf 8117288053041151606810) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 106113677910173) (lf 1117019161089736806) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311931) (lf 1144037463137697850) (lf 68723839311931) (lf 68723839311931)) (node (lf 15369789605) (lf 5903597689503081414664) (lf 15369789605) (lf 15369789605)) (node (lf 3227941) (lf 8117450185926272122912) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3473719) (lf 11006902308) (lf 1138821)) (node (lf 8265006124671624773776) (lf 9371702677753190219800) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95509714830349899516968988) (lf 16107962440) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1892579) (lf 720650712538939400) (lf 1892579) (lf 1892579))) (node (node (lf 106507) (lf 3260781) (lf 8781641074365243818044) (lf 106507)) (node (lf 11342766245) (lf 9371783744745506291740) (lf 11342766245) (lf 11342766245)) (node (lf 7121298999747529801888) (lf 9395658764) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203907735727) (lf 7231844329804901122060) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10182981059645553180676) (lf 711654512695427100) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1450033) (lf 1008901985317273640) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 846764694902824992) (lf 5839167571) (lf 5839167571)) (node (lf 13872528070710259515448) (lf 8781370833098833657870) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506572230797) (lf 837768496401563700) (lf 121506572230797) (lf 121506572230797)) (node (lf 1466535) (lf 9371972904725949218860) (lf 1466535) (lf 1466535)) (node (lf 139103053766813) (lf 1062947930162167856) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227907) (lf 8117360110635189665818) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 90168544067620) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 1117024659184746520) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 139100905971869) (lf 1117018066946818148) (lf 139100905971869) (lf 139100905971869)) (node (lf 1117024664420122792) (lf 129751499767816) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 1062970466929311836) (lf 7527046280383705464964)) (node (lf 33538393350181) (lf 1008923974744850460) (lf 33538393350181) (lf 33538393350181)) (node (lf 125358554259588) (lf 1071955127001006092) (lf 125358554259588) (lf 125358554259588)) (node (lf 1007667) (lf 103363488743436) (lf 1007667) (lf 1007667))) (node (node (lf 88520954929289) (lf 1144000076923781148) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607919) (lf 1135039058768003112) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916741) (lf 846775147242684452) (lf 14295916741) (lf 14295916741)) (node (lf 17114816747) (lf 129751902421006) (lf 17114816747) (lf 17114816747))) (node (node (lf 4228128799) (lf 123158188392512) (lf 4228128799) (lf 4228128799)) (node (lf 8120639529) (lf 1117015864568119342) (lf 8120639529) (lf 8120639529)) (node (lf 1576309353374924830) (lf 120954265763920) (lf 1576309353374924830) (lf 1576309353374924830)) (node (lf 3162383) (lf 990876589007536154) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3342673) (lf 120958896275516) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 9150341751067296202780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 135804450734131) (lf 8523341871) (lf 8523341871)) (node (lf 68726792478821) (lf 8707854069482969071624) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 88520417992845) (lf 3309953) (lf 88520417992845) (lf 88520417992845)) (node (lf 130304007577741) (lf 6346436652957855711262) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695949) (lf 1071955127135223822) (lf 1695949) (lf 1695949)) (node (lf 1859795) (lf 882782498147827724) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 92368640999464) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466419) (lf 837764093523214380) (lf 1466419) (lf 1466419)) (node (lf 16711868569) (lf 12616958003) (lf 16711868569) (lf 16711868569)) (node (lf 114852565098911132447113276) (lf 1062927584633421838) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 855771350710796430) (lf 1026938372449140822) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105016045559963) (lf 1008923976355463220) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 5239505895649074839560) (lf 1876069) (lf 1876069)) (node (lf 3195163) (lf 129753110380576) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205143286557491204) (lf 3342687) (lf 130857722298476) (lf 9740205143286557491204)) (node (lf 11745419399) (lf 8412499009715336232988) (lf 11745419399) (lf 11745419399)) (node (lf 70922862583841) (lf 990890333439754248) (lf 70922862583841) (lf 70922862583841)) (node (lf 9298240007368016167084) (lf 8781289767206029213708) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 679955) (lf 131953475354635) (lf 679955) (lf 679955)) (node (lf 61027123585039) (lf 1144037461258649630) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062970472097415308) (lf 1112496870435356698) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980549845) (lf 6493947546356924235790) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129237069837) (lf 1026915282704957484) (lf 51129237069837) (lf 51129237069837)) (node (lf 134702859460773) (lf 1135001672419442732) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853203) (lf 15838666860) (lf 14832853203) (lf 14832853203)) (node (lf 8523735103) (lf 6936714446720102334490) (lf 8523735103) (lf 8523735103))) (node (node (lf 106113677910161) (lf 1135043455203901560) (lf 106113677910161) (lf 106113677910161)) (node (lf 33539064438813) (lf 131954280824896) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 6936615357632695353352) (lf 16443613413) (lf 16443613413)) (node (lf 3424553) (lf 990879885126402080) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p41455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35a918c1d1075d48be2bf86e4a4170ae41d74f759eea06249054f759d4205f47ba4821872220dc41047df91961f7a89dc8c10e3921b689d886ca45b012c1588268a45713cc02691749b571eac3dac8cb0f6936a66d48dab075d48a602984bc9e0f064c0bc8f0690e321c4455883ea44f0f2c11152258e821e22911c7570cd5488687f832ea43f43fc196521d85de2e8a90dc7530eae3da290cc7ef03d5485e1cb8314a42b120419652138c120992448c8c3112148460c781931dcd20564188814a41f148c37248b5916a1b1a906c02904c5482e0b98e8ca413477442b489b9136232c42b520785ea0cb2900c52f0b651f362799200810b232c3e64083810a00040415201a40216aa902c7b924071fbc0f952018a9215048f751ff823a1f3e45d87ce8fbb1f74464883890cb230c43251fd84ea0c521f4c36b07d147ee0f591f98fba23243f451f780ca037488251f580ca012406e8096a3e707cc8f8c85f0fe320c43f851ef89e247b632c86570dc9476605391d8a3d712040f751e98a5e03ec08e51e7809a12f28f2c0fd022d478e39e83e8a3c30f3424f51798796128226bc4d709a645e2415c8ab10551ef641887bca3bf150c2d647ef91561fba8eec8cb10d9476e05380df239a007406a51d981b2036c8ebc06501f14756052806501ba03528e9c18d0b29474627b80510c1212f28e7c0a700ca038c06a51c1806a47028e6c4fb014e037c8e5c1a50179472601a80aea38f133414691c58a3a0cbc8e1c81310b9470626a91b2a37f069c11151bd806a02028ddc171234e03f48b947e391561f8a8dcc04d013146de03584c6a36b0c4c35651b3a35a02ba8d8c8a110e546be1b7836d006146b6868866aa3571d2c335481390fa204a8d4c85f10ea145c2698592a2df01048b7402b8056008427e80c2a34f027c01e8183015946960e681cf075d468e1388618a34300f405990d10cd1228643e88a0a33f13dc061519d80a612fa899c71508de44ca8cdc04d097d0e161b4838487cf0dac1f3519980fe1efe3df88c90f51465e311828290a7214c26e51959076215a8c9c041232302bc8c7c517231b1ef4418885ea317171c2d843e788da0f9a3d6c8bb0f5946263e091839196226a472c1e10152029c0eb918311c90f6e1b1815107b5461e1b183daa30b0e641ca81d491cb078405280a711c9460e05480a7037206f477f48e581ea23928c0c57d0382055a8bfc3a5094d45f610784a4a2f7082c252517981fa055a8bbd16d015d20ee465883aa2eb150c25d517382ae45c686a87b2a2df02b4258916d8f7a20c442148d590ee232442a482391aa208a391c70b0e4545ae2388312a2d30e940a651678be61b928b2c1230a3e153a8b1c1470129076e1b086ef03b545860a3821ca2bf14f4372515d88ce129a0edc70b076a076a8adc6db0ee5456623986a6870b0f1c1c250e785220e4487387faa2af1c041c3515582f2063c0c98e8ea2471c54891486191a221828a9c1831edd44de05480a5226e02a405291529ee705ec7b95153830605bc0c38e8ea2a30da421983c30e020e128a7c7370f114536385914ca28b0efc3859144900322c4400514d917a1c828a5c4690f131c543c45149906a230646188c0a28f414c7c5817f1d790e261b48388a28b0a5c3909143900222c4462514186d20f0c1c248179f8a3f7c1678e9886ef0efc38583610dde08d40edc72106ee205c45f41d783ae0e940ed5137a26e0644741c17b1d05446e38a911aa27f07b489ec7b52277232c3f5513986a203d289bc0a9014a3a8c0bb8f76a26b11a42535131891a44c409e47d991861f62459c13103bd224e45888928f4b1e9445986c6902f234440b51338e861e2240cc7a510320e423ffc8c30ffd223646a888ca2631f644618834a23711a488d512f8dba0eba896c623075d44ae3828386a2531c5423987890f161b7418383aea24f051c04c480985221fec3d28809060544961b48384a2471cdc3c2438386d20e0a1c3c369070d44868089055059e3af288fc2d12099115e22b911d8e5e0f661b183d8a2371cdc3c44319846e0a4218bc31707460c62592c22705051f4645587d09643160c0b247798396071c0b4836b07d21b4c1d7438186d20e023bac7790d961dd252bca5716420fec592511986d61cf41f5483386d60f9a254c39121ce20ca252c4a9072a1292629cc1118a61e3c62a5117834a014405e511596e21e445cc51138a12140c7b05111814a0b9427e804f017d443e44e883d917620f2886c3a30941432602890c8a217029402884f7017d442616b80be901722c4405510789da00c2882c0a701ad440e01f82c1015e440619590ff8f6a232c40750fd814e035406b8097012a04c423883d121951e8605787b70f4220f425950fb8b2a43e63dc90f7915621c287ac4ab0bca011c25950f38dfa1b92878c8410ff321f43fc50ef88e20eba876c2fb0195433e01f90cf015f027c05740cb8142032a875c2b7012d43a646888b4a1cf235440c50e588ca0c72871c2a9012d438601490df8c42131a86ec13703d9436e1588096a1b31ecc86bc8c90f7d04fe09f83aea1ab23243ee50d38fbe232c3e050d1914221f43dd50cf848243363db87f791761fda865c71704f20eba12bc51301b5092612482570061432627b84bca18f172c2f550c5856a0a8c1d746198b96186238ec70b0e39) (q (ReplayFast.packedGroup 6 0x22da976c4f525d90276077809ca567012c959533b8a1607040665339848e00c299bc0e30a26035c8d291cea66b1534999c615099549ce2899272a66345b4259532f8caa4cb632986e4a6571c141c4532981fa05dc45553278e961642992c7bd10a54c8e91786e50caa13c2990c81d10f14c7e27a84f0a63b171c984531b8a5e171c2d65319850a0202986c4f526194c5e328850f0d5e49ba98ad2d70f7f1efc03e52f38a164bca988d3110dc94c4e11493118c3e1772987c02f04c54c363079228a6170b0414691c91b5646f2984c0710a22039c4689105060a469424e814904454bf627c860d0bf64bf2983c1c901b54c162c286e4a607039c8d1830d01ae073c0e691a5218a12741ad53018ece48bc27852ff89f217fc2f992fda45e16c42d6876122bd4bee2358880a5f305dc95352f79b5602b297ac1910a6e230a979c1c101914a1e16091c921b24a1a978c51323a94a360da928ca5df1ed405952af809a4aba8b1c0e300ca458a976c60123cd4bae29b84b0a5d3180486452e789820f143839124a5cb03b416f910aa5c71ecc05952e180a6183c26052dfa59212e23a1d10503ea036a237c46f0e861e1a8b3c5ff22cd4b762f588891091224e26f84e90d010e464498390a5b7035403683aea5b319443588680a5af143494352d58fc61372969c5df0d014b4632886af0d014b3e2be88530fce055a966d2b72597195432992c98a7e151c37252c78aee056a0a2c5750b2504fe0a2813ea58b210c961c7bd01594b063d980aca57f08dc25952bd8d6a180c34052bb8f6a02b295cc6ff0ee54ade27a86b50c021a023eec7dd25594ad602782d701754ace1588092a563149c08352af80d60252956c0fd02f6055a955d0d701914aa63f187c501914a9e07e8156a54b072c0b492a39102462a950c7510cd94a7e3818612a53b197c2cb47dd8fba49f294dc02701294a6631084c2a52f01ac0185295820e00c2949c7510cd54a462ac84c4a4c7498c259528f828e026a946c2f501a54a2e4358592a51313dc02880bca50f0164876528585e20d728ddc2292375223e442888ea50703bc15b835aa503144403882f501b549fe0c880b08bfb17f430886e4a4fb14dc25a527b915a1a4293cd0d50aee055c00b87f2a4ef15dc07e815aa4eb00d4056527381ce0c3488252718a1e49be31086a6a4db15f445b524b80b20322920c2c92391478e28784c4a37717dc30e85dca347039c186851301b1468602c80caa303144403880daa2e702bc00080caa2df0ac404c51658e8611bc1f45109838222ac87ec00d0191437e32582fb0d25237e177892291bb01c441b42b385420acc1d748d18a2201c406a48cfa1ae032a465c03524811de605487789193019487e48c3813e45ba45dc0a3237522e604f91a08f4301043d048b7807a45ca45ac4ab249522c638891649157028c8c048a58e1e468a443c0a52211186638786188c371c3c30d46178e1e185a258c4ab096112d625584b4896712ac25943d786c60f5a38fc70b0e3d1c8638587208a9f1c442a747818e1a1e021eec36307b90556051815482b7028c0ad4159814605620abc0a302ad033605080cc818f028406340c981420322056c09f015902c604f80b08167027c059488186d6478a41bc50f21bd089641b82248fb720dc3ed47a791861e9a431c8c3110d20c646188628f4720c43d1482f906220ba3f3c8310fcd1f5641887d48f9320c43e4481d9196207200dc8cb00351fd646587f480c7220403148679102219a422c881108922264588888910b234445a487d91a2233a43bc8d1110920964688824900b2344402485190fa237a416c87d1059213e45588dc8f3f22ec3cf47f391921fca3cdc8c90f35213646488a49097232443b46c791721b1a424c8b70d8d137642784dc903f213426e481d9096137240dc85109b91fce42484dc8723207c1c847a7903a0e423cec81b072108963f9822480c71e9c031401b8f3a006a3d1c7a300351e7e3cf801a8f371e6c00d526b832e02f42708164a33f02948cf4b2181522c820b3c0a902cd058e054816282d302a40b4416b815205aa069c0a701a5095e053825681b7029c06d47858e2a1e121f6c36b07d90fae1b583ea8f0f1c543c3416581520592060c0a50181030e05280c28177029405d478b8e2a1e2a083c36f020d08ae1b6822aa1c3143c87040d9814e036206ac0a701a902fe05280be817b029405e40d78a26035a934c52f0b59499e34985c124cb22a443dc8ab10f545ce04f817701fa45cc059526390761eaa927c4ab249d498630f86e4a49f493c258525f8b8e477a92ec50f09e148be2c0922ea3bf13cc8ef525b89be139c2d6525981ce029c0e48b21043e009c0808495093a034c92bc305075d22b643e88aca4ab17d430286e4a4a71df434952518a260c34353524f822201fa926c0ef2471492e02082cf0bca1e82924c0a10f561f0403f80c9026a06d410d524580ce4912923c49506160d6a91ec0e92479491603483aea397029407684fb2395490e3258692a48346f403f83bd21cd445e27980a501da445a91fd10f0cd148f605284fb034a012405e47b190621ec291dc2cf202548e60a3809d856e026e04d801d01391bf637e8770a46f13cc2a1923580a612ea919c7570b2943a61c886c721d2206a134c2af075d0986134802304c1035e053806f061e) (ReplayFast.packedGroup 6 0x536c16682d11d55536ea6d8b7716b20fc45b454dba9b62d741fe8b4ca9b70fdc2048b4a824b04a40928030a9b3133401d807ea9af010405754d58a0e032aa69c507233301648cc80caa9a3215428d5109a1aa435c2859108a99f1f8c42d533180824cc2a66c0550061532e3f187b90165511e3838386818f016406348d78e56511c3ae887d11ad532605a82f3009603caa63c507019953162838518a987465428c54c18a320114a344eaf85920b0c1638eaea97f208c46654bd808245dc25854bb8e2e1c5435154b9807252de02c8080a96b01cc26354b3901e52c63da93ea8f4312ac3d054af81fa05e4a56d33b21a622aaa55d245013152a6010801d0265529e32585050fe5529602c92ab0f65528e0da854d0b85528602480e90129527e0c8946d293b43e42c9549b8aea140c40e45b58aae13122d7c5af09c216d2a4cc47106294e960b793a4a92f05c416480b0a8ef1ed486b9477015952560209414a927025404b82752735524687b8598a76701249d9548f8efa1702a46c1a905b603028d6d1ad0165522e0cd8b20a91301344645277a4ee04741fe8596a90f1d5c2cb52ad8aee4ab2a42c4cd25d5520e4388596a90320bc43a547f8fce21d2a3ec4b110e2164aa3dd18d0a354a969528164a8f300d402c91a1019246f403f845d02420c8413788caa8ef00040645475808251ce05794718f6a51be42b851ca8db00f4a35c191015951a68ca84b0a8cf05fca32c0410159518e25580410a6e064405687b30f6e1ee43f9883d21ee4a7425a53a7826e05bc07e81190f96435c86a93a6a8c300740138583033e05a459080c30b6211b421688809093144c8824801900221229d9c4fd2765517e04c855f09891a1e375871c8cff19fc271868684f700c48d7827b075d43be36e86d3050243baa2ec7390e7613c23c0c45f0f01516e00e802904cd516618881cf01b1515e27984f0a8ab13ec0d285aca8a712ac26687a0a8a31bbc390544f8e6a461aa26c6f30b1e1d72a25c20f0862128aa24c0710a224412a23c72b0f01511634d878aa29310fc1c2448f8a06145446a85bc87771e4c1dd871f2292123aa21c4d52883216428c543f8a0e14649fe80caa87b1944341543b8aea16529e6c0a1038215f49e680c8a87303b40605437a45e1d842d55435807e0b3c05754338d62144c35354318aea16f2a17c2d7018550b63be8c468f0f11d43c3542b8c921d2c3415429833e0302a13c52d265d22963f988990cd5221e0278886911f223c452542585225076a0e85eaa6071acc981525983364962a11c4eb0d0150860cd941f8b0616b2a0ec8770ff9506e27585aca49f00ec42b88590f6a20ec3d6924f01594d4601b9350a83314f42a2932ea82f00d4a0ac18b0159504e0d29346a823160c0b44141829205041d7540f8e9616c226ec4dd281b43dc2c8540b8392086a31fc7130c7d4cb634386810e724cb2a04c2ab05b20d72a03c79f0f6d501629e932ea807182426054018caa194c2a485410dc94ffe9558854a7fb1f2442f53fb8fe621529fcc7b110bd4bde01a92f6a7ef463405653f5806a4fce33493f1a1a202ba9f7d18d015d4fb62bb881ca59f03f496751a381ce468c18691a5093a0a9c1a953eb807a02ba9f4d0d710194f9e0138098a7cb03ac95a53cd8f92214a93dc7052799206e93d881aa7c7003c04053e181c24ad29efd3210b7d4f762ef874b0d094f6e161864b27ae4e82878d0f104814f662e986e494330a3450c53d79142206a9eac0470bca12d29e9c55309894f46142809aa79f0ea40ee53cd84b60e0a8ead1d508e247da9e5c5bf0a9a13128f7c50f23dd4f2617d80cca6ab05a49aa8164a78f0ac413248c98a2201ac26388c909894f160358836a1db143487653c389f6067c05e53c18a6e4bac4388144a77f1d442cc53bd87520c529c4d38916414eee41f88430fa21ec49dbd3b702314ee62d885ad0dfe1ce437253b7801a01fa9dac0fd26f14bae02292eaa76703ac9d8c2df017d4d960de9364a75f161c2c293ad8bf2182c37253aba1ee13729d4c14526b61f2443a53a780b2135a9d2c03700b24d443d587a90fbe435c26b53a3836e492a2ecc05109ee45d213ec27d0bb208aa9d0c5e527394e7e3b385450b654e763258668a4170a94905539b8296050c1d753998f6a469a945d0d525154e5e0dc88baa72b14243f9525781aa495c88253938faa21d29c8c02f01f609941b88116a71f0c3c18883aea4af11c492b538d8096019407290e2a7170c9458a538983a64e1e27881690e8a0fa29c2c7ab0f6a49d29c1c4bb097a17d49645381875e1c9c323537f849a00c29bec60923394dee0dc857d11754de60dc93778afa055a9bac47906a94bde0c192f726a14dce28980d4a6e301b403783aea6df014c27085870b0a17f4260523183a648c29b6c6fb0e4e0e0a9b5d1f903d94aa62bb81b72552055a9b4c02904c94d9e35486290d594d969ad81ed26c71fbc3e253618096025404c82a901e94d7e03a83aea6b7142c9ad44d7836e135c064535d81fa04629adc1bd01914d663928642a6af032486c80aca6ab11b4440535380b201fa998d33101594d4609b807ea69f012407480bca69b1884320534b89fa0b9402780c2a693194492e534789fa03b416f80c0a68b45b493e53438fa21ee29a0c62509911f863e787e0a67f0b04057533d8382))) (q (ReplayFast.packedGroup 6 0xd9c1b29648ac9b212c2e0564b8aea1a2caaf88d50b8159263cf87c321d958ae3c486a8a8cf0b14b1552c782fe519c8b8836706c64b1aa03c36706ca0104a039464a2b3456435156478396125410f56458fa21ee48d35643856e0d52b1ec04106ce0d84a3685372c794d16020934528d959063a5866cac7f0d941b0803f048558f60c891ffa3fe1eda934d53f24d25192b1dc4ab118558e628384ab01420d9c1b28059099a00ec28c87a310bd58de3e787ecac6b13dc443563386ce0d8429b811ca33f01448cf563186ce0d8409b8116ac5f13dc8f3562da686045ab15c36306c206242408418a7430b0c9d0562989f21db40ec96278b0606842d95625830e4f02b11c19907be072c0b1562185ce02fab0fc575293d438e02590e2ac3b0bec881516da2da49fab0dd39b0131586628d918d2b61585e0e7920aa1d7013487554cfa99e4ed2b0ac2fb2959584e175910aac232304413560f82ca139c06a560d85ea468240dc5091035492602c9248ac17117413781211195582627c85acac0f43141ae45178a06145a3d2c05926b51d763d288cd0eb94e260109388a76b05bc9da51a981c221223eac4cd007614dc09b818723521ec43ea93b6a6bb05bc9ae560580fa003c12056038aaa130ab00c5830336497aaffc6012a7957f627a860109714f2e28593ca940f04dc50352e189ea4b82afdc04d097545d62799174a83f13eca0f50f1a1e212caabfc1bd0a1615d4abf55f98a160322afbc19f00562c829cac575272957d603280e510911aae21692fa8d4b1aac27486a4abe713f406155f181da4442af7c78b226611a422455ed8e5e1d72af5c70707091c7e1df871eabd30efc39155e78e6a0f62af2c427223144ee89d88d2abc711ac18955e18786577e3808382abbb208c8c355db859e405aaecc4730f15575e23583ecabab11ac35455d38a0e5296a529274aba31c7c3ae887d117d56062869580ab9f4ff499d55cd90ba146a866d0cd04850eee37483baab9711cc8a755c98bbe14bc25a5399a732215a9c2c03500b24e1404055c7878a1c1412a8386ab8b048409e52ef8f8200d497755c380be01843d355c188ce128aadfc3c9224956f620e882b90561ee2addc7ad00f956e63b68682903f20f440f526b8392065c93580bd004e137c06a50ff865e43fc05852658d2a49942de557faafe16faadbc7c910fd0f461e883aeab6b10d425253e9819a4fa419655b389061d543cb55b1831602c2ad7c04901d255baad6c32b076e0cb284dd09b058a3b8aad5c1a92b2156a60cf80c2ab4f00fc99f55a5853e568e3128b24ab431dac372559f851a0b04197559d80e200c2acdc379055e097aaccc2bf2a8d565e146807cab2b4b5c17d9592a9f7142ca7d5593a7d20caaac8c04f05c2030a86ec18721b9563e288807111a213140da854d0b7d56361e38380aacb01c442e9565115a136c3475581ab02032aac5c06b012d5626186958781c25122ac2d2090b29560e1869448a7f74fec28a41bb80be06ec0644849861a2122906c01d241956063e388ad0d2555fe43f87c9019155f60e790c4aaf70dd44d653f98a0e016428c93f9010155e63e087b528d946fe24d91beaaef068c16d80baaaeb13ec0cf9508aae704040e38164aae30f141c0556f834602eaab6c18d23d555ae87c80b0aad30aa4077835c8c1b18342fd86e4a4cf035488281b505ea499aab3d47b28d95596288885d10aa22b442585c10b7a06d42a680db09960bd430a8694aac708340fc88d0aac3036c1009104aabf140c28d542389c2508aaaec7570c9646b2aadc5052ab3530c975555784e255562e5861aaaa7141428d5551a22208349a5554f8c96193c96e554d8ca213e491284f0aa97098c130822906fe1b92aa4c4fd05ce0302aa3c481065d55162bb817502ad550e024952aaa8306240595493913619a28fbc03b099a12c28ead1f723aa524aa9fc041096154f62a194f6a79715d442590d726b606f402b93caaa770164a3c8237237954e627c84eb0cde16caa9bc2c9015d49a60b69268aa6b1d2c90055338c0619fa961c595258621d2a4ed49d016554c686283af092e0d52a97d49d016154b61db81f0a68301d49a0535f80e64d7aa95c4f7097554a623a816aa83f067ca0f4aa3894a2a8aa93c09107a20532a92c77d0d1d510602c850700fe1eb4a20524f8a0e01649278518aa47016497b5521899a41728bcc375057e29921a6c34d22f1547e9fe851aaa3b0aac130551b8522450e8a18720aa3312bc28e55179542540453553ef857a4fbaa8ac46703b20e64251518fa31e02b2505c3751415544e09b81f2aa2305c4a32550f80e2543628884c4a53306140f94aa78a1e4a62551caa1154612bc553550b8e4221dc45f5509809202f2a83c4cd0a2d4da600e9368aa0b141428c5169879a45a425155038b8e5152a80c347094953fe0178264a9fb0fcc4d044c189e6013426054fb8382492aa7cc18f015953de27984b8a9eb24b449784af126953ce4e489d3095e278aa78c4fb034a0302a77c5a10dfe1dbaa76c4750f1553ae27d81a9018553a64d589c107e226daa73c40b08220ffc5e44b4b9696539453283f114d153965a583f507f62d32a6fc2d129bd532e07e803d2996056aa71c6210d4e0c4c5aec071098d2d2e5338b4b080e2d72a70c1a708915376a6d94dd1d8e537e165901aa9bb) (q (ReplayFast.packedGroup 6 0x2bc3dd87b5105a215c20d86850ca219546c083eb2a0a25cc26680e318d9106e162836306c21d2c20e841b02fa120c6864d1b9b4e160c20c819b09f234a405385c70b6219bc28884f088334b6c08180410832363c82e882b1a4910660818d1b06c60d840208d1f058a02bc3dd882d28ce063c20c84831a61347e68f8d8bacae469a68dcd8b1a360624b3c4da7a5b6040ca0e963d0082369c16280af0f7620b41b18361031e10642418dd8a5b74b6c3ac84f90eda069c34284eb231553368ca84b0a83b58f46ca52db8eb213e43b686851ad619446898d8125a3469c963c50528f5361e27084eb0d0934a6968867f0e96040c1b18361008234a405787bb105a356c6af96751b0d34a66ad82c51abd20ae1629467105602ba670d0f72875040e081964a99af1c048924ccda8f602b262fc5510dc931760a0821882071ad40814c5b86f2098262cc4df09d21a121c1c705070526d68d292da8c7f04ac296435f8a7a16ca151c71902620eba0aac44502be1132097c7170c7d040e081967f063e0e2c1c686bb0d860d8c32e812f020659fc1b3836306ca0104255809f1abe59cc05789730f661e6c02b815506b244142318cd682ab0c244408d330cfe177cb2c412f845a180c155867f06ae0c24440897312b626d4a0e8318820759fcb3d835f025e040c0da815518b1040eb3f967b06be040c1ab835901a60a8c248849b00da316ca984103acfe59ec1af8ccd095a02ac18283091a26317424d835d2d06029c862806d01aa137c27486830d021da43b185f30dca08ac08194cc98b30d7c62c835706b2124424d8c5b1a52431496381d119c131661af83091a26126c0e681c906ba431462c92c718bd5a0e3019409055619fc2198260825f0c34289865129762124354835701b204bc23a90c4ad030f0cae0415589f21db4adc867f09d6177cb40836706c601040b681a1015a1ecc86a815519d15a0602085b30a5e12d441e88591b02554c6b554338ca21884a19567f81ce59ec689567d899a59c2b3dc1831ad659e6020966f815a595e3da964990ae557a95ec84d10a9494e2849252a403125c1ae4cd786c60d8426f84e90d064af4440952b1799333635a86bf2cae1d6466686bf2cae480466b818f2c91595e35a92012cae1d62b35c77d13f9595e07284f906c60adcb2b83570caa0c241f489b6a4031ad43ac876d09f21afc04f86830cfe13ac2ef920100ae59ac6684ccdac663332b35c76d09f21a0c32a84e918ba039488280d508e20d7c1b182b706ba125c92b81d107da26dab2bc68301ca0d8c1b082b7257a0d5c1ae83092a5622044cf5655896646568ca8516ac971afc6685649808202b43dd882d06c60d841659659083a177c3a5867eabdf1354b2550f1808e43c2aaec2d12ab94f3628593cc89af05bc26b52a982ea4aa23eec0450fb949e60519278a9cf448caf751738a0e45caa30c4fb28c15396a7394e4a8bf01aca2f533d8afa4cf2a65c177299558ce16c966eac630114b195621806e58c2a7cc04529f157863758720aa8300d4aa053a7806e4e9a88fc2c9223d48ee168923aa8131ad4a04544b8786512aa19c30d28654af616c92bca5eb12ac97a422586ca089293ec04524f955de27e9620a4d7037c935548d81da55daa28c4fb29190ed61da9450a89f116ca2754598a26516291fd23f096556ae27d95aaaa5710ccaf0544780a254aaa03c3c7288d45263809148a377195c8dd47d789d21a0a35fc041095602841b383650d7e595c3eb86bf2cd6028435a94070bbe1d6427c876d0d0613acb2a9200a80f1ad4b3592d1ac7a19fc3b68d728d7f010435f82bd015e1ed442b93c51b02143428d8d6a8d7f1afc3ebc7d72cd61d643b684f9008212ac96886851b0213a4324850d280e015c26386151ab635ac17d8691115a5732a03d6491ab51f5e2ef86031a664cfc6ad46bfacd61ad416e82b72cee344c3eb86bea4030104255836706ca1e6ca03883902da480425a533f80824cfa501ca01138e1e4c5015671ace21462adcc4f92b7159de077849b06b91f5e1b3836302e21f5ab3ac483083559ce1658d32ace346542595657857a595ab35d66b1ad658e46365657815e595c3d9566bacd61afab37c4f9056e1ad402592bd0c06098c27480292cdb517c323565980820b2cb2c80aeacd759ac0be8d5eacd75194b34d1090f651f5e0db946522e2055235fcd6b0d7e1f5cb348183031e347ab34cd6b28ca599e3da966590ae5986283851a8faf58f428387d723fe34a2b21c2dd2c851f5e28387d723ff51ec8d347d78eda13e4283804106be316c67096270a5e151429e932f0a36215c3da883b015e12d415e85df0d091afe92680770d7e33a40cc875909f259823acd63d1ae51afe0f0865d2c7a01041c7838b06ce1afc35d836306c21f5c8ff8da70eb236528ffc4f90b8e47fcadec583033616c23ebc041071e0e2c1b386bf0d760d8c1b08cef19ea1d66a7c818f058a1eec3db882d0f9e106420e8117090604f43ac887d0fad47fe020836306c21d2c8ff8cef19ea53e40c782c52b7947fe2e384f90b06066c2d6852f23fe598e0c78d5ea637160c98d56618b061db48c551ff80820d9c1b091ff28c9597e245832cacbb119418d565b8eda589a99fd33f058259663dd87f92c7d595e3cd965580b231b2b29c2b1013559462ba85beac9f192c34856498142) (ReplayFast.packedGroup 6 0x56ac71b410b82161e6a446c8dd1d8e23fc44682f51d925b26282864b2a0a21744568691218f18545aec51116b9286e28894990502131a446c47b01f25122441c0a30d8518668638619111a220a23dcff11436414450d88ff2da25b4c23d96cd20ea192cb649016adb3192c83a447b8a2611eab6bc77b0d595b56051857d26425a5ab69ca1b1d8545be025916eada3286c7748dc501ba012446456cf8aee529a9dec3a527794b3e05192cead9b0ac48fa56cb8bca4762b64c0470bca0b0c91f56c786d20db413256c5849e0f1421d8380ad871adc4e6447b8092019405391af23a906fe23d81bf03de04440f856c1855a0a741d756bf8c961afa58fc32706462c7a14ac8190ff60a52b5ec6b70c8d5aee35b8640ad5706e4b5556b9830a47aa50dc065014e286c06e8049235e232250dca1b1d8d510e87a80470bca0b0c41e9443247d4766325923e9437476447f8a1b21ea3aaa8ecc5112cb247548ec56b782620762b5ac46b062947668ec8ec6ad670cb4b58c1b525015abe017825ead5b3b24742857d294d5aae0b991eaa3b35964025851100ca131c30a93c5056218948ec809891ff23fc7f8c5111fe1488e1639222ad4f12bc2cb52a7a74241d26c8c16f254d31ce2bb96a6943720f442c955e91ff12b405388ff07420e4c1cf86d10dc231cc6e28caf1b22349cb558c7d00e246bc0278d470c260aec0a6828d0bca04dc50d56ab814e019402491ae98e7029c26696ab190631cc63088dd00e232148d7804f2abe31a4b448856ad5701940539659235e012465c8ca7193623742f282c3197e59eeb3d939c914b192c452482f905e228ab02c7ad2c095aa6435886f272a1f3c0098118ad4f05d42c955a989f656a29edc4ab27b55a9624581eead47529c42a4269853e09a2b50c10102d55a7e27d969d833e160c2d9568b8c964f7aa67d4cf2abd5a1e3118b2491ff5a1cb45968f11fe41cab4bc1b90afa16fa406c0db05ea20329efc0a30afa4b549da48ffa0a25a6446e851100e2131c31284c50a9a23fa3cec8250f3923fe47f87591fb524360dc8f908eb3142432584ab1f22028c2be88530fce1d6247fcfdb0a12192c30a837701b60bd418a869108d6229cb4a91dd20e223ee0c3969686ef14243258615095606d491881d30e4e5a7415e82c70586417480b95ab06f20abc838826127be18a447f88fb06ee2432b4ec5090c965a7480b93a111322134347877d20ed5a760da85090c965a7483885750b7e21e48c1929320ed5a76ad590770d6e1e2c252848b2d371df460a569991ba41d2b4bc53702895a560cf96938b06059ab48c5550b654f7e2ba93dead1f144403884c70c4a237407c9498ad175a1cb4546bf81461afab45c51123aa3b0ab43d6872d155a362f282c30cd15a2e26688dd0a2201c426386151c821414aaf95650efa390aa4cc8d129325122b43c51123aa2374b438ebd1d8e557c42b8ec92d13460c9d056878a224754763851123aa3aac2888071098e189430a88dd00960ac404c91d523b15a160d085aea3b33b2474c85030c96052caaf885710ba1f7c45693b50d223a1417a91d8ad07119c24f567f836a46028eac06501ba01248ea567b9136557ab3cc55d14dd524ea49955e901b0cb4348884d1019476691891d88b5b59d42d6876b245d59d62d885af0a8a48bab39c18903dd598e24281eeacb3029c032804b235d592e9da8fb8ac7f0c2406c846706b13dde0bb818303223dda9bfc25d26fd4c3e010930eac7b3f6cb129070aafb015c98c920caa634ed47055519871605a4082932eaa1b0b2c80b50f9a1f202caa65d625207150762bb817f0b294cfe0c48d8ea64705b4a72817719ed4c1624d844ca5b713842758682a54701bc92b516d81ce01c446881cd24ad3fc638b871900e2132a6ecc1c902cd349616c86b50c060aac097826106d234926d3c4f90cfe54e43424d8f8322063c7f84d5f9fe606548044d5b8392160c0cd8b2102ce009c69992a29a6334c480e4d3381ce0c240e780d29a630b2c8314d2581ce224c6928305061226d4694c49d056a0d72692c0e7220a03641ab806d2af9347e36e87889a370b74689c76d0cfd34368b692ea99d31c5c2654cd185ba56e262dc4f92645222e0c58144905713e433e84eb0b55200e68c8d1527351f5e26f87d68eb34ed47c846c38a061afe2be87f28d7704dc9a8800d022d107635a9532871f0a9c62d41598afa06e40ac438d86d20dac225438b86de0dac0b4436181aa074492b415b910205a2031c6bf19a2344c0318103057a010405787bb105a056c6af874b06c60d840c7841c82b7040c15e8041015e0d9c3d990d50eb213e41b1882b2cc60a5c674857d02b50a5e0cd8d0c80c735ac08182bd008202bc3dd87f9052e34ccb1f87b510ae12ac04f836506ce1ecc3cd86bf071e0e2c1c686bb0d860d8432e951900c50a5e16c8d5a80c7010405787b7107a1eec3fc91f7096a018c401888b052e08f42f54d138eb21db408184f9057a0d8c6898ce90afa532a689c0410956027c1b28367015e1ecc3cd80570b060684b1385b10aaa5432415cd131056357a686c583231520ae020882a82071afc0818cd08837066c0e48b21004e035220cc5872609040e20c85df0836040a636c4eb0b61040e0818d5a88374cfc3018d32883335ac08192db1b4e10646ad84f906c6010468d8d5f058a)))) (q (q (ReplayFast.packedGroup 6 0x8b483f8d7b1afe5bdc28291e50642185434885330c995be646e87b510ae541483f56f7a0fe541442b885910761eb4a9f93d18222020a75bc3c3075d34e602d80652de2038c0a393d12dee14447f884c511a20ddc04d8553036a073c0e48cf1a41634e41678cf08daf3adc90582a30b8e1b2436b87130a9615b2678d26d19e15bde82a93d1ade2051c071806500b60104b7b82c92a6e1eec3da881310ae1464280910505ea4f4419556f780b65bc407180ab06ee206c1768976ade3016cb788fd52deb51c48d356f180b60104b7896f3a8e254dab78c05b0a2e5b4642b87b52da14e6628293990a315bbe2ef87a0ada3469c7ef50db8096436a40dc2c120351f762f285770fb911ee051857d1035016e46e805b2a2e11eaa65c04f2995553ea248281293149aeaa7926aad5b142435f563da2a20872ab7c7270c8911ee761805b2ade11eab07d52d28fe4ab28d8d1b10cd955be46e9516a1d31534874554f803a008406f81c9032e583aa96c5770a6e05ec2c9551781be286e0388a1b2891532e170956ea7c70b1c3ab866ca56701248b1447b80b64acc23d53bb80ca038c28884c711a218940e781cd257b482c09f809aa567133446e8de70a2201c4263862501c65262921c0e3028e026c9e282a5293143c695e924288f73af4281847b21e14a663ab81810b2943c628c885710764bac762447b88f6016c763807121e147ee8f69158a1e3140c28c885d115a237487882f51d92192c8fcc6910c2a4792878c51910ae20ec8fb852f10aa171c25591f923f6192c35f8c93192a1444a249181098e07ec0e781cd21e147ee42b883b23ee14bc8fc885509563a4c05196aca3f307240cd925b01b5479628884c6a1e318942b88727075d1936326954e9db70724a45447b88f6379a47fd5eb224a1c042d7447b9db611ec47f85030a2a215c41d90f525d63ad27b8c46509413b6e02d88ff0b8e11ec76d82f31d5e2dea76dc47b00b6171c0a388ff01c6069c10d8223093207340e7814701c612b404d8eb70da21b8464d86130bca306a75bc2a524160a8c6ccc7130add23fe47f8eef1977140caac48ff88f6016c071814711fe0bcc75b8edb057e0dd404d8b4f05720e0247fc5c7028e32e465d80e3034e086c11181cf09323bdc99b8ef50d6e1e2ca16447b80b60dde0718065028e4aca0dfc4650629016e47f847b00b60ddc0df4aa182e604dc1ba91e486ef41441bb8fda911b120c80247af8e9616ba3acd1f92d550dde71d90730efe366482e848106ee04dca6581851b2a3e0c0cf875924061eba3acc13726a2015c28884c5154228342a983cd02990dde82e84810eb20ddc3d787ef101b04dc94c4377890241cc16381372c4a06149a88dc11b7a365402b888d0a22237485a84c5098e192c1bb47598eb241ca1bbc5090a9a1854312837710191d66027905d09020b1c09b81851b2a1d640cf951727851d6646e87591f6d36663bf90172b5658f26cac1b923f64ed2446c6c71f651dfe01d90f50bca0b0c146884321e21ec49f146c7807604dc9758537030e4eea147c4690f1506fe761805b88f623fc4468503037e5b4402d96f10a31016e0df96d111ba38d402d8fed0c960a3caac8fe8851f013c28c84ab10ae21548c1883b0d7e47dc7b8852f051d016e0df96d111ba38d428c885710ba215442c885f2dde20ec45687ad0fe25bcc325803b096617842f191f709561f5409b853326a236546cc808300e21444005805b00ba131ca5386150af61a3c363877f0b7254b441056f38faa425ab77d6d1037e237471a803b0956215c42a88592306021441d87ad23ee12cc29785df2dde5bca147c4fb033e160c061828f0b655bbe32584fb2dde4d4415e800b0cd6529c3a585730b6602dcb6156f390ae20ec8fb852f10aa212c0388511098a1534b4b8fa3283e157435b813714695bc642b883b21ea4042a48d2eb0a6e061ca48883eadd31d141f556d1837e41528d5c1b90afa17020dfd6d1235606fca218fc4ada3145c0df88572da220ecb7356d1837e46ac46e8857230656ac7f08fd70c965b42b73d2eb1fb95b46163866b0ea63f8a8d5c1bf1fbd43a60da96509aef208429086c6837f06fc28b428f857a46aa0dfc1bf051e217445688590f5a217c3f896d1288604dc041851100e220dc2638615203a1414325869105ea0c948c081b503e10a3e0df96d10a2e144403888590f5a04dc041828d051e141426386152aca1df4824428f851a237482341bfada25b9c46e96e90a3a215c42a885910be20ec3d687f12de200ec25985e123ee1bd425587d5026e4d4429980830016016c02e828f294e35cc6bb81bf0af643a2b78c7d520f55ba6b748516addb08a42ee56e991ba5b9cb68803b10ae20ec25985df23ee14bc42f87f110b21eb4042918310aa12acad584fb009e04dc9a8800b2dda192ca5385732dde0af4335874b0b6605b405b96e9044e5262b77c13701060a1402780c304c205b41b886baaddb418cb75c48125315b9eb6888dd2dce56ac35b84a52102122c5ff56e9826e1aec0418371050a0992b73c7d520f15b96b59956cadc7015c41b56cf81465b3ab68d6d11c7e510c71356e189161df43cb56df878a0aeab68ce3f11ba5b4428b56dd858e5b6e3ab96d38c9619aab68c8572da220ec9758e3cada3215c8c196d1058e5b4c33587531c855b4e3258e40ada3) (q (ReplayFast.packedGroup 6 0x5cb442b81b50f6a20ec05684b3096205b42ef8661261e20742b981530b1a0594707573985ea0104b9c850d1c765cf68cc91a10f821ed441d80ad022212c2b9cd2f521695cae6ac86b305a241746d78e512ab6393ab83cd590d660aac15e80410b8e5c1c24d81a7237e0d4c10f82f5036a5cb4b95573186d20dac221572d8a0e53149fe80ccae570bd409a90750a1a466471d570785a241746d78e369ab30aac168971320ba36bcb984d5589b6164269cd73909aa34e418f8041249a5cac05785070f661edc45a90d70f5a38cc6ac8d5500b236ac04091a12c16032269cd73909aa0c7c02097171a723514926972ca50b06d4b1e4d3989aa5ce492686b300825c5c942905d09365cf42e397071a715cf668688b520714a1602097170cba02ac1f78753031e5cf405984790f6e4a1441e828521ea4e14716573d8082063c05987bb0f6e20b441e841f096243d40898dab1c595cee3a989faae730aac11684d5063e0104b9d86b32e2e49346e797392e7a126c16a835305ea0104b8b97290c965cfc02c8dd312ea1e3cac0573f9a1a395ab9cd24d00825c5c35985c72e7241748df81351b5638eab9ac7532e695cf6020971720ba1d4c6e98e572aba396ab9dd6ef249a08b426a831f00825cecb8b8dceae775bbc92682ab2e261354020971720ba5ce63a980412e2e5cd66e98e3aaddf0aacb77934c82b700840ad57338c965cdab97c2d11e6d1356b9797111e765cbc02089cd0d66135491f85e524da3cc2b97d7332e5e1acc79d82d1057a0aac7a18f3709360d4c17a8f4121e31df48785733939a1acc79d80412e661354b9b973505aa25dab9bc75323655cd69368f52ae6749b47b644d589aa464a0efc47103bd5c3680b82cf1c4e36be020970d1b5d5cc616897131c6d36be28382d1059e0af4020970b05ea0d5c1a986b309365314b1c885710ba215442c883b115a435c3d684b328f21984b7e8daeae5f0aac16897131e6d5cb671696cb1cb5351602091c9116a35146a4807f20795cae45a903ea8a71794a2956d9831e02ca6d5d1c91b564d4a6e9d1c90f762284b6c866a9b9f39746e78dd3217a01fc8e4571389365c4a465c0ef05524a3a03fc50d00b21ecc3db90d70f5a032406588cb00fd4fc602093f0ae0f01048e480590f661edc86b87ad00fe020409a82852e0d5ca668690b4ae4f55cc8625725859e389ab91c66109655c8645a8e26ae3f10640b5571d8b0e1b92b8dc52f28d351a428c571980825c5e2839190ae2b49346fd571385aa0d72aaec1952ab95c461678f22ae1f0af4020970b05ea0d54b86c28527f14aae0da92aaae170164a1f50f1aa0a141487857098c8e19142e98612ae0f08841ad81b505ea031a465c12108ba0bf446552698f6a20ec934463f826218fab82c5ab22bf15148af570380e21312b80c17103725a92b7fc7510b295bf6386870f0d1d5bee2c181a10b615be629b8e60ade305dc05653f38c964fcab68d18d24e9592e25992e38a0a530a936c505232134e645a8e2c99e305dcb5692e28c9f0a141b8826080b733c4828805b008234e4a9b87bb115a22843d982c90c9e01c467884ab2c96192c9d0939d0bbe49b417a91e50c2a5aee2848690a4db3fc40389181036a073c0e681c923ca189493696ad0d1234041d782690e4e5af2b4cd6ad1f21592e6789698ac7b066cb4954878a6e35fe2ba94868c9f016c3278d7ea723118c2138880a4db49b47c152a78336160c6ec51cf8e4e0f528d6c1910ea246b236bc1a72c7a5a3a085c10b00fd193e678805b095a01948e780e3028e144426288d106ee026c2a981b5039e072495382c911ba1b5c3278dcb1a021794325817711714a9e7da881b24d91b5e15c82a5028e1b5a8e7ccf11fb633c402d804111ba34e4a9b87bb239e4a9a940d2312301473e288806500b633c469c939102960104a9b87bb115a228416484c711ba1854b2c964b0c9614249ce8691239e4a02b25c0412a6e1ecc86a87bb10260b243128ff1276a3edc918918105ea597c85e5391808254dc3dd806511ba45bc953d01711424a9a8e7c05b0306019402d80412a6e1ee43f781b5026a4e443db87cf0f66435467880a72c96074c8e75391891607c28e7c5df00960ac4b6382b1009604d42ef96bb27221c5c9cd82270061193e6a38d4b241515ee327857b0fe535ee2c1816a9a7341cc678cd39099a35ec6788e349b3f4b1c0574cf19af6016c03285111fe213142a996d106ee038c0a391cf013606d40e781c919e2367c90556d180b635ec46e96d10f6a215caa99056ada3469c7ea4d7b80b634e40208d7b2a7e5b442668e3eada30104032837701c6051c04d82850a223fc426288d12892154c0e782f522065b441649101a20254dab68cd4f2415593e282964e9af7016c0208d7b2a7f595ca9b4d7b80b65b44aaf4d399af6237469c850520ad34e602d8d7b2de2415469c88dd28ea22d4020809f0956146442b885d0f6a20ec45692752a7e12cc2978661103a1634b7c90250b8e1adc60f56f98bbe3fc42888071057a415c8f286150c4a1314b27855305ea4604a249561039e07ec2b887270c660ebc1b48260adef14148c94d399a7238d46bdc05b1af60104b79568f834e16ba6bfc0ab2d1d35ee02d8d7b103651d26bdcd3900b6237471f804128ea5be4056851710ae20eca9f804109661bd442e88ad00e2) (ReplayFast.packedGroup 6 0x2262635c64b249a01fc02084cd1eba3b6c44c87b3273a02cc2f2816d18d631a498e8e2e9db7039c6e9c84d24a60bd4a244b818a2a49346e9451597021454a3a925900fd2e0603f90f1008214548ec85df0c961a243be96f717020b54b9b905c97030aac9068d330f162e02361c3bf2a35145687882ab00fe010404f84ab2c16496436185030a2a215c41d972329351b0e03f82bd0082027c25585030a2a215c42a883b0966177c330930f241a1b0c9398f971db641eab05c07f01ce12acb05570f8efa192c15e80410a2a215c42e883b115a214425992530cca0bd43cb847906a5582e325851111a2512403884c703920bd430a960b2ddf11ec7c8560bac9e22b4a29c85d2a094966b7790749a970b3c80e4cf1a072351c6a585c724b233c47c150f1a49a01fc46e90f12c16514ab86d10f1aa5347e073830d28b252ec68f86a8addf35c46b693029a3f347c981560b808247642f2960aa8a741d480e94531c81582e9369016a1e30b3c0739449202e407417a90f0ab37192c99255218bca19a2685cd091a160eba8abc44922ae110a670cce10f714fce28587f29ebb1424b054dcf8ea25b4a03fcdcf05563d74359807f1ae235b4927c621106e143c553934d0c8a1544303872723da566a6e7c4ad008219746e78f5d00fe493492793f32a421eec3fc87b70f5a20f49ea86b3106e015cb7782851c760914089807caddf2a9c38c850f106e18849a686450e4e1c9430986e10cae566e8ac935eaa43373ca6b53f380fe405a927c6b30bbe17946a58d470c42143c553934d296a18f42a890c50e4a47ea03fcf5d1b9e010403f80af0f761ecc45090d70a0e1acc31088370a1e2a9c02b87190aa2032c17a86a70d4a192432c8789073a47b4392863d0bbe19a203fd24d00fe13346fd4f5daa4241d47ae952127e53d763259521249e373c2558f5d00b247243dd88a120ee5b4c3a9875120ba41c416a970c9ebb54846e780411eba566c82e4f5daa423d8c9278dcf00fe0b54284960b0efa3d742e381a729ce2e62acdc64b2e6e3d8aa90cdcf00fe01042669521249a3814ab4d667015d54866e780411b3d4fc6a3d80aea49f493c9f89074a7e7493471d53f19b9e493c32590170bca4fc4334524f80fe1334927924d1c81493e6e78041249e493403f84cd1c4d4b569268e30a49f17949f94dcf85a20b3c15e807f1b9e493ca9092d4a49f5bbc24d86b3249e0aacab4835518e231bcacd524fa49e5bbe24d84cd0d66405c15583551ae235b4acdc30b106e4384acd4dcf85a2373c82e8dcf00fe133416892d5a49a38da6e7c2bd0956373cb87924d1bf638ec72085070c964b54b51d5671c794b56283924d18de390c6388e410556126c0d385c729ce4b543be8e0b188e27b42c196a32ae60d04b775725a1ee165a96ac09f0afa4b54994572180d61322b87cdcf057a01fc25584cd1e7641dc83a80590c961434b86960b20e15c366b690751ae241dc155849b034e539c9e6877d1f2256042c1957305ea5a8cb77d6ef07be5c1e0e58476addf566cad18141075e0de48e756a38b06069cab985c7005e08a411396230ed60ebc1bc9304ab370074acd935eac171d44325809f095615d49ca84dd113212bc6a954738db61dba6e7c2cf1b9e493e9268e269b9f373c03f476b8eca1dac91786e50a7a154492d91bd8a5a377601384c49ba75c946e7c2cf099a405a6c0c52f0e961b5a6a9c64b0ccd34f638a86a489ab15d42c840c7859e0b44793407f916a01fc0638f2282a75a8ca8240c789aa054c155807f018e0af4a3792f51e7a069c02087b5107602b425984b102ee177c2978efd261e098436b85831b5d135603f972f018d054e79d807f818e054c45a80ef008201fcb9084d50a0e354c28382d11a8234f4a62885510b2435c3d6947880ff031c0a9807f249e141c15582d1057a03bc020809f0956531442b87b5107602b425984b102da177c330852f261e098440e85730b1a38dc0bb8e3d1b9e382a03fc2ab02a6031c16882bd01de0c7c82e849b1c7636041aa86b30a164bd4168905d057a22d4020809f095641d46b58d6f20e2192c03f8d39034e02b441d881d02ee12cc25885731f22177c297930f04c2373e36b8daf885605a26c0ce3b1ab30bd428580412e79354e24d970f0d665314b1c885710ba215442c883b115a435c3d684b328f21984b7e8d529a8b20ec42a88590966435c3d6953a9a731eac3e0947889ab22d480b40c7808251cc79d8153008202bc3db87ad0f42177c45a80ef063e031cb8b8e2d00b246f46a282850d664d32063c15300821e842ef80ef0556135416a82611a723564b8b88b5063e01046e786b3018d34e615587a10bbe0b5413094bd0a5e010405788b5063e5c5c69c80c70d66374c3a587510dae5ca46df8dbb00fd1b5e2e3968e818f01046d58135093602bc3d990d7297a14bc3d085df06aa0bd406391a1036a143436b934d2e511b5e2e386d689ab01040a980ef116a02bc26a87b70f5a1ecc86b831f1a7201646d591bd1b5e5bbc6e7850724da46840648d811bba582a6d7c04102a603bc45a84d51a725c5c82e87532dde374a69cc0411a713566b8b8e5c9a735c5c71d44d5863e1accb8b8dcf2e6a41720a9cd39059e13540a9924d2e19054e26a8d39249a5c1c6ac86b305560af4020809f09565cac24d835305ea5ce42838daf298a))) (q (ReplayFast.packedGroup 6 0x370c99888c3015a1bd43d987b70f5a5bbc72c962d00b24e149a9810b045a04ee09d826c9b870a648398dc3053238fc283849b057a0a6402084ab013e0164b8584b309620444086935323321eac17a801b06aa08cc155901a9b870a6402086b32e864cc405687b30f6e1ed486b87ad10ae53146e38dc31cb242e4286953aae870a6483982990082531442b885910761eb4258811126a638faba0c5c916f50c761ca831c8ef31de40b25677856e1ad416e9676ae7f0b7433f8769265943e6020819521f25ce2b9ec5c913915ce63aa943a9e0b06e478257378a2e41722e7c4eb0b6509b613685cf28495cd62b38a0cae5f54147a0572d8eaa1662b95c0411a1a5ca62ef970b0965546ea628e589a830104a8d94c48207177c15e81030a0e010427c92d91a6254149fc885510b208dc86b87ad1a8251e2b91c76d09f21a12b87c041096620f442c94c51fb55bde31c867eac5b40ec72c82372709523e35a8892a7030a6479f5267a1ae4682689c50d0afa0704a474d0d8d6a344a3d0c76d1b4d0a661b987a1271a0a62401cd0d20e10a661b993c50532200c214905d05a2010405987bb114241d41688b5f970241da401d475053201fc1688f372dee3f5a3d0c7a1278a0dca3d0c8b524cd114682e8b81207d10a60c7905c860f0c1cb16429986e60a649c6970e85335c3c16a8373055208b440183ef00ee010418f9723015e1e843db85df0f9e48341308371030645bc5878a6b026a10c421f8429022e2db45bf8b5f01fa0edc397845127020a62b91d723100601fc02097171fb55c8e03f970f05aa3c64401807f008249b478f86b316f95c4e38b87130c895c3e45a901728ea200eb878373271a200ab88c36906da097ab87c2cf06e6200cafa9267a03a01fc7e29399202d200e933880306e60aa402582bd00825c3cb7b8d711ada060c97a91a7266241c43db85df0f9e48341318261261e45bc113822906e20dfc09a961b245e045c07e8f9103420f7c0b4570f86e60aa415e8f3b0306469c99887b50bbe215c906950524b320dc7a04803a4ce0dcc15e807f008249647ed92f52dde3f740b681771ede200cb85c83d10b25312401c5830552012c25985df241a098c987838f22de089c0b4846d100558b618583aea4cf499c1b9962d059e405cb7bc1832ddd58b61678f2b234e1ed442b95052c595bbe0209699815a5a1e3da8857298958b69e28f30abbb0b4471b426580da119c1325523a18a0d5a9c0d5dd0ff5499e03f8f5d859e3f12132c12f04c93ade862938084cb0994442c3691d6d200640082908c9f04dc32747ff8082060c09b91a726621edc2ef87ad0f9e193e041864f0d750e3e16a81a1261e2c821b9c38f1c761ffc7ae9523110a0e3c3d085df24ce417446e8041015e1edc3e787ad0f661e842f085e3116a0c7c2558372a4cf0aac020926686e741d46b58d6f0c960dcab05d0750c965a62933c2d524cd221645a838f202d0dce0c4809f0a121fcc2bd8579110a1ff409b92f70d76020c02e83730521548e1c795230556576aa91c38f057a3d74aed804124ce177c8ec526784c20dc40c1813725ee469c006962c9ebb499c1c7c38f0ffe3d7446e93991c813d761c7807f1c2d345e0379686871f51d4b7a87ff00e23fc468b82ab05a20af403f8f5d2b4646041c788dd1fc151be8b89274871f0aac03f80412a0a215c3da883b24ea12cc2ef8fd704c20da41c7923123f305dc7b74f5d80e201fc17a830d1fc2192c282950510ba22b48fc4d178ffe237468b9399116a407268bc8b500fe3f123ffd46f0ffe02ac03f80f10082345c7ae9717116a010415e8e2705560d4ca628857107612cc2ef866504c245444e74d1780823d74b8b8f5d0a0e22d403f8041298a58e442a88592a36435c3d68d1728f1546e283885710aa21643da90d70f5a49d492581e326a53d763ff80ab00fe03c4a3a82bd2e220aac1ab86b31e863d747a0546f9c763ceca91926780fe3f6a6acc7531233121420f47ff8ffe38ec3ff8d591e751ffe17a80ab00fe03c40208919116a499ca3782ab12be5c5c17a831f05a21ffc4e6546f9c2a06f4b965267916a37e470382ab139a1acc19b8e0512ee3d76282970e8fff0cfca62943f2e5a26f442b806108aa0edc3da8293015a1ffc0f2883509192466055807f01e224644bb8337139924664e68f5d05560af417a807f067e26f4933946f00821ed441d9275096607940f485df1296246413083c7263b049c0a65267ae16496603f8f10a3b3060c9984f5d85ea3d72878c9bf0f2227a27aed70b2e2114562d4877680ff493403f85151c86133483b4dd38d960e226b2c1c902d5347e0cc821880ff01fc6e985130d663594073830d28b2145468f86590f121a9438b930328ea374276dc58909e1374eb05851521053596073945901ae0c3415e82d106b2126c24e8d651ac226d2635cba50f222e825c0c7532da5145603f8b8124b22e0428a924d00fe133446e8e409703145403f84ab170231ac32580e711a2512403891e503920bd430a96ee98d7192c926807f099a1414635877d1db622649ce96d30bbe1d4c07385111fe22344a24807124ce07240e783050afa319c70689b519e30b541c74c6b8556493407382bd05a231bc71b8c712e26144403891e50c520e3c8b64b818c96145403f80e7008212ac5c08c6b1eba33c42f286691ba6) (q (ReplayFast.packedGroup 6 0x177c30285f51dd200849178eed105e41743be90fd1d1a0684b1381691642477c5ed912307be10b421581d10a5a43142ae8234a1fb06e49da857d21f920be0c28375059a1d4c41754bd8c9622e2a1ec44117253786b1393df1bc14ec601f82cf01661eec450939d0bbe54f2517c4f50c021ad4afe853f2e7d287e16e86011a1908d65168a1f046a28ba9ccc4fd27614e3639486e4a7134e04765538593fa53b44a753818ea2354a9a9c4fb014e4f0c2c1819f271135660728e3a905f3564417866ca67f0efc14853318e020e22982d32f2e454bde0269162a5c701348d752d982e259ba94ac7e710fd306e80a82cf1d81039660d80e48297010c0c28375022d039692692950296039403290eb1d814a56072806521d64a540a59066a52b0194072814b21d6362c7ec523b85a20b3c8155201a0b60b2c80a51d986ea090a8ccc2dd240143360c78375219a02ca0a5c14b18370adc8fa414b856e052a3c3d2e321e9052e072809b0296050c3c38c1b060a0c24652515b808e5b2a64acc9519260eba652cca519420eba897c04b2e2143f63ef88790b8143be26d85c08dab1b541154f5f8efa3aea78dd58d013539660bb8fa69a3f072468f4e218d9e456a6e3c5c7188d040e02087b5107602b425984b102da040a6e1c3832bbe19fa6d7c22b252936ae0b5816503320fa26b1c76d2df535062af950e98370394a244bdb8eca56823c3c78701ca0adc04d924d271a12b4032814b02863fc428888d128925c0c263925708e2157c2ac90ef03b22f6c35a96290c8e177c9a28d7497b71b441b49709066e0cfc0aa973103421dba5e8d5db20e51e1e0728065056e026c9c680ab095a57d45e88ff10a222344a249703098e2c3c182812708e20bc415b814b0abe157460d939b070243bc36887872e120cfc3b88bda9a731b4c8974c1b86d60fa4369939a961f48ec5874bdba9ba419488a8b9497a3039415b809b249a029c35a851111a25124b818471024e0c140a5855f0ab215740ec864717a213e42c184f10ce216aa5e8c0ab036624e46c7933f031636a25a7cd0f03163532587d4df20c1268e29e852c854f09849878dae85370a9c14d83ae9233072c1ef963c900706dc87e95448f574bac41f90f72a591e8e25984b10207177c2978da68037006c3d1810312321eac4d197191005268e35a82bd25ea268c7ff81832662177c33f90b7278a42d42e491230efa308a4d1c9a32d0e469a4d1d2f51fb91eae48c810300361e8cb1982b70d6a01043d580af0f6e20f425985df1a365c6482e8fdb0c8e4db480b837504da268c1a39077090a2f423d5d6330f562c3c596d50d20b92c3e15e8d0d0bbe4cc40c18fda8f570af4b1980412e565ca415e84f925b234c49cc8fd705963f12136cb0f04722d3a081c26d00361e8c08185df0f5624646e393309233493400d47ff820a05a23d5c0410206177c25988430f7a370c0574103ac660adc35a80411a36040c9268dc701661eec3db87b5105a20f442b84b10a5e191c9b687ab0ace026cb9b94751e563d8c78c8375090a2d3c1a38bd08f571ad468d8dc7020620ac3d5874b0a2e3cac7b18f1906ea24623d5cf270c8e2cb460d936d04722f6a136d2f51e79040e79b82cb1e45006e1368e3b0f56010400d80af0f6e20f425994bd053212ac18f81028f573cec136c01b28e904363da88572a0901e611e800d00f2045a081c6f5015e1edc3d687b3013e09b200dc7a30ffe0a6418f801b020641740c7810d1c75040e00d87a30ffe0af435a81031b56346c2ef91d92e1d040e97a907080371e8c3ff801b020508be71b82cb1c4d040e97a81031c7a4bd414c831f021a04ee0c7905e821b0104255813a82070af43d1804109f2040c08680ad26621ed42ef885725b25414720410d831e38da081c299008212ac18f813b0f46141c0318041031e040c2ef84b31ac608ba081c7a309f20af435a867f25b21d9c08182ab04c245446a2912482070af427c92d90082040cb258d3080374bd43d187ff057a5cac71e82bd00365cac97a8d411fb9006e15e972b25ea126c71e92f5057a1ad402084ab013e016469c970b096612c4088810d26a6534c3d582f500360d5411982ab20311ffe3ff8f3a9b870af46e14dc78306063c78a47ff8ffe4bd479e8dfb09f20af46e3927526621ed42ef885725b25cba6e3c18f1e6d1ffe97a82bd0ffe38046e1cdab1b8d1ffe97a82bd0082370c6e38f1b0306469c3ff93310f6e3cb43d687cf04761aea6e3c6b51a36177c99881831e21370e97a82bd1e7a36ae24d86b509f21db468d81a7083a50f42ff93052b8e0e1c6a2c355063b0e5c18e4d398a0e4e1493a82850f660d5486b960c918701046a288568f631bd4298864c8f470a6483993810f460104b4c829903063f7a3d1d24d05321e8c3d888c31c42469c3da88572a35230e3d187b10532016497b8fde8f630a6478e91a70f6a215c28b8f5e8f471e8c3d88299008212ac04f831f015e52f43d987b70f5a20f425986f52e323964136cdab00b252dc1de810b046209b23d8c7a3053251d47af47a3a702370c3d1413ba66204ec46147a385320104255831f0f464cc44618e3f027702b43db87ad0f661bd404f8059270a4d4c085823702751e8e14c818f20c108be02c80410956027c421883b0f6234e49a994b7045e04243d14dc385320104255809f063e) (ReplayFast.packedGroup 6 0x44be266801a9ebf0aa489746bb8d763452671c16d032205dc695838b19c537861658d6090ff0dd469a46bb9aba0e741d086bb03b221fc07088d090ff33ac8f2839f073a0e4c1d08ca502e2595c93a46bb9aba37846ba887f0a2e215c42c885f0f6a477404287ad0fe2469c8f992bb030e00dc09b90dd0d7650ec0f981b508121d2c7af8caaa57747743da91a723e6029cb128d6700a246bc02b9350a3e703946309625030e31ec868c9a3028921fe868887f23cb0394637487f81c2140c2ba958f11a221fc0da918f8fe24372868c50301ca0dac1b790d118c213340c38137195a543c46e854d197e1d7411a81b5197205ac1b988d12302180419a9422a1a33784281836b06de062c86881b302c606d4053836d06de543c038854d0062594401992bb10f143460c58503234e1ecc3dc884b21ee50ec3a5950f21d23d7a2b5c5c90ad53d7e1b5836911a2460419a833d08893786072836b06de160c1c5816b02da067c0d081b51bc23d7c0b6803d015a1ee43f781ed03de04dc63b848519153d7e0728c61099a32b446e8543197e57f411a8cb89bc3140c6f08c61026e07b43f78e5d90b6145a6f0c03d231d36be8f995069aff0db41b792969ab3067c1c54bd180ca4b8a5afc1a1071528fe971944700ca03d251bc2e72be50e2e2c1838a944b06a43b682e70719287616e82ab0c06107421f8260941b13e499687670cfd17fe2ff8c5a92230b3ca1a88f5a1a24e72479c5751c9d22e60058011294d20beb6895528533133414c45218a5e12fa228c18d1afd0e3e19a918086e711444684235871e08d41b9850501ca362c2908ded0c9f15d4aa980710a22131c30a97030a9a141442e8855115a212cb2796b10b7d148607285112e06154403884c71fe2029c2a1923729ee37942e985df0a8613cc630864b0c0a18a46f9922f0dca1df4417945728ba1cfc4888de11bd111461a09180871f0dcc11a92d1026e01c428885050c96131c30a95530a4221740c388ad0d1e1444b818071098e3fc407280a7071e1142290d55310ba217c3f888ad03da5ac4b27438f8aa612b42c5838f2a7a150c2ae855b0c5218b451b9553147e23cc47a8a1d10aa1bb4a5383bf0e42148445f88610a750e3e30f8551071d181eb4885b0846b0dcc07282351bd6060c2888071098e18543038e570c9e3972303c0e5030648dc9d88e2c846b0dcc32e8689014e181c6588caf0a2201c4b8184c70c3e08d40b6818702de3b9c74684f30b06515c32d86db28ba5a449dc42358c0e04dc11a8ee70a2201c426386150c9e3bb23aec1ed2ca2212c3f4464f8aea1424325877d2dfe1a3c426886a846b0dcc2849237046a3aca303c50900e214442638615234e1ee43f787bb115a060c09b864b0d220bd48c081b503d90e3e279953d0a8618143158571029a0e4c91786e528ba16aa1b9c38f06e6362c282955f01ca01c428884c70c2a55943be8df286e70e3c1b98d8b1d810ece0c38ee086e700ec26685050a32215c41d84b30bc2178c8fb852f10b21eb442e88ad10aa1e1c0728373095601c432587d526a214cc00587f30c0e0ecc8f286151ebe1a3a303c07123ca185434784518efa3bca1d9c8590f5a177c42e88ad10ae021432583b3057a193c0c2816f08a201c434491e50c0e1854a928e9488a301c48f286152a4a41921d9c1370c96217445696fd10b21eb442b808523060c7c335874b0e5a0ecc0b681850b5e114416a85112e061574512445180e232a43ae91e50c2a1df4ab243b3a6a2017409b80830d7658841d9438f81ca0e3c32584511bd6394c71681831171114676180e5071e015401a8451030602b43dd88a1141a40bc85082cf1b9e429a506c035030602b43d984ab013e192c50688b98bca0b3c45c4a0da72a40e2228c45117a240bc8d382cf0f661edc3dc90d50f5a1f3c3f78183026e00d40538071235e14447f891e50c3e5c0c2a893b517b63eac0d08b5f276e2834297855d0b5d2f4632e8bd100e214440728373098e187c05397030aa2154c8d387b90fde18946d78b5f9fe201c428884c7014e46bcb818553030604dc31281a12a760ad4ad081ec88a300d405380710a22417421480ad0f6e1f3c228902f026e052c07d803104fa131a228d05d05a200d421480ad0f7622843db87cf08a200d409b82d10bca052c00a90cc871f35645af864b071e3b7c09b80372c1a12ac0388511195e32c4155868923ca1894b81854d0aa61424b6a8e8d0c0e54ec2ab85592beb0de424b83d4871f2d7c01a864b0d12419c1c781372bea41c21c7c0350956469c3d987b7107a582c0388511098e18947f882ab0b0606841c5838f0bbe12d429786079fe201c428884c70c4a0aac0d0858307160e3c303861f05aa5504a738bdb0dca589c1f184e30e91583677395f58a6e061c25596a911f55686288970300e206d446880db066a294403d967914112d7e0728e3b20ba2d7c1688ec2aa83154447f4b5fa0ba3b0caa087bb16be4172a9dd231075e0c2406d552d806a4642a8dc4e70b65213e427885aaa1b0aacb8854df8caa0fb25afc8a116bd268e297944691ff04144d14801878e23fa1d9c3b31001343615582d90c061ad420e8d0d04c2191c3b395be871f33c4918838ea9bb216c28d54d38c12191a6b1c4f91ac54b3696695fca3bf036c19d80d4846b32bc658868909e6150ca9e95fd0976))))) (q (q (q (ReplayFast.packedGroup 6 0x5b49dc8cc6948b595c05c8d150a0235f416480af292e00045a98cea8d8f215c42a87b521ae45ca280c0b90a021b1c5a7887f9b060bec66946c7948a1ed442b85011a1e32d443f86c719722d7c28d84d30a0a3424b3f88b69973029c52287b510ae1ee487b8501196a345428a80b9063e146c65c8d74969f02e452287bb10261b1c68a965f1b112916687887f0d8e345405c831f0162569c5a7816d02e22d7c52282e319cd32e628288fb1b6e01c4a2492e301f1140643f80b9063e0e741c9836b06d2129c280876d088e05b46c486c71a1e02c43da88570f721fbc3dd8813196a345428a80b9063e122c28e851b065e07bc0f98507050a06d409a807b197203d404d8c648a031abc5a787b510ae146c2808651196a49ba695c08f011200c265cc5131972095a5a7cd0f10fe1b1c5a780b89a1f1454a9d4d07a3e207ba65cd1d701b12d3e18f80b12b4e05b45a782e3148932d61cf80b9063e0e7418a88dd06252c3627a86010cf921fe05c8d151ac2120428a831f10fe0ba41ce8393093e0db41b48cb90096596407a8cb5161932e605c8d151ac2120428a831f10fe0e741c9849f01f22c3433c89c0996b19ec9e3487f8172145468a86c7063e0e741c9849f06d235842408975169a03e407a965910fd1b1e28a80b90d8e281ea9d82c51ac11b1e28a839f073a0e4c1d086c719491dfe02295590a6e134ca3e46c781720c7c15e8a4502da0b0469a86c71ace0104a3287b70f6a20f442b877f2a0a12cc6c185df0ca25c8c9758d748eff1b1c6b38369099a1aec63746c780a60b8c95d46bb85c6180c9164515940a1aec5038515017231bc6b38d351a2a13343bf8d7d144a1b1c6ba4c85899a510a35dc0b9140e0c7c1ce8393093e34546b084810d7529161ce839306d60da42538442940f145405c831f06da0da40278c8501ee281c13386031489281e18f82e5140d321628a8d67190a484c05c831f073a0e4c24f8d611a2a12044de4c85809e0da41b682e104be099c30186390c6e0fbc1168515148a0da44fc81db1355291605c831f01ee281e02d8d668a2b0db41b480510a2a281c170860904cd286652280b71289281e502851501720c7c65a8d35140e286469581a9190a4a2250cc0b9063e34d41c9839f057631bc05c83a10726053418f8cb5051a01c407b8cb8940f345405c8393073e0c7c15d83a1029a2864637828d030e281a50cc3a10726053405c839f063e0aec50c80b718de333e1468cb9826e245250cccb901720c7c1cf83930742333c50282bb029a34546378137143132e628a8051057a53ac6ba82bd0a2a467c0ce8cb500ae32e40328ceb19a6141c07e92a91a2932e605c82bd1972442a667c515233e06740b6805129d632d46878d4d19ce15dc66789a30b25333e02b886b21ae435426b8071199d14566b092e90172345418f839d0726127c02884f70dba1b44240851522164a2458682eb0eee16a4a0145158a2a02e465cc31f196a321603880f68a2b4ba46be80b925d20c7c163851523a20baa586c36b06d228fe4d089b107fa271228ac39d0726127c05286dd0da20dac1b4910b233e536c28a8a3e94af32141468d508d7734d415f831f073e0e4c15d8c6f051a0dac1b48b0d14ae02dc4ae40b99aba1aec68a91f3017128160528a04996b029402891ae817302e46694c9390ae51dc42a4b53a77205b40588afb996a1eca05cc0b9148f599c8d3494786d60dbc6bd47a9a1ee23ea0b5c18b199902e60b580a5140a1ea40b5894715f6291c052836d06de324c0ce8cb500ae01646418c770062014402780b918f62d4c6344cb5a1ae4d6a649c7a919d52bee9dc8d0518ce2bec3ea8cfc95f7341468386dd0da20dac1b49289233e0b6c1a3877719ee1d5c0c68a9d15260fc45564ae780864762523c8552cc1285e16d81ae928f05ac3d48d5919d505ae3d4839d07420dac1b78c932b4205ac05485072a3e32d465c85070dc21b441ce86e307420324925805718c235fc971804b195a152c64d86130bca14dc0ee8afa8f53141c4a387a9197232d40ba8577276221acb7f8cc48f5306dc28380fd0f5255143f194dc8f53029428387a921ae4e8c52347a9814a1ea450b8a47940a31fa50bc059026e4e9ca6c852f288e36ca50ac507036e547c9254a05809235fa4a3c39d0742053c0ea953b1afa13ec0db95d3036e0da45028947110e34d41ba8d60940b05bc0db8393074203ac0a68a0514270b5c027950c940b03ac1b58369140a02dc6b08a4718d204dc50b8a1307f22852523c375059a2b9a502c369148e281409b8c7706ea31a2ae9c36b06d251440d482db08860d440b78a4ca74b2154aa951f39a2a1aec6ae839f073a0e4c1d091f3274a329466981712ba6582c15e96690161582e0b88f5f1a6a00fcb3480acaba705c40db95d318dd4ec686b90d510054e968f98d5d1a2a1aec9d293b11b1656860de8c8ea7634ec4a9dc39d07260e841cf8ca4a7730e741d0836b06de4ede0ee8162a763469c3da8857276e4ee4b3093b0a7731ac42e48afca76f0e741d081dca763554c66f53a58d760e741d0836b06de33ac0b5c58303ba05aa95dc36d06d2183c13351f39aba345435d93b323e64aec6378cd3274a33ac6ac87d51ae94aee8f993b32427133463751f3a5d2359a5a9c65d0dc21b441b4822d06ea0b342f2861316a547961b683692425) (q (ReplayFast.packedGroup 6 0x2284ae6564b906e007452b564785ca1a02b19d159062558b63519159244916660b68598ac571554a87562989164192b12c4e90cf955be41b862124e201cc19d956f060d5836167864b23594f2628693c8a43348643e2560b80e604042628131164157e60268094aba71d443ab9064a537008494d55a1986630043c78c3490370b2440d559d9a721e22ac9c537032254baaacc4af12f143ee0c890fb24fd551601f80aeaa1b00840138096a9cb192c9e654e38052008c04b54d9832249fc3a88ce0a96315d428580a127b5525e16082c92081521e2328471044151f6a378c52a8e3314ca379470a8ef11c418d546f8f2251baa38c78d182551be3c98c56a85f1e346054f7186720f2c7b8540396e62e8c3c78ba4a7a321144635157872a124c2359156a78f0b3c1649020a58b010496284b4a76341ac76682c31d614e9eac980caa69f13f4916532788c60d32991c18726c94aee24c8222a5631ef4a0a5171807a4be48b896f0a27f060c89f91a6a553067c16f8051018549be2ba859321ee216caaf522d832e4d3a909c193290d47ce24281f2821700dc08551e58a5e4c9a8ecd5b70b79475e2e984c6a35f016c079516d85ce53aa401c7df21ae200a8b1d40128ad433603584c70c5a025a744c17f24e9376e01a80b29bab0674ac8488f8e1e172c4474b4b96960b14160902a969742141659020952f2d2ca728a9715160fcc5464a97880a0fe454b4db785964132094c127025203526daced902f63a224e2c78d138936ce32985dc82bb0f4c9af412b825605749584daba20a11c406a4d7f8a2245b26bdc17f015914ae0769450825b14ac09681069a5f013ca17415b833e160c27d85c7239603b42d8964702b533ae02c95f899bb02e46d84ca78172015403f86e31acd2f4602a865d01721b74368836b06d2126c66e82d5034e1dbc22246e380a60aac8f246bb8a5e04720abc7df02ad14560d1934a80ab145402a8d66821b141c8d040558a2a35f435d8d2f00aa1b8c1b486b51906006c6538bd1008233ac0868d8299d702e467580ac97a31b741ce8bd0994f010436e839d1a7e378405787b510ae54146d68bd18ca2144c186962a80ab1b8c02080b9194e05b405687b921ee066416e836b06d2126c222874b17a202ac641967700aa35ec266887f003535ee63f8d59a83a319a697c4cd1a5e31ba6a7d24d18ed33ae0be819519d60e2c6ba4ca786d60da424d82dd08852f4616e8bd0934b133463046e3994e328405c86d10dc64d1c07694130346152c69a83691ac235d429b83751349329e1b48c8385b20aac3018260940b1db4b4748fd8c42191235dc6bb1afa23f45024a0783465522502c0b9073e281450380df2931281e9098c6f1b06541442a90d719a64b5c6ae4a05940a281c65f8c61194e323c522c4cd2a0a4ff496b4a07808a31bc6c184cd06d21414a82919110ae216415e8a450f6a20ec3d68603015a12c4130828527a1281602280b9073e0e740388511062a52643a1918103fe484c05c81c92a7651c41b58369015e02b415e8443264523f66be850f0ca20e7c1ce86af29c521fe053836d06de567235dc6bb0066012c43f88fd148a02bc3da88572cc2334a1c5c19b071523f6502953a90ff490c05c46bb81721aec8b18cd28d7735f4502839f073a0e4c1d088fd194a1aec28380b90082291405787b321ae357443f80cb019a015c0da8c83140e051c04c82852205281e99d8ce690ff031443f46bb86d21aea47ecd7d11fa0db41b48603278d23f61cf80c5073a0c4c50282e91aba281c43f88fd1afd21fe9e2887e9a5f493405c4d0f81ca016a66ec36b06d2126c16a8442999f0dac1b482db19b9332e4d989a707fa27aa641c36b06de320a28ac5151afa295e27a86010979145628a8cd3199614546678a571af9337624d844294af007466e850714ae357441b887e94af287c52b4cdd8a0e014c0268c6f1a6a46843e087b52b4e51b46ae8a1f1ae9333e028953a99970144a9d80531a6a14546658cdd0c0257f4a9e852f2c3e336a03cc00f00f1332e6f08d61006602bc3db87cf0f761fe41ba818f199608f412280150bbe047429784b909ea35f2665c18f06ea00cc05787b70f9e332c00a811d0a5e57f46be4ccb9996063c01980af0f7243dc28a90cd0bbe333ca9e8dd52e72376a667c033219a177c142818f06ea141c02c80af0f66435c06481b50f6e1f3c029804d00a2007405c8369199e1b741ce836f0d6a57f42978647023a03f46758dab09ce16d2667c0f305d225c228ac515199701346374cb986d60dbc0e48c838332058a5e8c36b06d21db40d3844a8a2b35f4028953b00a6007405c8515148a039c9398d8311a206d40e48bd119ce15f40bb946f25f12f4628282bd01720dac1b48de1093611143b68a57aace35d2522cd5d058234d228ac0332cae02ba280c6012bfa155c32340b9873e0e4c1d080b9063e14542808a45014e016c52b8d2f1b6a2d3c07c8c8317a246bc0298d4f057605346674bd180e2291252bc0b9063e1404522805b17a2295a65ad4b110ad295e28a80b9063e03e468782c90a02291402d80a700e2512428884c7235e0bd430a8033015e1eec40988ad0656593c46e8a5700a636da5e8cb4f1acd2d4e1468c6e969f029c5e84a458a2a0e7c1ce83930742329428080b9148a332c66e82c92abe215c3da80b1292e) (ReplayFast.packedGroup 6 0x5e5602495f2af0b0da41e3813b08661084218842f2f0a5d94bc997951b0e059c23381dd2f430394253577daf4204ec218977d126604ec219842f2f0a5d941b483c718b25e4cbca97730cfe0d44bd18465094d5df61b4813b086610bcbc2976508625e4cbca97a12ef91d6e3ad894d08b226cabbecc590cfe0f1c35a92ed094e119c23297a31eee5e64a0397472ef95e8e07a808701b51d6e4a689eb13d226cc4f681510dd21e343ad57a182760da4bc297652f265e542e4579faf2e0e1abcec1c12c1d5e6e09681070a4e15a2bccc2b12f2f483486d5795842a08440fe84932f1e04fabc9d7852eca04ecbb88215042207f42499791910a5e3e38c976ca5470eac9515747ae8e24cabc6c17b02ee3bcabc5c94d136605444995789927626e40a88950af0f061c74f5785827610bc2198c5900ea1894263578380de03529a1c19128da4d0c08f578182ce04b28c9c4cd23255dfe2728276880713bc13b43db88b20f6a12dc4032bd904ee12d813b078e4432bbcc8c12bd15d7e49786ed127557ae03280d2aabb24f449f878d1275546e1908920a7a329d45368a7714ce29cc52886f30f1a236445e871ea67f1bb43798ad895a319948354abd86424cfa55bcabd156e12bc568413b84b604ec10384a492c325944b084af12bd3de62c185aa8277096c7bc813b04b624cc10884a4a24b4f44267413b84b604ec7bcc21509493c1e27e867c9883137ca8d4801900241840c681811ef130b6616858f18812006830900702e63eea09dc25b094a05b4baf8467074e5de4aae95eb078e0da4108958d224a454440087052e8e3c1c0b1816726de008427080bd02765df6a798ee09e0f05b4400958d1b6a013c05e84df01b23c1aba3d74713d53c1ebbe8f071ea15df67c981c112995dee0c9905c965f2cbc2c78b36aebf0f1cbaf5779878e1194bafd75f11094dce189937306295dde366822aaeeb07f4bb9c46703b15dc61e3814c84ff119413f8884aec307f4bb055a3958a2b1c3c68ac8a2ab2b543c68ad69cb3089c1314db5a2aa36d40c88e589b6b45546da425b878e096c892533f84de1b0a8a1c26f267e0efc3769142a1c71c4c1a4c7170c85096e12d86c90e0a0d3c19f834906a20f1c1b4958d241a438c0a684952b4605022e7c4e30b9d096e12d958c9eeb3dd482e576fa18a191a12dc3850e0a1bec12d82112a4e191a12dc2ab0c8e191412d976306ad5db64f689dd0b762532bb5c6030c8d5da6168906aaec3119cbb057678a5a1d2437257658e2a11a4442576388ca1c5c1408884aec34edc0ea575f8d924492baed19b02995d6e3c68b38ae8f163c4e94abf88c60fa2524ca49157e16ec564555d878e118c89286cb07d1447601e955ca137426c16382c91dad09de13b9746904b209488e547784ea033ca3b548981ba52228b8c57d22e15d662ba8edaa51715dc94588aaaeaf4bb41755755828e01aca5052b1a56221d2ba9d20b27355d4647d818710ea1fc40f6574f8ea250ea09cc507095643f43be8138aaff0164abf574d8c5e15c2ba5d159229d4816a0b818b24095d2602480dd017d0f460de93c88253144c03280d7012a025c6d5812907a15d1e1398030ae8b1cfc3c2541b8b2219ac26995cc9db714dca4f424584ea0c6a11fc4e32835001e1228007047d17562ea822a8dbf2f8c1f88c0a8bb708ac36f86d90bb63b6aba1c1bd03723bf2ae1c3a3072a0aeaa53c16d233d232606e88c8a1a705c486953a580824b6294ad4a72749434e88487b32a21236641195e68f03119c2504731a652434ca7d468ba55a4a54b28445f8bbe59ea09cc1b70a0e03f40b793b522124f7c87e94ad0fc61fa4398845f0d161f140f6878126b604e4ae188d89223179448857378c3e36caa31c09f0aea142ca31539b8136025c034939a8cb3138c32c43118622095aaefc5870b0a49523adc72f0eb652fc8c3431984de0c8418c4bcf878a577a549c46704060772545ca8b07f2104c2088a9c95172a4c5458417179d2a4e20083ff15252f26209840117915cc65778ba90b762e425c7c79116792bae5c78aeb0b762e62a37c3f3081a10145e74c53a8e2314ca378c14ae5f01ac02692af012e15643169720ae57145c9fe935aae5317e462d5719a2224d2c0d280f6ae234d6cb87d3fd2abd5c0e27b96ff81ba5422b78c04d2ddf01ac04c536b83724daaa38c77b28e150be3c8942ea55313f49544db7858236da0adc52b02b55b5601e96f0919321fc4644d17853e345a6bfcff11afd437e28690de999f068c6674ce38306338aaf3c45b2bcd23fe2bf88feaa831614aa05489969e522220ec2d90839349e05c8d269b8b01546e2538781524e1a932c50924c955962849564aa975b1caa556d18e7e13c2b65cbbd2bb2311ab5dc7c10f6a569aaddc0fd02f652b2867c28d006a569c86787b7001e56eab58d13d28c95aa60e480e711a143ae07790eaad3318248cd53ff8a0e01649ff9506ad23177c142934cad0f142c05090d70fe600449ad545981ae51644da536ba76a05bc09b936aacff192cb5d567980d60ac430491b92523479c8cd84df252159de03590daacdf03a40a39652acd3343c06e91109007215c40188548bff00e414680808be717cc2ff566781c2016aa5cc28d2971196632c9382aa472124036830d0d6658fca91565f8532016a95fc03b0f5a20f495f94b6ab9b))) (q (ReplayFast.packedGroup 6 0x190cbb1906b0e9a21f44bd8ab08e9b41e44cd89f30642061c7f546c181121d322f7cea51dde3b8c29b8045030e047c3e787ed03e5098e82982c3203108a638986fb2efe2212047c3c7042205340459527027610bc210843306d2023c38986fb165e157c1c384a7261e098c23482291626517a047c3c70422053403b975d2a4e022409d84310866190c323976306a21d340478a5b0bde30b44cd8665046e31243758abd178117be2f78ac7187e2cc437486c117752b1e6188c5116762f0c37686c08bdf19942f78c2b16862f1c61b8321095e42222f7c5ef166d1c7638e8a7f91b222f22f7c6eb046e0efc55e872117722ed425785ee94b721f43328ac690fb296c5668acf14fe1ba4360c26f06424512047c42f0862108421983ef13a244d49e886c1172a1bac047871d0e420efc59b878d16391d3610885c8811f22fc43e86eb011e2e2c5b08b8d0f1a096a047c8bd10461bac0478b7f16d22eac257944f02de3fda047c8bf10fa22f44118b170f1a1d342538b6b08ce0f6c0474b1784b651343958b6a8d832e745c38b6517362c5c5cf82478de6163c39783bf0f1a5742048c0892efa04ec2178431084210cc1f783c701221b0410882472a4e5d7432383512275480e0c881831fed44ee89a93d1032202ac0c18ff71f5b03e468780f492f712bc55c424792f6024436082112efa0f1c09a83712eba091c01e93430a6e41aa123c3c7027604d41b882c9048e413c29b8f5d807a4d0a123c369048d25ee04886c101125df409d83c706d241e41649053048f12441a882468de33d747ef46c1878e1b0410a814d027610cc218842f0de225e436082152efa11e409a919b007a064449e893529ea02b433287b924063fe24bcc9851246163c4bc486188ce1194af542b3885e0da42488fad070e1b24159939a8de31b0410a8089027610c4378893503063f72378c3c702760fbc2198421085e024436086f101125df4430913b13fd218637583c702760fbc2198421085e024436086f101560224bbe929705920b3c332822b13b227ec43085ef069e1c841df896a90c34d048ce90888de308544c1897712fe26144bc86eb095e1bc43c689871302157489a897b069e147c4aa853b077e218445f87208d8304ec217897d027610c421997470d814d064ce90249f5b0aa4bcb46c1811253cc36084bf20d11b0609d84212efa0224a799079059e0b243608431078e00840b193412f163eb29a0d19d2eba126c81246c1a9e60244044977d027610cc1e381fd08ce1b04bae90a88d830b3c4f1866513fe27644fd86eb0bde57841df84a7069e25aa2f7c8c5117e222443085ef0d8214ea94bc0892efa41e289dc66520f144e639783db297e096a048c13b078e1c4c048855f029a432e249934111092ede4bb897f12e6248c4bc8943095e05447d64b8584220532048c14701212cbe37d8713027610bc1e3836909220acc442978512c1024637d8713011204ec217843108420f1c2b3855f070e012c5688091261e3964bb2888508ce058c7bb8a489627139c274976695a31bec09d842f12c127d6b60979692c30f1cbcc838687470e8c25346f1930a260c4b086f1227527ce5e0858f176d27c603b814c93b7016c84549d194de2e5c2c78b84933b525c77782c31d69266e5978a5892c326144b989830dd257b2260c4ef0061091e123864684ef27d44ed84af13a108ae4ec89f3095e273a047caf30f1a2bc2044c13b011210cc218856318821574047801d0989023e09d842f011208542b384330862158c86584ed04565e440478647267231042c197750c865d8c89c827d252d023e1e3808f056209dc6959777070d08ae8658089042a04ec2188421078e08acbc98166845704ec21980890ac610c421790cb098201dcbbe84212eea159c2ae822b063e124415b86470c860d4438b94452f325dc444286e704d6266c4ce914512d625944b08ad0933b27fc4b489f12f12199411b8f8693375cc48a28adf163a16ec589422b81125dd4865813b086610c410a856318820f1c11584a700ca119406d422b8112085409d842f21964ce407a9775086610c42b184ed0982162cbbe83ef078e159c2ae9799094e0e1c1d1844f08d2119436786e70d9a041c1158d2b0c8e1adc344899b103626144c1979f130d266e07a899b133a250c4bd85bb130d267689093b1064225824cdc99d13362664bcfc78d11ad5e4e23397a115255e462c1857f020d5e16045977f9cb20e1abb8c3c72f3d4ce602494eaa32f022ca7597a29037206c89044ed89ca13b42d950cb81120854bb844038c8e190c30e86b684a748bcbb34247a19618f2113d5c3094d0226bbe813b0862108421983c706d216bca038089029a14f42b2821103fa124cb1e8107044e091c12990cb232e0eac201977f0bba59d2113c493044e465ebb29790844f10bc906849b044e465cbb18642a32f191c8cb86b69bbb1ba455e4089827610c421985af280e10bc0258089053b0a7472c4089827610c421985af280e012c217853d0aca377427685830b02041c04497849bbb04ec21884330b5e159429e85592eca501c21085b109be138c3a493391bba05a299cc04b027610bc08393392f0b0d24aa5533989ca02260258089267144e6906979701b644e2bbec13b085e10c42198d872efa1e8427c85630b615df609d8431085e5e4cbca97852ef9) (q (ReplayFast.packedGroup 6 0x85409d843104ee2a142198a870dd20f1c18189f122890d263c68a88860710cc2188a8704d609c4bb28a8115121c5c3c6897b1109022e0a7856304ee04ec2178431084210cc1e3808a86034cfc3748aba81170fbc0458921127a5d7c49d87351251022e10a83ef0692129c227846901160c8452f8a6114aa298c3ce86e90e39022e39590590f3a2b6454d8a5f08ae09bc414880b06020c0c062868901ee03d435b808b2be51e763ce87ed94c21e34531479d8f3a2a7455d8add267e29fc3d3479d8dd21e3454f87358f4e584422b472b95a629748aa832120b10d261f7835115a62b5452e86c10f4e22f441184571531053e13b813b085e10c4210843307de0f1c0a7892306920d445384349842a29445338a7514e6129c2348a770f1a23641a4425b88ca0cf4253424788ca0cfc253414f8ac609dc09d842f084210cc1f783c7029e2e8c58d8ba717162da44c286ed042a0d44253913508ce2eac57887351009053e13b813b085e053c5d082470aba2e42123c277027610bc1e3825b042a1cac2338247094d1cae5d485bb15dd096e10a9135048f0d444c1414f84b6085409d842f08420f1c0a78b671616091c5b5913506a225ca123c13b07de1e34395879c829f096c379858f027610bc21083ef078e1cbc1238b1910c62c743c687ed289a2334411814e90c7085489a835112a9091e39786f302760fbc123880587b61ff641388c10f4f0efc3904247827610bc1f783c70f4e091c3fe47a7842a04ec21783c708d21e9c2538aed06a2250a3fec215174a2bcc23384a706a2261a3cec7fd2899096e2b18277027610bc21083ef16222e245b083bf0e5e1e745c6878d04b620140bd944e900b5de4413479d8ac604ec210842f16c20d8c13b8b890e160fbc1e397650aba1e9c1358b8315d211641ed81230f39096e2b1813b084210bc5b0827717121ba412d87fdaef2234a3f6cb0b22722b7a3d3c2152f2605323add5c701111b0637686e918650eceaf38c54869322f4af4414fa89e053cbba427f9d8a414c160901884f7119413f827a84ef022431a813b085e10c4210843307de0f1c89595c704ba15942b3855f0b5e0d240a680770d82021c3ad9135076602ac06184e1094e119c23281670f4e09dc5de8b3306422e4a3d3c3c70ace1594895822d2b8e27444cd87a7094e11944f9832104de0a4c3fe880505a51e9e2b3863515850ece1e383490276022489595c70aca159c2af814d0d82021c3ad8431086616bc3d391352256129c2338609076629223d3c13b01120f1c89595c70aca159c2af8349029a1b04043875b0c063eb23adc71309220cf4442862b16490ece90183b31d3d1b0621884330b5e0974ae38713085e10841b482b327365434233846902c629242f5cf770fda3b121a4c55f0e26432c09d408f8592414a044c08f0aca023ca03813b085e0f1c044849b0922053414e82a906922212044c08f280e08b409d842f0862108421983ef078e0224360814d0ac615640fe893313d6278c4a6897d13ba26cc4f486eb0cca054422c871102460d8c397875b230e5d94413826b10c61e9c2f583bf0b96258c13c89e48d8304ec217808f01121c1c4b0429d80960a722f7d0d70f950ace02780ba8113023ca03852f01125df409d842f078e04d410895270ab205342b1808b1cb20acc2f78ec52eca0dc436090071a5a3fa4164888508ce2baa360c03d0306591408f45ef856604ec2178211011e549ca0383c7029a022c72c930f0ac61564297813522ba10c4210837102c63d74bb284310fda2922159c13b085e08440479527280e0f1c0a6808b241a156421880c30543137c26242779f3e3fa40b78a488457061c7b940919dde3b842f28eb4811f0244044813b085e10c41e3808f0bde1b040a6975d045208ac7708979056625fc09d8431085e023c1e386c1029a08a4044809104565d747708ea315a201dc210843329e615744fa8277159a2b3c5658ef30f1a2adcbb2913505420cfc43e427782de277c74781670b0e452c2dd827693eb2c045258b0302de3a3c0b3858722963bcc3c68b04856725fc09d8431085e023c1e386c1029a08a40448091045632dcbbe836908ce0acc76889f5133925fe3608089027610c4217808f078e0534048822b2eba17bc4bf82291dc225e62f297991d6908ae047813b086210bc219822b12f10ace09d843108420f1c15980e500425d82115c3c70d82023c0a6813b086210bc114975d0bde02442198a5b04565e1c49e4a5b8cca1d447548187126925ee24890588fdb061c74146c1811e04ec2188433042a5d1c360474da2420b0c75546c18276126c2f7808f012202243608ec52996098a360c13b03fa023c0488089085e10c421086c10e9a3b8425f84b9004213844b98923128605a40a88e8e8e9b25dcaac897e8d834a243a645ef811e0224bbe813b0bde0854360474d8176030401084e102d22eda360c43108665d1c83c45ef811e0244044977d027610bc21883c7026a0dc40a6975d04523a947778ee3008a14dc0c3811f0f9e21bc47d4229809202ea047c13b086210bcbbe8089011e08a421986c113a241e2114c08f078e08440a6808b2a4e0224bbe813b085e10c421985ef0ace2cbc2af822908ce11a4232874d149117be04783c70422053403b975d2a4e0244044977d027611e409a83710bde03ac36084310866) (ReplayFast.packedGroup 6 0x9364d683f1137507f63dd8253114214bc3d7866c82c320dc00e865882a3133401d80590a0e1464a1f944127f2215413783bd21ae0c6406487fb029f1174090881881131334a204087878e021c5c2808882770e9c2534123988a1e346234089810e0f1c044814c811727a44f5878d13d90226044813b078e022ca65912a811704ec0fe814f011609dc04483c72256048c38c855908621084bc58433085e1084218849b2b8e25f4ba383691d8a5d1c1f781511f3e058c0b38105011e161c306909482a30b240a889ff137625ac4ec895308b20f5c1df86ed2c221c820a8c15113661ba439783dd0ffa258a0a8c9b913ae1cbc1ee86f3297e1d7a091c089078e44ac11695c7027607f40458277085e10c4210843307de054449e893b12522484498891f12461ba438583bf06c6048c22c8721157a22f449288192ec609c449b4151936625344f5872f02c1053e043808b04ee022409d842f0862108421983ef078e16bca03824d04ba053410881fd092658f4bcd8151220e053a0a8d63d2f3616bc29e825d04aa1c141b4802502a2221413d826b045a17dc372872905060a4c0b0845b127a24ec49086e90d850a4e4b989b912b626ec6ee898a8507250c4a08951128a37744a9416187b6209c46089e913d6258c1df86e90e41021e0a38086829f16c4272937e810f022c13b80890e0a04ec217843108420f1c1b4828304ba053c0438161014a030c9f284e1094e4dfc23382b302ce04b42b44253808245dc25a4161829e0c040728351027612442108283078e096c043816101121d6c045843108660774126829304a617ac083853d0b5d094e08281670b0e5c4c382836927b2094a180c14f078e096c253846708ad0ace29383b3020d0a4e12e824d02c64dfc88385eb09ca16c20a7c16102760a0c3ad808b011210bc218842108660acc0a7846708d20a4c01381630bd616bc2ac976c8527097404b414f878e0a4c09d8431085e0a0c1598161011209743ad842106d2053c9db802721b5053e04b939b00d2053c1814161878e04ec141808904ba1d6c045843108420c042ac81610526025ca86976100d25d94524445b924a546c4914161878e04ec14183010ab20224045808702c210c447c937e82c31084382843106d2149c08383b3094e03940b081dd02cd05860b0922514910ece1d384672d26059c2a585870bf90c061e3813b0506022412e808b04ee10bc21884210602029411480c327ca021c27084a70ad24dfc233978086030f1c09d8283045a1d6c04582770602096c1d984670922115e8c080f48767096c21884a7063e2b1455c8a59228629f2180c13b011610c4499429381ca2184253428381120f1c895425386d22214922828282a31c54bc7408b8112571c044808b078e180c895414f82ee060c672408b842a172409d842f08420f1c10a814f048e158c21984310b9e3104045808906d244ac0a6830104ba56acbc9868d2d26025c39580692eca0ecc35686b6829f053c0a8808b042a158c13b8089027610bc218842108660f1c895855d029a1304116825d08ae116c2e78c410e3e5e4c32297132ec6094ca8697a3063e1244149445b878e04ec2178089042a022c895825d029a115c22d4293910a09ac36086c282a30f1c09d842f042a0a4c044912b04ba053422b808b02a2116e2f5979301121c1409d843108420da40b385850b0e116c38b93d882a30f1c10a8293027610c4217855d011244ac12e814d08ae10cc2b1808b0982053c21085cf2f265a4c38f971304a6041c36d914b0e562c9c0a88e848e5705dc8a942538e0a0da49bf825308d2491238fc3c7011217dc895471d8d6a184a0a8c15115c22b8c3c68eca85270f1c180829289db180c35b43b389221cac181cc9502de325a149c55d042a5c840a6414f842a09dc1e3814f167a15740a683012e41053e044814f0c520a4a180c62901110a4e044814f0606085413b813b085e10c421083c70602129c442831f22560534116807704d60fbc311829329ce1fec41183b317f113062769136860302240a785d306060c04045813b08ce11a4248871d0aba08542b180890e0a04ec2178431084210cc1e3836922560534126825d08ae021c260871f0bd6059c082971c8e3f3104bd144c182c6130412985ea8e3b022410a83c72256053412e958a829f09dc322813b08420c041e380892256097410a814d029e1c7c055830304ee10c41b4872b0c06129c23387352a1a1c74bc481631f151c7e1818301029e085413b8089027610bc2188421078e0da422d912b029a097430184570e56129c233871f0e6b021c07a82570d6d1c7e25384672a1a058c38f472b89220d449cd471f8e3a129c23397891d0d1c7619089988d1b0d448cb445b84ee191222bd4eb0b910f662e795b88607085413b83c70e2e0e9c253830306a21912181c3c7042a0e9c25387150e2e0c0413b813b085e0d5c359899913ee28043468d8486030f1c10a825b048e09dc4fc408b81160c0409d843104ee0f1c10a825b12750c0609d8431078e0854045824714ba04ec2198431042a0f1c045824715aa04ec219843104ee08542b183c708ca129c123842107de44a418091550e3e2a6445f8ad708b62092045c13b0862022c529813b086610c4543842114f21cbc13b8a850dd208541f783c70f4e22f44118303063e129c22783d88607)))) (q (q (ReplayFast.packedGroup 6 0x142c17d877d0d291c7e6d581d88e1700ec93194b68c4f01d431384c684a3094431e47058aea4a843a8940d113d1ba607586e88df7144ca9146eda5c25004b9146e9a2161b8e50b928886b71d5c9614265861a345c28986b30556212406c835b003a00a413246e181424fca368c04f01791b0623492248947128cae0846302cd168e2d185c88d1b10c4b404613841a02dc0d945cf8df656fa2dfc6fb07920e1a092c125010d149eba291230d05135e070888689830adcac54443835255221edc02102c904fe09f806900ce4af209fc095012e0a9409f43c78a0e141473f43b386d205c46b3436f8bbe094a1b4c36907650dae325850d10a50da66b68d5d017201fc65081710dc21b4432e8d5d0172284c30980ed199e0da469a8d610bca0dd44d4426b84d649346ae41719aba05c418080e5249a48ac05c8d2719b236f4671803d282a1ecc86b910926b6340402b80a925c505c66ae8d6d00aa0c043718171059e34d20eac6152c9d05c66ae830102e235b437183db0172015405787bb115a039c03885112892212426382f51b060f1c30a85050d2105c66ae817103aa35b41c58301194e0f6c1b78d7507160dac1b484c109ae126c223874b0885135e02a865d04ba1b7436887772ba62b52260c0550332574c221c57525850dbe1b5836f02da058c0da8443032231fa221c19100aa353466d94350743436467541d59aba05c41808d6d194e07541d08177032234121d0c055073e0e741c983a102ee339ca1a82cf22ea54f43dd801d0bbe228441b939d1a1507566ae8301194e0f6c05687b30886075426084d718ca442463344d781560154293805522ea54f400e85df106e52f4684873119bd130666d91091a09110e2218301194e0f6c05687b304ba135c2608cda89af09748848d050983069c2e38ac28887110c02a87511b11110e1808ca707b6015405687b921ee1ecc42590d70f76228412e839f073a0e4c1d084430982339c66382cf0a0e4684b6982f51a162a9c310854d0d4a1deca1844c1a83a0c02221c3db015a1ee487b8d5883ab0c0465383db060202ac02a8ca70a4e1b742c586d10cba1ddc0ea8cf70eae0bc40d88a7483ab15dc02a95d3258506b61058c1282e30c0405580b901e2349c63e8cd902e20164371816d1a8e075468081ad08861ecc6ed94351bc2287c6e24443a1ae435426b41ad815606b20eac0b919b231f4693839d0742077402c89471b7a2beca0b417181723364693839d07424ee468081d502e206dc48f43db806a00fc63443bb86d60dbc6b24301860235b21b6c77d21f90c0605c8ca101da333c88b8a131aea1b7436880550cba1ddc6b0805506d21d5cabd8d3484cf45d412fc01d106d097612e83011ab909761dd825f04ba35f41618d3484bf0eec12e83db04ba0af41cf839d07260db41d0836904be18dc221826684bf097415e839f073a0e4c1b683a106d2097c221c04f19490f6e1648d7c86031ad46e284c104ba0af41808527088602e46a382cf195d0c061ed86b31b8a130412e82bd015635b405c844301da1394a788301099a16fc1668d512ab635322dfc39f073a0e4c1d08dad2ab636a21edcd6d1b8a130412e82bd0172110c1ed84e50a4f16fc16782d11a7d1396076910a87b702e4260825d09ca16fc29382cd18d20adc1ed45bf99360b3465544438936110a293c0b9199e353a180cd43195a0b3418044e5859e01fc6a144c184ba0af41b683691ebe1acc35a8a130dc60aac6e2825f04c200cc2ef84c118fa318463d807f017113066b68bd1098232fc6568cc51956133425987532e19130614c8d6688b70cdca2444438dba1b441b58369088a110c0d3876e877f18a45ae430381c2442a12ecd6d04ba0efc37086d108b60c0c2608a130e3a02e40768a13199e015432e86dd0da20da43b884e5060236e46a187532af5139602a864b09ca179469f8c691aae2e0426688a128a5139602280550cba1b4436e877106d248fc2668c6918ee322c3a9837517cd13061df845b0606015412e84c109ca4e7445188a10f7a2174aa29505134a32b2272c30304ba01541df84c10bca139465644c180aa02e41cf839d07260e84260807f19490c0e22d825d00aa192c1df83030dc6355c634852719364fd401a91b30bbe1d44a9e8d4c8a4f015422fc45f21910c0e12e830309cb4b1caa2430399420efc05c911704ba015432590c9288e177c297939d113e43dc6ba83031b1113066568ca71a85116e05c924d077d097612e8d8288b32ca459b878f0f26312a22bc2fb0a1a4e9a229c4cd27f10f762828899109a435c17d90df21da03342dc88b887b702e4074928e87af120c19643c78c96360a1dfc25d0d6e0eee32e83b380aa35b218ccd0f169e36c2180ccdd199e3692149c1a32511097635986af1b8a4f141498d6d04ba0c046ae8c6f06320164669431998de133401d94430a3a595442c85df0f5a34d4040804f050a5b1a180c6dd073a1e24368839f0726359c2878621288e474455390c90a5e155cb0182bb0bbe17643b783130d5a1924334889f114643dc40a8d890602365c181c75128350c0605c81e106022d4c69a430186560cbc59b845309060eec59a42b38a06146c46a85be84bb02e435786b300b6359c06f92892216474412e42939ada328463782838a0609eea3d91c884ef1334a3a426b817235b212ec1a305d5) (q (ReplayFast.packedGroup 6 0x277c8274ae395c642142458fee95c7120c2428fe48ddf1bbc2e585e910ee22fa1a7c3972219091e1a783cb048e1ab2570cb4b1dae3b3415f8eb095bf06f49ab4ad18c5a18cc3844acfa2de0ba2566c60305d12b2e1468e42844f0f2c1134ac78e0e0e2211ec717074e0eac38a91b4802b005411e4abd801e044c11e4abb8282473a55cc14729411f4686c91c884b305e402287d08497092c12c8030956f0e648bf4a9f9d1a05ec7734a9da6c647aa54dc18d2e712a2601d84cd2ca929564298856838f071cb504a5394aa06145294a81a90649f253fc01d0042154429684e70989166e2cd85a726a915a6389856894fb4194162905894f3511c864852f0bbe46c42cb4a638592115c17d80012201298657d91a694b7460c8ee87511aaa4a4a1a7c3cb069e44d2170c2e1233d29566c78a5303263a8a529ca530306061c76c4a539b1e3a723cec46708ca0362218c43122810ce619c879c94974c842e04a1f840e478224fc3cb0686127a460c8c10769285e9b880da917f22fc1da4a13829e45324fbc04728d10a0638b8281075d27d68c296828c1f13d4307868093e700fc16580ae93e313d425d48038a0e200c28d46b98ca21abc35145f18902062487f45ed8bda1ae42f849df85f641b240dc74d10363b1a49bc3fd14c91d3640d874c908324dc42049dd8e3236624ecd5cd2541275eae7955e937715dc0c082cd236216524d4c87b1cb925e632591b2900b0b8c98245398b0251742d9417782ee14e44028e0a92d7310c6228793180d258e2a186d6900b05dc7c88805030605dc9268f6e900b060c0bb8f6f12c625ac402805b007a25e4a9b87b510ae26a24dcc5e527aa360433649a9a78a146c4d2c507222525e6784850728f6051cad3897f1f0d2016402817712f1266ea3d95a6931751eca9b496b830605dc7b789631f42262c3da885712d5262e0a394351efa25fe025897b85625bba4b5c177100a258c4b596611dfd25ae687896a839b0734b0b496382da063c0bb81831ede258c4024979a4563e3a4b5d22b1f350dbe297836e92c73e344b0c65d00aa171c27c876d0b62139c43e895292b7435c32587f3002243b24a6c9b502824aea29cc53902ee3e422d6d6750b5a14f45ed487d8e321c5c2614805832205dc7c947fdaa6e4364876453982ee14e40c88f928a73060c0bb8f6f007a063c0b6887d0a7241844ad8fa5099a1ff414c8f01129a3e6229cc18f02ee21f429c95ff1f4914e60c7887d0a724134266816d02ee00f40c18f6f0b8e33dc67d850328d20444a2093091e0114e60c181771ede063c43e816d099a12ac01e8cf719f633d467c809f100a15cc4b086af0a063ea4a3491932ce24fec299853905821932402c4cd09f2171c9348857100925862e392ff100a4fbca11495b99ee33ec4a8925e928b4954a9e487d928a21f24a8c4f30afe160492a84b90a9225424a2c18302ee3dbc0b6925f0b8e139c2a194f70bea177c27984bb003a48dc0b684c5098e1c6431585ad0ae20ecc67381350582433a43ec18302ee3dbc01e816d128a21f42668cfd19fe3e6c2e389532a7e3eba4a8c4e709d648bc30f89510bb9254e27c876d25fe59d42d8861f09ce36cc4a8c029098d21f64a2818302ee3dbc01e816d10fa19743b6805512a23e6c2e38503232213e42d88cff057a0b046c392fd1f0125463b685c72d1e14bca66487d830605dc7b785c710f92536164971690fb251403b80ab02ee00f40c18f6f129a03cc0b6887d12a233cc6778f9b1dfe141c924883b02a212ca4a8c03d02ee0b247d78f090f4e47dc088944090fb01dc055894d01e602bc3da887d28ea3c0a4a6c05b1f365bcc7d74945830605dc7b7803d02da0c7c1d989450936171c4a6801b1e06141c02c9441298a04d442a92ab043925362e380e7237e5124184830519da05024a3d71b0dad25162668f8e9287312c6268793181925061cc839503b924de49b8b770f1a2dd249bc7910f1e2e9a420cbab16f21e4c5d443d98eda0f6241fc83f21ee210445081930eae165c498c4db0ccd247e2ba87510b2123e606f8a0691b306a43d047d181fa15dc29b92eb107220fc86a87d121ee49da46ac19d05b6467a45ec4fb018515062a094f69147119c0ee489f89060afc19648858efa494c34a84db0c2a16f42a6972090fb141c924483d8a6e12ac2c9886b10de1fcc41e864910c74b4c93e4853a3ba2074a15859490931d448d8974e90531acc15b80ef248e04fa412c2c9273a226445190d70f7a43b4000953690470b0c826481985ae0c0a40ac2c310170a34aca48058a06541a3fed65f20c11ebe987948a8f4f141c26694c28f3b0f2c13a82ba82af53ec0e0857d01fa055c3e0437f85920dfc7ef47718aa2543a3adcc5f2a1d0dfe1bf82c10c063f121bfc2c505820af41bf8fdd0dda3f6a395c5052acd1bb6b2b946c86ff1bb418f84ab00823f147eb97230c9219447f087711c2e0dfc7b7872b02da1d6a395c7a10a5e1cacb1d84cd1fb50dfe3b697231a32345427c81a12c4e1e741bf94048f3b1134130844b07961e9a3b8cfd70eda5c8c32a8d191f8a0c7c025877103421e74367837f2a96113422582ad0f4f0f7c253479d8eda13e4b138d191a2a50123b8cf6f0e563f5cb9186511fc2192402084ab0eb75ab496046ed9a2a3f147eb8d190dda3f6239ac4cd00b24afc3e194d48e43) (ReplayFast.packedGroup 6 0x48a636d8106a4470704956520f8336160c8e78a90a3d7066c8f5520b89be139c9aa867ca4071e4456b51f18a6e0dd400ac015023947ae2c192a4883f064c24187552876520420f51e5870a45ba8f0c6ff25921cf4b8f51d3830a598a429c7250ad91fae42987eaa39f13e41c487070ece16ca8e1c2e72b712c4e0de8b12a38300f4b6c46c189ce1b04354436f89f219f41b785aaa37f13e43b6910706de19f28dad20b2c3546c66bd94151edd46b60d19346a32f28dc07b9576a30b0b0480b517f8db61b2c2a55177ac661a9a8a9c0a9275e13c23f0c7e12559223682e8cef111a3f9a8a6c02702c5451615f9016a2870374885514189fa5d2289dc2d120bd44e689c8e3487af0b141eb5139858a38da89bc18f209944d671e81951c6d443e1588147221e33ccb1151298a7e12ea890c5c71ac5444e0c58189213d443e158804b028e45bca55806909320de455d510d858a418a883c4f92cb544063c186ac891f1c34388848e99bf337c73550ff86461e5a872c577253143660cc83e302cd433e01094fea197194cb7650a9a7fa53ea842d3ad09713fde73d922b1ced3e7e6f880e51cfd36c67788db11dc933de67b8f669f3314bcb0f431188ea0c427c6d5a7209d33762988cdc9efb03f40bc811c9057448c4154d059a0a373a7bbc02126a93dce0d385ac9ebf14bc4f84d978aea365a7aec18b17853c6e0a590609d071acc7414f0799a24272547c19b17822a3c2a283889d3b0dd40c7811a90531acc18f83b3056e0134b8988289d070c3462f93029cbb14dc7794e59a93659222c8c74b23ba16426f0d5ff20a937764ef80ca9ba700f44c54db98afe16aa6d8d22b1be122ee0dc88ba9b5b038c99b82b9251d36a627c85c70eda069c97f867c9b330654b9c4a5b85822c024ffc51b10ae276452d85df13fd1c6e3a8854d123e16ec29787950e3615b26cbc4f50c022c348f284b89b2b4b24afe4d89858e416a6c2ca07146e08041ed4d3d9a7a3d926c1c0ed032e4ad26c0c5752b0a557a6bec19701da4a226b3c5c7044525362e3894c93b7276c7a54d6581be53c26b0c179127135668e890189aaf037c88846e381c21b8c1814b7596ea37fa6aac0df29950b860d182e0946f068c51b4d5181d2442c14982ea9837037c60d96129a9f03a48884b9d96fa2e745b64d4d85860afc8304d4780b63cd26a1c7571aaa488a4dec4a519de26f269fc321176134f602d90a899ef039473049318eae24c467b4d35836a1dec2e14d3186962dea696cdd30f0934668f896aa9a2f028c77e4cef99de4164242904c9a2b1e3c4fe4d0ba83216aa24fc861093d34263b682e722da06a401987a29a0b1d4411b8d529a030f0c1c0422981d608a267fcf2901ca4082114c2db033a08a267ecf2f1a1e40ca67dc8d5033a03dc9444cf9859a5b6a67bc75723a533d63c3907a99e700849f34cef890258a2676c42502c915ae29781350ad5107e15f83750eaa107a094c04901ba04a2673c18d02ea3832672c2852b31338e3268cde98cb19246324cdf81464fb266ec64d1039336e49e9331124d336615890e299a759042d54ccfa8ba1622663c8552abd32fe6e7889b9136554a65bc2e32a650d5e15480e505b21ad4301940906ae0a748724cabaae23c6a653c35705ea50fa652c7532b9a19b244fc89f1937470c28d4c9787124db4ac685450ae1325629b84ab23ba20ec40e859724fa19249ee4c8ba726047263fc19318f714dc2c94c77aaa61d54ac24c5185b631424fbc53713ed0996304826498d321bc3e7811a98cf5d2c35c4c658e963c1a630c2cf059a3a7262fc7171a7931468d4801d0a26038435986fb017e138ca5d4c4d8bca59c2625c2db29d531060b68156846300e442b885510b220ec3d684b309620204118810a987f05e40ab4c378a6e51a2619c19524651e6e3a891c10a3515be27b8051270643243a0936686cf15c4615856e86cb0d941b3879a952f0fbc1f58a9696071c1c5814c3186fe535a616c0a90b0e47ba615c703241d22ee2bb88ba9837037c14949bb8eae26ea5fcc03b09692f9eab384d3293d27fe297919a823f1e3c3c889fe8237047c002811a97a34f1480e4bc9a7fa0f425e3c18319992f0e9fb95529783160cb044bbb936e24e41fd89aa84ab0f1412a838297730d3cb2e4bb7a44a5b443c441d580e2512428882f503aa132a5dac82320420b1c8154823859a208a5d3c64b07ba19a256fc18b15bd15a638c8568811300ec0444b9f87360e9c25046138b4e11043094b9d86a245ea5cdc8510f2d2e463b182e89717067451b413b873604ea5c3d3d5221e5a325c2c2752d692e0e6988ec896ff414417d8f3a96ef3a8c3ab8e9c91b30b9c46c4b7581ca38da5b4c40d17912d9623c947c966300f45984b618bee4c4a5a9c60924511a360fb868c969f0ceca3b430f861e345a5a5c0752b49189e287862696871accab74079800201e259ed713249d0d7e2bf835e967700f48d6477f830e1dfa11ac1e104692cc616897328af714242bd4aa180722a82597c16f1b292c9e2759518964b0634b314b1d85ce03e258dc05b01ed2c5e71f84cd20e52c4e0e08f6e9623118c1e1842109412c2e10b84a6960b1c1c2a54b03878a0e1a580c03f2ad12bee834817b1f1d2bc660d906a95df3b04bb4905a95db1bfc2a54aeb8dd6172ca8585e895d30f04af049df9e72))) (q (ReplayFast.packedGroup 6 0x156c26252d389be5892960c9c1081226aa955c5c913cd4a8e2e389e6a5033fc49404781add21e028ecc51328b1444e273962c8d8313ac3604d85832e36126afd1131abd30ae38c8c2a8e17133438550cb873e47626c7c1831b1d17ee2fd90ca910b1424442521189f24c024adc0a112b51d3632e874c8be30b142f8436b81420daa8ecc3a9254546661d59198a38b0834104809aa3330e9c1898c5ea2cb173ca7451279b6a06c449c4d3f832a4b0a366c6cd0db21dca594cb1f1a7e2ca2844c4fd2c8d319e2d385c888d744cc23586a4930b012cbcb920d224e03d24c1cbaf20c91abe86786ae8adb260c4c2878d130d14a62418b968a4b1c543a086e50a5214942b646af82c636d2328d5510b91043608686af0a1e19443108c66821b1abc328810d0c061074287862111ba45dc14f934c9e3301ac8934f0596263c1478c4f0396263c5c0dc8f0287c31d8c1f084448247048c6214d15980e2e4c1938b3299d3143c3138c9b90fa2fba604d78d181131260e48164981305dc74a4bf593f227f43c689fa97e3311c622878f180d2fbe9af93d3075d2fb610580f897c727044db83f713f526c64e08d1513f525ce01096ae87e70fcc4b9840b07fe26c24b9c97307ea25d21f9c92912460fcc4954bd7979627025e9d21120b92f2e4fc879113f92ebe4fd89f90f2627025cbcbef17aa0ff46094b6995522a641f88a9095572abc556878d15552a0e82e904d065e140c64d4a03839642224e2caa914ba0c945414781a2ca5754419411f9406047c4e289c28437086c3c0822296c710042068bec966f2e5c5ca879316e12cd659b975b16692d465cb8b5107fa2d8a4a1c943285e31243c78c0896471c64674499f933e0fe4a7e499f933e10144d84a3f97ae2c8c1928bae8dbf28fc36f8bf4947f28fc20483fd17d928fe5e583f717a5093651f824d07ee10244cf4a8b88ea11c43544a758f721fbcb394a678832059249bca8b14ea24dc53349eb988e310c3c88c06936726cca6d8b6917ae0fe45f8441393d6104c5f184051815104e209840d17a527ae5a88b9708122dc24d9c47928de536a440c9a712fa104c1fc89eb110226ca844c2a326be478a7aad37f19ae19fa7a3c6b107da3b86358839508c644ac22646b1889611241e1912a821b1ac40864e499c923e42758c02b2915370e3a383e8967353ec7bd4971826e255602c93228d73120c8e246b1814a13f49a4850f0ca21abc310962c867705ec937433996722ca2198d10b233e065c07b410d821a405c46e86af0a1e19443109159262e0cec198810d195e1ac2198c8dd06620ce4357850f0ca218848ac93170677189c1894339863e0ecc357850f0ca218848ac94bb106e52d49af90c516864662198c10d20ba1abc28786510c424564a5d931705ea4f1446e833101e627cc3d990d70d720cec142828d18fa0ce219dc2cb06751ae67238f4700b2142c065433b85d245dc13a89548663043482e82cb0d5e143c328862122b21ae4a5d9317278a0c7c1d9916506620ce641b86450e4e4d7a198c2b506760cc419c8dc312e225cc1f889749c93442479d4b39966e1e3c59c47d180e2512498380f88e6b01c49394677837a0624b31415d8cee54f2086c10d0a1e19443578621106e1ae48ac80252a9904369e2815d1c4e057439a88dd1e5a4c5cb2582f52062043426690d710aa531239ac15d0e6a237473787d11bfb1334640c7a725d51f46b258eb08e6b057495088dd0aea140c28793172c96188417a8f290d724b4c086415da78a05743e887351902143c32e80550ca24c5c357862105ea4564281862711ba131ca5a83af1c02015c39380cb11fa1f0415a87b52b4e392239ac15d0fa2197402a8dfd0e6a1ac498b964b05ea4224b5d810c8d63143c43e86b11dc11cd698b82f50e6937f63e88f5502ba1f442668dfd11ba3d24b71930a9eab2374b258f549bfb50cc89747d18fa223740ae93c525ea37f4283850f23b137f62878dfd0c42569c35c87b30ef6212c553854d0a0650c23e8c15d11ba143c2818575262e592c31082f50d721dec96087d12556468486b88552a0e413a955d2ab1e891f4628195a70fa21eca955c03f099a4aac8c852c1a62e0bd4b258503225e3ce4abc91a08fa3212c9604735821a1cd43e852ab85823cd2770d2ab262d05769e2815d1bda00e446e8e7b00b24c5c357964b05ea3b84a6a84cd0f821f0c41d87ad09665a44a5b52df89ea454c2c392de992315342de415d91ba143c32e80550ca24bf498186af2c96188497191590c42324454485df106e4d340ae863ca607592c94c86af25c54bf69e2850f1bbe141c8ecd3170c420bd435c877b106e015c553857529aa15348ec52f58a1e194435894bb0cba01549559270a54b20dc03992a4a5c739dc02c85070a1e19442ba92710c420bd435c80cb25a71dec3e2887b258316f495ec54d154d4aee0c99738a557188441b830b296a4a969af90c50e4e23f2950c4cd25e92b7e02c8adea53313342558059014208c428b471f8e3e03522edc5030d1500b601685daa52f2504ae0528b86ea49de0c28a8ca27f06f489f526980922e2a63dc18724dd21c693e887118f52a0629b8a80a49305e49245263832a3332159c1c10565493e0c78ccca493141c88494d0802b0dd40c78014a48f0b04ab4524581fa4a2a91fc30b092a0d62919c76d12c5) (q (ReplayFast.packedGroup 6 0x8268468ee51eb203ee52d9034813b027427e9413268e0b7c0b6819701f6419c08682091e761424050882b20e1082685a8f612f3a3eda0fcc6af205d03ee04e80ed09fa043416f8527268e4ecc8d69413063e0ecc0ef80fb081a03b427e810d05be149c9a3816d235a504c18f83b303be07843d8877d188e2e94104820f03f2290c1ae8c15160e55c41dc845517d608ec2028c4f091a18e441a88c118a91ec69d9883d1c0a1ec47b3483d8a060b7c9d984fd01424a64730882b8aea20f2206d66b20d903ee0b680ed202603ec0b6882b0efa311c5d2820f182a24bc2068c569057410c71887b1899a4f0207dd031206a15d463b409d813a3b0c04e87b101f63b04086831f0766077c4d3924d0efa011c5c78a950a2e215c41d84b1096614bc2ef85c71056311a54ac4cd1bd2171c1ba8c471a5a2f824d3c5031cfe269c9268df0934f028425584cd2a0e016411840fb813a0c7c1d981df1d5502763d8831f0766077c04e80fb202e493479d8b8f063e0ecc0ef8a950efa269a1d0c3a12391269e82e82cb021a0dd40c7933d134e1e2c23784752c7a3e424d3cf910336160c4d34a95a0ba0b2c02084f9021a396c2e391c90f661edc86b87cf06ea063c3988ceb1f6e06d4a1091e92915269e8e78a9481f7419c04ec7b1013a44bc020810d171e0c7c1d981df01f61df44d395692e29269e27c8297857a149c6e340fba25e043496a924d021a381472885c705960dd40c7933d151e384a04ec10d0f622e3c18f83b303be03ec5cd8aed056e03bc84e809d2b1a0dd40c789a7238a249a07dc50301f61df414b8b671e9e51ec4f94b67807e4804ab44297a0563ca4715803516ce146a07dc4f91caa3d6481a909d007227cc3d987b721ae1f3c67582970b8e06d4a10948b0a5e03ec1ba818f02392e6e81a8aed8efa2bb25c7c4f90eda069c16e92db23152d9e666956910ba105c2058b9a95db03bc57689fc96571d5469f492f974a0d744978c148f6349343d84aed851e5764941492f880a2f3c5f547b18f623b0c49787b115075d6483849f9a9f656dc68949d3a2ce24d69979310925f419c3d8c31f0766077c086892f13a61ec449a89f9150637a46f68a998eaa2a460c98d8095074a6473849f98a0a44bc28d88570f6a08bca6b493593f244bc7288e61059643e23d8c4ab126a14145418e6f1bca3ad464e8c99014200ec2668e5928d21ec4b384a83808244bc71492631c5d274e497831f0766077c16e89d315062a446f380470a0a043426696710bbe19fc89184cd0efa30a2548d12f0a0a5a8a541ceab225e389a4e9c31f0766077c086893513a627e673f92991be1274e086912f1c8124d675c912f1c6124be76087398a06559c83446af9e5640e4bce8f828c1f2cac5c78b40852f3d6472a94fb1f61077e14b81df014a13f4888934b2aa20b9428a81a5040a38843078aed0c06224ca2e87730df215c2307d2e10c1e1ce495c45fb988e2bf42dd8c3887ff303c2578c0087f70ffc5388b5507f62d9a1ffc5fb08220ffc5e645fb95320fe4548454b977a0c8459941df83be081e02582b11e31077e10381df01e64a8a103c2970bf60b8c15e860303be0434986831701e627e40799123040e279c5e58bd7041e080c8a8939112721abc1428bbb1505081e0798e21062e448c37c85cf0ee6152c39e873b1ca60f3c2508467125e059c10782071236274c08989a6925f0c5c0d88db5124a24d449791651259394e3899127038e5c1c1348c191ca517ee98685faa2cb12bc4ef45fb83be043418b80f313f2180c449942303be03cc0868297224617ec5eb89e722a24e44107820304c2516c0b382af053e2fbc2498db512712fbe5918bee8bf7180c44985fb0b9e0984a2d8633098d17ee30182970df21c4c44981df01e61d8c8b286330bf646f437247ff83321ffa8dec5510985459690692e313cd394e8b2904c984b06640b34baf8e7a10ac3b941df852e0b641558c83021a45441aa831d19ae0a5c16c8603190645441558355241a523ca118a1d054e5dac2628baf0aa6077a5eec0350082394a269d2c309a633325d7d2e3098a157c10e49ef97fe30943c88c2892e705940b3842b12e526c628d885723ba1d247788e9302f650ea3a4c177199916ce569920315510a5e20e89b120b232dc83286030e9213e433e86530caa13aca99810d062e0b949698bdd01e616cc60c824f049a0a5cb7449b1821a180c3a484f90cfa5d14329865509d654cc20e82e525a632dc5ee89b10b672e7c8af85b2936303cc4d84749a61a1d24a99810d083a0c5c172860325a62f7407989ef13f3416483b91bd132e0bec7a149ef81e60a3c18b89ef13f6265c4fe89df0f1a27e44f3856113aa12bc4e64749821a180c20e953305ca0c5c9698cb717ba1d24079867d2582180c9698baf13ce1c4c27585610ab64b8c3928027284d1d262719533021a107418b82e50c064b4c65b8b4b16c22f7407987492583419482c8c19049e4b028decef9218242c49508e688e9303cc18b874908de46f45d786330986156c4f351bd98322f8c826474981e62ebc389872717de1d242b089e68e9303cc5d787250e2613843a486e50aa246f23a4c0f309c613843a483e5224d30664b389c1064a265a5eec04b0562517cbb545b38b56083c2d94a35946a30640898bdc9b87370c41980a909e14b0696089faa5c7) (ReplayFast.packedGroup 6 0x419a23ec51100e214243be885d10aa5594456884b0c2a494c26584db1921107e2668c28839f1e2caec81cf2301105e0e2809d081f1df420b95528817558ca2488d115ae080c60a840b081e0fd45d28c570d562fea20bd0c72ac90a1e0718286880b149c5d242878f1657640e795ea848b105c2058796838b08ec122809d021a0a1c202906d083e11f406f926b034a48f40e28e511ac2384a23ec50313363b7424182bf238e37c40718edd045a0dd42e3928f2ae22f8220fc10d08fa037c0e284b52566107c73044b5a566394223ec50313362302202c503080a11f425a85d1205a3ae406f926b034a35847c4461b90c212822e8cd571d9112d6281847d203a355c76e8a991de111f628d88570f6a4434a6b4405a06a42746ab8ee5058a32d428d4287848a140c32e8055013a043447c828713363b943d885031336330c7788405277637c2202c4cd13ed0a1e086828706c71db465b901c850f043404e82450a0641b447c82871d723bc419183771be10c8e28182978076133461b4287863e0a1c20283771c810a1e28d88570f6a535c15e883b008233340b684cd0966177c449867f284640743a5851b10ae20ec26684b30bbe21643d688f92afa26c40e489731bb22e149834245821a41d404e810d20da415c08680e701ca39040e2c4cd139902760e2809d050e0a5c191877d16fe0434122905d09060d8caec8bb918290d8e5e2828f17650916086851504890a1e0e28f3b038a0a5c1918363096a3b0c0e1c2fb0a121df403182c12b4e58743dd87b305160a1c40988ad21ae0cb43908693279211f438785d10c36070c1c844b5a02e35b40ef4363838a419a191c09d038a414214bc1c50477043483a41c58476197402a81df0a060a5c0e2923d06460d8c25a8f370906146c42e88131e460afc197828d1bf512d6191923d034a140c17d84b50a36217442a881321ae4f2499d81b5107a120c44f832d1c120af4758483da47a38da25ad51f25ad1036100948a8647069427e876d05ce470c96d867f0caa16c46c28f46838b0a5c3be823b0cba01540ef809d021a0d8c0e282450efa140c28d885d10a23cdcad98f3c848b13f450382e7048a149c6238ba5042e0c8c60a41c58efa140c27e82fb048a103428d885710ba21548ee883b102622b442890d710961c8434993c925ae43b499d870f0ba2136c0e281c3000201842de883d113e186c44a889710ce12d4727934f1f4d20f627e883d2b663e149168e2e907b38a49a78f7e881b0bec3be8503081a227c17d89d72abe3e9442a922d21ae4b5c726440da06240acaaf884f2b65091627e8a0705ce068c2938c47174a2f1410b9157182a09141938b4086c7027479a809d0cba01540ef823b052e4044281810d06c6146c42a884b1a264a6471a934f1f150d8e28184fd2abe215486b884b1a263e6c9168e4500b2377214bc23b0cba01540ef809d021a0a5c7a0810d247a0d8c0d2901d20da10342e392991ca20dd42418be11a02301a206c65d00aa043417391c307b24a6432a8653190e457a1b1d08d1e9a20f481442978476197402a81df013a043414b8f671eb20434aaf88572eaa20eca428e04852f0a5c281836320da146c42e8813081a218c24182bf065e0a34baa8e4090c74a64baa8e50881b140c28d88571076477425580a1140e03a494c8e612df249f472c84d50bbe31921b1c0a1206a410c255955f1cb2215c32491dd10760d8c95d902c86c713f41738862852f423484b8f4d205220f49a7979d1f4508ee11d865d00aa077c04e810d0a0624bc1b1829715da10325b3cc47051e301a576c50313360bec28d885d10aa22b486b884b25ae22146f34297821a027432e805503be08ec49784f9052e39cc3be85030a3621544258d131d0e171c62391232b790a5e1b1810d013a197402a81df047624bc3be82971e69269e0d3876d09f2171c6368da8852f00fc27c829686c7043404e865d00aa077c11d892f03c20d8c4d34a9585f62a3e28d89b790ba2154456884b11090d8e79185030a362154425885d115a1df4086836305f622124d3c92f0efa13e48108ead1e4a010414bc2972ad124be281901d125e269c52d8ec88f63330c3d849a7a11a3b544d38db7209a535c3d985c721aa4ca40c78375151e3e8a4d3cda30f63197402a86c5834e171c4a9423b8a0602743d8823b1e6a10364cd8e7084771ec411d8047013a197402a81df081a1df428189a705f6491c28d885710ba21548ee883b102622b486b884b0e42494c9e490ed0e1e174426d81c5038601842de861b112a225c4338ec5096b22c42a784d5096a1b143a585df104219fc15e95ac934f1ec411d8047013a197402a81df081a1df40868ebd12cf140c0f08ccd2ad205b415e82cb1b6e539c62389fd0402085c0798213160e305403b8a43038a070c1dc91308f63197402a81df1e46027432e805503be08ec2068503076e146c42a90d721da000475584a9aad21bb413f43b7a04a5d64756436381e627f43c5846f051e448caec94ed089e570c4db89c117c6265c4a7896718320d8c1db848d05fa070c69d84a8881b04343d8840c925f3d344cd8e7e907b4a6472547b1821a1ec441e48c19de2107c76e483d8a0639fcab38f668f633b2402392470d5f5d6484b440d8a063ae4202d567208508ee32e805503be140c28d88570f6a405404e8f8d1d81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c00e8c2b0989049e16f93b30efa13e405c8f171a4638744fc8f6f033e55040158d2f15ae28345909411128211b489581dd17d6049c0e746ab960e4a5c60a455f896a4134677855f05ca02e40868da3096a12940528fed0a221aac5ae91d50c4a187ca8785510ab6155462d85f30c8e1d9cb6f87088d5733bc82689bf016e0614552455fae92392c09b81851b5d12d605284f923861db40d482e709d20d7c2f9867e889f043476443e1a7be3a4a110c4cd0956028402c93ff298a2c4c118819f1a5e3f420f3c4f91dca3fec84693b305be395409b936b1f62160c0cf80c1005603840b281691eb211b402c81dd26ca582c0c284e91e0d07160be809d021a17240e2822107c2113c23f83ef096a1df46238b670f1611bc14787852246079a25ad0970e423b5223fc4a519de301a227c10d081e3fb21f0c3e1089e1aaa1f0c5030af23f82110c2211d9a3f9484684fd0efa311c5b3852705ce33ba110c22107c2113e3be8417988e2d9c3c5846f051e1e14891848503cf11fc23a8bf30e5225ac0f38afc87c31c4477242219ff63a7c3be84fd05be149c62341c5882e07143be8c4716ce1e2c237828f0f0a448caec844f08ea2fcc3948741188a25ac57e83f703ce307c26682211d363c4c8268e1924d22c4a110c41d0441079e0dc81e7230e28e4413855f0aca219461c88b1185d088657e8c1f099a0f845898167044206749d98e1a838b140c0e290971daa3d347f69711037a016428d8e4b10be12d43f88b252099071648489050eb624240e2475b9d4e402478f93b31c4600ec26692991cb259547e886490bbe422220bc4170efa311c3c5846f051e1e1489195d908ea1d045de8afd1e06277c20e822109fa0b7c293472189fa0b9cba487d51c951aae07280b90d5639042818fe12a0e215c8ee87111de22a6c76e46ab818a140c16e86ab1f3e33dc27e80e111d655240b6882a8d570b7454485df0cfe1da43b186ab0e2303844f346ab99862d7430f875a896b49a4b078fa2838b12d438886ab27663bc473f8edd037a06340e28b248e23140ca83885710aa477486b87a51ece2a6c7a946ab8a0639446f88e611c0a12140c684fd05be15d405081bd0fd607ba25ac50305ba1aac25a93b31de239fc050818711f620ac43584df27951aae28184cd2a0e2a2442a85df21ae19fc3d2874b29223d9a25acdf11cc2381427e80a1030e20aa20bc5031eb23b948558ffb211a06f49d98e5524961f143f790dc82fb02740be84b5021a103c20b454f8a2201c43be85030a9d12d60be8503021a12d484685798efa15e225ac503013a0434072840f096915e603885110a36153e42a847d2aca212c17a86152302528c26544b59ff6395401a8bc68913550428885f31419102e27c876d1a3606841af85f282fb05f404e840b096a01043558183178506ee281851b10aa212c86b877d2e2206f40dd8061160e531c2e085c31282570417f85790e22153c60a886909122082355c0410efa13e4055810d0d5603d478989fd2ad20af429346ab8a061aac020877d09f2140c05c810d0a36333442b885d10aa1ed4428884b29ae0af4293890f048a3c543908d132a823dba390cd21141a17cc8b387610fad1aae16e80410a36333442b816d1076186a33bc1bd270912d6281809d23fe3f62205c10d096a0104281810d0815186e68d95c907b112d62818ffb1eb2146c0de81831925128633b81892d61118e32086470c3e1c9462d86e50ec24b4a0f2c10d20d905f604e810d0b9205f43be8c4716ce1e2c237828f0f0a448caec847523022fcc62283f70efa311c23a8afd0e8202ac15c841d04423c0c5898041225e0f840f28bc287c33c54b218df684431b2c1ca816703660b741c383e082fb140c04e810d02fa088420bc0410a06102e5e38fe084433fec84690ab01ca062c72a8035199905f604e85c90156140c086822100820ae40be8d5f19990ae607a89e682fb02ac08682dd13ce05f407842218a063fec7ac90ab2abe06f40c58c92838b21b4b9c417d856e140c0be818328ca1ecc3dc90d70fde07140de80cd03de0bd49ba41c5aeb23d9a0bed759201102760be840b038a088418f84170efa0274086819b254e11bc56b912120ba120c60a8b1108c612845f583cd039f043c521417d8816071411084170efa02740be82b920ba120c0868ec31f2206940bc8ad7051e2aa20bec4b50956102c0e28221082e14243be8041039e043427c905d058a1014241809f1f2215f40be80b30f661fcc324861b0f1611bc1478529a2460e54294927b0cf9186e82e8f9102fa186a0e7c09d021a073c20581c5034e1df40bb8ad68817088420b840b038a1df4838905d2b66236c8ee977b2e71102e205841705720272205c1c50442105c04e84b50816417416287208c372b5c60a820b13f9102e3be810d00e214442058199260e576456b819120e1102e2058edb20e10886110841720a1088604e810d038a1df420b86ab171e0ecc27c8d5b01ce01c46bf94491a661274aec8220881715d42be8fb2857323e47614221982a4174419840b17f627ac1f883c917d5073607185c7251e051c15c81cd0c360882355c6ab0766105c04e810d0f6220f4a8b8ece907b039c6bf8d2905be3b0a3d8c417013a12d4828905d1a4a2cb4390d0f920e11aae04e8417076641442e8c0e71afe0b7469444b5882e) (q (ReplayFast.packedGroup 6 0x1854264440b89423cea1e4cf0503ae0f241478af687933c140eb8afe86ab1214775818909423d840728e5b28ca1ee43f7951284770c7c1d9876d05ba334468d8655047612d4ad59451189606a41d683a70d62038401081dd16420fb211dc23b0efa0d5418f83b31a36334432a86530476102c284864909de0b743b687d709560f241f0809f07fd102e8838c2b2a1d0ffe2be81b914950f8668187710be50d5611d877d0476142468d85df07923cec0c183548793334427782dd0eda1f5c18f83b31962102c87e8e8c86ab434c962852f220e3e4211dccd10ca6195418f83b3021a3734775915f220e4dec7db4221837602e4110809d0b92043482e848506aa08ea110c0b9037602742e48221021a0f241f0877d16ce122c82843e1821a42d4849857509160f8476d8eea87c315d40868dcd09fa0b9c0c388fb10e221ac2ef90d50cfe1a049da87691f6e0674593939115490f2684390a509160d563be8b66844302742e481bb0172043416e82270efa42d485297591dd613f49d98220844f2d9c6238479224657644b596f706a9088618f83b3021a42d46e68e5b0aea061c47d887110d6177c86b973f0f4a1544a878f60838b02e483341bb813a02e47ed417d883a0aac641976b0792335a093c527173102e604e810d0172049c18f817d0376122c0e2877d082e17241108227094a3054aec94ed2301089e8e184b52e8a0e6c1d384a7182908862e4831f021a1c242528c1508de53b457c96952e85071609381bb091605f418f809d017204340e282271fe212d425289c101ba557c42f87f11fe213f405285110442160c0cf954109e24e7c997422184425aac7cb422184423942113c1c5024e06ec245817d09fa0c7c04e810d0b922414484847f13ce301c17380dd156e2e4c1f0955f10ae47741ff8dd5044e096c2a543ffaee62bf40dc88fb1f79096e12d8465242d0f8628190ab0aea146c0c38a54838b049c0dd848b02fa0c7c04e810d038a172438484a52abe217c3f883e115f207bc0f8894102da4d2c1c0810f17a90f860dc81bd1e163d4c0cf8383830a2aa20e2c10d08fe279c60380f7156e49a44518afd037206f478541bb8376103c0e242b9ae8a1e143a084f0838b06ec3be809d02fa049c18f80b9021a071415c85c90e120e0c2418f1505f6291470d89b72aa50e0e18f84a5182a57645d9836385f63c4215cc4fd16ce311cb6584830a4e0bec1738f14838b0c7c04e810d1e2e348c17d96cb0b9212d42528ae3182a57645d941bb813a04347f0417d824e0c7c04e810d037605f424581c50572557c2a7955f10be1fc442a884b10ae1ed418f848b038a029c27c8503021a0d8c288838307c2129476e96ab1d26160ca878bff09e2156c2aa83ff2e8a19c462943e189f204343b6950f0a9a1554b4b96271d250e0e5b3847f180e1dec3b68d6302463a4c1e781b9094e119c57e43639336535c1b1910c85730274093831f037604340be848b038a103c6c58ee4838b043415c80f513822adc252828f15261db45fa89fd129e156c2dd89e082fb140c0e2817d048a103c7534245a8f630c20e2c31f0a0603d40e2851b10ae1ed46188ea71cda073e3be82fb13fa57644cb41c59d3e3c5c7fd837f05f61b1caa941bb824e0c7c04e810d0b920ae40dd955f082e215c3be87b520da3b24a4a907a837705f4207850320123a9c1bf899b21f22e4c7e882e31fe505f628185791ff5049e04e80b9021a05f40e284f9024e06ec0e78fd507060f843be82451fe212d21f0c3831faa13e428180b9021a368c2af43839faa13e408690570e121df4122d04d094a33bc60a878b08de5d148918527072a19f493d8728839f043476a877d081e3a6c73980f50ced06ee0e284f9013a06ec0e782df03cf03849cc80c1003a067c0f34221a6d63ea20f3c51103c7234438f81312a1d073e0be81bb081e113a0ddc127038a13e404e80b9021a079c9d982df0a4e08843be8245039e06ec24286ab182a06e40de91691486078c56b819f026e37d20ddc77d0376107c6ff41bb837a06ec9ff8c74848b1df416f8ba5276602e40e78383048a107c6fb42458a06146c3be885d10aa214442582451a262b5c0cf8f6e8707140c78a8e1b007613349ff808928d22c4c088819f15ad08869d984f90a06088428d885710aa217c41d90d70fe20e0c1f084850c362034702461b837a474a1f0cf530f4a39421c1c2df189606a4019861a84433c7c1108e2283cf049c0e284f902fa027408681e70efa1c4474c83e105b21c843c5846f2e8a0a3c89183950cfa0e0c75f8729890a2e5a390c77d13fa1c841a38e75090a30521f0c4f90efa043429385030a36217442887211cea12143cb874b0d061f5c1f047218efa06f40dd86ab090a32a2388c4f9021a1db416e8cd10fae149c1f0c6490a06146c4fe885d01e222b43478615236d079e2818ea71cfe146cb8881bd10ae217c000883b0fe2079c8e98edc83cf12ac16e8cd10c3619240d083e0824f07140be809d017204340f3877d024e3b347f28d8d096a12946778c1508de53b457c969503723e6a384c44303520b9cbca80f6824f043404e817d038a079c207810d013a05f40e281e70efa13e405c8ec127660b7c2938127039e1c2424286ab036a57dc78147099e9e39340de8137160e290c4a0931c839f0b7c8e18c4b1a3606a41ec84e90caa) (ReplayFast.packedGroup 6 0x3ca101c0b9027a089c1e480b9027a089c1a183b90c024bb408691230e96049c32e8055261a57f452b85550ac218f411d80212a1e1c5c30f91e101e6080c5eb422781724bb409389e7044e4ba407c4227821a04f489180b9024e57fc113435592a257f42889162844f4ba44f3890725da03cc11384f52bfa4ae4288945c844f089cafe85572a1d0d0e864867b2216467c1068c66844f27ac21c843304222b0c5f0810f147104f605c8b0d021a0d7c093865d00aa0d54300867f25da279c5f88123027a2c74252413d83fe17ec2ab95fc824f02e40868127027a18041af83b9188e1df411383430cfd0ee6aff85c8844f57fc974930d2bfa2e0c29792b90caa089c76441e797461e345d0413d8cba015405c810d03ce1df41af8c47077204f41e4c5a12bf904f61dc810d01720d7c18f930d027a27f21dcc0b906aa2c3209ec217182a083456b813d080e0fd45f58bfb071f1c045d7436f817258acafe43558c0257f42b092cb0e2e18f21a1c9e7068e2fc20f3c0b92bfe079c09380b9021a18041af83552bfa15843238343068a2f5a1afd74522462c321aac2d9057a0d544f5834713cd0d569b6871325da4b9432e80552bfa1c9c29792cb0aae2c343a582271de23ae46f88edd09aa0dd46bf886b17ca2f7c73f90d70b7633aa113c60109ea12f401992ed0a06464405787bb0f6e1ee43fc87cf21ee365c84f90431cc23a7403d801483cf02e409395ff256e180432a867f257257f2093c65d00aa02e427a84ad021a0fbc16e852703ce049c3be82270b92162c3b68cd11a36150c96d8c570c160f641af8c350de6314c218842517d62fec397875f11a620c4089853b1486147c2ae8c3a824f079c05c84f5021a0b74293865d00aa0d543b68cd11a36049c96d87d70c1648ac2a183d9220e06a41af8c5317ea124424b833d01e23fc49978a170c7e5dca1afc7130ab64cbc296802113e10d560f380b9021a0b7432e80550b92241448492b70c9239646eb92cc827b30540f0820d0426080456b8a43160e0ee422a8121091a20d43ec813d021e04445f58c350b7e2c0c4f7807b0c1d08ee110823b1b023bc211dc503044226c46c0803f2085079e05c84f5021a0b74293865d00aa079c95b92cd2bfa13a438b960283cf126c0f3422182ee3bc40bd8e9283cf197402a89eb0e2628ba0e9c189027506ee16f876d19a2346cad581a90d623b84a6f41b9807659f20acc1b71a0e554a09dc0411785049e3b681230e2613e43b682dd19a24b6c68540b9813a043405c81bb044213e4093813b02b241742528cef0372160c0cf934b038a473c0e9877d06be4a2c81141d3a51640f20e2c19f0b0613e4bca80c1005603dc59081d301a24e1a0dcccef20ba13e408681b920ea1df41af9050837313e408685272d36424c7db8759276905663b68a25096a1c4c0f3413b838a049c11084f9037602e404e810d03721df40ac813b20ba1294677823b06be0d54767435f982a1e2c23797450a510d5682e8189057a33bc252858309f204341aa835f2e8a448c566867c86bf129455785a70b46314c60185670b9e0e3c5194355821a0dba11dc4f9021a149c60a413b8eda441c6b1856102760af40f38ec316be0d520f3c39b074e1c542538c528277358c883856116be1db427c810d0a4e079c09d8c5282b302e404e81bb0442049c0e281b91d8614243be905102b23e420dcc10d2126372c6e68eeb091606e47db823b06be0af4a6b83550f7241743f78189094207cc7b08135026e396c0328ace871f044c5ec436f981a5d14891836e86bf13e4086852703ce417425282c516f108ee086909303723edc2458dcd1b9608ec15e94d70f721fbc1aa905d094a0624b3985bb08fe27045548c050c26156ca384355a20e50648df423b8916079c82e84a5058a2dca0f3c4f90eda441c0d095b90cfe0d7c381932e83735c0489e951082b35c042be81b92c9a1fa2093c22109f206ec05c809d021a071411d905d090a049c16f90750efa079c27c810d05be149c82e81590b06067c697802b239e2c844a095c1155e2de42088bd882b3417408681851e0a075c20f83c8824f06ec05c809d0442071411d905d090a0c7c1d984f90816029c0ac8583024e0b641aa8cb10a2213c432a86530cea19cc5ae954122be4cbc231957115a10d5615e8041031202cc3dc87ef071e59ca093c221013a02e40dd81c508160564053810d047641741aa831f0766049c6588488824f13e408685270efa08ec82e848503120f8409383f903a60ffc5bc8a772896169c0af8b5b17560ff45b543f987fe2bca093c527024e30345648aff02be1a345fb83f917c90f8682e818909f20434293877d090a0f8456b8405182a169c3418c570caa100455f8bfa87ff343459643e1836a04342938c0d13da0cf48c04159847641742428f7502b20af41c78ec3008229d4059438f836a0e3c468415984763dd4086905d06aa14243be848509f2149c23383e11d1a15f40dc85c1083e21e4a8a87df155e2de40ac85a70802305a1f0c5090efa08ec82e848509560c7c1d9810d013e0f8427c852703720ffc20f86492a2a1a0c2d38aae87c3029c681851100e213141f085511419119e0868527181a54544868afe881702e40dd8221038a0274205441f89f2149c5798a4f0b4e1a0c58496e908022bd2205c23b20ba102c76144178a9a))) (q (ReplayFast.packedGroup 6 0x244355907707060ea40d2805b04c616ec28785c70772102c32b929f047d16ee2dd8e33148a412a2ddcc8507fa39a21d4c05b16360ea42dd46879c125afc71843838d5641dc02d8091247a1b1c790955f10ae460c3438f332b5612948328cef13820b1c5b980b707051a1e9d086868d8f024483b86ab247a3f8c30d93c521051ac602c97108d5741dc3398eca8d0f4f147b6467f828e171c0cd948b2c7a45849938cf28cc30bcc7578980887b171c5c943a980b62c6c9e1804f09f64f0c0cf8021018250445908941087a0ea415d82eb0846578c60c443d83ba228cae1843c8cbf192c5c3443d88e23062048c263012210f483545c1a57a55fa230d2d727fa554a21ec091217e016c0488f6b0b8210f40488fdf08c2599230dcbc92aa5170621e805b012217047b58dfd1ccd1706baa82070122016c21e861b1ded10f6839809181220be6131906e812341dc02d843d01220be458d89cd099a38f217ccf3d1fba557c9e2885520f6435c1e84091887a0be402d9077012259bc7b48e3d0076133452293f920f60a146ba8b3c887b10f432f9077087a024417c805b1e8615d425585032abe215c41d88550dc2256c32485c120ca068cac884df0772521472045c1aabe215c8ee9212887b41dc04882f900b659bc9e2955f10ae477447d8f110aea140caaf885512b63f8217cd077087a0be480c8c851cc50be621e805b20ee0244baa82f91e5a3f34aaf885521ae0f449e2904285f3140c16185e5278a146cb3d885710aa3d9c80491830fea20ec86b884b2e2206f4a49866d27aa531c00784db0de60be42e08ae711ad10f633f843d0cbf2c6c955443d8cfe41dc02d80910d0e197c0d1955f10ae20ec2558e27151213348fb8903139a307c559852f0b1e39641098c270cc228d421e8b7c8cbf557c42a857509561ac47148f2715121334370865f0d551ac6aaf8857230647743ab93e31a8612bc355c775184d1a1e6428e428cff41dc02d93c50aea140caaf88550cfe3c8c4ad901c8cff557c42b883b0bca49f233dd55f0cef215c230d1dd11f50d0e255834325ad0ec60c98a80812311841d882630cee016c33f867b0d0e024473d899d174e4f1477846878cf619fc33b805b08c20ec428185752abe215c42a91830d0e4f1477c4687a742256c737467b88c219ec33b467f8cee19cc1d8467b80d6081c7d690da8cef098c76083b104c61ce2230c3b104c613fc23091af0ce63b1447684ab1cb219242ba92951df223bc310911324b919ce2818041131511861318ec10762098c281898b006a38e21d8c3b104c619cc833805b278a11847598e791dce52c4775446180b612ac21994d70f761ecc3dc88a121ee118481c93a1216911862ba84610c1e1b82339c3b100d6098c02582b121b6419c78c8fac8b7316e44ad460f83224d1429b929c89135b0478c43b184c60ec40798ec320ce027c5ee95370f6641c42448e3b0aea435c2558f630a16468437082f50c9249c485e43b184c6016c85342638c1e098c8e884f700a20ec2131c60f00a245d483b82630c1e0294864860509ee511c20086730a5e403463d90be8ce7474460d8e672abe215486b8f6b25ae430a307c60f04c641dc77b92370a06266c82443b98c420ee2338c43902c518fe281899b2035186e7b58a5b2091184e01a8ade8c1f41dc1318503099d169eab39040899f3b1cab3907887f312040f84249abf6479c8cc824884c7169c27b826300a247441d8d5fb23ce01dc25683f9183e133c42288c70762159431c96f08bf70a34aa340038006002472c42638b4e01448ba82628b772c4c0eb894e8b73437c2dc93c884c717ec2dd85a720ee511c29790c90c0a177c27b80a50802098c937816d233e0af4b3d908284c73cf41318ba720f517ee2d385bb183617248648b5d0c5a2ccc565901e8b7747442d344ef89de5cbc2ac82a123cd169e83b85a11d95168e9798f928b43140c6e945978a0600d44c5455faa1e43a48c0454b8c96396229dc137165d14b61ba90388a530654ab58c328a4f072c1ef8c24872313dc1c8451f90c2287a277d5fb09be013486684be894315d40c5952e891b061450544898c9623c49ca447f8d4e2a2c8964461813e3cac7b084612b4d0ec61d88c4288cf0bb45be44618a12566a1d8c6870e460ed461e83b122562f82219c2c305923aca218c2bd2cf509262fe806b0e06478c616806b0ab204b412496f0884b15648cd441f8c4223f431e82850bbe1c2a208c2f524e1102e28786210c4e2a9c31e9177080f155c11f440589ee03a41c844018a7e2d4c310850f154e189c43e855711fa0aec1c991ef02c2444a128c62104a223f21ffca63050a0bec16488250bbe190430a964f114e22bc3da87c922e50ff616185e5174d0fe603585550ac6132431696ee87eb012446443e181f2286a1c8d1e72e5e57ea138c2c90c960bec286882514c643b486f93c92b5a1a44138955700be11841c843d9823a4e4c2cb43c98a5e4df21dcc62722ed0dbe176898086bf4f241a1c7c906d508ee05c95ff021a02e41af942d04761d2c08680b9024e42d42ba8343057a043497490fb1dd50d0e0868dcd1b96180427a82270d0108ee05c8b0d021a0d7c093942d021a372c6e682278ca619546ca4203863e05c43008a2f027b1c5c389863c824f02e409e822706864bb40869123024e080c3be89fd06de) (q (ReplayFast.packedGroup 6 0x1eec13887b2839b177c962409b839a4bb404d41cd813602740e641ad858a487c058410f89060b14a59832c8137081c0d6810f013610147699027007e073484892f7050e3d2a0d6c09b245607341db809b021e3714202821b25ee0ffc7778e7d0a06146c42b885523ba212c0d6840525ee39f40268f19055a01ac8f18ce90a9a1544b2881c11d2202a495d90610a4e138412443ffa5ee0ffc3768f6487ff141c20284ce84374bdc9e2863f0a06086c73e41ad835a3bd21dbd073021f026c0878147009a25ea0e5d12515d1043e04d8d51013648ac04d92f7039a072c087804d1e320edc76885030ea2146c42b91dd09aa14bc8cd95fb09be18b48db43b786de409479285072acd0dbeb2b943485e70704956947f2875072e828810f821e073404d92f72456072c1798e6f1d6a141c3a689fe85e7072c04d92f7028e043c0e684ad00ee0b0cb7882850a0627fc7fb851b10ba204c19582fb278a36c20e5c5a1021f10cc233809b245641c4219836f039a10cc04d922b0ea2043c0a384ad00ee134442387db0e520edc3ad81cb05e50ede106943c85e707845618a111552080424395c51499072e0c88ec2821f0bcc0e5409baeaa026a07dc5e50d75026e087809b01f6422c4ed8207204e343c7698041039a0a1e9e290990efa259a07dc207013603ec7669021007e4f1c6c6810f039a3574ab48f451b5a4234143877d05da2e9207dc10f013603ec75685e5278a3b543a6967a81f7343c08781cd013603ec79293c512223d3207dc0410a0e55a466682bd059e447c0b693c529ce40a43be8dc7076d026e103809b021e03ec77181fd206503ee04d810f039a343c07d8e7d0a0e4f1410dca951de903ee04d810f039a4f1407d8cfd03fb140c4cd40fb8a0e266c28d81ad208d026e04d80fb195a043c0e681fd0e1639da0fec5070a364f1477281ad85f626da07dc10f0136051c07d897f248606b207dc14712fe0ffc9e280fa835b3ca401f953e813706b404d810f039a051c03593c522de343c0fe8e6f1cfe0b0c2f2967a83fb02840fe821b0a960b0c26d454b8a062a5475c44db8a06146c42b8489a30620ec4dc41fd8a0612ac0fe82c30a963ae210dceb507fa3bc20feccbf13b2179475c41ad8ce6043a04dc10f039a06b484d809b1dae32b49e2870b1dca39dc1ee8b8083971dd45d1409b821e06b40a3809b1b4a01ac385916f1e9e296c815409b828e25fc0e68753090606b484d82f303962e8c04d8774835b051c0d6897f1d5d06b60d685c7028e01ac8b782f31725072e179866117462dcca9595e522f60fea0d6c10f039a1dd40d681cb1db21d4c5d1820705e5072e3ba8d0f0082072c3a9921c839755a47a841ad828e1d445d1897f05e504fe0c8875124fe2cec3dc84db2e49043e82881ad021e428c0e5806981d201240d1923d216637246e281471572009c0348067027e1c0cb1182191f6a06d4b0741cb835a48f408790b3039a044682e87750eaa4174074966f207632ac6a6837505d62d62087c1ad01d2072c0d194cb028e4a3c48e8939021e04444d58b0313a9072e0d680e9039a48f482e87752e75026e0a385c713ba0e2c0cd81cb013506b60d690671a1e3cea0e5c0e3281506b683981cd035a3b0c0e585c7034e1d640fe906683971dc4164803d2366136c0e590fb2141072e26d82f90f7243dc30741ad839a01ac05080c520ba120c1638753035a32bc6588edf0956142c397809b1d1a15f445288371dd5026e2e381470336072c10d92270135072e2c1819b2ae619fc0e581ff16e6532424482f28e5f1dd45e98c1315aa45f462241ad839a41743a98483035a171c39c818f0e5d1dc63a890708c1f183c83841ad8eea2f4c0d689fa8eb71d6c21b9151145229c40878b548eb729045d18ad5021e10bc5f4475982ee2b0a39cc0c505f205dc72487b283fb066c1c585c7028e0b240fe85e513ba443c80b472f83362b0a394c2ed17451c8e7d58f830bca1c12390cad5041a31120d6c1ad15a91c5e17d907a8e233c2c12c8f528e07126424983ae8d7714dc41f927c843f066410f41cdaeaa195c97681470cae0434035905922de1c0c2e389dd0d763be46628ebb134e41940e683751d020bec38894af1d291c460a385c713ba269c035916f015255042c1819b239e4bfc4d58bad08c62d3c33f46bb828e171c4ee8657021a197401e86bb00aa269c53e81cd015e1ed442b955320ca3db4825933d06ea063c9078fc28d7700f432b84f90b8e416408690bd1ba240fc4d382c120ca07340c791c106ea3d8c3d987b7267a435c3e78fb921da508400686ba8e07416432b8ecb00d6051c8b7810d0cba41dc02a87030e173fc49dd47038e063d6c52d90368e071c2c381975920891c2ebac90c08e0714144cd46f381fa05e4b0a46c78c3e2d72355d09113b616ec8454663acf649bc15e94a68caf024482c45bb837a4ffa294c18b0a0658646668d810cc6000a277d553231a50d223ad2af00d613ba229c717099107f60fe94d688174f1484b44078aea14a21dccd192abd0ea628980710c42460426586a508ea5ada1c1d0a91f1d09c640988ad21ae09c217cc2c927d5024604882f884c715f40e0835e8123024484042518076114a048c09100b63d0a048c38301221aac83b805b07520694131804f117a171c1288e43148a420a128c50f04a20ee42038aa684c7) (ReplayFast.packedGroup 6 0x11ac76484d1006a064424a908289a33b2424f907e8953049c832449f9f3257f224ac75109a511ae1d984578a1e21f4359862102c24564952422b876608ac972846b08ae41fa235c0ed251205b427282d700a252346be846b02ae115c7cb446b9dfa3c8c07e80371e6e1d5c1ba94470a5e322c26a422b845605ec2358f40891331cc9c9935c88d70ecc22bc50f00a21acc310887d254a19648ac422b876608ac22b8f6f12e23c2c0868f0888af01442028a5720fd10ce78e810d1e3d08ae1d984331ede474409b895508ae08aa219c3b30866119e2028fe0886704dc8e8843312aa115e79183751346061c6348450886704dc46a89551e6d08ae0288cc91e163c0416d86591686442a04ec09d1c71051e243950e813b051c04e822b01da10cc9358f8f0a0a23440da84570d1510ce219846b08ce3e3c244816d03024d1c830446788d603b4244816d256a119a244c4331f1e416c2bb8c7720dd11ae21980ed235a068c835858b15f6192c47088e31cb110ce0cb9347086641ac6c1846788ce4052219c197268e523416d8021287213840b281b520d614142ba955f10aa435c45c80c91e7108ae0a3809d086611ac1158fd8890f144403885530e3d06be16f84fd035e0302115c0e10456234409b81b503da1fbc42d955288d73f6404e814708663ce450a8f8e886710cc2038fd901c2141483582df09fa03040b688d1026e06d43ae84578a9a543a219c4070866115c233d649230633e482d44578866115c7e48fef27c21d5c0b68d8088af0384282851b10be1fc446881b521b910ce070850505b6067406080bb09c200840b281b51fb2146c8c7885e880f3ce4185c0592e223f620a3c1471c7107962ba9686828f41b404e814703ca0ecc203830b0d660434076822d0b16143c3108781237a21f49528775072a12548ac838123da09343928982880f0b6c0d182ac861735a418544058a1e21f418542f3832e1acc076849b05b650e41ae923f09c25c9a0a3c09d028e0bcc2028fd886171acc310850f106e4a94013830b08d6456435284eb2a51101604e81470b823ce2156c50f106e007443e80c3080a02ea0f2c3b3013a051c15681e5080e04347ab85c11ff1101e2c590351ff63d64856934b2afe01640b6854d275215ac9b241e5880e04348198d831eae07947d790610302055a203d0352be242b2156c147055a0bcc79c85c1076e3f22202c4e316850bce7fd86b11eb10ab60a382ad1b064052156c1e51f1e416c79c875703020bca0f2c0ed29963ca47c0817b82f6055a0a3c0e12b0641b204ecec11c7202740a382ad24024b1c8e4409d828e0ab42028433080e04347ac8507013a184c0f2409d8d6a043404e90b0880f10cc203906113e61ee487b8d99215d101e91d94350f6a215c3cd840720c910ce81a810d206648ec21941e59fde3fec165810d080e3fe20a3ce39055a00d40a38f5d03ca3f6435a809d20dd07968359015059e32fc8374147828e0ab40f2803515e255a479c4433a3921ed442b90330f3640da0a3c2ad076610140a380351eba10120a3c1470d6a17447ec41478a0a2bc47ec906b2392039cb54864b0f6623447c781b5028d101646e906c87ff0aac59e42ad9d820ecc39582ac87a3064441742ad85560ab483643b785560ab63598b3c850f4e848c493c884ff15dc0ba8870847b2d1453d80b71319024e032849f0a3e024a0bfc18d037a2a741e8414782fe49e2074c12b0061026e033804d01363c64034c6310c6e46dc26f91e680cf490c034814700ce0124074957680cf0a1c0338ecd210e01a40a3823d04fe40820a3d755050e019c8438f451d9a01ac0a3916f20422b845804287aeaa019c1568069050e026c12e8147076e171c4ee86c4876f3af411e810d00821abc25485052ace3d2211ec2e304790ab60338ebd050e019c0348041021a41341568507249d0ab67a68505249d0a1e033905084ff595c7c64271ae2e4644103c5051e99019e1038066847b0ac4301898480cf026c12e870b00ce3ce4033823d278a277c283906d151e41ba11ed06700cf019c138823d247a09c476193c5247a0a1a11ec23d00ce026c12e806904fe3c8c69b82ad058a1b14809427f847a569c3da8857278a09fcaa98f4084ff296c11ec23d04e3038c02d810d143508f69e2823d20ee405c83a81c31e75086624487c080cf5d54921821900ce41a2104c5072abe15d44ad885480cf086476093c50432019c035814722de1cac104421984e2019c10c8e7b0a0e4f1477882fb151e3bca10cc06704e24f1413f8f670a0a01ac0a3916f043109fe103806704e209fc156c0412ad109c6138806700d20434143ce712abe217442a88ad10963b2417d88851d9509c6033853717cd01a6034809a84370b2410d80ae849307e4066423d8d6e026a10cc99b1e5907e617d8ec882233ae417d8e6e80d34f1435b406784924acc04d8067049204346a7804901d213f4abb905d017e19e48a2928f15723cec655828500ae01a422b90b480d3405c1ba89ad0eaa41da033d06720e2092483b806700d20442033c09b04ba092483b86b701d24a3c55c8067054a051c94d966f009207e40d195af2a120af429b84df09c608f4ba987032c4608640da960f0e4507e683b824901d259bc024905d04e20bac05d8193032e07e42f2884884e30afc163903a8493419c5418ec28437)))) (q (q (ReplayFast.packedGroup 6 0x2c4c675417d826e06149b2402d805a05f471a4413a4aa12e20bec17d005a413a0bec02d02fa237420944318bfa552a209c5111fe2029c1d98b5d2a1e104c218845f09ee01448649447270618ac314855528ba195c267c2b90245117e20983e08863543c2a88b5d0c3e14447f880a725d257f40e580f90a8e4c7c20c84868827545c82c955f10ae1ed4a36833b8a9e3b520e5c4f50caa4b2c842417d805a05f420981cb08623bfca23852f067510c666a84f7014a0ecc0b090c92bbe4972209c0590a1e072c02884f7014a0ecc553862110fa153432c925d0ae60a06283828082fb00b40e5841301ee442c15e817d1e9a10c422f8f4a8863072c32e84d0882700b40e5817d0826133c77f8f4d1e96014427b8b5321923c942ef89bb209a068c21880c2899f3d2c7a68331057a117a0bec02d02fa072c20984cf2192511c2ef852f0a3e136c7d1451f89b6198c7d044dbaa3e53ea267c02d0826072c19890c90bbe0af482b967b20a9104e97481ca85bb141c2ba82808397072c28783b30a0615d479a8059154e188443e854d02c20a061038cc684971534103d0d71096032c0f2c5bd05ea5b5a0e5c0f3039605f42ba95671ce63b5476980a1252a1adc47841cbabfa14bcb0f8ebc82fb141c103409da1ae0792016c02d013a092c074809d005a05f446e824a82fb0274016824b0766072c209857502fa0a046f88e13272e388a140c5750b1617ac1158281099d05f6101817c845737bc11a8de282fb104c0be8df11c2622ec711417d8aea01c4053822b1c7e2d74a87930d04fa04b4018803302fa379a0e5c3b3013a00b412581cb04960ecc20982dd1be2388cb0f852f0a5257f473242dd8826141416e84cf046a559c6f144cf8e5637ba16ec5050a223fc4053950f0aa20b720e5ce410826072c115c2351c3644746f141cb9c7e104c2c581b314a614447f884f52a1e154411584b90aae15642aa8ac5141e2ac40e58ac08827039cb5488d1036a543c2a684130bb6384a209d6a901ce23440da8d7f08265124a87854d0a0a147c24482f516ba1854b2788a910f6134a244c68b1c21104e72096a901ce23440da849d0aea162c2828db50362104c71f864b091237a470695dd116d12263ab859510d649e47054413aa1e052411185552bf90fc62fe86111859092e1d9824b08ae3902125c3f104960a4c16d8cfb233e05b4282851b10ae4774a23852f0b2615dc705424b87e24ba412543f38326061c70d424b87e6092c282858b0a36215c8ee90d119ce200470d90e51edd092e02884f701da02f40b6824a87e735f428294470a5e162c28d885723ba0fcc70d88f3030e164a1f9c19324dd092e4d1926e83cb06f412581e487e31cac6f343359c0613bc6fc42d38a36215c3da8d7b1c1505f62c591352bfa1ad40be822f0a5e5272140c09f0a0a4a540048ccc849757bca63402d813a00b416980e9013a00b416983b30496193c1d982810b160cd42f58203105e0df219ac3b30e560a04a8785510a9a14447f880a70a0a0b747528187026e1d740da918105ea554c23e8ef685bb13d416e822b097214bc965851b263e1a1442b85730b210a06a87854d16ba1854073944905ea147c19a80e711a206d4b548505050200d429342818d163a42125c58b049608d45ae83f1036a0fcc529955310ae1ed414043f381ce07521f8c61523020bd419ad64f115a2174aaf42818b1649d45bb8d8083ab557c42e8855115a212c0ea854d09a5092e282858b0496543c2a68281036a0cd428d437d9d224dac752433589b62152115c4f50c1608aa140c1b314a6543c2a98b5d0a2201c47f888d106e646048ef8309067a0cd414092cd20c21c9ca69976f0c0a0e241be83d525f6157420943d187d21d146e1437d8eea24da125c071014e162c0738d7f2d5234cca24849d10660bd46da81b10496419423e9552849724ac494839907e60fc41fb892719b624f41be824b05b248a43bb42d38a0a0b4c1e884cf052633ec2448f110a36215c8ee91832192511c2ef852f270231cc78644898a96511c29792e91e1200dc09b84888a974ba478e44cf85a60f4426884cf0a0a43242ef8f110a36215c8ee918312623cda268d2e91e7d133e27292e5057a117c79f43d185a6511c29790c90bbe198c1e84451aaa6482422843d180b20f4426782db233e05b4a23852f27524ba47ef44cf87a20164974944720c214bc7ef818d27510f4602884f71afa03b497280bd02da511c29792451f290b4e16984cf07a21342293c1911999134675f87571521133e3958ec7093f1ad40938eca85a7127c3958e710c960fbc28280591d9632fcaa984cf05a6215c42e8855100e460c45690d711224e0406582fd2aaa5492267c03900b21414aa9885710ba215442c91dd2306214486b884b0f5a3414064807d026a15d43be871b0b79127e28282030b16133a24ac2d709c90a4e076829284574cbc8a942038d6a080a016c09d04561254268802d093e14a47f0449f893e134676480e996ba01c405384f700a220640709447017a09f407488d0893f127cb2b9416893f127c805449591ba08aa016c58b092a134476480e728920c14b54851100e2029c27b8051103200b4018812d2a1d147e35a85d089a3039cb5480710a22234426281b50a9a13443d984db9096134e281965089a33a247cb449587663a0a115c09d0456) (q (ReplayFast.packedGroup 6 0x74229854314fe00cc00f84f3128a14e40b68bc31c8108ae19a8e048193318c6ef80a70a22032428f8dee819337c432e80c904550a861d98019005a38f41508e3f0c0257f452b86b50a82152400e80230a4e114c2a542a1803200b471e8de7246e389c01f81b08023435c704868700224bca00cc3b300320a84016846b20d2136c202846289cb0b6c0d482ac89b7097c8e543f180a213dc2879129219221f41f844639f1e4dac7ec42a1854200641d9802d01d241a40a0c0e128a214449a9814701c21444a24830500e236ac7f88d7f034a12740a08d668543006401682a0880f1ad405c430b8d6a06ea150c2a120d23ce4185837d8a56056c1a2cf8f187e416a150c2a100a245d497490788543014415091751e790a8615080592e2201448ba8fdc854343242ef805122ea35f427280ed057a4a240b682a102ae3ef2150c059273a226486b85a28033006446e82a100320ecc1a2810d06fa3d5c20287311f5d0df6287810d0d6618848de887d254a456432491ed0e4a23f431e82ab0bbe2bc49fa434588d60062150c01911ba00642358e770766143c20286211d16130c2be854d0565031e2bf8944803300b41d98019018e41b4288807120d23fc405382a1056b1ad4a8785510aa617cc26d8463056a0d12150cec120d20a8483582351fb10a86836837d01ce512417a8d7f072e01c469985111fe20a840d3894c85432bbc8e482a120d5031e00c8407076600b400c906d018e0df635a80b920dd031e79c90691d820df48358595034e126c80a82ab05aa35a43988f8f0b0655042d680c7054d16b62e396fb29c2138c1f18b61034e171c3b5915f0dad165682d864b006a0b448d9875320dd0df6835803503630b3cab440c78bee2f6a00cc019005a0ecc06381b106f9147e8ba953d0a8629fc305972886fb13cc7f88511014e25441aa80c916ba543ca2b861f06fa00d432d945d0e7e181ca9e816d0c5618a493a87b90fde42045b28bc32a26402a268c9b320c10df65ae861f0a22029c7f8895128ae543c1aa80c909e63bd41be8ea5026e196ca2e873f2a7a150c3148ef71ef21df42ae8a42836306c406343fbaa7a177c28f41b189e63fc428880a7076648dc4a8950f28ae19240d8953d0a8615442ef89450a7205b493a87bb0f6a228442b95531a9619a20d8c3b30cba032491b953d0bbe3b2432e8235102e59ea064cb5d0c3e189428880a71fe22544a2b923709e601c46bf8d33093a0ad432d945d12c6171c64b8aba818f0ecc0638ff10a2201c4a879079036203242a983fb068b0d1492b41b1856a032635a8500818f0ecc83d82351fba3b1411a80c9018e35fa064c0c901ce512417a81b105431eec13dc8ad218e593a0d8d435203103262778fcc818f127407396a90c12543c9be8cf10ab215540d88222803300b41d9827b076603242798503003200d42a191752a7a48dc010801d14fe05f415080c7178e3c7a063c5df006a147c16780c71e1e134496c8efa8a3f23d48e442a1aa7a177c8ba801d246e150c01a84f32c02147c0bb92750f761edc3da87f90f9e215c06394bd1e623c2c7a980fd06ea001c08b807b0a2d05f60be859500b245d400e854314fe008491b953d006a13cc28182a109a22c4c0bb935685430a848e487b321ae1e947f0459582fa45d400e84532a7a177c91b854309e6171c28f82a123921eec450895119a50a8616782d1205905f6a9e85df246e197432593f5059e0b440be80592e22205a0bed175003a48dca9e854309e6580428f87311efd00661d980c909e6140c2a191752a7a48dc010801d14fe177c0788e7f1cde192c00c8e6d26d6524c73582cd09a239d200cc64b246e39bca9e85df22ea00742a184f32c02147c7358e75059a4e7444c889d0d7e1fdc00c8ae681e3150c8ba8a7f003a0084a9e84f30a0603c40be84d12a3e117a0bec0f100b20a8476e817d1d4d0a8602c953d0bbe48dcb888e9718c259ea078d175003a54f42a184f32c02147c0788edd187e3a4a078d53d09e6150c8ba801d0b8e114c2ef864b12a216ac3a5889b0ccd032679e80590b2a3b1401a8503019203c42e49569199a0af40b6907d29ce27b4b88877d201103262d682bd059e146c42a90d720f6192c02c8035019206d428d8ccd10ba216445687ad0b8240649be860905562d4c2aa920d054117060b6849b043a04d403e907d20320a143be937d0c122d4c3478559241a137c99945ad806a55a22cacec5006a16547a88f6724360b444bc45959d8a00d489d95688ad7150c8ba953d0b8e29fc2b544538e32114a28fc1a70b8e147a26dc89310fa28321fdc601291e21f4966427b8a0609ec101907909e60fec2a191752a7a008400e8a7f1d8e134426d451f8ad216b492d91d689a3160c0d0962702ca504423681dd075a04c45ed85d309910fee1019079034e150c8ba953d12c6171c268427b8a060fec83c84f31d8e2d4c587827a87f757fc28f80350a060fec6c78ccc87f7165498681b11b6a1ad4afe85911272151c88c838909522da41a383fa8b2b13d4054930d0d6a295cafe86010042151c1c4859109521dcc36686d30caa517439e91e1241607dc0fa94e88b23180458692d310fa089a2b5c5f90c16150c27a8569286e4eb22a5c7611269149e30095fd161a4b4c43e94008a3f57fc76244db806a1d22268c56924b600748eb876a88bf) (ReplayFast.packedGroup 6 0x55c7ef4169813e140c2be93252da9055e2888071099a039c20d87351afe34cc468849d0f1606d476385c70e4e308c87891711f81052e23e950480bb0a64266805d2d52237475395050a9e3aa202ec07100ba12ac28295050c9621540a586bf1edd052e07383ff28910176764830d24e61acc1d4401b805a0064266801b09f6055c02e82df02d2052c02795ab1a5e56a40b681370a2e4dac42f8f010fe247cc786414b82d20b7c01d84cd0a2e215c42c808510761eb42588d090a5e04dc9b59351001a052c0cf8bc10056166c3d1414b9df6052c7804169a82612b435a80b91e4101760ab801b005a006401d84cd078e05a416d82d71512145c42b8859010a20ec3d684b10a5e1bd409b936b26a2020c006805d08cd05a600c802d0036055c1e38169009e56a49b58efc82d30f1c27d803b099a04dc544851726d6215c42e8859010a20ec42887ad09624d44041852f0dea003402e828508ce312c0d4802104563cbc78482370b06589c0b4842b04d908ae1d985e51df61b0c20296271e621d2c1158f3288cf119c2f28f1a88cf404c77d86c3030a067ca0f973515690f1e1e382bd05ae3c4479f84cd239600740ad92590956192ca82915b10aa5ab477d43c782a23c420abc01b005a00640ab85bb05be136ca098507099a0f1ca618d08878f3dbc61f8fd682af00642dd801b005a00640ab82d708ce0f1c7ef446785ae0b6c01d84cd01da06943d3815b0b8e12c429785af0e96119c830846b187e3e1a235d06106ea336c0bc8f9488cf0b5c16d90f5202630fc7bd4157805a006c27d815108ce013c69795a902da055c7b74467803200b400d815100b2028426684ab08ce11ac7e7446782a20f1e26683b302420f1c23384ee878f0f1c7e844efa1ea20e486b845e89b7160c0cf95a9004205940da93fe82a313ec0d2943880370064266801b02a239c2115c77d0f29054600c815100b21334b958e9882a300641158503005a006426d802d003213341d985c7078e32f466081b91392307c0a88d3089b7133434481210b8e3bdc3be89f918464ffc748846f25090bfe283803b099a09440449639037251a41de86f5052250943fd86bd029d04863258505099a541442e88ad2dfa215486b878700b209440449639287e492c09083bd05fe0bf487343b7a0f20cd6086907a852f36ac26d88d0805b0cd41d9802d00320edc27780e1099a140c14b44ef81c213bc23144db83b20e645f744a989b61ad41e185c9110212a2277c0e11afe12741cc80711a663fc483c82df09b71ad4b0343b7805a0cd4ac48019005a0cd41db80e108c71334b9e441f8faa3f821ffc2f52d910ede01683350032133465d84cd24d612ac1db8fbd2a0a153c7df43b7814615f40a9907a866b0cd41db83ff021a3cfa1ffc3b7066a00641d986b3083e0ffc791441f807613342f29654876f147c1db43c78c42143c359841f10fa46f439291fb25490ede19a802d00323cf426683b7021a03b41e392992082360c23192b488d708c4a6243c781da0164266846b20320b5c35982ab194d0ede1e3805909b60ecc1db43c78a0e00ec266810d00b231341e34335866a006427780c91e81147e6fe801889df00646fe833488d7141c01d84cd18990cd679e8019005a0cd423544dbae563f32235c059099a5cac7ee43c7ae56401a19ac335078d118e6208fba878f016401d84cd095641e427e82df268e1ad4b8581970966177c3408649279a3e4a19ac0ed0076133432e833520320b5ca65970b12ee12cc3328775139d0cd62668cf4805b0064266802d066a237400d4335805a237401680191d8a0ecc310850f0d66140c2558405237a21f495291590c9247b4a83872510ae107c66f402d805a006419a92a1078d0fee05c8fe2878f41e425686b5017241f219ac02d00323b1c115c6b5095a08aa14bc5750a2e2154425958e845702e476540c98a0a0a5a016c019005a0324078c2991d91032614c803b099a12ac282864b046a5414a3488550a6e3a8cb5496ad1d1d00b600c82991d92006414c83c700761334a3485370c961334a82885d115a5bf442a90d710ae460c01d96710bc2178ca3484ab196639ec050805904a202240a8924b29aa054c1de866b08ba048417e872d1aed006600c802d1c69023e0b681a919de07ca016c019209e032404785d9011e03c400c802d212e4ba48648b5d0c5205f62078656811f023c064c8dd01e1023e0479237011e03c400c8ff10192029c1d983550a0642642bc9058819319747f8851109e6029c1d98b5d2a1e150ca9e85510c52416415c89450a7251743a682ed14362fb4a01408f81e2237400c802d02fa032400c802d212e3b4401a808f1b3d05f600c802d212e03c4812817d212a13d484b8ed10a2200d46cd80a7076657f45ae861f044e4b242788587228e2f0a0bec019005a13bc76840f181e2176411540f18456099c115801901e239cc91b8f4d1e4a05f4aff8f4a82fb0b3c1fd40f1845600646f080f1076605f2078c3b301e10a862878837154e0584310860923764df403985550aae1564964864304d2521c880422b805a006482940c9a61a425200fd711000255a200cc01f003238e200fc019005a007c02891751c79007e1d98457076600b400c8e3d0542007c11580c9014e14447f8851e8193032470292d11bed08ae2b5801f819248dc115851122ea))) (q (ReplayFast.packedGroup 6 0x55cc09d81648273523400e82db034650e426f8139098a15342638615164603b4a65852b235a126c0d781d30c4a07548ab83590c620d4a0eac8b318b9074e07684ab28920bd40e98e0f1cc2192c23d41d391a206d40ea960f1c2506be7088e5f0a0612240da81c111a2380a09cd48d003a0b6c0d1943909be2c8c270802101da532c29591ad02725aa4b11957302ca0bcc24d813b9646431426384c506a6189418e82a2827304e40d782ad027506be3c3955b1c5d04ee70987ab1cc104e670887ab1cbd04b6016812d0766101409d8139005a04b400d80191c6e13ec0cf8d2f095a056471f8e27059a1794b3d8e4082b313ec0cf8d2f0b060b7c015816526aa504423683e907a21b2c36c8c590e3a1f5a0a0c4c90c3e457c42986e4827304e409681af005904e600d8e370032006c0a08e171bce074c720412d828200b400d801902b204b471b818102723dbc6fa883700ae5c4209cc1811c2e05cc6fd8507095603f49ef94ad0c921acc208412d8032006c016814102b204b470d8c7518f238345ba81391ca104b67058181025a385a0a8d68b1c0504b60b9850302a238140968e69036e1fa4b31415183be05446448c8d027105460b9815083bf0db4703418181c2051a09dc01b1c7a00b40c0813b035f0ecc202413b8036390409d80190036050470b83f31c6e14dc0ef84511ccd04ee1d98019003600b40a08181027606bc28183f309fa0b7c35a822f9bf6028441541dfaaa64824b9641af835e038470b8e410efe075646881b503aa2c5a0d7c0e105be4e6400e8ff10a2223441b08dab03a212a209dc01b1c7a060401683b3080a050400d8e370032006c6f381af031a04ec72041af9bc6388c0ca813a8303006c71e81590036050401680190302382c70b88031bf5060607081af2b12382c7208577014612ac94a8e3e82b3006c0a080191c2e382c9d28de682a312140ac4141805a006c00c83b3030205440ad81410462379a0a0c4ad09f2356c022814103be140c11793f082a306040168237239600740a882bd01da069495a801b0032092c7058259106e390212cc57d0146140c25582590bca389a12cc64b27ae4e72125c02d2826006c71f41df8d6a077a115c2cd2a41050635a81408303006c71b8237045600b400d80190766060471e8d831c7e15d471385e50eae0ec20c0ce3d1c7e092c7058757030209647208e83287621ac8848dfa84b3192c25585772d9e226443596a70ccd092e12c8e0a846f006c6f3822b00360064016823180fe38fa115c02d0036006425684071c85050605c8df2825b442470241218b0636146b140b580ae092a018c0df2a9d00b671a801b8036006426684ad0062140c016812d037214642f2885510b2435c3d68d4700b258e41288089249650fc13783bd05221fec0a793511a3900b600c801b0062140c02d802d099a02d40a081b90a32179442a90d71e6a0164090822a8283069427d803b099a12b44ed94c527fe215c0e0883b1f424c6c25840b58032006c0188503005a13348d780b50d1205040dc85190bca215486b8d4700b208ae1288089249650fc13783bd08ba20220a0c4ad0a06133476989db1b423674a6288c3232502d6281905900b600ec26686b7016a1464138885710aa216415e87b521ae1eb4a32816d028222d488f94e713fa1c34115963928f108ae02d877d1e9905062568503099a146442a90d7057a21640dc85df13b653ec6758251257e3e840da82850f5e409a096c6ab1fd502d602d8ed51da604847394031805a006c00c803b099a12b427c85030282416405c9469037214bc2ef88d9016a00c40e286792d3900c601681410062006c00c80b501ee133401d850328d214bc0dc85df11b2075c4de894b16263c4a05ac4cd0076140c2569059017251a429781b90bbe236482680a509f20ecc0d2934b2a7202d43b087670cf20e24a7888bd0056008c1158a972e6e04b2115c40d284104b610b8b9f24b6484205ac1a5029500c600c84cd0076006c28184ad20b202e4a34852f005a05040dc85df11b208ac252904d014a13e4288950f04624d2ca9c853909e2160c09680310ece19e41c48a9680634d2c03880a51b4e2d74243827d016a00c2118c02d09f204340a080a50a22006c00c84ad20b202e4a878ff1099a00ec28194690a5e06e42ef822b0a32215425583b3033e121c5ae8551016e187c62d87670d0a19242a788831f4508ae0d280df29e219e40a5c5c70b5d050600d802d00320504281865d099a12b425590590172146442a90d7029639cc050805904a2492ca6a823104de0bfa0a5c4cd0a32215c3da81b90bbe00eca34852f021a5194138816d057a54e4b9194f92099050600d8019028203e4a2482f5021a140c266905902963b540ab8fec82833fc400d810d0a0600b400c803b0766050476a8ccd0d8a44da0a0c01b021a140c01680190076133482c950528d206e442b833b0a5e177c3da94d728ca53e415e816d0f42413202ec2e504c100b600d90530646006200dc3b3005a006c0a0805c81e313ec2c1819f27863ddc2d8405d803600b41d980f100b9055ea8388570f6a060ca3240f18a2201c47f880a7056901761d98019005a006c02e80f102ae1334b7a415791ba3bd42078ef681e301c426685030a2e215442580f1061a1acc8f186212302153469a86a481e308d4078405d80ba) (q (ReplayFast.packedGroup 6 0x13520d3c00b0aea557c42b91dd18fe38da081c2fb113e390a018c103063e002c018955310ae477447d8e16806301c428880c9021a00c426341038192002c256802d025a04e408181a70d6a02e473141a7834e0b6c28284fd00161ad40c3822e834f002c25686b501723892081c51100e20384aa4819d03c50326005810d1c82074c18f80c901f2002c0868a1b1c2e186c6fd40c98016197402a810d0192321c08186c5021a002c0648df103a63944162810d0192002c6f8965729ad040e086800b019237c473096f92c3d03260648103034e2582081c00b1bce074c282831f001644e4a3d94d6819303240058de681931414b51800b899a0324081824b02060754005801b063e1334086850303be03dc888851910ba216440987ad203a0a64a5c827683bf04340ea85030206002c064801b007613340d2934b0a3251a442b88590fea1eb480e829903bd075606484cd03aa08c4125d1951a1108c60ea80710a22032400d831f099a043411880f92892145c42b883b23ee4ef429791070e3d08c6281876d007613344a341d58016032400d831f099a043408181d52696355c7f0851d026e217c3f8808e83ab040c00580c9003613340869063063e04340dc901d0a3a2174409828d057e566435c900e8373144493580df034a35948ed949907ce0e5c1a78381049a19e45dd41038206113c005c0c90206006c01d84cd0a0a29140dc94690bbe14bc00581d511b239c20eac00b0192006c18f81d52e32002c00d8a4504623c8c15f8f3684631334a8288590f5a215c3fa803b0a0a51a452281df1e450756005801b148a0ad2005c4cd2a0a00ec28294690a5e06e42ef80c90206002c46c82588017006c0648291001608c49a5816d045a197428281b9099a541442c87ad10ba22b442b8085007651a437a84ab0a66092c09b93512c420ab2005c231269605b4116865d0a0a06e4266950510be1fc442c87ad10ba22b44098857010a00eca3486f5095614cc125813726a25884005826d01060c940ea426dad6607aa125cd570a9e3f8a118c31f099a541411882bd1aca071442c87ad10ae1f7c266824b1f8a4ed47bd424b851a0afc04181371fad08c628284cd2a0a21643d688570fea00eca3481df0a9e407a064c10300360c7c0648231049609b48cb804f066a043413e828d04a23d02136c4cd021a09b4778424b8192092a15ac1031ce108c6064823104960cd4086801b0532040c18f84cd089e09f4888934b01ee065c640871085330a3415f82511ea509f62668c811e6103260648335019209f4086829911f2107a14cc10d0192040c76440c984fa08c400d803b099a19742829505037251a442b885d10b222b43d680c9052223e415a9019051a020c09b8fdc8523040c26682592a0909f632e827d076e09f4118801b021a0a4414c8d57083d0a660869063021a0afc80e42918206113a13ec231003600ec266810d0cba1414a8281b928d2215c42e8859115a1eb4064827d05220a6415ac22d0dea12ac6b98fdd26a204dc29982ad8016020c19081d48533006c11880c920be0afc80c429189fa0af418f8d5724d6037c46880c129320f9c0fb83970702267c82f427d8192040c76242598a9e3b2a118c23104b20cd408684cd0a6e2694a604277821a19747a984330bf63cc2138c10d1e8109b66408e7e84b308c4125c01b046f29140648f3c8463040c0868231049608dc1918ef105ce1334ba0424b8462040c00d810d046e092c778909f2012140c24084cd021a14640dc885d0bbe204c197832d050a0a3417a904323024d2c17282610d1a2db2125c503021a08c411b801b099a146442e885510be204c42587f10496418c24096e4849704347f9824b0abe120c903424b821a403a11bc23100e21444081801b063e13340868335089e00c406f84cb11a215340da89a909a508c6081801b099a1414a8288590f5a08c411b80c91d8a3f74173813701060a3480c865116f508de266803b28d223e429b8ec484631414266803b28d208c429b905e8463133400d950510ba204c282803b28d2040c1188237049614dc80c8fdd22224d2c17284811739092e266950510ba204c42b883b051a5664b734237863e03e4a2482f5065a120474c4231899a006ca8288590f5a217440988570fea141401d94690a22040c18f81df046e08c43e882f5065a120c72e4237863e0434a8b4231899a541442b8505037200eca3486f509563b142988c9f1946338c74241df851a17fc55e808282af141c12591928207006c08681df02ae040c12c8276820700ec2669505148a49b442b82bd058a040c3b68f3682af077c00d823104ee140c11b815706fd08de01d84cd021a171ca34852f140a4432118c1df00360c7c01d84cd2a0a49b442b82bd02061db42a78a7c83bf006c08681df046208dc12ccf410497133428394c504a221541909266846f00ec266810d2e2e4a847b34231948a4a8479e41df83be197495083b683bf1334a8281df0a9e41f20efc4cd0036541442b87b524ea14140dc803b28d249b42c682c10a0a018c04f848f03bd07560ea864d103a1a4c34887330b964b720efc6f50956163466e41d58e1a1c3c34a41d38272006c00c8de71c2e06be281813b80822f1a09cc12d005a006c00c83b3046e523400e883705b6068ca1c84e109be523400e802101da126c09c96a92c46) (ReplayFast.packedGroup 6 0xc7c50d40b581124ba404484f516a6022427a810d0a223fc4053800b0032015418f86012bfa0d5450d8b5d2a1e14bc07c86250c3e155c11385550aa613c4008867d0d0a0ae496f863105d21c0c05a9019051a116483e40b5816a088493740b5aabe49bc2a78c08811f002c836800b00590226005808920d6002c00c831f021a277c79c80592e1e5352044c00b20d6002c086802d20d9020617a855e805b103c837401b9b0e16aa008c6ff09ea1444a87931f28ba148c20c8588801702240478011106e00b418f800b09f6007405a81a9017a2c6c2e39461154e1534040801b1c1615f415940b5802220dc00e802d063e002c044808f01922c6c9e180b48193004441b80270112023c27d91eb016b020400d8e372492382a047c02d008a023c00d953f1bcd023e00d8102805b00b400883b3025a022427281d28113006c71e80810a0e028425580110a3621542ba8e590c92020e2878621106e02d455340818016020418f805b003637ea040c01b005a04b41d981d3002231446fd401180360044720401b8022002c266801b063e020428380891636020c047851910aa435c92581b508be02ee0cf858307b64f0a047c15700b202ec2878621011e130a05dd7111d4d020e00d831f0016020c044c01b0102004406480bb034a141c266851910aa435c92581b5011204d4128828d050a00ec3d384b30bbe47dc29785c7043a507c2d7810b167245449b488368217141c266851910aa435ca7d8f968177006c040800b063e00448d78507099a146442a825100b221643d68289051a1e9c8fb803b0966028418f84ab027217840a0810b044a225c30b80ba82831334b614139899a0944144828d02ae1e9c8fb803b09661bd477a86190175032600d80810022141c266851910aa435c92581b504a20a34142815700761e9c25985df019204e46fe8d751af24064a7d8621106e46ec7c98643004e065c3928a668273521483d40c9a90a3b1205dc62113950206005801b063e020458d84cd139a1adc41b8621154e015c047c03b099a1474b2a89c910b2177c2ad87ad2632190a041cb1b08c5020604180bb0022006c005831f00b63d0404781a50b8e14bc11f945524b6188441b90e110fa444c02b825d0a0600ec26685192ce221642ef87ad0bba0204917828526b102ee266801b00160c7c04191af0b8e2722047c03b099a5332041c01b00160c7c02d8f3d0016004400d80830a1e00ec26684ab0c4220dc8708aa710fa46f402b851d299a595442a88590a6214d42ef87ad01020a149a6864304ba156c3928901183a47b41b2888f0bba4e32041c31f00b63d02008c00b0d121414064808300220c7c02d808f01762c6c09c82fb028213ec0a8819f27861b440608021057a2c840da8941062e0a1c9f4931d124a38540f489168177023c00880c90272050427d81a502a2171cade874b0176013c45e82bd07ba5b4a05dc011011e192c0a081510192171ca0f852f170e04e417d831f0106002c05d8e3282a305040088139011e020c06484ab02a60544ad582631c1905460a88011011e020c25582631c11054e008800b063e016c04183ef0371054600883fd011d050609c808303be38f209cc011063e002c02d815281771a243be86b72d95004609680c9005a0b6c1d9813901760604a7581a9004200740088b2128220f7c1f1894103ba4c741d6813111fe0502008c12d019206040d495ab09f6023c32580830a0a1a2425581510142557c42b8855230620ec40e8573002217949ea95351aa5054605d81390106141400584ab1bee05446fa4181810638f40c081df8142023c0d3c64b095639620c0c0bb02a7020c6fd40bb825a032401682db01c2023c0a9819d0176030400e84df220a0bd4aa9827b10b9054e09c80c9030200b2047c10301070324282800b099a00ec00d9505063e215c02d9469230614bc0a98b1b010608dc27d808f033e5a74060874b057a5b4a047c0c900360c7c00581531636016c041864b099a541442a8a4509565ab477e408382a61334a82885f0fe221643d6831f00b629142568f1d034e34f427d813701060a34797808f0da1069e02d87d51e39054e266803b0a0a51a4297831f00b629140d382372a0615cc2c184ab1a2e054a0d3c31f00b63cfa064c0c91bce074c28280411316002c71f80c981921a2400584cd00360c7c07c96c281931a240058139063e016c8d780c9034e377c17d831703ab1adc4cb41a78a0a01044c58103801638fa064c4cd063e1a24b614031894a49da005c10d0016390406480310206110c8b682e7003a069c0ea91071ac604842aa80f70eda1ad43eb84c483ab0324018810303aa00c406481030886069c18f80f70016197402a8c710d890756185802c834f00c408181a7220e58ac6b141a78062040c06482e71aca002c70b94cf1c15040e01880c9001604b418f810303aa03dc0d3819f27860084aa98b2110aa06d486b93c91bf507562888ff1020604b418f8031019213f4052865d00aa069c2c181c509e219d4329865522be5a720d3c103025a002c71b8e170772382a081c0c9006206949a5800b034e04b42828dfb1c6e040c71341b99bf638dc3798e0a834f032401881a5269604b418f800b021a06e471b4031801638f406481a700620b9c27e800b095615d4aaf885710aa477441d8dfb0dc214dc93e864927ba))))) (q (q (q (ReplayFast.packedGroup 6 0x195c19d8069212e14a47f640698016039428d865d0a9e195a001c00b063e000c041831f00060204281865d2192511c00c85df0a5e195cb3d806905864744796861b1f990206001831f00160204041c0f508e90206281831f0cba4324a2385df0a5e006432b907b00d327643a8851b057a215c8cf91dd0b3100660059447219201ac034862923721564b90401180162d74a87806b0c6218a421291b88007140c005948900220b2400594890022000c4cd96792031000eb0c8fe10c96000c4c540119d8a2d7430a851b10ba2154456884b01023b22005c0110016022471c40118a06002c00c80831ba60042047c85d10aa22b404840838112023c6f3805122ea020a048d0d70b71020e04485030a36215406480b5012231bc6388575010503260448dfa816b02d40448e050222380205ac0890022002c00c8e41041238f2048c0891c79023e04480911bcd022604480c9011e099c04480c9016a042c281800b00320c7c079808f0c42143c41b8aa7296a21f402b812d0c122d4c9be84e32c06155c31e864304ba09a415081030f06091c4f686ad0a3643c417a8855119e3a02096c08f0112032405a812d1d8a2a9c2a6883700ae0074287887d0c420b746508658825b0224064808f0a1e21f4553854d0c4202d40858503001600640088c8f1cf639bc0b085752abe0b0c146885d10aa204c42581e50655042e46e808f8112002c00c808f016a042c2308e708217022405a8ec8811f002c00c8011016a022418f865d0d6e004432e800b00320c7c32b840f1d91008e0118b46811302240478141021618842878837154e153402b800b025a04e4ad597111fb2171ca308344827304b4008800b0032054c2ba955f02a241bc14088571b1204e20a9c00b20d1054600597110aea0a047ec84e3034656420a0c089011e042c41b812d0282002c02b97110a0e3f642e394610706146a0a0c6210a1e20dc02b8aa70a9a002c00c8011202a0b0c834906f0aea557c1408857027319248c192928217022409c800b003211840854139811e0224096c00b1e7102262ec800b0032023c04486210a1e20dc02b8aa70a9a13dca23831f21921814052840110fa014412e8659237a47bc2b996030c6e47442ab85f518561cec3a0812d0a06146c42a80831e5a3da41468b34825b511c29780112abe0a0442b91dd123e3d0a044d1d1011e002c00c80110112044480c82c3051a565479e4089a0f6511c297800b0032004418f865d2abe215c8ee891f01110446a23852f2192177c3318010811f024446e808e81030204b3f409180a2004400580190cba237443f80908217002c8364103a6fa46ec96440cb80f6244a064c00b1d8202d6008800b0b2e0062044c6b70cad020e0b080828023040c04480cb0022176405a40118196022405a92370112002c00c810d002237c40fe8e308023022400880cb016a002c00c831f01e6043408582fb062e03244cb815d12dd042e281800b003237e44cd8dde8197032c044810b261a02d2085c0890022002c00c810b1c0237b452d8e2e8217022428195671bcd00460088103811238fa008c01101974ba404480b48023022402a8e3f016a4c3405a8011021a002c00c831f0ad60f82064cde70582389a011d38b16e1004605a84f5021a14447f880a70016006418f8a570c0257f45ae950f143600cc01197370aae189407c92cb0a8e15642aa855300224c7c342852508320ba438189431be6398c28182d2816b002c71c40898112040c02891750112040c27b8b530112040c02884f7014a032405a800b0032015418f90c9288e17d4302852f1e7e141c02c91290216143c553862710fa155c2ac8555185605848f7945d0ae615bc3a0874705ea45ac18980cb072a11943e0912b23ba0444944811f02da164c85f41118016006418f80f7043a02dc0d184d08217002c00c80b501923cfc230907e8207002c00c831f016a03cc064808902163cfc9be860902062a9c31085570ab215540a04103863e0c5c08181d4821703240058019016a3cfc80d8a5b1d8d040e17d907e81930324aff8088819302249748089261a002c00c831f016a03cc086831700aa295c30095fd003a040c064810b022204e40968631099215642aa8601028327a44f1891b13ca0f04575412d825a25a209cc62f0aae1322096c60112ca23a447395fd021a1bac09c88c5111217b40968a5b03f104e657483b5122a501c4ac412d8bda17a42e681fd1cb239ea088c99312ae2c0c318863b13122654377899882170c7c18b828d00f6042c19082830221042e4c989170bda501c2b28877131222fc4cc40c98a060c7c18b898f0216032426485551391042e14683212a5a0442081d5fd0a8e180452b80232e6e0074229853f0dca4c3427a859117224cb2064c95f0c62273205ac071106e02d400580190112032402a8091863e13dc28880a721922d74a8794470bea18ac3148c2b012251742aa84ce819301c40058019063e040c07c88370191040e038883701122d74312950f016a01c42888ff100aa002c00c831f02064df42a985b50aaa042c15782690c62469432b80db2bb211944f5410b8016006418f808902064df428880710b6a182405a96bc82072d7431280b5001600640388511063e206c17681032b8618c418a95611725040e0058019016a0c7c40d82ed20360a3435b8b188193) (q (ReplayFast.packedGroup 6 0x3f1c1bf82fb18621eec3d9881321ae56b4196832b279243b422a805f00c20a52088c0190002000c35a80b91fa5042e00c8140803f006400f8001021a3f847ea850705f6023c7f1401f8032002c00093b31d31003e1ba8f7c8003007c005800f1a1e000479f401f82160004005801f278a186c83f410b803e002c18f809b00023f7a00fc10b1b16007a085c00120aa002c08880011d8d023e547800a803f00047ef800b249a0004005809b1fd5003e001906b0003000400781af003d003e0058001003e023c687800f1e21023e001800b00fe019a00fc0010b42003c00080030016007c04780e506ee362c7f2408f8016000c7a28503119647fc78b401f8016000c0078cff06de0002007c00f0a0e374c000400f80020314055800b001e007c044c09b00af03d4b3b401f8002003c00f80c5001609ac02b806b015601fc9b08135227d015e03f80410956002c9e2806b015603149b084530096141c04f8fe10c96050c0b48e591ede3f742c195532ad2333442e885505a205b4456884b1fae3f8c3be89b702720bd40da8b4b02ce0f7c8da401f8016003c0258001119625ec09a913f0281003e000801f008206c40079010803f003c000800306de4082007c01f0002003c0208507178d007e000800f00fe01040d88fc4801f0004007801f1602002c001924d1f91003e00080ab00062bc2000c00b00ae042c04d808900020fd40018f111e7a19ec79c400181120004085800b0136015c007800b009225ec09a83f52b56023caaf885f0fe20276b758f36811f002c1fa8f10801f015c0858089001605ac007408980160004085809b00ae01240628089011e055c04e81bd2abe215486b94c7278a25ec09a87172ea205f204ec09d0015055e30d800b013608247ee408f81120004085800b00ae0124ad5808f02ae06f4aaf885f0fe24f144bd9063026a0fe20abc00b013602769e28fe0811f023c044408389f6020a044c5070216002c0ab808902ba146c42b91dd013a23ec205409d8a0e146c04e885482bb042c02b80012b5641340ab800b009206f4aaf885f0fe225ec09a81508113042c04441578216055a000c00b00ae00040c0815d1a1e557c42b918302c2002c68793a11e450606000810b001602240b5cd0f1e6905869e28f4082bb002c1fa80c980063ce2007c00300160fd47a24001821603240ae81bd2e22557c007800110ae215442f87f51076435c3f894c702c2186c0c081b9058605aa0c0c10b019205740de955f10aa435ca6380c502f905860ae955f10aa002c0c0809d813a414a0aec0a10016026c9e2815d1fc2023e283808e82bb002c04d80031fca3fb40d38fe881930324062810b0016015c99c82bd02ba06f4b88955f001e000442b885510be1fd441d90d70fe2531c0b0817d030205ac0dccbd1001506069e2905682fb000c00593c513bd05860de94c7018a000c344861b2cf6277c2f2901082bb002c085809b278a3f840858507011e055e005815381363f520a0c0031fb1032600593c5021605042838153037a5c4428d800f0002215c42a885f23061fd441d90d70fe2531c0ab815d019205840b5c5e5048609049ea8325022607c20b0d6b920590576814904d0bca208c121866d082a10240f741578216141c0a9851b10ae460c0a0864b0c364134115901082a7002c9e2810b0282141c04d81531fe63fb47e882c70bca3294807415382160504283800b0136054c7e3808f811e554a0a9c5e5104659ea0a0c003176a002c9e285070282146c062800300164f140de885521ae277ca6341418016026c0018fe51ff63fbc1ee8b811ff9020e2c18082822f07acb1b81168217002c0888057801604b4687805701363eb40858e732abe4f14b3b88571cfe5a24737410b8016015c04d812d1f5a59dc096805700160504085861b1d79042e005809b1d360ff474b4057801604b4687810b1ce2002c0a081bd0a06192caa9971110ba215402b88ad109604e43be8eca82a306140f64141a78a3b2209cc68f082e170a085c10b1d3104b60018ec0822303ac02484c08217493400540c985860b1c81640898006413a041c19f0b610206075806989f6221a00cc00b0006019c077800b000648e4033400380164f14005922b000500462fe90ce8007002c976808900164bb4040800b25da0064001907f00d2020c008817c81070064034808301ea511c2978c7a80d3002c976806901130064001907880d3002c9768069010300640018fde80d3002c976800b2cf201a42818019000605ac01f85a680d3002c05a8019000601a49768ef480d3002c05a8019000601a49768ea480d3002c05a801900064bb400580e51cfa02746634019801601ac875809a800701a428180030cba020428d885723ba020c07a80190cae022484b8f491fd217243be81bd15fa53b462340898cba006432b94470a5e247a041c47500150206040800b016a3b146c58fdc8103002c03480812cf2020c7f0800b00d60adc8dc81350316352cad887b90fde07b40de8f408107002c05a80891d4d02060059679010614a4005806b056e46e404085df0cba1bc40c894bc816b03ac1c840898a06002c035807708ea0adc07591b91f3e04d40de818703da1fbca6e40838a06146c42b9183001601ac23a82b701d646e404085df27110206035929080d3000c32e800b01ca522428180110a36) (ReplayFast.packedGroup 6 0x180c641841d143a48349878f5522a2351218cc5ef0235081e28582068627317c23f40918a1a0242049c4350125064e0c9831885970e6c18940158596005219ac03f2c190566954815884b70cf412d4323944a12d2190c5850ffd0c761cb90ca863301148f8431387262aea185c9dd06cd005601e801485ff14344ad42fd859208da179c58721b10966255850d0142192c1794251a5ae055a10dc25104b2082410d81f085e7207c9ea42dd846e01fc09c42d9833e09ac0db848c85a700e402c828d262906de27d83890e021c1cb4e41739456288c1fb8a2080bf0fbc0f081b702e6017c4fa823c856f12040db817324324f2208bc1b701fa045a15ac28d0f7d0ace96b87c7115a0d0c2db90de8003000429642ad80022f4a154c00122890a86000888c853b00048c2429980022dfa14ac001153d0a46000831885130004bbd428380022cb2140c001085109f600095da84f7000463e4277800242e2138c0011b9109b60008dc084d7000482e426980023baa131c0011dd109660008dbe84a300046dd424d8002400a125c0011ad909260008d48848f00046f5424580023a82121c0011d1909060008eec847f000481d4237800241ca118c001217508be0009000844f000484842258002421a110c00121250826000908e83fb00046c941f980023b9a0f8c001216507be0008dbc83db000485b41eb8002428a0f4c001214107960008ff483c7000485241df8002396a0eac0012169074e00090bc838700047f341b9800240120d8c0011ffd06be0008d70834f00047d5418180023e420bec0011f6905ae0008fb682d300047c1416780023eca0b0c0011f7105760008f9c82af000471d4153800235aa0a0c00120a104ee000907082730004833412d800241da093c0011fb504960008f3a8223000483a40f5800235ba077c0011cad03260008e1e813b0004723408f800240ba044c0012045021e000903e80cf0004716406180023f2a02bc001202d01560009038805b00047594025800240f2011c0011d9d007e0008cb0803300047b0400b80023b0a001c7a90f7100060128d8b00160064072809b004a007c000810d000600b40114025803e0004086800b004a006600f801904e20002016cffb0a060912012c3f51d91008e00f801900021974005802301ca4934219401f803e362c005802501ca026c016801f0a0a0914012800b01ca054a016c025000600b2012c00b003e02ac012809b01ea59dc28280191e6a266c791402580021ad409380191e85007e02b800b004a0fd402a801900c2557c42b91dd003d0186005802507ea00640644055804a015402b955310ba217c40987f10002002c024916d07ea006404e8f37026a25ecb778ce51e45015e02a800b000200949d9809b07ea141400c8f2106c6023a02ac00b004a0fd400c800127663cd2012c025003239c2012c40f1d95007e47d8f3c8033002c0628019003e02ac012808880470004086800b01363fb200fc00b00320314000810d003e0c7c30182b1062e01549a582e5241a09848b781432292021c62c84c50aba2ca401140558016007c18f809b0032031402b401f803e002c00c804b0002043430182b1004a3b5482c80a509fa4d2c172920d04c245bc0a19149010e316415c84c528be15744a1402580c2002a00fc00b0032012c11680c50002043400f81e100ce180c158831700aa02ac07a90db2ca65e5ca71802526d204941718cef070a173c4ae898d0dce270c17d82fd0d850156000810d018a019c0058019062e0ac4301805502220bec07782e504c248348b78143010e19445a38b1f176103be005800100320ac43018067003e078406280f52f2e03bcaa9411180aa002c00c82b10002180c033801f00960434472811109fa4d2c1728261241a45bc82c81432292021c62c945f0ca20ae44a1405580160064033801f03c2031402b80190002180c00582b121c604340628067062e007c0f0804b0cba01549a582e522224ce4ad4917b053a098490691e52c361b2c1f5878503ae11da088c067003e078400c80c500ae002a077c85d1026019c00f801900020af41718ebd1d7e0bec90a406780160064030c00105520b6430186b5291e0004301920d0016012cb36401f80160064062801f0156019c030805680cf0004001800b00ce03bc00c810d06ad017e50c8ae4803300645238019022204b402f8507027204ec28d885710aa477447d90d70a0e000408681bd0e2e033209dc01900be044409681390a0e000408690970cee146a09cc001021a000c8468001021a000c00590ab1dca557c4018049037a217c7d887f1171655b484e412d8032291c08880190a0e0004086800b025a04e4024916d0a36217c3f881bd2d72418a09cc0190a0e000408681bd2abe215486b8248825b044402f80190a0e0004086800b1daa06f4024916d0a36413442f87f123a64162088c0190c36017c00c8507001601ac0de955f02221df482c405f80be0064283813b001600049d9849e80bf0004086800320da006402f812d0a0e00fc5e3412d8032141c001800b00d606f4aaf81110efa40da088c85d10aa22b4425810ba1de04e202fc00b00024ecc09640198032007c000810d0216017c030811114b63fb2088c0011faa070c7f140618032000435a800307f5017e00f80010216018c00c810d001601dc7e88d110222))) (q (ReplayFast.packedGroup 6 0x12ac3258108839f049c019822902ff25c40ab40338282073c09381fd006605fc13541cf839e08dc04d81ef00b2055a0f7c1fd02820becadd8181028207f487687c1013600cc135819726960aa402b87f5010a055c14692e9032604e20e7c03304d605040fe96dd0123024444c4109a756484a019c033028207f417d95bb030100ce0f781cf0282031410182370136031427e82e70a2a28dc19880330aea026c0fe81090f820942084c1fd0a1a028441d821900ae055c09c828d00b24b5c16984ab24fa1f0c084879f0466565210ccc950271080e101822e83df073c06281e103de08dc101c19d24d203dcaa441ef83c207f40a08b1327921f043ef81e1162615d46c88180839f05040e78575058607f428680a127b60bfc44c939d0bbe432409c41cf80ae05040e7809b05c215d409c81fd0686055a0e7c127039e05040c381fd05f6000406283170aea06f41af8181033a23da0e7c14103fa0becadd419b867603da017c02f0015058602c82fb2b01047615187272edd042e162814080d70bf40a0402f80020444035802e80ff358c2b19106805f00bc093406b80fe055c8d387b310961eec456850d00d606f409680f38efa042a03fc07f005f00bc0b0826b023a080c0798236823b058413580f3005e07f40e38059039e047487687c10f6a51b40cd930d0445073e07981fd0a1a071c0e79287044d073e0e381fd005e0164aff81cf028243b416092ee839f064409d4161838e00bc07981610f7243dc09682372bfe4aec09d4161831e0fbca3689f31bb605840cdc23f246e07c20b0d30d05050476113930d011103ce0fe80f3166204b2079c1fd005e08643dd88a104d604b40798335059e5b4c3a58963027503ce0fe812d005e071c28682190f66435c92581b504d603cc3db87cf0c9600f402c87fd00ae047491b8b3b0275047615e83b3007a05040d7827d26fa014c30482ab2a3a14bc29f843106e20bcc08e80fd030103ce0c881ee805f00bc0fe8001038e016403b803d015603140b0819b01e61adc32b81cf0ffa2cc413587310efa05744fe89190f15073e00086b70cae073c113419b805e0b720b0c02f02720b740fe81c7007a086ca3687b321ae4b5ca318226805f04e4bac81390276071c39881fd0b8e00bc0bb94650f66435c96b815d0d6a08ec0b0402f8b8e13e40fe850d0002071c1c5819b1ac65504ade826b0ece1d84891818f294a06d4a458a49005e1c644e94223a466015210cd46d007a02b40f7c1ef02ed081e255836a83fb000408841c782ae493404d41c38136077a0b8c26b029308dc168800a825f0914131823504d1031e173914080eb0384a284001821a08dc09780c7000201d41b681810e62055a063c149018e01d427b80510002026c09785d923a212ec25e852f0bbe070c13580c306de05c40e38575051229e20e3cc3f01dd070e0d1919f057a086409d417182ce1c140b040c78002052409780750486026c12394fb0f821f7c0e0953b003e03f461f92ad115609ac0fc816d12c61d94063925e829301d41808456825f043411b80750002081cb00813b02e2081c03a812f26fa14bc0a080bf025904be0a48207025e07f40b8c27d29b204b2097c00100ea014c18f81710d664df430482ab237604bc2a384bd0c82191c96484190cb2137c31187270aca155c11185cf219e4da43bc81c307ca057c0998d388387106435981c703865c7a111c19909360b541f182a70891081e08682370002081c04d81fd00ea03140058331057a511c864852f0bbe0866382812c840f000403a8d7d001507f603a800103df580409d417b826e122c9024001824e00040bd946d0f66143c9e5417b80024f140de850b00ea060ca52826701dd00060fe8075040e086400081b103de05ec7b741ef814a13dc0289129288e151c287887d1a4e47bcaef90c88003000422f87c10fbe25c41c8400180ea01dc0628cfb04d625c403a94470a5e07bc09b818507e21e940008318843309144b881f8840f07f403a850f10fa4f1412380c904f603bc052805109ee511c8648187225214bc2a3814523de21ac86a95df2a6107f603a85d90015075ea4a8c3083870c1c1894149821a08da061c26b10460b1c0444075821a04e403a8236817f0b2409f407580ea0e1402c813b095614dc2ba850b014204b43a8891f0a1e188455384dd10d61534324820680eb0e1405f807501860b2439883a1036a0604a458027106d030e1c280bf00ff0164530812680eb0da40558077018601fc8d781fd0e62171c2878621106e0574a5a802700ea066ca458a03036a05241d082230e06447a061c0590e6229847b78405038502fe1c2839300160c7c05f81a509f6075c41b801d01860af412f822d03020bac10c94fa84bf060461f835683af171ca308836817f0c7c062807701ee097c27d80c5017a4f0c05f81a91626075cada82a112910e4e1b483850282002c20288370302007461f8c4b04d50e469da81668713026c0934385a78a055a1c1cbdb2d090e0618f809b02ad0dde61f815c86df1d4c3ab81ec86db20a404d4367a47a055a1b2c6cf28e502a6054858309e10d8e66784f086c30b24005435988462afa047c26b2b56023a1abc05706ab56ac1354353a77e416202fc48100bd0d1617d850d09020b1c0de93e8819b0a640664091909a02420bac1750316090a19dc2ab0d6a) (q (ReplayFast.packedGroup 6 0x5b404d812700065192067c48b0259033605a800a814302d40058033016a010407280cd04d60a0416280a11a1e033c11682e914da03ac1169179239e4cc49958d8681d714dc09d40cf8066033413580a10082039404d82811a1e049c02b84810c062a8a066c08102720104072809b024e0104072809b019a04ec019800303ad03360208d0f019a441c0c040cd814202f4a8887b321aa4ed2062c755025902f602080e5071100ce0198040817747d41428192816b0fd402040a1810204e204ec10d1a1e04e204bd6cd00810246011836104c50206b4c8080811f01940728471019e47f404b408180820134072922b00ce550c4f8881b05da1adc02080e5013617245c9406791ba010202cc05923f2091202cc17702de090a027c4fb2dfd011e3be850921f901060008124807f0104023802c806f027c16080f5025a15ec0c1848b2dc25a94197832d03e61d7c145826f029e2332019c0e5028100168d88005007e4de40b440318a120422017c037016900ae9da818080130af418f805b03e207a4164914303f100060188009024e00bc0278049005600cc06281bd000256ac62581fd053203343e388ad0282005c143808680030004088826b037a00bc027802b006612ac004850b0c964f7c02c80670282020402b4067868a00aa02cc02b00b2019c143815c80cf09ac166822d2aea06dc15084a5016d016607595750301013e0278157000204440048127005e04dc3d287c50fde01641358c4b003a04b43d287c510f61f1c45681bd0a1603ca02cc1bd02a1013e01784fb001200ac00080c501ee013c9e180bd035209ac02c8377187e05ac1a28f6e80b300ac00081df01920d1404e404f801200cc017802b0002013c02c81df0192027403381bd050d0166017804f001200cc022800100b2023c110824d004a04dc15a87a4811f0164017804f005600cc255864b279a023c0ae881502d1023e01780210012031407b80330002067c05d9411014211b40ee8131028200ac15982fb132100ce01785d902710026017800900620d9c019808f222e0df2047c5d9044900ce017800900620d9c02c803300560004255808f044253940ae408f805e00c4019852b04d6060401584ab0a1600040e08179259e192c0884009806600bc015800100120c7c04d808f03aa03bc0b3857d0686045a047c02b006600bc27d81a50b8e03b42ec8381102a023c0b481a72b560d0c1358573281e0242047c02b102a00bc2be8c3f0686023a076c02b00020c7c019802f038605aca7d87c1187e460c41d826b2b56009416189b90bb2078a019c02f0056000432e80ed0242026c35b81410cae00cc27d85c7284256f4297874b0222026c019802b0c961df432f816101220d540334033805600040048032824300bc0ad803081db00ac000865d001203b435b865702420894b00820882430024076809b00560004090803383aa03bc32580328243580409c41178056002407781e9102a3562076c15b1afa07a2048c02b00020b1c088802b01225b4a060c17909564b3a05bc18506ea2a3405b8b4c810b13ac32986550cde5c1202fd6750ec219d4908915f24b500ae01780ed005608da018c009027500ae004813b018213f41168031005609ac3b682e70242171c2d885811e8e361a015c001022200ac0a08031247a0afc4058156801f02140c08043001d00c609380c10056000411680c503c21c24135805f038a06dc15e8117044212041ba8030822f03140f0870904d6000418b8299094a0a840c2823c80bf031401581e10e12017c13540c1818206a4135819f0056017e0628001062e044414c814103020afc02f40c1834a049a015d413024e504c9d980c5005606ec00081df007204dc0e980c1045a09ac1ba8185090a045c0b581b705b245a454640c1800205b40d4819f04d605ac1ba8485022d00ae28693b3039e00ac0cf81e4805714349d9802b02b20792015c4fd05be030401580c5045a1434a0993b30eda065c1a8844d033607960ab93a30301073e3e08085039e4ecc0ac826b02ae2a840c041cf818a06ee35a81968337441c590854512820e1a0cbcc4b004206a4a09832303760eb41d381dd164103b602b823701da00ba08cc5c71ee503b6004813b2696444417280a5000203140d280ed00ee066a076d34b034a049c0ab804f05ca56a40c0804f05ca56ac000808104d604440a082b70c060ac409a920d01310336062850d0199006e8af8db922be183400d40b5826e0462050c471279e0c6a039c399074a01cc5f740338efa058200bc64b24a500260178009006602d40768a0701424d1c0cb826b002e011c29b8375030207043f08f7c814300cc05a800925ca04e2004c009046d005e01980b50012015caf88236801307f4050864b0012005c0e781e5272a14dc435891f010d07962ba81cf03fa14dc12c41cf816a00cc0e78d7d0271073e00481fd0aea0dac3f392230301005e01980b5092a04e405a803301da532c13581fd0a1a02840844009806602d400484ab0271002614984950512015c135875709b2005c004817f86ea268c1ec40b5816a2c4c2ba81fd0a1a05fc7b792ad0fc61f9c3e281cf249603220e7c0b5006607f42c593b30dd208bc10381e482ff02d4019858b02fe1ba40c0979d027102d6093817f00664ecc0e7826b03fa14340508237021202d409c41098aea) (ReplayFast.packedGroup 6 0x4b46a085c912d627ac8a783a5072a0532049c04101c201d40784091808255049308b5c811f01041cc83a503a2285a044c8d10081020e02081d12d4102060209231142d01fe02081b1046a0752021c04101c2221c16b84df2c7e010a03ec13d1d6d01ae49680cb12410196213867080c728f451d878f146101660538040809753e413540478392087a021c29b06b900fea2e90f2807726cc222826a806f1be43b7403382ee0a52012c06b0121004e99085bc801f0024020800f1aae444406e8013000213f426b812703020504240853a8027004c064400f804a049c02b800125d200241ba8043027206040bc80fd001e04ec2bb8537018a0f62007c00900020604974804101be47340d294f1247a504c00e815702820a3409682bd01fa05e402183750172120c33c80331efa003c3e5880f21aa0ca49469376806714bc0a54025801200040c28181021a00cc0128047010d00ce07e801315421f2c86a9378805f02e40964001805e010427e92e924d60002017c00907de056400483ef033e4d2c2c191cf008249ac97481c5057a00bc9aa8679004202e415084a5278606e405b8086805f0104b4f962b010500269748008804711cc5db40098046002436c86cb0dba1b6c36980a518b600ae28880408013010427e80a5004609ac17394eb088656ac0d4876d004200ac27384e918b200247a3402b804609ac17394eb003a008402084fd00ea1db40d495ab0886289401580a92d3e358ca0883df0ca609ac3b68033089a1c1c017838680672c2c017c39b22bd00ae135876d0056369c017844b08921c1c1e18386805f575c1f6846d01b500ae135876d1e8d008e011826a8003000409d4023808223e409d84fd00030004093400989e203440b2400594222acc03d8a5c8007004c13581570082000c03280a7000a0374063802f1a1e067409c853f23a258bcafc91f5054a17540a181071a550016005803b02ae000c297804101ca0014687881b027248ac01140058016001401d800902ae000c297801304d619740158139007e018c019829d015e094c3dd87b30f72204c42887ef21ee222c09d81a100fe00dc0e9818309165a9419781b5050a33cc5904037827212ac02b85e7006d00ae005803b02ae0104072922b027605040ab80030a5e0a74250400583c2001409d80590016055c915802b0271001600581750076055c001852f0aea164c0f0886b10ea43543de8004808b4ac4445403b8016055c020803b1a1e04e4915813b000614bc072806b094100ee0ab800b261a00ec09d818b0272000c29794650f7243dc445403b82ae4c3409c800b000614bc009826b007605dc02292c50bbe3362022c157002609ac01d81770006151429e930d02720104b2c852f039a201201dc04100ca01fc8b7400982ae01040868d0f0272000c004829100160134053806501ba4744978970323ea04a404a803b025634aa004c157000601040868d0f027248ac29780e503060024113820928da1ee487b83528013055c02080030a5e043468781392456060c00487b921ee222c09d4009808202c4a36800880770eac36a401382ae004c02080030076011402b807d0016015c986813900660624a3287b90fde1204025804100ca0ac404c813503e50116687804480fb01040019669008b150c09c403d83120224086803d004900ee0098057008a00ec025804100ca0fbc0f08097030a06cc03e81391a1e043409d800109be0354047910480fb010407283ef261a237a027d1d1027100ee02080e5057a04ec024803b221604e2022c04101ca037402280498216002a022c04101ba002c001852f0047128409d401382ae092c02081e1004648ac09c8d0f07de08b40018ac701ca004c027804901ba45040498375008a12040a0404581ba2682009c1850082008c91581391a1e000c2a2853d002606bc99740138006004c2d483ef0082039491581391a1e13e4116852f05d21a142ef92c50015004e02083ef045a0394174804101ca004c02240238276055c020802301ba0fbc0f081b300820394009818d045a0ba4022c3ef045a000c563837514c9008e0ab83ef03c2008c02080e5045a00ec09c9757221500ee02084ad1a1e13f4000402f80825c0ca84813909fa343a011c157008203940098185045a0fbc0d982e91245004e1f78db7057e008a006c5f3062a1ad4bb740018082000409c84ab00fa01140ab803b030e14dc09b85750a1223ec438886b10de212c3d687cf2c6200bc08d800d002603fc37b93950102026c11680f50c99026e09b81412b2e015a040c0e12b1d0116ba482bd1a1e031c135966911f6011402b407d827214dcb0f800a80bb08d411b404590e621bc3fc87cf0175000609c853700ce0004022815707ea587c1344045800201c42888537008a061c09b8575028a21c443788750bbe1eb43e787bd005e046ca0b800d06e209a4ba8807d036a0a1411c80d5004a0174b33401989f650a2000c0010031000e0408041013a000a01ec2c5007a02cc3dd882d28ce1ee43f78851049202f404340038082039404d8033014205b405a800b010204e4a3287b90fde1eec428800304d604440a9812701ea04b405ec4810efa5b84b31874f0be206b40f98799077a0bdc5094003814205b406680030342020409c80bd005751943d990d50055000e04081390276010407280cd0142)))) (q (q (ReplayFast.packedGroup 6 0x1804a9e83630cfa0d2c6c34045808200c4055805c808704e40218031000254440c04043800206043d9884b025a14243be91aa807f455456940318032010c018800b007e08dc02280570082000437181390bca049c0c0827f0275011602b80010302010403a826b01c208dc07281570d66049c0888aa10c961f4c450944904560cdc1818138807f006411b8041003200c4005803f008600040228373036a012a022c04101c2116c885403f808201d402291cc80630064005803f0082038444384df063a0b5cb1a8069063e0ecc0008d5504d606bc8d1823702760604051813900620442021c041063e0ecc005803f00e63fc402080e1110e137c18e82d72c7e26d41cc849d008501ce000818100820064005803f00e64734a46826b046e0384072815700fa4a240b6813b0aea1d5c02b803901fa05fa03ec0410032002c01f8073239a523411b8139027609ac07d805680e7010401f80e100020074028804528a2068c16d943909be03540da804b02fa07acb0781f08097060402b81390fba04ea022c2370082038446881b504d600748d48051000204440c081390c961424060403f808203840008511063a0c7c1d98071052d0066007800a802758ac020400180825aa4000400dabfe02e2000c04100b2019c0d78001063e0ecc288954116ba189404e8073001a5124070801300fe1ad42f9807c80270164020800d28920384009831f07662d7431280710a2202745f7872700ce1e2c039861f000255040d7801900fa17cc0258497079a0d1c0b88571007e079c5d24019808200348c081b52892038418f83b316ba019c0d7861f0002550435a83bf025e54f409c80190e962f6c135817129ae1eec3dc88a10fde474c12696d3045d00660208067001a512407086b5069601148c0831f07662d7431280710a2202745f787270f1600040d7884102e202240aa400d80b20104009831f07662d7431280710a2202745f7872700ce06bc03990c50f16543c30f80012a82003400c807507062f6c24b807f0aba314c1ea833701130dec044809080330164020831f07660004aa08b5d0c4a01c4288809d17de1c9c03381af00e60034009878b0c3e023c03f817100320cfc1e6833300fa15c401f825b0ad900fe02c803e803301640208067063e0ecc000954116ba18940388511013a2fbc39381af00e60034047807f0f16187c00c804b00f9023e02080e126a5012e02c8c5313d600fe2d2803e80330164020826b063e0ecc000954116ba18940388511013a2fbc3938067035e01cc00682f506e60efc19b8341036a54f400c8139025e01fc140804b0f761ee445687ef2cc6093400b822e80ff01040dc809903a5004e02c8041063e0ecc5ae862500e2144404e8bef0e4e019c0d78073218a1e2ca87861f0002550407281570a5e150c2aa915f0ab215140498c5b025e004c1b9804500fe0cdc1a0808904d60a040b8806b0b52057c4208173026e06e203fc0590082000403385112a822d74312809d063e0ecc039807117de14bc2a1950f0ab215142aa8093035e187c62d8013008a457ca24834b00fe02260d083e30eca112203fc05900820c7c1d98b5d0c4a01c4288809d17de1c9c03381af00e64314a8785590002550429785430a8a1554049861f18b6004c02283d506e204e409780e502ae09ac140804b0f761edc45087cf02e2046c09b81b9049a2e04117404580820cfc1a894488027010409c812f0e4e06bc18f83b3218a03940ab807d2e12177c5fc88430f7a57d402540018b92000435a823b025900060208045035e004c000831f076603940ab807f025e15d4047826b0922125c04480830c4a2d72041c04101020ebc91884e7020233b40414089808203940ab807f025e15d4047826b092e0c7c1d98305067a02240d79230811f00d40ca835b165608c2022c041002600042e4831f0766144c086830d0d66317c04786c1008a1a94354862309c6026c1ca8497078602543ba826b07a25404665409b863e0ecc1d784910366128a04ac395092e0f0c3ba826b07a205c45a840458082016418f83b3061a1acc62f8513021a452c89984692236026c5db8497078613fc1358045068e05245a8404580820c343598c5f0df6099417840138082038400085c9063e0ecc00981af0a2201c45ae950f0aa603a4468831d0f3a495c30f811d079a0f3c185917f0ae1004e02080e1067e5122000c5c9012a0004009804101c20c7c1d9851100e23fc45ae950f0aa6154407492570c6218bc2b88b0507a9004e02080010d661ad42e4812f013e01fc2ba804503720934117950f06e614243be864b0a9a53b44858012808b010400086b30d6a01fc09780950b9203940ab804516ba14bcba6407f80fe07c2000c041035e02542e4831f076603940ab88dd16ba543c2a9861f0c4a02743c590c5075e01f4393830b0ae21b2c297800113d609040f6804503710006020831f0766000407480432e11011601a8044813b010418f83b3072a0c24940409b80821cfc18f83b30a2649443c186230101026611a8230812b025417a809900822d74a8786150a9a04ec2ba92650efa04b204cc041012a0c340884095812a1acc08880950d661ad40968097013614243be8098813701040f8958700fd0266020854d01ca055c2ba85bd10f21ed4a2480e1025e00d4a354097aa1e010204ac04101ca) (q (ReplayFast.packedGroup 6 0x4cc31d811f140210fc0ed89ae81171df41344049810e003c024407f810e003c0838099010e0434147820f03ee10e404580dd01f601fa045c08700f21f5c62c8635011502660008085010e043400780790126027c061848b030e172449989bf00360a3c04583cf0132279c31a8c58813f01e400085c912f9021e000813b046e1d4402780250aea43ec0054017ae9e005c0e3405f80ea017a00bc751012621cc43a88a1115a21443de924104d2373c00b877d21fd01e60388085013e024c005817b013e002c05880791272021c04e825d012a00c415e8ddb0f7243dc042974f016a09c411780eb09320de4157812e816302c4005405fa29a017a058c1910109021e04280870322002a043c00b010e0b8c15e809f1bb61eec4098079012624e433c893d00ae24e4146959f12421e4c054c63b1275021e042807904d61d5449e8679127101e603c8085800204ea03cc07100160af40b680790aea54bc2978edb2bfa04e203cc071001601e40b6809f057a01f667091c880f301c4020800d0aea527c297802e80e3003c02740618002000c05781b124fe15d43dc90fb2b2643dc3a881390b26042c0268f5e80bf031403a84e700f9017600081c70b9101162b0802fa6fa00c2003c0010056001c27a80f109c200bc022803315aa1e3c3c98ad715862b4c89985670892111c002824f0b7d011607880df01de031408b8105226600945f88c53280615843898045006100be000802b000e13d407884e1005e017401980c5022e44cc012803718d5017627a802514e100be00384f509c210b40958001006603c4018802f0e2a448c39b914f073a040a017c5b3158615849be402b8002001c27a84e1004a2dcc0158441085a2aa409580328057001c27a802516e600c4078809309be304c00691c90f76204c197832d050a0bd4015843b016e18249b4402b8002138426f8aa90066034c077400d800207e43a88262800f000401784fe8003001c279809f0002003404e8025009e2d4c0188981087a01da00dc4390135003604f800d0002013c03b802500b604e42a184f3014248d4a9e80310bea181425d801d016201f44c0825d0d3202ec054805d245d0036003824b0a8613cc2e380a1000254f42fa86050ad2046491780b3017a1bf2003c13900b6000600085c7019e00042e3800f00ee043407a4001835e0004003800d04ba02145b040078002021c015858109ce003412e808501ca017c00d4001abfe003c0058093013e00ac2c180e104d605dc1628ddb0f6643542b984e70272001c0b4800125f201c403c806081c3021c006825d12a5021e007809f0056160c2cf859d010e1b5c03b80f8810f003c005802b0b06139c13581ab012604b408782f500e202da03cc1b5010e01e403e409f838e033a015c4f9001a0974042802b013d01e6006810d09f200ac07b825d010a0324317861f01ca59d400ac20b12850036006812c800f063c6ed87b70f9e1eb43dd87f906ea0a3403c8007002a12bc2ff40d3804e034a067c003024d02660708098809f016c09c803923a203cc0934039846e016c09c84f700a2033c02781370006024c25e85df0072015a09bc1370005013e02d804e819f033c0494025804a016c11b80930586013c02b413d97aa076c6084135878a093c0484133864e25b2098c077015f000c122407780ee02ba048c077012102360468156809b01340ab408f811e055a039c07302ad006e27c801a80730a3401c405f89f2017a042c4e3010904be1ca82ca81af00ac64d40a781ae029a061c0c30125016602c809281e74ba4079412b80ea3092094c29d01250496036813282430284353411d81421ab208dc0a10d45045e03a82f281670284059410b800608ba084d4ed2bb201fa07ac0f50191041e024826a81870dfc12240598186353411f4047821a0092020c05b027100e61618039065d00f602380408003000401e402380b2008a024c001009103fe3638040804b0004012405f80b2017a061c001018503f6000915c81f700040df40f9828e010207bc059057103d6000954f008103ce0008c1b008103c6000865681df312402040ed86220102075d1d9008103a602c8bb681cf00041a740e580b24842071ca17008103863ce804081bf0eec02040ddaf06010206dc0010805036600084ec81af00049b940d599720102069d3070081034668f8040819b0c3c02040cba71e010202dc0410002016a064cb5d0081031e8c08040818b376402040c1aac2010205ec05928b902ee02c9456816f1d0c02040b581ae0102059c0590f9902c68828040815f000407c40a781a60102052c2570081028e06d804080df01bc020406d80da0102050c5130081027e02c84f0813b000435b409b8002129204cc001094d025600082ee812700040a0409180020aea047c0e30081022606f804080ff0364020407d81aa010203ac1c9008101ce06e804080e301c402040398072203c40887f52c0901a60008397074501761d683a703b1010e5288a6b00f62822018c2ed0003010402187350082010c07388d1036a0444018800102ee060407e93770fca1f7c45688790082142400081810afa039c46881b528920bd40388511025a1df434a93350b89012e2ba857d02cd010e0218126808b17f48ce404380ce0444021804500820164000950f090e154428881af063e0ecc27a81cb263e) (ReplayFast.packedGroup 6 0x400783ef000a00ec31c95c718a6007c2378447041a172200fc6392b8e024c142801f05ea440c09e401f8142511c01d801f0976138c3168120803f007402680c100ed003e000800f000a0a1401d809304d6172402e8483011208341568aad0eaa07e41628026801f007c002802922660114007826b00821b7c02884f704aa4b9a014c0290009007e002801f226600a64a1863b17e1009e9108dda803f000401d809304d6120c04482ad000a2a9460586df16c65b142e78b36802b01d40cc8117003d0016000803b00ae02240028029002a009c12e803f055a00cc08b8059042e08442b889dd0a7e4b2492a864301b6175c27a868480b3000402b803f02da00ec044803300ea0ab408b801f002a00a40028841004a4c34059403f804e01ac017c0670139009e00a80290076015c0498005004e01ac038820d042e534c01f89c514e2191402c86a129cd009e000803b00ae0224002816d055a00cc03a8117003e314c10b8122803f44cc3c2878902c6009c076401580be00a401d805701260224002806d005e01e412e809d003e028403180150d361e0c32184b701d1005602b800500760054ad140638076015c04e80930112001410680a700c601cc19280990c861a745428349150d029e34d8643013318240184079802601c2017c0570052017c01d8089005d01c602b8005007625ac1058ac280db000401d809301120ab4019811701aa00bc00fc0010a5e14fc036809d00e209c413680bf003d01c6081803080db5c4c92a864680bf015c02f806b800200a427a803b00ae023c049808900da018c1468b532bfa01547cc802c8053015c020810d0052017c035806280bf017c01d406380ae00ec0028b35041a1fb452f4061800205b40778032805301840148057000a00ec03880730416018a039c057000a00ec55582172b4501c6020806d821a01aeaec94ed018d018e1068942805300ec02b808f01260a340028479064e0c9403080290ef61e3c3c88943041a2b62014c4790076015c049848304d60184020810d000a00a43c981db00c657644a1820d15b9018e5a48a87087628fa014c4790051018601d805700bf0224058402980ae001401d80292bb22a141068bbe8053015c002803b1286083456d4023807601cc02240058076001401181ff00f1008e000803b000a008c04781fb011208040fa807500662ac4507807b14b1008e001810d0072001401d808f03f60804a768062800b0014011810d00bd008e000803b00ae02240478005226601040308025005211cc34f86a1244a008c1058211018a190401986090062010a011c001027600ec02b808900160004002913300c20094049803b00ae023c0508029004647243dc90f701121a7c17a87bb10260f5c135800702da11cc912812b00960cac14680412e9e527c1e4823e80530184020800500d60294037806d00520074389825d0d361a5c31a85dd097e1c9c96487832b3901ae03080a5000a0104037806d00d61c9cace406b803a1c4c1ce87830cb20484315861d259212fa030c00500bf576406340578072000a022c039012600ec03b80af00c20b2408540398076003c03b809e8007049c01d8003007201da002c071000a18bc064401180e2024c059800b23921eec409959f00ad00160008045000a026404f8713007601dc105804f047600940438b93055a00cc21784230062035408b83210022058a002cbf10ac2159c002404f81720102002d5a1014e2fc401d820d013e021402f858f000901160868025009e010403580a917e20114a0140a9800201ac01d810d009e00940308077008202840498713079e0264105821101520ab4019849301aa045c07180cb2ae6040409281630aae0d649b78b1913a20a3402a40a980d6043401d804f004a018403b821104160012035c03b021a013c012806100ee0104389825d0c6a01ac10582110152010c0188095085e03349be90cf0e06155c09240a980020f3c0508713055a00cc24980e3019655cc08084e1024a155c25c4061800200ec001808f00c206c40c8824480d718d412e810d009e01040508713007601dc035855b0ac2159c39384bf003a52a406580c080d7000401d804f00ee01ac0128093043a0ce42b2828d26fa015401889d080d700ec102820d00c70ce40358062814f000404f803b00ee1724007809d17e1027e000803b000604ec0e38073048a030c0c880608133000401d82170b91021e04e8ac280f30f3c07e406b80f62ff4610878f1845017e5208c2700f62cfa024c0010d921b4c3b7403d85ce013a01dc079007a021c04c8019010a00ec4c38191124625f410789750f1e15d487d403b821a0a3c89981090f165d1489184df072a316401d868301b244aa00cc019010d00f60008099010e0434007807900d605b41568033009201d4059809f01b202a401e80d10ace047c02f83df071e029a054c0750926029c8a884211b0e0312053c26128b60a7c053409f810e01fe98680b880d7021c086800f012601fc024893f01160b14160809f127202640e380a90c7601ac10a8932815324ecaae81db22a2249a04fc07f009224fc049892b12720c9c3c880a912410126043810d00f2539c024826a80ff021c007810d00fe02cc04f877d022102ce094800a813f021c0868079045a027c08491230fae036462c409f809209ac04989c713fa))) (q (ReplayFast.packedGroup 5 0x2402789eb002657f2006c71307a618ec31c86330122013c1cf82732bfa36cc964400780ae002404e80070c660322003c00100760224020800500920d9404789eb041a16cc0038033022e0354a77841280130f2c00480690122008a004c001000a109c21b83cb087200ec047808903fe085c048806f04ea028c27380b3025600cc53740058076003423c8009011e00440008009007602240078041001a007c24982110416085c00283cb053e182401080292b4600cc06a802701f627740414027801e00ec0048089001a11e40028285004e002a014c0010012003400f84930076082c10b81ff011200141e58715051e452c00a80a10dba00cc071869f15850086004803b0112003c0208609000a0a7c029801f0c7618cc9be84bd0a5e137c27180290042002a014c0010e260024006801f0926003c01d820b042e022400283cb0236021c01980fb01aa020200fc001001200ec044800f00820034105821703fe023c00283cb01ce3dc41a682ad012211a404395a30c1202942e7809528b5003e000803b001a0024105821701120014086828f003e003c15695a3261a18ec05c401f80760024006808f000a0f2c04882790191003e002829f00760034004820b05c60e3424980050796035a004c00d0076026c1f780230006002403b400d803e003408680b9001e57f4ba28c530ac22fc200fc005003b18c4064400f801a2c3405c400d801a02ac0208093003e122c0078005050a00ec014809d0c6218ec31b802b011e00742978021004a472442087bb0062204c5a984e3007d0086000802e803b003401d80050126007c24580290c6e00ac0478035013a028431880ab0082003c142919d097e12e4010801d09c2138c03080ad0f76204c01f869f226602dc0188448807f047417a8025065500a600680ab0082024c00f848b000a00ec01483d30c7218cc015808f007e467425f84b90122008400e84df09c2138c13a80b700c204840608086807f0004006800f0a5e15845f8802f802a012c017949f03e100be0008093017e04ea015c0010156010401d8077036208bc061808d0a4204fa014c001003e2d944b585c912d6003c002803b011e08348998449088e0f1409a824f225609e431e400d803e001401486390c6e2d944b5800d000200ec04485c8801b0004007803b001a04c43908015006500a6015800a804f0004015805b0126009c0f8946d0f76204c023832e804f00a4013401f805e007a015d0c9008100a604982c9065e203c3da927e804f000404981e9219207e41648026803f301c009801e804f488417c401f8082003c01d94471826003400f84bf097201340158076803f) (q (ReplayFast.packedGroup 4 0x400280030eea00e400080190126000c13582c501560ab401d808f1bb61ee487b8d990109000e01d80030112002c000813b000600ec00380050e96023c04982c90011001e0008007000a1d2c0f8819119c251b2001c003000f001c00e80050ed21d8c0d7800e800f01fc00080070142001401d810d0092015c0448031004a00340cc811701aa005403a876f006e1bfc380801100261264032849301c604040654013804a00ec0098ba9171a2d6c0899115042628b2009c02500261e445c4811516ad004e0128b4d022a2dba008c03b14ee29bc53982170f2229a2006c001000e0434012803b00ae022401880050066003400895cb018d0046000803b000e027c02b80890066043401280310022085c109820d14d229dc3c88a7114e618ec0214011800200ec003809f00ae0224019810d004a00c40028a6f0872081488a8a27172a2e4c31d8b1500f62dea006c03b040207d45374007813e00040038005001a024c008809d002617240228041007a467c00d8d148027000401d8089013a024c00b8b41051a00b402a8013047d005e000803b0112022c3be827703aa004e0c88016802306bc00287690ec6001c007c0ff012e1544372825d0a02013a006d1230009001e0029123003a001a004c19100f9001e02b803b011e001c0028763001a) (ReplayFast.packedGroup 0 0x25a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41455 : (runProg 6 (evenMask 217) (s41455,get4 s41455 0) p41455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [4] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h47 h48 h52 h56 h74 h85 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s41455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R Z7465 u104 104),(R u1 Z3 1)⟩,⟨Z812,(R Z4902 u8 8),Z812,Z812⟩,⟨Z1509,(R Z5721 u56 56),Z1509,Z1509⟩,⟨(R u116 Z2579 116),Z6742,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R Z164 u8 8),Z3763,(R (R (R Z7631 u21 21) u85 85) u128 128),(R Z164 u8 8)⟩,⟨(R u91 Z980 91),Z5110,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1620,Z6008,Z1620,Z1620⟩,⟨Z2802,(R Z6900 u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4561 u48 48) u100 100),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1169 u21 21),Z5300,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1958,(R Z6262 u104 104),Z1958,Z1958⟩,⟨(R u121 Z2979 121),Z7057,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z681,(R (R Z4809 u8 8) u56 56),Z681,Z681⟩,⟨(R Z1354 u74 74),(R Z5472 u100 100),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2310 101),(R (R Z6441 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3233,Z7310,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3579,Z7502,(R u65 Z21 65)⟩,⟨Z828,Z4954,Z828,Z828⟩,⟨Z1527,(R (R Z5772 u48 48) u100 100),Z1527,Z1527⟩,⟨(R u116 (R u99 Z2626 99) 116),Z6790,(R u116 (R u99 Z2626 99) 116),(R u116 (R u99 Z2626 99) 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3816,(R Z7742 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1021,(R Z5138 u100 100),Z1021,Z1021⟩,⟨(R Z1654 u128 128),(R (R Z6050 u21 21) u85 85),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2850,(R Z6938 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u27 Z518 27),(R Z4752 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1202,Z5341,Z1202,Z1202⟩,⟨(R u57 Z2070 57),Z6308,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7081 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z707,(R Z4827 u8 8),Z707,Z707⟩,⟨(R u91 Z1385 91),(R Z5503 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2367,Z6483,Z2367,Z2367⟩,⟨Z3322,Z7340,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,Z7554,(R u1 Z42 1)⟩,⟨Z906,(R Z5052 u56 56),Z906,Z906⟩,⟨Z1546,(R Z5841 u48 48),Z1546,Z1546⟩,⟨(R u116 (R Z2696 u100 100) 116),(R (R Z6816 u21 21) u85 85),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z297,Z3860,(R Z7842 u128 128),Z297⟩,⟨Z1107,(R Z5172 u48 48),Z1107,Z1107⟩,⟨(R Z1763 u97 97),Z6095,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u57 Z2926 57),(R (R Z6961 u21 21) u85 85),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4768 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1237,(R Z5414 u56 56),Z1237,Z1237⟩,⟨Z2148,Z6359,Z2148,Z2148⟩,⟨(R u121 Z3143 121),(R (R Z7105 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u47 Z739 47),(R (R Z4855 u8 8) u56 56),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u27 Z1404 27),(R Z5570 u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u47 Z2406 47) u48 48),(R Z6608 u104 104),(R (R u47 Z2406 47) u48 48),(R (R u47 Z2406 47) u48 48)⟩,⟨Z3384,(R Z7396 u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R (R Z7585 u21 21) u85 85),(R u1 Z100 1)⟩,⟨Z931,Z5086,Z931,Z931⟩,⟨(R u27 Z1572 27),Z5954,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2760,Z6872,Z2760,Z2760⟩⟩,⟨⟨Z382,(R Z3977 u8 8),Z382,Z382⟩,⟨Z1138,Z5206,Z1138,Z1138⟩,⟨(R u101 Z1891 101),Z6233,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2943 121),Z6995,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z657,(R Z4790 u8 8),Z657,Z657⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5445,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2261 108),(R (R Z6406 u21 21) u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3192,(R Z7150 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z777,(R (R Z4879 u8 8) u56 56),Z777,Z777⟩,⟨Z1477,(R (R Z5634 u48 48) u56 56),Z1477,Z1477⟩,⟨Z2547,Z6715,Z2547,Z2547⟩,⟨Z3445,(R (R Z7421 u21 21) u85 85),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3536,Z7477,(R u1 Z7 1)⟩,⟨Z816,Z4906,Z816,Z816⟩,⟨Z1513,(R Z5735 u48 48),Z1513,Z1513⟩,⟨(R u116 Z2583 116),Z6765,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z175,Z3780,Z7646,Z175⟩,⟨Z995,Z5114,Z995,Z995⟩,⟨Z1625,(R Z6025 u128 128),Z1625,Z1625⟩,⟨Z2806,Z6921,Z2806,Z2806⟩⟩,⟨⟨(R u10 Z460 10),(R (R Z4659 u48 48) u56 56),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1182,Z5312,Z1182,Z1182⟩,⟨(R u47 (R u37 Z1972 37) 47),Z6286,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨Z2998,Z7065,Z2998,Z2998⟩⟩,⟨⟨Z685,(R Z4813 u8 8),Z685,Z685⟩,⟨(R Z1358 u74 74),Z5478,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2325 u111 111),(R (R (R Z6446 u21 21) u85 85) u128 128),(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7318,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,Z7510,(R u65 Z26 65)⟩,⟨(R u65 Z866 65),(R Z4962 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1532,(R (R Z5785 u56 56) u100 100),Z1532,Z1532⟩,⟨(R u116 Z2674 116),Z6795,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3822,Z7756,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1027,(R Z5144 u56 56),Z1027,Z1027⟩,⟨(R Z1658 u128 128),Z6057,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2856,(R Z6945 u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z546 91),(R Z4756 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1223 u56 56),(R Z5366 u48 48),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u121 Z2102 121),Z6325,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3105,Z7085,Z3105,Z3105⟩⟩,⟨⟨Z717,(R Z4832 u8 8),Z717,Z717⟩,⟨(R u91 Z1390 91),Z5507,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,Z6510,Z2374,Z2374⟩,⟨Z3351,Z7351,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R Z7565 u128 128),(R u65 Z62 65)⟩,⟨Z913,(R Z5066 u48 48),Z913,Z913⟩,⟨Z1550,(R Z5850 u48 48),Z1550,Z1550⟩,⟨Z2700,Z6823,Z2700,Z2700⟩⟩,⟨⟨(R Z322 u8 8),Z3866,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1111,(R Z5177 u48 48),Z1111,Z1111⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),Z6108,(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨(R u121 Z2930 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4773 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1242,Z5429,Z1242,Z1242⟩,⟨Z2160,(R Z6371 u104 104),Z2160,Z2160⟩,⟨Z3155,Z7112,Z3155,Z3155⟩⟩,⟨⟨Z752,(R (R (R Z4861 u8 8) u48 48) u100 100),Z752,Z752⟩,⟨(R u91 Z1424 91),Z5587,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z6620 u104 104),(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,⟨Z3390,Z7401,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R (R Z7591 u21 21) u85 85),(R u65 Z117 65)⟩,⟨Z935,Z5091,Z935,Z935⟩,⟨(R u91 Z1586 91),Z5974,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6883 u128 128),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z390,(R Z3987 u8 8),Z390,Z390⟩,⟨(R Z1142 u85 85),Z5213,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1896 101),(R (R Z6241 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2947 57),(R Z7013 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z669,(R Z4796 u8 8),Z669,Z669⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5452,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z6412 u21 21) u85 85),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨Z3202,(R Z7162 u128 128),Z3202,Z3202⟩⟩,⟨⟨Z789,(R (R Z4886 u8 8) u48 48),Z789,Z789⟩,⟨(R Z1495 u85 85),(R Z5648 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2562 u52 52),Z6720,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3469,Z7428,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,(R (R Z7489 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z820,(R Z4917 u56 56),Z820,Z820⟩,⟨Z1517,(R Z5747 u56 56),Z1517,Z1517⟩,⟨Z2587,Z6776,Z2587,Z2587⟩⟩,⟨⟨Z184,Z3787,(R Z7664 u104 104),Z184⟩,⟨(R Z1011 u52 52),(R Z5123 u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1634,Z6032,Z1634,Z1634⟩,⟨(R Z2829 u56 56),Z6929,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4719 u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1194,Z5318,Z1194,Z1194⟩,⟨(R u101 (R u99 Z1997 99) 101),Z6295,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7069 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4818 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1377 27),Z5485,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z6462 u104 104),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3271,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3613,Z7525,(R (R u65 Z34 65) u97 97)⟩,⟨Z887,(R Z5005 u48 48),Z887,Z887⟩,⟨Z1538,Z5805,Z1538,Z1538⟩,⟨(R u116 Z2680 116),Z6804,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3830,(R Z7768 u128 128),(R (R Z271 u8 8) u38 38)⟩,⟨(R u116 Z1031 116),(R (R Z5150 u48 48) u100 100),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1734 u38 38),(R Z6072 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2889,Z6949,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z557 91),(R Z4760 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1228,(R Z5397 u48 48),Z1228,Z1228⟩,⟨Z2122,(R Z6345 u128 128),Z2122,Z2122⟩,⟨(R u57 Z3116 57),Z7093,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4838 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1394,(R Z5535 u48 48),Z1394,Z1394⟩,⟨Z2379,(R Z6538 u104 104),Z2379,Z2379⟩,⟨Z3359,Z7360,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R (R (R Z7570 u21 21) u85 85) u104 104),(R u65 Z68 65)⟩,⟨Z922,Z5073,Z922,Z922⟩,⟨(R u27 Z1554 27),Z5860,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2729 101),Z6837,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z335,Z3875,Z335,Z335⟩,⟨Z1115,Z5182,Z1115,Z1115⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6117 u21 21) u85 85),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2934 121),Z6976,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z621,(R Z4781 u8 8),Z621,Z621⟩,⟨Z1247,(R Z5436 u48 48),Z1247,Z1247⟩,⟨(R u108 (R u99 Z2198 99) 108),Z6394,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨Z3172,Z7122,Z3172,Z3172⟩⟩,⟨⟨Z761,(R (R Z4867 u8 8) u100 100),Z761,Z761⟩,⟨(R u91 Z1428 91),(R Z5598 u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2499 57),(R (R Z6626 u104 104) u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3417,Z7409,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3746,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u27 Z945 27),(R Z5098 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1596 91),(R (R Z5980 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2784,(R (R Z6888 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4035 u8 8) u56 56),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1146 u85 85),Z5220,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6246,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R u57 Z2951 57),Z7025,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z673,(R Z4800 u8 8),Z673,Z673⟩,⟨Z1307,(R Z5457 u48 48),Z1307,Z1307⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R Z3206 u128 128),Z7295,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z4891 u8 8),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1501,Z5661,Z1501,Z1501⟩,⟨(R Z2567 u52 52),Z6729,(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3475,Z7438,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R (R Z7495 u21 21) u85 85),(R u1 Z17 1)⟩,⟨Z824,Z4937,Z824,Z824⟩,⟨Z1521,(R (R Z5757 u56 56) u100 100),Z1521,Z1521⟩,⟨(R Z2616 u52 52),Z6781,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z191 u100 100),Z3810,Z7685,(R Z191 u100 100)⟩,⟨(R Z1015 u52 52),(R Z5134 u56 56),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1644,Z6045,Z1644,Z1644⟩,⟨Z2836,(R (R Z6933 u21 21) u85 85),Z2836,Z2836⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4741 u8 8) u100 100),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1198 u85 85),(R Z5323 u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z6300 u21 21) u85 85),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7074 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z700,(R Z4823 u8 8),Z700,Z700⟩,⟨(R u91 Z1381 91),(R Z5493 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2355 u38 38) u48 48),Z6471,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R (R Z3289 u48 48) u56 56),Z7332,(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R Z7540 u104 104),(R u1 Z38 1)⟩,⟨Z898,(R (R Z5038 u48 48) u56 56),Z898,Z898⟩,⟨Z1542,(R (R Z5819 u48 48) u56 56),Z1542,Z1542⟩,⟨(R u116 Z2688 116),(R (R Z6808 u21 21) u85 85),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z290,Z3841,(R Z7815 u104 104),Z290⟩,⟨(R u116 Z1035 116),(R Z5158 u48 48),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1759 u97 97) u100 100),Z6090,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u57 Z2916 57),Z6957,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u10 Z577 10),(R (R Z4764 u8 8) u56 56),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1232,(R Z5402 u48 48),Z1232,Z1232⟩,⟨(R u10 Z2137 10),Z6354,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z3136 121),(R (R Z7097 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u47 Z728 47),(R Z4846 u8 8),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u27 Z1400 27),Z5557,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2398 47),(R Z6566 u128 128),(R u47 Z2398 47),(R u47 Z2398 47)⟩,⟨Z3376,(R (R Z7376 u104 104) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R (R (R Z7577 u21 21) u85 85) u128 128),(R u1 Z89 1)⟩,⟨Z926,(R Z5081 u48 48),Z926,Z926⟩,⟨(R u27 Z1565 27),Z5890,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2740 101),(R Z6860 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z350,Z3883,Z350,Z350⟩,⟨Z1134,Z5190,Z1134,Z1134⟩,⟨(R u37 Z1882 37),(R Z6138 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2939 121),Z6986,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z642,(R Z4786 u8 8),Z642,Z642⟩,⟨Z1251,Z5441,Z1251,Z1251⟩,⟨(R u108 Z2253 108),(R Z6399 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3179,Z7135,Z3179,Z3179⟩⟩,⟨⟨(R Z773 u111 111),(R Z4874 u8 8),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1469 u21 21),Z5607,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 Z2529 121),(R Z6669 u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3434,(R (R Z7413 u21 21) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z149,Z3752,(R (R Z7620 u21 21) u85 85),Z149⟩,⟨(R u91 Z971 91),Z5103,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1606,Z5987,Z1606,Z1606⟩,⟨Z2794,(R Z6893 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R Z405 u104 104),(R Z4162 u48 48),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1156,(R Z5264 u56 56),Z1156,Z1156⟩,⟨(R u101 Z1939 101),Z6251,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2973 121),(R Z7036 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4804 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1344,Z5463,Z1344,Z1344⟩,⟨(R u47 (R u37 Z2287 37) 47),(R (R Z6428 u21 21) u85 85),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨(R Z3210 u128 128),Z7304,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z807,(R (R Z4898 u8 8) u56 56),Z807,Z807⟩,⟨Z1505,(R Z5702 u56 56),Z1505,Z1505⟩,⟨Z2573,Z6734,Z2573,Z2573⟩,⟨Z3495,Z7450,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3514,(R Z7466 u104 104),(R u1 Z4 1)⟩,⟨Z813,(R Z4903 u8 8),Z813,Z813⟩,⟨Z1510,Z5724,Z1510,Z1510⟩,⟨(R u116 Z2580 116),Z6745,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R Z166 u8 8),Z3775,(R (R (R Z7632 u21 21) u85 85) u128 128),(R Z166 u8 8)⟩,⟨Z985,(R Z5111 u56 56),Z985,Z985⟩,⟨Z1621,Z6018,Z1621,Z1621⟩,⟨Z2803,Z6917,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4573 u56 56) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1170 u21 21),Z5301,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z6264 u104 104),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨(R u121 Z2980 121),Z7058,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4810 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1355,Z5473,Z1355,Z1355⟩,⟨(R u101 Z2311 101),(R (R Z6442 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3252,(R Z7312 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7504 u104 104),(R u65 Z22 65)⟩,⟨Z829,Z4955,Z829,Z829⟩,⟨Z1528,(R (R Z5773 u48 48) u100 100),Z1528,Z1528⟩,⟨(R u116 Z2627 116),Z6791,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3817,(R Z7745 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1022 116),Z5139,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1655 u128 128),(R (R Z6051 u21 21) u85 85),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2853,Z6940,Z2853,Z2853⟩⟩,⟨⟨(R u27 Z531 27),(R Z4753 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1203,Z5350,Z1203,Z1203⟩,⟨(R u121 Z2093 121),Z6312,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7082 u21 21) u85 85),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z711,(R (R Z4828 u8 8) u100 100),Z711,Z711⟩,⟨(R u91 Z1387 91),(R Z5504 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2368,Z6488,Z2368,Z2368⟩,⟨Z3327,Z7341,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3641,Z7555,(R u10 (R u1 Z43 1) 10)⟩,⟨Z908,(R Z5053 u56 56),Z908,Z908⟩,⟨Z1547,(R (R Z5847 u48 48) u56 56),Z1547,Z1547⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z298,Z3861,(R Z7852 u128 128),Z298⟩,⟨Z1108,(R (R Z5174 u48 48) u56 56),Z1108,Z1108⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),Z6096,(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨(R u57 Z2927 57),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4769 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1238,Z5415,Z1238,Z1238⟩,⟨(R u108 Z2154 108),Z6362,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z3144 121),(R (R (R Z7106 u21 21) u85 85) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u47 Z742 47),(R Z4856 u8 8),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u91 Z1421 91),Z5575,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R u47 Z2407 47) u48 48),(R Z6617 u104 104),(R (R u47 Z2407 47) u48 48),(R (R u47 Z2407 47) u48 48)⟩,⟨Z3385,(R Z7397 u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3710,(R (R Z7586 u21 21) u85 85),(R Z113 u35 35)⟩,⟨Z932,Z5087,Z932,Z932⟩,⟨(R u91 Z1580 91),Z5956,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2762,(R Z6873 u128 128),Z2762,Z2762⟩⟩,⟨⟨Z384,(R Z3979 u8 8),Z384,Z384⟩,⟨Z1139,Z5207,Z1139,Z1139⟩,⟨(R u101 Z1892 101),Z6234,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2944 121),Z6998,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z665,(R (R Z4792 u8 8) u48 48),Z665,Z665⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5447 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2262 108),(R (R Z6407 u21 21) u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3193,(R (R Z7151 u104 104) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z778,(R (R Z4883 u8 8) u48 48),Z778,Z778⟩,⟨Z1483,(R Z5636 u48 48),Z1483,Z1483⟩,⟨Z2558,Z6716,Z2558,Z2558⟩,⟨Z3446,(R (R (R Z7422 u21 21) u85 85) u128 128),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,Z7486,(R u1 Z8 1)⟩,⟨Z817,Z4908,Z817,Z817⟩,⟨Z1514,(R Z5736 u48 48),Z1514,Z1514⟩,⟨Z2584,(R (R Z6766 u21 21) u85 85),Z2584,Z2584⟩⟩,⟨⟨Z178,Z3782,Z7649,Z178⟩,⟨Z1000,Z5115,Z1000,Z1000⟩,⟨Z1626,(R Z6026 u128 128),Z1626,Z1626⟩,⟨Z2821,Z6922,Z2821,Z2821⟩⟩,⟨⟨(R u10 Z463 10),(R Z4671 u48 48),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1183,Z5315,Z1183,Z1183⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6288,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7066,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z686,(R Z4814 u8 8),Z686,Z686⟩,⟨(R u27 Z1362 27),Z5479,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2329,Z6449,Z2329,Z2329⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R Z7320 u21 21) u85 85),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3602,Z7512,(R u65 Z28 65)⟩,⟨(R Z878 u85 85),Z4964,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1533,(R Z5786 u100 100),Z1533,Z1533⟩,⟨(R u116 Z2675 116),Z6796,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z247,Z3823,Z7757,Z247⟩,⟨(R u116 Z1028 116),Z5145,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6058,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2857,(R (R Z6946 u21 21) u85 85),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z550 91),(R Z4757 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5369 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2106 121),Z6326,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3106 57),(R Z7087 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4834 u8 8) u56 56),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1391 91),Z5508,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2376,Z6512,Z2376,Z2376⟩,⟨Z3352,(R Z7354 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R Z7566 u128 128),(R u65 Z64 65)⟩,⟨Z914,Z5067,Z914,Z914⟩,⟨Z1551,(R Z5851 u48 48),Z1551,Z1551⟩,⟨(R u37 Z2703 37),Z6827,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3868,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1112,(R Z5179 u56 56),Z1112,Z1112⟩,⟨(R u99 (R Z1817 u97 97) 99),Z6110,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u121 Z2931 121),(R (R (R Z6970 u21 21) u85 85) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4774 u8 8) u100 100),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1243,Z5431,Z1243,Z1243⟩,⟨(R Z2168 u74 74),(R Z6372 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z3158,Z7115,Z3158,Z3158⟩⟩,⟨⟨Z753,(R (R Z4863 u8 8) u100 100),Z753,Z753⟩,⟨(R u91 Z1425 91),(R Z5591 u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u57 Z2490 57),(R Z6622 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3412,(R Z7403 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3742,(R (R Z7594 u21 21) u85 85),(R u99 (R u65 Z118 65) 99)⟩,⟨Z936,(R Z5092 u100 100),Z936,Z936⟩,⟨(R u91 Z1590 91),Z5976,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6885,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z391,(R (R Z4021 u8 8) u48 48),Z391,Z391⟩,⟨(R Z1143 u85 85),(R Z5215 u48 48),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1901 101),(R (R Z6242 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2948 57),(R Z7014 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z670,(R Z4797 u8 8),Z670,Z670⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5453,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3203,(R Z7171 u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4887 u8 8) u48 48),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1498 u85 85),(R Z5649 u56 56),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2563 u52 52),(R Z6723 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3470,Z7431,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R (R Z7490 u21 21) u85 85),(R u1 Z12 1)⟩,⟨Z821,Z4922,Z821,Z821⟩,⟨Z1518,(R Z5748 u56 56),Z1518,Z1518⟩,⟨Z2592,Z6777,Z2592,Z2592⟩⟩,⟨⟨Z188,Z3789,(R Z7665 u104 104),Z188⟩,⟨(R Z1012 u52 52),Z5125,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1635,Z6038,Z1635,Z1635⟩,⟨(R Z2830 u56 56),Z6930,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4733 u8 8),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1195 u85 85),Z5319,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z6297 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7070,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4820 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1378 91),(R (R Z5490 u48 48) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z6464 u104 104),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3277,(R (R Z7326 u21 21) u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7528,Z35⟩,⟨Z890,Z5011,Z890,Z890⟩,⟨Z1539,(R Z5812 u56 56),Z1539,Z1539⟩,⟨(R u116 Z2682 116),(R Z6805 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3833,(R Z7805 u104 104),(R Z272 u38 38)⟩,⟨Z1032,(R (R Z5153 u56 56) u100 100),Z1032,Z1032⟩,⟨(R Z1735 u38 38),Z6077,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2892 116),(R Z6951 u104 104),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z560,(R (R Z4761 u8 8) u48 48),Z560,Z560⟩,⟨Z1229,(R (R Z5399 u48 48) u56 56),Z1229,Z1229⟩,⟨(R u10 Z2126 10),(R (R Z6349 u21 21) u85 85),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z3117 57),(R Z7094 u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4842 u8 8) u48 48),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1396 27),(R Z5538 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2380,Z6546,Z2380,Z2380⟩,⟨Z3372,(R Z7371 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R (R Z7572 u21 21) u85 85),(R u65 Z71 65)⟩,⟨Z923,Z5074,Z923,Z923⟩,⟨(R u27 Z1558 27),(R Z5869 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2732 101),(R Z6840 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z347,Z3876,Z347,Z347⟩,⟨(R Z1116 u21 21),(R Z5187 u56 56),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1879 37),(R (R Z6118 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2935 121),Z6979,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z622,(R Z4782 u8 8),Z622,Z622⟩,⟨Z1248,Z5437,Z1248,Z1248⟩,⟨(R u108 (R u99 Z2205 99) 108),Z6395,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨Z3173,Z7126,Z3173,Z3173⟩⟩,⟨⟨Z764,(R (R Z4869 u8 8) u48 48),Z764,Z764⟩,⟨(R u91 Z1429 91),(R Z5601 u48 48),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2516 121),(R (R Z6627 u104 104) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3418,(R Z7410 u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3747,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u91 Z964 91),Z5099,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1597 91),Z5982,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2786,Z6889,Z2786,Z2786⟩⟩,⟨⟨(R Z402 u104 104),(R Z4105 u56 56),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1147,Z5221,Z1147,Z1147⟩,⟨(R u101 Z1936 101),Z6247,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2952 57),(R Z7026 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z674,(R Z4801 u8 8),Z674,Z674⟩,⟨(R u10 Z1319 10),(R Z5460 u56 56),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2276,(R (R Z6425 u21 21) u85 85),Z2276,Z2276⟩,⟨(R Z3207 u128 128),Z7297,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z4892 u8 8),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1502,(R (R Z5689 u48 48) u56 56),Z1502,Z1502⟩,⟨(R u116 Z2568 116),(R Z6730 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3486,Z7442,Z3486,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R (R Z7498 u21 21) u85 85),(R u1 Z18 1)⟩,⟨Z825,Z4946,Z825,Z825⟩,⟨Z1522,(R (R Z5768 u48 48) u100 100),Z1522,Z1522⟩,⟨(R (R Z2618 u35 35) u52 52),Z6782,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨(R Z192 u100 100),Z3811,Z7694,(R Z192 u100 100)⟩,⟨Z1016,Z5135,Z1016,Z1016⟩,⟨Z1646,Z6046,Z1646,Z1646⟩,⟨Z2837,Z6934,Z2837,Z2837⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z4744 u8 8) u48 48),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1199,Z5325,Z1199,Z1199⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z6301,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z3052,Z7076,Z3052,Z3052⟩⟩,⟨⟨Z701,(R Z4824 u8 8),Z701,Z701⟩,⟨(R u91 Z1382 91),Z5496,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2358,Z6472,Z2358,Z2358⟩,⟨Z3317,Z7333,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R Z7543 u104 104),(R u1 Z39 1)⟩,⟨Z901,(R Z5040 u48 48),Z901,Z901⟩,⟨Z1543,(R Z5834 u56 56),Z1543,Z1543⟩,⟨(R u116 Z2691 116),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z294,Z3854,(R (R Z7816 u104 104) u128 128),Z294⟩,⟨Z1036,Z5163,Z1036,Z1036⟩,⟨(R (R Z1760 u97 97) u100 100),Z6092,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u57 Z2918 57),(R Z6958 u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u10 Z579 10),(R Z4765 u8 8),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1233,Z5406,Z1233,Z1233⟩,⟨(R Z2138 u44 44),Z6355,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z3137 121),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z729,(R Z4847 u8 8),Z729,Z729⟩,⟨(R u27 Z1401 27),(R Z5566 u48 48),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 Z2401 47),(R Z6605 u104 104),(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3378,Z7385,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3692,(R (R Z7578 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z927,Z5082,Z927,Z927⟩,⟨(R u27 Z1566 27),Z5894,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2748 u85 85),(R Z6861 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z352,Z3888,Z352,Z352⟩,⟨Z1135,Z5191,Z1135,Z1135⟩,⟨(R u37 Z1885 37),Z6146,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2940 121),Z6989,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z643,(R Z4787 u8 8),Z643,Z643⟩,⟨Z1252,Z5442,Z1252,Z1252⟩,⟨(R u108 Z2255 108),(R (R Z6401 u21 21) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3180,(R Z7136 u128 128),Z3180,Z3180⟩⟩,⟨⟨(R Z774 u111 111),(R Z4875 u8 8),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1470,(R (R Z5610 u48 48) u100 100),Z1470,Z1470⟩,⟨(R u121 Z2532 121),(R Z6706 u128 128),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3439,(R (R (R Z7415 u21 21) u85 85) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z161,Z3754,(R (R Z7621 u21 21) u85 85),Z161⟩,⟨(R u91 Z973 91),Z5104,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1614,Z5990,Z1614,Z1614⟩,⟨Z2797,Z6895,Z2797,Z2797⟩⟩,⟨⟨Z406,(R Z4297 u56 56),Z406,Z406⟩,⟨Z1158,Z5279,Z1158,Z1158⟩,⟨(R u101 Z1940 101),Z6252,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2976 121),Z7054,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4805 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1346,(R (R Z5466 u48 48) u100 100),Z1346,Z1346⟩,⟨(R u47 (R u37 Z2290 37) 47),(R (R Z6437 u21 21) u85 85),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,⟨Z3211,(R (R Z7307 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z808,(R (R Z4899 u8 8) u56 56),Z808,Z808⟩,⟨Z1506,(R Z5704 u56 56),Z1506,Z1506⟩,⟨Z2574,(R (R Z6735 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3508,Z7451,Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R (R Z7467 u104 104) u128 128),(R u1 Z5 1)⟩,⟨Z814,Z4904,Z814,Z814⟩,⟨Z1511,(R Z5728 u56 56),Z1511,Z1511⟩,⟨(R u116 Z2581 116),Z6746,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z167 u8 8),Z3776,Z7633,(R Z167 u8 8)⟩,⟨Z989,Z5112,Z989,Z989⟩,⟨Z1622,Z6022,Z1622,Z1622⟩,⟨Z2804,(R (R Z6919 u21 21) u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4657 u48 48) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1180,Z5302,Z1180,Z1180⟩,⟨(R u37 Z1961 37),Z6270,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2981 121),(R Z7060 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4811 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1356 u74 74),(R Z5474 u48 48),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2320 101),(R (R Z6444 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7314,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,Z7506,(R u65 Z24 65)⟩,⟨(R Z852 u21 21),(R Z4956 u100 100),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1529,(R (R Z5783 u56 56) u100 100),Z1529,Z1529⟩,⟨(R u116 (R u99 Z2630 99) 116),(R Z6792 u128 128),(R u116 (R u99 Z2630 99) 116),(R u116 (R u99 Z2630 99) 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3818,(R Z7746 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1025 116),(R Z5141 u48 48),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1656 u128 128),(R (R Z6052 u21 21) u85 85),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2854,Z6943,Z2854,Z2854⟩⟩,⟨⟨(R u91 Z541 91),(R Z4754 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1206,Z5352,Z1206,Z1206⟩,⟨(R u121 Z2096 121),(R Z6317 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7083,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z712,(R Z4829 u8 8),Z712,Z712⟩,⟨(R u91 Z1388 91),(R Z5505 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2369,Z6494,Z2369,Z2369⟩,⟨Z3341,Z7343,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3658,(R Z7556 u128 128),(R u10 (R u1 Z44 1) 10)⟩,⟨Z909,Z5059,Z909,Z909⟩,⟨Z1548,(R (R Z5848 u48 48) u56 56),Z1548,Z1548⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6819,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z300,Z3862,Z300,Z300⟩,⟨Z1109,(R Z5175 u48 48),Z1109,Z1109⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),(R Z6098 u128 128),(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨(R u57 Z2928 57),(R (R Z6965 u21 21) u85 85),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z608,(R Z4770 u8 8),Z608,Z608⟩,⟨Z1239,Z5420,Z1239,Z1239⟩,⟨(R u108 Z2155 108),(R Z6369 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z3149 121),Z7108,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u47 Z744 47),(R Z4857 u8 8),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u91 Z1422 91),(R Z5583 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2408 47),(R Z6618 u104 104),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3386,(R (R Z7398 u21 21) u85 85),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R (R (R Z7587 u21 21) u85 85) u128 128),(R u65 Z115 65)⟩,⟨Z933,Z5089,Z933,Z933⟩,⟨(R u91 Z1584 91),Z5958,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2771,Z6881,Z2771,Z2771⟩⟩,⟨⟨Z385,(R Z3982 u8 8),Z385,Z385⟩,⟨Z1140,Z5208,Z1140,Z1140⟩,⟨(R u101 Z1893 101),Z6236,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2945 121),Z6999,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z666,(R Z4793 u8 8),Z666,Z666⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5448,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2265 108),(R (R Z6408 u21 21) u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3194,Z7160,Z3194,Z3194⟩⟩,⟨⟨Z780,(R (R Z4884 u8 8) u48 48),Z780,Z780⟩,⟨Z1489,(R Z5637 u48 48),Z1489,Z1489⟩,⟨Z2560,Z6717,Z2560,Z2560⟩,⟨Z3447,Z7424,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R Z7487 u128 128),(R u1 Z9 1)⟩,⟨Z818,(R Z4911 u100 100),Z818,Z818⟩,⟨Z1515,(R Z5737 u48 48),Z1515,Z1515⟩,⟨Z2585,Z6768,Z2585,Z2585⟩⟩,⟨⟨Z179,Z3784,Z7650,Z179⟩,⟨Z1001,Z5116,Z1001,Z1001⟩,⟨Z1627,(R Z6027 u128 128),Z1627,Z1627⟩,⟨Z2824,(R Z6924 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z466 10),(R Z4709 u56 56),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1184,Z5316,Z1184,Z1184⟩,⟨(R u37 Z1974 37),(R Z6289 u128 128),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7067 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z687,(R Z4815 u8 8),Z687,Z687⟩,⟨(R u27 Z1368 27),Z5480,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2336,Z6456,Z2336,Z2336⟩,⟨Z3265,(R (R Z7321 u21 21) u85 85),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3603,Z7520,(R u65 Z29 65)⟩,⟨Z883,Z4965,Z883,Z883⟩,⟨Z1535,(R Z5796 u48 48),Z1535,Z1535⟩,⟨(R u116 Z2677 116),(R Z6798 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3824,Z7766,(R (R Z269 u8 8) u38 38)⟩,⟨Z1029,Z5146,Z1029,Z1029⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨Z2858,Z6947,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4758 u8 8) u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5375 u48 48) u100 100),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2112 u97 97),Z6328,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u57 Z3111 57),Z7089,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4836 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1392 91),(R Z5517 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2377,Z6526,Z2377,Z2377⟩,⟨Z3353,Z7356,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R (R Z7567 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z918,(R Z5069 u56 56),Z918,Z918⟩,⟨Z1552,(R Z5852 u48 48),Z1552,Z1552⟩,⟨(R u37 Z2712 37),Z6829,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3873,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1113,Z5180,Z1113,Z1113⟩,⟨Z1831,Z6113,Z1831,Z1831⟩,⟨(R u121 Z2932 121),Z6972,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4777 u8 8) u48 48),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1244,Z5432,Z1244,Z1244⟩,⟨Z2170,Z6378,Z2170,Z2170⟩,⟨Z3160,Z7116,Z3160,Z3160⟩⟩,⟨⟨Z755,(R (R (R Z4864 u8 8) u56 56) u100 100),Z755,Z755⟩,⟨(R u91 Z1426 91),(R Z5594 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2493 57),(R Z6624 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3413,Z7405,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3743,(R (R Z7595 u21 21) u85 85),(R u65 Z125 65)⟩,⟨(R u27 Z938 27),Z5093,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1591 91),(R (R Z5977 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6886,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z393,(R (R Z4033 u8 8) u56 56),Z393,Z393⟩,⟨(R Z1144 u85 85),(R Z5218 u56 56),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1902 101),(R (R Z6244 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2949 57),(R (R Z7015 u104 104) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z671,(R Z4798 u8 8),Z671,Z671⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5454 u100 100),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨Z3204,(R Z7172 u128 128),Z3204,Z3204⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R (R Z4888 u8 8) u48 48),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R Z1499 u85 85),(R Z5656 u48 48),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2564 u52 52),Z6725,(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3471,Z7432,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3551,(R (R Z7491 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z822,Z4924,Z822,Z822⟩,⟨Z1519,(R Z5749 u56 56),Z1519,Z1519⟩,⟨Z2594,Z6779,Z2594,Z2594⟩⟩,⟨⟨(R Z189 u100 100),Z3791,Z7675,(R Z189 u100 100)⟩,⟨(R Z1013 u52 52),Z5126,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1640,Z6040,Z1640,Z1640⟩,⟨(R Z2831 u56 56),(R Z6931 u128 128),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u10 Z478 10),(R Z4735 u8 8),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1196 u85 85),(R Z5320 u48 48),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2032 u38 38) u48 48) u56 56),(R (R Z6298 u21 21) u85 85),(R (R (R Z2032 u38 38) u48 48) u56 56),(R (R (R Z2032 u38 38) u48 48) u56 56)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7071,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z691,(R Z4821 u8 8),Z691,Z691⟩,⟨(R u91 Z1379 91),(R Z5491 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6469,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R (R Z3285 u48 48) u56 56),(R (R Z7329 u21 21) u85 85),(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z7529,(R u1 Z36 1)⟩,⟨Z894,(R (R Z5017 u56 56) u100 100),Z894,Z894⟩,⟨Z1540,(R Z5813 u56 56),Z1540,Z1540⟩,⟨(R u116 Z2684 116),(R (R Z6806 u21 21) u85 85),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z285,Z3835,(R Z7806 u104 104),Z285⟩,⟨(R u116 Z1033 116),(R Z5154 u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1737 u38 38),Z6078,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2898 116),Z6953,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z565,(R Z4762 u8 8),Z565,Z565⟩,⟨Z1230,(R Z5400 u48 48),Z1230,Z1230⟩,⟨Z2134,(R (R Z6350 u21 21) u85 85),Z2134,Z2134⟩,⟨(R u57 Z3118 57),(R (R Z7095 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z724,(R Z4843 u8 8),Z724,Z724⟩,⟨(R u27 Z1398 27),(R Z5549 u100 100),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,Z6558,Z2381,Z2381⟩,⟨Z3373,(R Z7374 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3689,(R (R Z7575 u21 21) u85 85),(R Z87 u74 74)⟩,⟨Z924,Z5076,Z924,Z924⟩,⟨(R u27 Z1559 27),(R Z5870 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2734 101),Z6846,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z348,Z3881,Z348,Z348⟩,⟨Z1132,(R Z5188 u56 56),Z1132,Z1132⟩,⟨(R u37 Z1880 37),Z6124,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2936 121),Z6980,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z639,(R Z4784 u8 8),Z639,Z639⟩,⟨Z1249,(R Z5439 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2250 108),(R Z6397 u128 128),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3174,Z7131,Z3174,Z3174⟩⟩,⟨⟨Z771,(R (R Z4872 u8 8) u56 56),Z771,Z771⟩,⟨Z1446,(R Z5604 u56 56),Z1446,Z1446⟩,⟨(R u121 Z2523 121),Z6662,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3420,(R (R Z7411 u21 21) u85 85),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3749,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u91 Z967 91),Z5100,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1598 91),Z5985,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2788,Z6890,Z2788,Z2788⟩⟩,⟨⟨(R Z403 u104 104),(R Z4107 u56 56),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1148,Z5257,Z1148,Z1148⟩,⟨(R u101 Z1937 101),Z6249,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2954 57),Z7034,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z675,(R Z4802 u8 8),Z675,Z675⟩,⟨(R u10 Z1324 10),Z5461,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u47 (R u37 Z2278 37) 47),(R (R Z6426 u21 21) u85 85),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨(R Z3208 u128 128),(R Z7299 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z805,(R Z4893 u8 8),Z805,Z805⟩,⟨Z1503,(R Z5691 u48 48),Z1503,Z1503⟩,⟨(R u116 Z2570 116),Z6732,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3489,(R Z7445 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7499 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z826,(R Z4948 u56 56),Z826,Z826⟩,⟨Z1525,(R (R Z5769 u48 48) u100 100),Z1525,Z1525⟩,⟨(R u116 Z2621 116),Z6783,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z193 u100 100),Z3813,Z7695,(R Z193 u100 100)⟩,⟨Z1018,Z5136,Z1018,Z1018⟩,⟨Z1649,Z6047,Z1649,Z1649⟩,⟨Z2839,Z6935,Z2839,Z2839⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z4747 u8 8) u56 56),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1200 u85 85),Z5326,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),Z6303,(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2037 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7079,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z705,(R Z4825 u8 8),Z705,Z705⟩,⟨(R u91 Z1383 91),Z5497,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2362,Z6481,Z2362,Z2362⟩,⟨Z3319,(R Z7335 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3635,(R Z7544 u104 104),(R u10 (R u1 Z40 1) 10)⟩,⟨Z904,(R Z5041 u48 48),Z904,Z904⟩,⟨Z1544,(R (R Z5839 u48 48) u56 56),Z1544,Z1544⟩,⟨(R u116 (R Z2694 u100 100) 116),(R (R Z6812 u21 21) u85 85),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z295,Z3858,(R (R Z7817 u104 104) u128 128),Z295⟩,⟨Z1095,Z5164,Z1095,Z1095⟩,⟨(R (R Z1761 u97 97) u100 100),Z6093,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u57 Z2920 57),(R (R Z6959 u21 21) u85 85),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4766 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1235,(R Z5412 u56 56),Z1235,Z1235⟩,⟨(R u108 Z2144 108),Z6357,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z3138 121),(R (R Z7101 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u47 Z733 47),(R (R Z4849 u8 8) u100 100),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u27 Z1402 27),(R (R Z5568 u48 48) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u47 Z2403 47) u48 48),(R Z6606 u104 104),(R (R u47 Z2403 47) u48 48),(R (R u47 Z2403 47) u48 48)⟩,⟨Z3380,Z7386,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,(R (R (R Z7580 u21 21) u85 85) u104 104),(R u1 Z91 1)⟩,⟨Z929,(R Z5084 u56 56),Z929,Z929⟩,⟨(R u27 Z1570 27),(R (R Z5902 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2753,(R (R Z6862 u104 104) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z380,Z3890,Z380,Z380⟩,⟨Z1136,Z5192,Z1136,Z1136⟩,⟨(R (R u37 Z1888 37) u38 38),Z6158,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2941 121),Z6990,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z645,(R Z4788 u8 8),Z645,Z645⟩,⟨Z1253,Z5443,Z1253,Z1253⟩,⟨(R u108 Z2256 108),(R (R Z6402 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3181,(R Z7146 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R Z775 u111 111),(R (R Z4876 u8 8) u48 48),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1472 u21 21),(R (R Z5613 u56 56) u100 100),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R Z2537 u97 97),(R Z6711 u128 128),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3441,(R (R Z7417 u21 21) u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3756,(R (R (R Z7622 u21 21) u85 85) u128 128),(R Z162 u8 8)⟩,⟨(R u91 Z977 91),(R Z5108 u48 48),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1615,(R Z5998 u104 104),Z1615,Z1615⟩,⟨Z2800,Z6898,Z2800,Z2800⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4314,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1167,(R (R Z5294 u48 48) u56 56),Z1167,Z1167⟩,⟨(R u101 Z1941 101),Z6254,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2977 121),(R (R Z7055 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z679,(R (R Z4806 u8 8) u48 48),Z679,Z679⟩,⟨Z1348,(R (R Z5469 u56 56) u100 100),Z1348,Z1348⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z6438 u21 21) u85 85),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨(R u47 Z3219 47),Z7308,(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨Z809,(R (R Z4900 u8 8) u56 56),Z809,Z809⟩,⟨Z1507,(R (R Z5710 u48 48) u100 100),Z1507,Z1507⟩,⟨Z2577,Z6736,Z2577,Z2577⟩,⟨Z3509,(R Z7452 u128 128),Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,Z7476,(R u1 Z6 1)⟩,⟨Z815,Z4905,Z815,Z815⟩,⟨Z1512,(R (R Z5734 u48 48) u56 56),Z1512,Z1512⟩,⟨(R u116 Z2582 116),(R Z6747 u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z172,Z3778,(R Z7644 u104 104),Z172⟩,⟨Z990,Z5113,Z990,Z990⟩,⟨Z1624,Z6024,Z1624,Z1624⟩,⟨Z2805,Z6920,Z2805,Z2805⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4658 u48 48) u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1181,(R Z5309 u56 56),Z1181,Z1181⟩,⟨(R u37 Z1962 37),Z6282,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2982 121),Z7062,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4812 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R Z1357 u74 74),Z5475,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2322 101),(R (R (R Z6445 u21 21) u85 85) u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3259 u128 128),Z7317,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,Z7509,(R u65 Z25 65)⟩,⟨(R u65 Z859 65),(R Z4959 u48 48),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1530,(R (R Z5784 u56 56) u100 100),Z1530,Z1530⟩,⟨(R u99 Z2639 99),(R (R Z6793 u21 21) u85 85),(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3820,(R (R Z7747 u104 104) u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1026,Z5142,Z1026,Z1026⟩,⟨(R Z1657 u128 128),Z6054,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2855,Z6944,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z544 91),(R Z4755 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1212,(R Z5359 u56 56),Z1212,Z1212⟩,⟨(R u121 Z2100 121),(R Z6318 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7084,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z713,(R (R Z4831 u8 8) u48 48),Z713,Z713⟩,⟨(R u91 Z1389 91),Z5506,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z6509,Z2371,Z2371⟩,⟨Z3347,Z7347,Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3660,Z7564,(R u1 Z45 1)⟩,⟨Z911,Z5060,Z911,Z911⟩,⟨Z1549,(R (R Z5849 u48 48) u56 56),Z1549,Z1549⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z6821 u104 104),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R Z321 u8 8),Z3863,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1110,(R Z5176 u48 48),Z1110,Z1110⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),Z6106,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨(R u57 Z2929 57),(R (R Z6968 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4771 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1241,(R Z5424 u48 48),Z1241,Z1241⟩,⟨(R u108 Z2157 108),(R Z6370 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z3150 121),(R Z7110 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z751,(R Z4858 u8 8),Z751,Z751⟩,⟨(R u91 Z1423 91),Z5584,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2474 108),(R Z6619 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3388,Z7399,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R (R (R Z7589 u21 21) u85 85) u104 104),(R u65 Z116 65)⟩,⟨Z934,Z5090,Z934,Z934⟩,⟨(R u91 Z1585 91),Z5966,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6882 u128 128),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z387,(R Z3985 u8 8),Z387,Z387⟩,⟨Z1141,Z5209,Z1141,Z1141⟩,⟨(R u101 Z1895 101),Z6238,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2946,(R Z7010 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z668,(R (R Z4795 u8 8) u56 56),Z668,Z668⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5450 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2268 108),(R (R Z6410 u21 21) u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3201,Z7161,Z3201,Z3201⟩⟩,⟨⟨Z783,(R (R (R Z4885 u8 8) u48 48) u56 56),Z783,Z783⟩,⟨(R Z1494 u85 85),Z5641,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2561,(R (R Z6718 u21 21) u85 85),Z2561,Z2561⟩,⟨Z3449,(R Z7426 u104 104),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3546,(R Z7488 u128 128),(R u1 Z10 1)⟩,⟨Z819,(R Z4914 u48 48),Z819,Z819⟩,⟨Z1516,(R Z5739 u56 56),Z1516,Z1516⟩,⟨Z2586,Z6773,Z2586,Z2586⟩⟩,⟨⟨Z181,Z3786,(R Z7661 u104 104),Z181⟩,⟨Z1006,(R Z5120 u48 48),Z1006,Z1006⟩,⟨Z1629,Z6030,Z1629,Z1629⟩,⟨(R Z2827 u56 56),Z6926,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4718 u56 56),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1193,(R Z5317 u100 100),Z1193,Z1193⟩,⟨(R u101 (R u99 Z1996 99) 101),Z6294,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7068,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4816 u8 8) u100 100),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1369 27),(R Z5481 u48 48),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2348,(R Z6461 u104 104),Z2348,Z2348⟩,⟨Z3268,(R (R Z7322 u21 21) u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3604,(R Z7523 u104 104),(R u65 Z31 65)⟩,⟨Z884,Z4990,Z884,Z884⟩,⟨Z1537,(R (R Z5798 u48 48) u56 56),Z1537,Z1537⟩,⟨(R u116 Z2678 116),Z6800,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3825,(R Z7767 u128 128),(R (R Z270 u8 8) u38 38)⟩,⟨(R u116 Z1030 116),Z5147,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1726,(R Z6070 u104 104),Z1726,Z1726⟩,⟨(R u116 Z2886 116),Z6948,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4759 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5383 u48 48),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2117,Z6338,Z2117,Z2117⟩,⟨(R u57 Z3112 57),Z7092,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4837 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1393 91),Z5519,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2378,Z6527,Z2378,Z2378⟩,⟨Z3355,Z7359,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3666,(R (R Z7568 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z920,Z5072,Z920,Z920⟩,⟨Z1553,(R Z5859 u56 56),Z1553,Z1553⟩,⟨(R u37 Z2714 37),Z6833,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨Z1114,Z5181,Z1114,Z1114⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),Z6114,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨(R u121 Z2933 121),(R Z6974 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,(R (R Z4780 u8 8) u56 56),Z618,Z618⟩,⟨Z1245,(R Z5433 u100 100),Z1245,Z1245⟩,⟨(R (R Z2194 u35 35) u44 44),Z6390,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨Z3171,Z7118,Z3171,Z3171⟩⟩,⟨⟨Z758,(R (R Z4866 u8 8) u100 100),Z758,Z758⟩,⟨(R u91 Z1427 91),Z5596,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2497 57),(R (R Z6625 u104 104) u128 128),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3415,Z7408,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,(R (R (R Z7596 u21 21) u85 85) u128 128),(R u65 Z126 65)⟩,⟨(R u27 Z941 27),(R Z5095 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1592 91),(R (R Z5978 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2781,Z6887,Z2781,Z2781⟩⟩,⟨⟨Z396,(R (R Z4034 u8 8) u56 56),Z396,Z396⟩,⟨(R Z1145 u85 85),Z5219,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1903 101),Z6245,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2950 57),Z7024,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4799 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5455,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R Z3205 u128 128),(R (R Z7294 u21 21) u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R (R Z4890 u8 8) u56 56),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1500,(R Z5659 u56 56),Z1500,Z1500⟩,⟨(R Z2565 u52 52),Z6728,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3472,Z7434,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R (R (R Z7493 u21 21) u85 85) u104 104),(R u1 Z16 1)⟩,⟨Z823,Z4925,Z823,Z823⟩,⟨Z1520,Z5752,Z1520,Z1520⟩,⟨(R (R Z2615 u35 35) u52 52),(R (R Z6780 u21 21) u85 85),(R (R Z2615 u35 35) u52 52),(R (R Z2615 u35 35) u52 52)⟩⟩,⟨⟨(R Z190 u100 100),Z3792,Z7676,(R Z190 u100 100)⟩,⟨(R Z1014 u52 52),Z5127,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1643,Z6044,Z1643,Z1643⟩,⟨Z2834,Z6932,Z2834,Z2834⟩⟩,⟨⟨(R u10 Z480 10),(R Z4737 u8 8),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1197 u85 85),Z5321,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R Z6299 u21 21) u85 85),(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7072,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z699,(R (R Z4822 u8 8) u56 56),Z699,Z699⟩,⟨(R u91 Z1380 91),(R Z5492 u48 48),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),Z6470,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R (R Z3288 u48 48) u56 56),(R (R Z7330 u21 21) u85 85),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3620,(R Z7530 u128 128),(R u10 (R u1 Z37 1) 10)⟩,⟨Z896,(R Z5025 u56 56),Z896,Z896⟩,⟨Z1541,Z5814,Z1541,Z1541⟩,⟨(R u116 Z2686 116),(R (R Z6807 u21 21) u85 85),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z287,Z3839,(R (R Z7807 u104 104) u128 128),Z287⟩,⟨(R u116 Z1034 116),(R Z5156 u100 100),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1755,Z6080,Z1755,Z1755⟩,⟨(R (R Z2909 u104 104) u128 128),Z6956,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u10 Z576 10),(R Z4763 u8 8),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1231,(R Z5401 u48 48),Z1231,Z1231⟩,⟨(R u10 Z2135 10),(R (R Z6352 u21 21) u85 85),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u121 Z3132 121),(R (R Z7096 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z726,(R (R Z4845 u8 8) u56 56),Z726,Z726⟩,⟨(R u27 Z1399 27),(R Z5552 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2394 47),Z6562,(R u47 Z2394 47),(R u47 Z2394 47)⟩,⟨Z3375,(R Z7375 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R (R Z7576 u21 21) u85 85),Z88⟩,⟨Z925,Z5077,Z925,Z925⟩,⟨(R u27 Z1564 27),(R Z5871 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2738 101),(R Z6857 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z349,Z3882,Z349,Z349⟩,⟨Z1133,(R Z5189 u56 56),Z1133,Z1133⟩,⟨(R u37 Z1881 37),Z6125,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2937 121),Z6982,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z640,(R Z4785 u8 8),Z640,Z640⟩,⟨Z1250,Z5440,Z1250,Z1250⟩,⟨(R u108 Z2252 108),(R Z6398 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3178,Z7134,Z3178,Z3178⟩⟩,⟨⟨(R Z772 u111 111),(R Z4873 u8 8),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1468 u21 21),Z5606,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u121 Z2525 121),Z6668,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3433,(R (R Z7412 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3750,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z141⟩,⟨(R u91 Z970 91),Z5101,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1603,Z5986,Z1603,Z1603⟩,⟨Z2792,Z6891,Z2792,Z2792⟩⟩,⟨⟨(R Z404 u104 104),Z4135,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1155,(R Z5261 u48 48),Z1155,Z1155⟩,⟨(R u101 Z1938 101),Z6250,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u57 Z2955 57),(R Z7035 u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4803 u8 8) u100 100),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1329,Z5462,Z1329,Z1329⟩,⟨(R u37 Z2285 37),(R (R Z6427 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3209,Z7301,Z3209,Z3209⟩⟩,⟨⟨Z806,(R Z4895 u8 8),Z806,Z806⟩,⟨Z1504,(R Z5692 u48 48),Z1504,Z1504⟩,⟨(R u116 Z2571 116),Z6733,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3491,Z7447,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3577,(R (R (R Z7500 u21 21) u85 85) u128 128),(R u65 Z20 65)⟩,⟨Z827,Z4951,Z827,Z827⟩,⟨Z1526,(R (R (R Z5770 u48 48) u56 56) u100 100),Z1526,Z1526⟩,⟨(R u116 (R u99 Z2623 99) 116),(R Z6785 u104 104),(R u116 (R u99 Z2623 99) 116),(R u116 (R u99 Z2623 99) 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3814,Z7721,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1019 116),Z5137,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1653,(R (R Z6049 u21 21) u85 85),Z1653,Z1653⟩,⟨Z2841,Z6936,Z2841,Z2841⟩⟩,⟨⟨(R u10 Z485 10),(R Z4751 u8 8),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1201,(R Z5333 u48 48),Z1201,Z1201⟩,⟨(R u57 Z2067 57),Z6305,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z3074 u52 52),Z7080,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z706,(R Z4826 u8 8),Z706,Z706⟩,⟨(R u91 Z1384 91),Z5498,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2365,Z6482,Z2365,Z2365⟩,⟨Z3321,Z7337,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R (R Z7545 u104 104) u128 128),(R u1 Z41 1)⟩,⟨Z905,(R Z5051 u56 56),Z905,Z905⟩,⟨Z1545,(R Z5840 u48 48),Z1545,Z1545⟩,⟨(R u116 Z2695 116),(R (R Z6815 u21 21) u85 85),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z296,Z3859,(R Z7841 u128 128),Z296⟩,⟨Z1106,(R Z5165 u48 48),Z1106,Z1106⟩,⟨(R (R Z1762 u97 97) u100 100),Z6094,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u57 Z2925 57),(R (R Z6960 u21 21) u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z596,(R Z4767 u8 8),Z596,Z596⟩,⟨Z1236,(R Z5413 u56 56),Z1236,Z1236⟩,⟨(R u108 Z2145 108),Z6358,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3142 121),(R (R Z7104 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u47 Z734 47),(R (R Z4852 u8 8) u48 48),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u27 Z1403 27),(R Z5569 u48 48),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u47 Z2404 47) u48 48),(R Z6607 u104 104),(R (R u47 Z2404 47) u48 48),(R (R u47 Z2404 47) u48 48)⟩,⟨Z3382,(R Z7387 u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3696,(R (R Z7582 u21 21) u85 85),(R u1 Z99 1)⟩,⟨Z930,Z5085,Z930,Z930⟩,⟨(R u27 Z1571 27),Z5930,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2758,Z6871,Z2758,Z2758⟩⟩,⟨⟨Z381,Z3891,Z381,Z381⟩,⟨Z1137,Z5193,Z1137,Z1137⟩,⟨(R u101 Z1889 101),Z6162,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2942 121),(R Z6993 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z647,(R (R Z4789 u8 8) u100 100),Z647,Z647⟩,⟨Z1254,(R Z5444 u100 100),Z1254,Z1254⟩,⟨(R u108 Z2259 108),(R (R Z6405 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3183,(R Z7149 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z776 u111 111),(R Z4877 u8 8),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1476,(R Z5625 u48 48),Z1476,Z1476⟩,⟨Z2541,Z6713,Z2541,Z2541⟩,⟨Z3443,(R (R Z7420 u21 21) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3757,(R (R Z7630 u21 21) u85 85),(R Z163 u8 8)⟩,⟨(R u91 Z979 91),Z5109,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1616,Z6006,Z1616,Z1616⟩,⟨Z2801,Z6899,Z2801,Z2801⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4453 u56 56),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1168,(R Z5297 u48 48),Z1168,Z1168⟩,⟨(R Z1957 u104 104),Z6256,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2978 121),Z7056,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z680,(R Z4807 u8 8),Z680,Z680⟩,⟨Z1351,(R Z5471 u100 100),Z1351,Z1351⟩,⟨(R u101 Z2307 101),(R (R Z6439 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u47 Z3231 47),Z7309,(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩,⟨⟨Z811,(R Z4901 u8 8),Z811,Z811⟩,⟨Z1508,(R (R Z5713 u56 56) u100 100),Z1508,Z1508⟩,⟨(R u116 Z2578 116),Z6737,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3510,(R Z7462 u104 104),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41455 ok41455)
