import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s39973 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3195157) (lf 155655) (lf 155655)) (node (lf 10805829783) (lf 13423370352) (lf 10805829783) (lf 10805829783)) (node (lf 35738222026805) (lf 1071955127001006092) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057755) (lf 6936669403027247153164) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 7379454317793767399556) (lf 3227973) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3154436131) (lf 95667176210478) (lf 3154436131) (lf 3154436131)) (node (lf 11806208975238779568176) (lf 1112485875721568288) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911075) (lf 6936768486617095995412) (lf 16040911075) (lf 16040911075))) (node (node (lf 10182981059645553180693) (lf 3375481) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 97318390243469) (lf 954848890963263516) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399305) (lf 1071953476324278320) (lf 14027399305) (lf 14027399305)) (node (lf 1007699) (lf 7305703374689027883040) (lf 1007699) (lf 1007699))) (node (node (lf 10404369013426366930962) (lf 756690508633669660) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466515) (lf 630578722608611336) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 6493920521460625080328) (lf 14698586323) (lf 14698586323)) (node (lf 16980599005) (lf 8781641074365243818044) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1335435) (lf 3326235) (lf 1335435) (lf 1335435)) (node (lf 10625756967207516209176) (lf 702645114417414168) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95509714830349899919622172) (lf 846775146168942612) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298154428528259072156) (lf 7231862344203410636812) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 3154370567) (lf 3244369) (lf 3154370567) (lf 3154370567)) (node (lf 26940786647049) (lf 1026926277821235264) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953526433) (lf 990890335050367008) (lf 12953526433) (lf 12953526433)) (node (lf 15302459560) (lf 8781541973183208931348) (lf 15302459560) (lf 15302459560))) (node (node (lf 5838659603) (lf 3441023) (lf 5838659603) (lf 5838659603)) (node (lf 385063) (lf 900818892795314216) (lf 385063) (lf 385063)) (node (lf 1925327) (lf 1112510066856788028) (lf 1925327) (lf 1925327)) (node (lf 8121131109) (lf 8117504229121800667168) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069837) (lf 107212853674012) (lf 51129237069837) (lf 51129237069837)) (node (lf 417815) (lf 792708304630841352) (lf 417815) (lf 417815)) (node (lf 117112149942421) (lf 6051252706886319079432) (lf 117112149942421) (lf 117112149942421)) (lf 1720444884563640382))) (node (node (node (lf 1105927) (lf 3195179) (lf 1105927) (lf 1105927)) (node (lf 303139) (lf 756691608480841758) (lf 303139) (lf 303139)) (node (lf 139100905971885) (lf 1071955127537877012) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 7305793435686459179020) (lf 6913040483) (lf 6913040483))) (node (node (lf 792721505079361672) (lf 3342685) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416524453) (lf 6641602569237720039448) (lf 12416524453) (lf 12416524453)) (node (lf 7822338331541218279556) (lf 891802890870874148) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369609389) (lf 7674584209669826576410) (lf 15369609389) (lf 15369609389))) (node (node (lf 31338296188937) (lf 107214464483380) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737416622121) (lf 7084387488397454164012) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832738445) (lf 936857586157355078) (lf 14832738445) (lf 14832738445)) (node (lf 1040503) (lf 8117450188125295378468) (lf 1040503) (lf 1040503))) (node (node (lf 86322065875085) (lf 963877533915988008) (lf 86322065875085) (lf 86322065875085)) (node (lf 2023575) (lf 1112503466297262088) (lf 2023575) (lf 2023575)) (node (lf 14430134423) (lf 7231916385199915925512) (lf 14430134423) (lf 14430134423)) (lf 3195139))) (node (node (node (lf 145137145552902) (lf 3473719) (lf 145137145552902) (lf 145137145552902)) (node (lf 99517145063587) (lf 810742500590780460) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228243487) (lf 891811142845382682) (lf 4228243487) (lf 4228243487)) (node (lf 15369789637) (lf 8117261028144852451348) (lf 15369789637) (lf 15369789637))) (node (node (lf 10403111059) (lf 3211631) (lf 10403111059) (lf 10403111059)) (node (lf 1342130966160048162) (lf 7084333436405832597532) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 13490512069) (lf 1112492473865175088) (lf 13490512069) (lf 13490512069)) (node (lf 110621361578709332567638062) (lf 8781532969282489057306) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10268876937) (lf 138548129915004) (lf 10268876937) (lf 10268876937)) (node (lf 106114751766697) (lf 1135017069340753972) (lf 106114751766697) (lf 106114751766697)) (node (lf 184724396580942) (lf 1071977669606621276) (lf 184724396580942) (lf 184724396580942)) (node (lf 16980599019) (lf 8781532981377116962864) (lf 16980599019) (lf 16980599019))) (node (node (lf 6936696433977169445004) (lf 109964250480692) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12416524441) (lf 792710503654096908) (lf 12416524441) (lf 12416524441)) (node (lf 6241869907) (lf 8781541966586139164680) (lf 6241869907) (lf 6241869907)) (lf 3178765)))) (node (node (node (node (lf 548899) (lf 3326229) (lf 548899) (lf 548899)) (node (lf 855771900802187414) (lf 116561319559252) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 33539064504365) (lf 720657307662549012) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555767837) (lf 8117261023746805940236) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 17985404941) (lf 3162439) (lf 17985404941) (lf 17985404941)) (node (lf 15503532199) (lf 109963243552820) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 1112492472791433248) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911015) (lf 8117360107336654782484) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879686285) (lf 1026906485001322524) (lf 11879686285) (lf 11879686285)) (node (lf 876623) (lf 882808889044140092) (lf 876623) (lf 876623)) (node (lf 2023669) (lf 7231970441589584003104) (lf 2023669) (lf 2023669))) (node (node (lf 8043618172539944263818) (lf 810733699330375708) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 93091568025198314593337364) (lf 666607519627640840) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 7674512142180183867400) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072821) (lf 8117504248913009967172) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1597603) (lf 3211553) (lf 1597603) (lf 1597603)) (node (lf 106113677910161) (lf 774704907478728732) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187757) (lf 1112496870032703508) (lf 106115557187757) (lf 106115557187757)) (node (lf 14430101663) (lf 8781388846397831544844) (lf 14430101663) (lf 14430101663))) (node (node (lf 148439304618014) (lf 3473749) (lf 148439304618014) (lf 148439304618014)) (node (lf 10920688686960707141640) (lf 13422952560) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 565315) (lf 1112519960582537248) (lf 565315) (lf 565315)) (node (lf 909419) (lf 6051252716781923729434) (lf 909419) (lf 909419))) (node (node (lf 14429659287) (lf 107212585435160) (lf 14429659287) (lf 14429659287)) (node (lf 7449600047) (lf 6641611587432091074604) (lf 7449600047) (lf 7449600047)) (node (lf 1925339) (lf 1112497972765573188) (lf 1925339) (lf 1925339)) (node (lf 8389566549) (lf 7231916400593078714404) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521685) (lf 783713205909569566) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515699) (lf 846775145363636232) (lf 1515699) (lf 1515699)) (node (lf 16443416773) (lf 7305631303900850290696) (lf 16443416773) (lf 16443416773)) (lf 17114718399))) (node (node (node (lf 4764803079) (lf 3326251) (lf 4764803079) (lf 4764803079)) (node (lf 15235063971) (lf 109961767157790) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697964) (lf 1112477079225761818) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023779) (lf 7674737324360576057356) (lf 15504023779) (lf 15504023779))) (node (node (lf 936845490254913672) (lf 3514795) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 11879653513) (lf 9297996766251510611992) (lf 11879653513) (lf 11879653513)) (node (lf 12027736550504854511682) (lf 936847139790258212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138554170245292) (lf 7231916395095520575514) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 10330428900450345598984) (lf 107215269789760) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 62125695672361) (lf 9298023798844391161900) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449747535) (lf 990900781685899334) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 8781541981979301953572) (lf 2023655) (lf 2023655))) (node (node (lf 121506572230797) (lf 878297596391964716) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825639449) (lf 1071931485487259656) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 8781442887394336833544) (lf 118211661586583) (lf 118211661586583)) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 3522875) (lf 110510650499207) (lf 110510650499207)) (node (lf 125905692598437) (lf 954857688666898476) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 990890334647713818) (lf 12953575599) (lf 12953575599)) (node (lf 1876165) (lf 6936696429023057936404) (lf 1876165) (lf 1876165))) (node (node (lf 15944596496403) (lf 3375473) (lf 15944596496403) (lf 15944596496403)) (node (lf 1417261) (lf 6862999529118679597084) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 891811144321777712) (lf 114912455614601) (lf 114912455614601)) (node (lf 1144045712696983758) (lf 8117504225823265783834) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12416458905) (lf 878287699444989976) (lf 12416458905) (lf 12416458905)) (node (lf 797232803100295312) (lf 98415686901772) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 941365585509941392) (lf 5903588682303826657288) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114816731) (lf 8117504237917893689392) (lf 17114816731) (lf 17114816731))) (node (node (lf 8117414155484147122316) (lf 1035935128759353396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094124059) (lf 846775145632071692) (lf 4094124059) (lf 4094124059)) (node (lf 8255135771) (lf 5682263784414951669772) (lf 8255135771) (lf 8255135771)) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 138551552344160) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860061) (lf 806234503185203220) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441861148) (lf 6936696424625011425292) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 86321394720901) (lf 3162443) (lf 86321394720901) (lf 86321394720901)) (node (lf 15503581351) (lf 864793392700719162) (lf 15503581351) (lf 15503581351)) (node (lf 12953575585) (lf 1112496870838009888) (lf 12953575585) (lf 12953575585)) (node (lf 15504023753) (lf 7674692292762348781588) (lf 15504023753) (lf 15504023753))) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992653) (lf 7822176178857304195102) (lf 12684992653) (lf 12684992653)) (node (lf 1486246157188972610) (lf 1112497972228702268) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2056439) (lf 8781496943784004911136) (lf 2056439) (lf 2056439))) (node (node (lf 18143888236565) (lf 109961632899100) (lf 18143888236565) (lf 18143888236565)) (node (lf 134702322458773) (lf 720650710592782344) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879364) (lf 6051225685288554807304) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072765) (lf 8781587036667273412678) (lf 2072765) (lf 2072765)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 11074084997) (lf 11074084997)) (node (lf 106113677861009) (lf 864776900026302492) (lf 106113677861009) (lf 106113677861009)) (node (lf 103916399599773) (lf 936830091722645524) (lf 103916399599773) (lf 103916399599773)) (node (lf 119861130412190) (lf 7674638245168773726220) (lf 119861130412190) (lf 119861130412190))) (node (node (lf 114908697043081) (lf 3424599) (lf 114908697043081) (lf 114908697043081)) (node (lf 11342766245) (lf 117657408634966) (lf 11342766245) (lf 11342766245)) (node (lf 1728707) (lf 846766893926080548) (lf 1728707) (lf 1728707)) (node (lf 1925347) (lf 7305631313796454940698) (lf 1925347) (lf 1925347))) (node (node (lf 7895918115861830975622) (lf 86871082819614) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1071961176731410598) (lf 783720899605282860) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432133) (lf 990899682174271556) (lf 14027432133) (lf 14027432133)) (node (lf 112434676557187076642734132) (lf 8781442902787499622436) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 33537050976269) (lf 107212987826206) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023609) (lf 1112496869227397128) (lf 2023609) (lf 2023609)) (node (lf 134704470204565) (lf 6493992579054663139336) (lf 134704470204565) (lf 134704470204565)) (lf 17114833089))) (node (node (node (lf 10134560903) (lf 3309873) (lf 10134560903) (lf 10134560903)) (node (lf 55528894275619) (lf 783718703803252776) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808193998979228) (lf 792718200235491354) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 55531981545509) (lf 8781587004781436207116) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (node (lf 3959808045) (lf 6862945485923151052828) (lf 3959808045) (lf 3959808045)) (node (lf 127007083520135) (lf 990882085961695268) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129856929895) (lf 8781442897289941483546) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10268893333) (lf 117660831580246) (lf 10268893333) (lf 10268893333)) (node (lf 11216124826914795126824) (lf 7084387489496965791790) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 909391) (lf 1112519963132674118) (lf 909391) (lf 909391)) (node (lf 206716307161144) (lf 7231970450385677025328) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 121506840682645) (lf 1026927928967725100) (lf 121506840682645) (lf 121506840682645)) (node (lf 3825541145) (lf 806225706555179020) (lf 3825541145) (lf 3825541145)) (node (lf 14295834777) (lf 8117414143935113560072) (lf 14295834777) (lf 14295834777)) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 3309885) (lf 92919001391241) (lf 92919001391241)) (node (lf 6641602578041397330052) (lf 1144008873016803372) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 1112519960179884058) (lf 12819325087) (lf 12819325087)) (node (lf 15369543845) (lf 8117288049742616723476) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801122323) (lf 3359091) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 7084387479601361141788) (lf 4094009381) (lf 4094009381)) (node (lf 14027399365) (lf 936847140595564592) (lf 14027399365) (lf 14027399365)) (node (lf 62129856716849) (lf 6936714450018637217824) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 17044376608787) (lf 878304192119652376) (lf 17044376608787) (lf 17044376608787)) (node (lf 1466419) (lf 98417297514532) (lf 1466419) (lf 1466419)) (node (lf 114912656949392) (lf 7231754255613330292744) (lf 114912656949392) (lf 114912656949392)) (node (lf 9372081034554964132026) (lf 7674728343549600366652) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2214846487) (lf 954870335869190202) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559963) (lf 891811141905858572) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853147) (lf 6936642381429482881036) (lf 14832853147) (lf 14832853147)) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 53330676293657) (lf 1144040762276560998) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570810925) (lf 806241100255068180) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135028616763703500) (lf 8117288045344570212364) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 7526974222789667537028) (lf 3293515) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26940786663461) (lf 1035930178541109306) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953559217) (lf 1112497970349654048) (lf 12953559217) (lf 12953559217)) (node (lf 15436906664) (lf 8117450179329202356244) (lf 15436906664) (lf 15436906664))) (node (node (lf 7822230220957885309060) (lf 3441021) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 401455) (lf 6862972508620426952734) (lf 401455) (lf 401455)) (node (lf 1925325) (lf 1112503469786923068) (lf 1925325) (lf 1925325)) (node (lf 1728691) (lf 8781532972581023940640) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 107212853477404) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002839869819446395028) (lf 738665109102297096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832804051) (lf 7305604282303086018568) (lf 14832804051) (lf 14832804051)) (lf 16980353213))) (node (node (node (lf 13221601413) (lf 3424553) (lf 13221601413) (lf 13221601413)) (node (lf 864779649745649808) (lf 85771571429404) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557138589) (lf 990873288056397844) (lf 106115557138589) (lf 106115557138589)) (node (lf 1144034166482518174) (lf 7305757406889440149516) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 97317584773257) (lf 3178845) (lf 97317584773257) (lf 97317584773257)) (node (lf 101716705222821) (lf 125353990160484) (lf 101716705222821) (lf 101716705222821)) (node (lf 178126521409602) (lf 882795691481915428) (lf 178126521409602) (lf 178126521409602)) (node (lf 16980467941) (lf 6493992588950267789338) (lf 16980467941) (lf 16980467941))) (node (node (lf 18143619768329) (lf 107213927612460) (lf 18143619768329) (lf 18143619768329)) (node (lf 130854635823270) (lf 900818893063749676) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832738501) (lf 1071964475467087940) (lf 14832738501) (lf 14832738501)) (node (lf 16443547861) (lf 8117414159328276348964) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521223397525) (lf 878300894658461736) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564839) (lf 1112497968739041288) (lf 1564839) (lf 1564839)) (node (lf 1540295949585891350) (lf 7674584199774221926408) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 17047716032))) (node (node (node (lf 13356032135) (lf 3522869) (lf 13356032135) (lf 13356032135)) (node (lf 55528894341157) (lf 109962438246440) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 846775146571595802) (lf 4362592287) (lf 4362592287)) (node (lf 1603345245796859940) (lf 6493947549655459119124) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 82814444134824463330082835) (lf 3424615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7181131821) (lf 6641602571436743295004) (lf 7181131821) (lf 7181131821)) (node (lf 8486466154191170060422) (lf 1071946879254511652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574767) (lf 8117414153830718210074) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 88520954912905) (lf 126456924602470) (lf 88520954912905) (lf 88520954912905)) (node (lf 106114751783085) (lf 837768493180338228) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695943) (lf 1071971072536854608) (lf 1695943) (lf 1695943)) (node (lf 8523833435) (lf 8781496952580097933360) (lf 8523833435) (lf 8523833435))) (node (node (lf 103914386137229) (lf 1035935128356700206) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622761) (lf 1112477078286237708) (lf 12416622761) (lf 12416622761)) (node (lf 117661972889752) (lf 8117450172732132589576) (lf 117661972889752) (lf 117661972889752)) (lf 3227913))) (node (node (node (lf 7379382255801213173892) (lf 3522881) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 109962840899630) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 1112479278651703328) (lf 17114325151) (lf 17114325151)) (node (lf 134705543946405) (lf 7231862348601457147924) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 46732801187861) (lf 3506547) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941055082509) (lf 9371783744745506291740) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 990888683031461936) (lf 13490495625) (lf 13490495625)) (node (lf 958547) (lf 8117306070738196004896) (lf 958547) (lf 958547))) (node (node (lf 50031738707987) (lf 107212585173016) (lf 50031738707987) (lf 50031738707987)) (node (lf 417811) (lf 114361222750288) (lf 417811) (lf 417811)) (node (lf 5704933395) (lf 8781280757807751200776) (lf 5704933395) (lf 5704933395)) (node (lf 1711436586065756220) (lf 8117459208518689669180) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10551816850933027127318) (lf 116561655914580) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9224227824150620029082) (lf 936825696293617676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 8117234002149041668108) (lf 14698569883) (lf 14698569883)) (lf 3358995))))) (node (node (node (node (node (lf 286727) (lf 3227925) (lf 286727) (lf 286727)) (node (lf 12819112095) (lf 13423370360) (lf 12819112095) (lf 12819112095)) (node (lf 35738222026797) (lf 1071933685114978316) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555816989) (lf 7231817308207136849932) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 1155211) (lf 3260741) (lf 1155211) (lf 1155211)) (node (lf 3154436103) (lf 95667176276014) (lf 3154436103) (lf 3154436103)) (node (lf 11806208975238779502624) (lf 846764694902824992) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15504007367) (lf 7231916391796985692180) (lf 15504007367) (lf 15504007367))) (node (node (lf 99516071190675) (lf 3408249) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 9371900838335818137628) (lf 11879686309) (lf 11879686309)) (node (lf 1646729) (lf 1112519961656279088) (lf 1646729) (lf 1646729)) (node (lf 811091) (lf 7674638256163890004000) (lf 811091) (lf 811091))) (node (node (lf 102815008792731) (lf 878294296783290396) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 1112466082901360648) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 6936642379230459625480) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980598973) (lf 7674737355146901635140) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1597579) (lf 3440927) (lf 1597579) (lf 1597579)) (node (lf 88521357631633) (lf 810731505474502680) (lf 88521357631633) (lf 88521357631633)) (node (lf 95509714816837451367415836) (lf 846758101792555028) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1135028616360984732) (lf 7305649320498383061004) (lf 1135028616360984732) (lf 1135028616360984732))) (node (node (lf 148437157003270) (lf 3293521) (lf 148437157003270) (lf 148437157003270)) (node (lf 31338833158153) (lf 105562780926016) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953460897) (lf 1071944679626792992) (lf 12953460897) (lf 12953460897)) (node (lf 1925227) (lf 8117504222524730900500) (lf 1925227) (lf 1925227))) (node (node (lf 5838725143) (lf 3473791) (lf 5838725143) (lf 5838725143)) (node (lf 516143) (lf 7822230227550390878248) (lf 516143) (lf 516143)) (node (lf 1695883) (lf 1071960072789655603) (lf 1695883) (lf 1695883)) (node (lf 8121131093) (lf 8781587015776552484896) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384569883) (lf 1135014318951071772) (lf 51131384569883) (lf 51131384569883)) (node (lf 516135) (lf 806241099449761800) (lf 516135) (lf 516135)) (node (lf 14832804037) (lf 6493974564656153624584) (lf 14832804037) (lf 14832804037)) (lf 17114816751))) (node (node (node (lf 73735) (lf 3244331) (lf 73735) (lf 73735)) (node (lf 319523) (lf 774706006990356510) (lf 319523) (lf 319523)) (node (lf 139100905971869) (lf 720660606197432346) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181475939) (lf 7674728317161321299980) (lf 7181475939) (lf 7181475939))) (node (node (lf 936836693155217544) (lf 3318163) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11342749833) (lf 900814493674995736) (lf 11342749833) (lf 11342749833)) (node (lf 8412634141899923931268) (lf 891811143516471332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 138554170441932) (lf 8117306067439661121562) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 10330320810210796666888) (lf 102264246198330) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 62125695688745) (lf 837764095133827116) (lf 62125695688745) (lf 62125695688745)) (node (lf 1679501) (lf 936857582130823238) (lf 1679501) (lf 1679501)) (node (lf 974951) (lf 8781532974780047196196) (lf 974951) (lf 974951))) (node (node (lf 103914386186389) (lf 1026927928699289640) (lf 103914386186389) (lf 103914386186389)) (node (lf 9076653869361316282518) (lf 990866690986631176) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1761479) (lf 7305703361494888349704) (lf 1761479) (lf 1761479)) (lf 3227907))) (node (node (node (lf 145138219294726) (lf 3506487) (lf 145138219294726) (lf 145138219294726)) (node (lf 99517413499043) (lf 837764098355052588) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341871) (lf 936833390257528858) (lf 8523341871) (lf 8523341871)) (node (lf 15369789605) (lf 8781343814799604269076) (lf 15369789605) (lf 15369789605))) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (node (lf 1342130966965370924) (lf 783712103512260636) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 110514274869385) (lf 882803945067020336) (lf 110514274869385) (lf 110514274869385)) (node (lf 110621361578709332299202606) (lf 7674737332057157451802) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12416393365) (lf 138551552508028) (lf 12416393365) (lf 12416393365)) (node (lf 106114751766673) (lf 864793389479493690) (lf 106114751766673) (lf 106114751766673)) (node (lf 184725470322766) (lf 1112519964609069148) (lf 184725470322766) (lf 184725470322766)) (node (lf 16980599003) (lf 7674737344151785357360) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 954870335466537012) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1531963) (lf 806241099718197260) (lf 1531963) (lf 1531963)) (node (lf 8255152219) (lf 8117504215927661133832) (lf 8255152219) (lf 8255152219)) (lf 3195149)))) (node (node (node (node (lf 1161964990027153414) (lf 3375385) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1318945) (lf 116561319690324) (lf 1318945) (lf 1318945)) (node (lf 33539064504349) (lf 806232304161914900) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057693) (lf 8781343810401557757964) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 17985536013) (lf 3211591) (lf 17985536013) (lf 17985536013)) (node (lf 11745419427) (lf 954862086713409588) (lf 11745419427) (lf 11745419427)) (node (lf 12953575613) (lf 882793492458659872) (lf 12953575613) (lf 12953575613)) (node (lf 15503777959) (lf 8781442893991406600212) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915460010125) (lf 85769960947740) (lf 103915460010125) (lf 103915460010125)) (node (lf 745539) (lf 1112496872717058108) (lf 745539) (lf 745539)) (node (lf 2007267) (lf 7305757417884556427296) (lf 2007267) (lf 2007267))) (node (node (lf 8043618171440365453450) (lf 878300893853155356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916265447573) (lf 693629112828510216) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672045637) (lf 8117233999950018412552) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549853) (lf 8781587035567761784900) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521223381137) (lf 783712106733486108) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557187741) (lf 891794094777851924) (lf 106115557187741) (lf 106115557187741)) (node (lf 17114521759) (lf 6936768482219049484300) (lf 17114521759) (lf 17114521759))) (node (node (lf 1216014783430770694) (lf 3490133) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 10920724719606218145800) (lf 138551888052348) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 581699) (lf 792723697793630244) (lf 581699) (lf 581699)) (node (lf 876643) (lf 6493974574551758274586) (lf 876643) (lf 876643))) (node (node (lf 10671546515) (lf 85771571781660) (lf 10671546515) (lf 10671546515)) (node (lf 131403519221927) (lf 6862972516317008347180) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794187) (lf 936856486645727300) (lf 1794187) (lf 1794187)) (node (lf 8389566517) (lf 7305703376888051138596) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477261) (lf 837756401438113822) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564857) (lf 846751504722788360) (lf 1564857) (lf 1564857)) (node (lf 14295802005) (lf 7674566185375712411656) (lf 14295802005) (lf 14295802005)) (lf 2089151))) (node (node (node (lf 188423) (lf 3178801) (lf 188423) (lf 188423)) (node (lf 1017911383462019235) (lf 86871083057182) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298023808194401697948) (lf 738675004706947098) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 8117459182130410602508) (lf 15504007331) (lf 15504007331))) (node (node (lf 7674638256168252833928) (lf 3375461) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416524425) (lf 6420178592157042720796) (lf 12416524425) (lf 12416524425)) (node (lf 12027664488512300269574) (lf 1112503468176310308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135035764260307116) (lf 7305703371390492999706) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 10330428900450345582600) (lf 13422952587) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62126769446957) (lf 963880282963492908) (lf 62126769446957) (lf 62126769446957)) (node (lf 663631) (lf 1071965570347876403) (lf 663631) (lf 663631)) (node (lf 2023639) (lf 8117504231320823922724) (lf 2023639) (lf 2023639))) (node (node (lf 121508719730843) (lf 878300894926897196) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639541) (lf 1071955126732570632) (lf 8120639541) (lf 8120639541)) (node (lf 14430150857) (lf 7231970428395444469768) (lf 14430150857) (lf 14430150857)) (lf 3326211))) (node (node (node (lf 110511187370119) (lf 3178813) (lf 110511187370119) (lf 110511187370119)) (node (lf 125906229469349) (lf 94567664582700) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 1071941381091909658) (lf 12953575583) (lf 12953575583)) (node (lf 1876133) (lf 7231844334202947633172) (lf 1876133) (lf 1876133))) (node (node (lf 29138736029715) (lf 3441009) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 900818891990007836) (lf 3288703013) (lf 3288703013)) (node (lf 1646791) (lf 891809491229130800) (lf 1646791) (lf 1646791)) (node (lf 1076488969238724782) (lf 8781587012478017601562) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416393353) (lf 878294296514854936) (lf 12416393353) (lf 12416393353)) (node (lf 864788446912544912) (lf 98416223772692) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 941365585509941392) (lf 6051162634893771505672) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114816699) (lf 8781587024572645507120) (lf 17114816699) (lf 17114816699))) (node (node (lf 8117414157133615890572) (lf 107214464221236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 67624059232283) (lf 846753703746043916) (lf 67624059232283) (lf 67624059232283)) (node (lf 1810651) (lf 5903624713299868942348) (lf 1810651) (lf 1810651)) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 126456924340326) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221977645) (lf 738671710735466516) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839492372788973043740) (lf 7231844329804901122060) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 95118293082253) (lf 3195211) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503515783) (lf 954865385248292922) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171377) (lf 891800691847618592) (lf 106115557171377) (lf 106115557171377)) (node (lf 15503794345) (lf 8117414150532183326740) (lf 15503794345) (lf 15503794345))) (node (node (lf 7822230220957885309074) (lf 3375485) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 846773498580074636) (lf 6420241643651337650206) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695949) (lf 936852081955274803) (lf 1695949) (lf 1695949)) (node (lf 2023635) (lf 7305793446681575456800) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 109964250284060) (lf 18143888236557) (lf 18143888236557)) (node (lf 6936804533563976614036) (lf 806232303356608520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 6493947543058389352456) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980353213) (lf 8781641079862801956934) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 13221568645) (lf 13221568645)) (node (lf 7084274890716363292816) (lf 109961632940060) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139100906021037) (lf 936847138716516372) (lf 139100906021037) (lf 139100906021037)) (node (lf 139652608213150) (lf 8117360102938608271372) (lf 139652608213150) (lf 139652608213150))) (node (node (lf 97317584773261) (lf 3473751) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318121824393) (lf 9664594016) (lf 97318121824393) (lf 97318121824393)) (node (lf 1859779) (lf 846775147242684452) (lf 1859779) (lf 1859779)) (node (lf 2056427) (lf 7674566195271317061658) (lf 2056427) (lf 2056427))) (node (node (lf 1253401) (lf 107212988088350) (lf 1253401) (lf 1253401)) (node (lf 130853696299174) (lf 783720900679024684) (lf 130853696299174) (lf 130853696299174)) (node (lf 14832771277) (lf 990899678147739716) (lf 14832771277) (lf 14832771277)) (node (lf 16980549861) (lf 7231970443788607258660) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237020685) (lf 1135014319085289502) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564851) (lf 891787497708085256) (lf 1564851) (lf 1564851)) (node (lf 9003002017000365523092) (lf 6936714436824497684488) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2081020))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (node (lf 29140078370853) (lf 810740301567524904) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 806241100657721370) (lf 1564735) (lf 1564735)) (node (lf 64328208785445) (lf 8781641047976964751372) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 5570207763) (lf 3539301) (lf 5570207763) (lf 5570207763)) (node (lf 7181033517) (lf 7822176177757792567324) (lf 7181033517) (lf 7181033517)) (node (lf 8486466157489772093634) (lf 1112510065246175268) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129856929839) (lf 7231970438291049119770) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 88520954929289) (lf 9664815200) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124835161333678124) (lf 900825490267832366) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14027448519) (lf 990906279244038224) (lf 14027448519) (lf 14027448519)) (node (lf 8523849851) (lf 7305757426680649449520) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914654638221) (lf 878307492130979886) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639529) (lf 806229005090111500) (lf 8120639529) (lf 8120639529)) (node (lf 14363033800) (lf 8781496930589865377800) (lf 14363033800) (lf 14363033800)) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 3350935) (lf 110511187435657) (lf 110511187435657)) (node (lf 8412526040113757855906) (lf 810743600102408238) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325179) (lf 738678303241830432) (lf 17114325179) (lf 17114325179)) (node (lf 16443547845) (lf 8781370836397368541204) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004497941) (lf 3391859) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020201997) (lf 837755299040804892) (lf 3020201997) (lf 3020201997)) (node (lf 14027399365) (lf 1112503468981616688) (lf 14027399365) (lf 14027399365)) (node (lf 202317723713584) (lf 7231862355198526914592) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 32437673631771) (lf 109964250251288) (lf 32437673631771) (lf 32437673631771)) (node (lf 434227) (lf 98418102820912) (lf 434227) (lf 434227)) (node (lf 1728595) (lf 7305541231908302716936) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 8117450201319434911804) (lf 2072701) (lf 2072701))) (node (node (lf 4228128799) (lf 1035935129162006586) (lf 4228128799) (lf 4228128799)) (node (lf 138001394393243) (lf 1112497969007476748) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794259) (lf 7231790286609372577804) (lf 1794259) (lf 1794259)) (lf 3260687)))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 10625612834976808796184) (lf 13087211632) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810909) (lf 792714906264010772) (lf 68723570810909) (lf 68723570810909)) (node (lf 995415378645057692) (lf 8781370831999322030092) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 7527046280383705464964) (lf 3342667) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 22542605918217) (lf 102264246042682) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559201) (lf 936836688792412192) (lf 12953559201) (lf 12953559201)) (node (lf 126459139653800) (lf 8781532965983954173972) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 1677910035) (lf 3539325) (lf 1677910035) (lf 1677910035)) (node (lf 7449485359) (lf 783713204097630238) (lf 7449485359) (lf 7449485359)) (node (lf 1679499) (lf 990895278289027123) (lf 1679499) (lf 1679499)) (node (lf 9224480056518695862450) (lf 7674737335355692335136) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537051025429) (lf 1026927927893983260) (lf 33537051025429) (lf 33537051025429)) (node (lf 9002857884217955877012) (lf 806234502379896840) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916741) (lf 7674539163777948139528) (lf 14295916741) (lf 14295916741)) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3457321) (lf 11074183301) (lf 11074183301)) (node (lf 864779649745617040) (lf 85771571626012) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 139101174472885) (lf 990890334245060628) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332555735073) (lf 7674692288364302270476) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 114909770817673) (lf 3195229) (lf 114909770817673) (lf 114909770817673)) (node (lf 97318121808009) (lf 1144039659342381156) (lf 97318121808009) (lf 97318121808009)) (node (lf 178127595151426) (lf 882803944261713956) (lf 178127595151426) (lf 178127595151426)) (node (lf 15772459181) (lf 6936714446720102334490) (lf 15772459181) (lf 15772459181))) (node (node (lf 18143619751945) (lf 95667176431662) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 7822230229749414133804) (lf 1450033) (lf 1450033)) (node (lf 1679557) (lf 1071964471440556100) (lf 1679557) (lf 1679557)) (node (lf 16443547829) (lf 8781496945983028166692) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521223397517) (lf 878304193193394216) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023615) (lf 936823494652878856) (lf 2023615) (lf 2023615)) (node (lf 1540295949585793046) (lf 8117306057544056471560) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 2080960))) (node (node (node (lf 891803995751907463) (lf 3359031) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 10773132750418941878306) (lf 92368641196072) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 4228341807) (lf 1112492472388780058) (lf 4228341807) (lf 4228341807)) (node (lf 1876195) (lf 6936669407425293664276) (lf 1876195) (lf 1876195))) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (node (lf 3959808035) (lf 6862963500321660567580) (lf 3959808035) (lf 3959808035)) (node (lf 8486466157489704943750) (lf 846773490995847216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076833839) (lf 7305793443383040573466) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 101715631349909) (lf 13087408240) (lf 101715631349909) (lf 101715631349909)) (node (lf 97318524526737) (lf 864790090944610356) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040714439) (lf 1071971068510322768) (lf 16040714439) (lf 16040714439)) (node (lf 8523833403) (lf 7305793455477668479024) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572181645) (lf 107214061568046) (lf 121506572181645) (lf 121506572181645)) (node (lf 12416622745) (lf 738667308125552652) (lf 12416622745) (lf 12416622745)) (node (lf 14362935448) (lf 8781532959386884407304) (lf 14362935448) (lf 14362935448)) (lf 3260681))) (node (node (node (lf 7379454313395251101828) (lf 3547567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526040113757855876) (lf 963865987433283630) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 792721498770374688) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7674584206371291693076) (lf 1892455) (lf 1892455))) (node (node (lf 10182836931263069331474) (lf 3539315) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 33538393350157) (lf 864776896805077020) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490495625) (lf 1112510066051481648) (lf 13490495625) (lf 13490495625)) (node (lf 958515) (lf 8781388857392947822624) (lf 958515) (lf 958515))) (node (node (lf 10404224882845128286226) (lf 107212585238552) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482931) (lf 135805658841139) (lf 1482931) (lf 1482931)) (node (lf 6107619411) (lf 5682263782215928414216) (lf 6107619411) (lf 6107619411)) (node (lf 14020088513050675216444) (lf 8781541995173441486908) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88521357615255) (lf 13423370336) (lf 88521357615255) (lf 88521357615255)) (node (lf 1126003273486450842) (lf 1112503466565697548) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846119067) (lf 8781316788803793485836) (lf 16846119067) (lf 16846119067)) (lf 3391763))))) (node (node (node (node (node (lf 286739) (lf 3277077) (lf 286739) (lf 286739)) (node (lf 10671579287) (lf 138551888470140) (lf 10671579287) (lf 10671579287)) (node (lf 35738222026781) (lf 1112519959240359948) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294557) (lf 7305604284502109274124) (lf 51133398294557) (lf 51133398294557))) (node (node (lf 1269899) (lf 3293509) (lf 1269899) (lf 1269899)) (node (lf 6912598055) (lf 837768496401563700) (lf 6912598055) (lf 6912598055)) (node (lf 11806208975238511067168) (lf 846775146974248992) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15504007335) (lf 7305703368091958116372) (lf 15504007335) (lf 15504007335))) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915728511117) (lf 963856090218020892) (lf 103915728511117) (lf 103915728511117)) (node (lf 647235) (lf 882808885621522483) (lf 647235) (lf 647235)) (node (lf 679987) (lf 8117360113933724549152) (lf 679987) (lf 679987))) (node (node (lf 6862900449933387776138) (lf 783712106397941788) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33538661720085) (lf 666607515064238088) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 7231790284410349322248) (lf 1744981) (lf 1744981)) (node (lf 16980599005) (lf 8117459212916736180292) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 106113677910173) (lf 711654512695427100) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714830349899516968988) (lf 1112492471986126868) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 17114554583) (lf 7674584201973245181964) (lf 17114554583) (lf 17114554583))) (node (node (lf 148439304486918) (lf 3342673) (lf 148439304486918) (lf 148439304486918)) (node (lf 31339370061833) (lf 1135012668878323776) (lf 31339370061833) (lf 31339370061833)) (node (lf 7121298999747529801888) (lf 1071955128343183392) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449960547) (lf 8781587009179482718228) (lf 7449960547) (lf 7449960547))) (node (node (lf 10268893331) (lf 3506559) (lf 10268893331) (lf 10268893331)) (node (lf 909359) (lf 810740299420041256) (lf 909359) (lf 909359)) (node (lf 1794243) (lf 1071960077420576828) (lf 1794243) (lf 1794243)) (node (lf 8121131061) (lf 8781641058972081029152) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888187405) (lf 774706006654812190) (lf 18143888187405) (lf 18143888187405)) (node (lf 974871) (lf 1112485874110955528) (lf 974871) (lf 974871)) (node (lf 16443482325) (lf 6936696422425988169736) (lf 16443482325) (lf 16443482325)) (lf 2089211))) (node (node (node (lf 1543577607) (lf 3260715) (lf 1543577607) (lf 1543577607)) (node (lf 811043) (lf 783713206245113886) (lf 811043) (lf 811043)) (node (lf 139100905906333) (lf 806232304564568090) (lf 139100905906333) (lf 139100905906333)) (node (lf 7181492323) (lf 8117450174931155845132) (lf 7181492323) (lf 7181492323))) (node (node (lf 936845489248239752) (lf 3440993) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716705222793) (lf 7822203197156533583896) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172895966150788) (lf 891802894159364132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 138554170441900) (lf 8781388854094412939290) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10330428900450345598996) (lf 107214867136570) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 62126769446959) (lf 9297996777246626889772) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695823) (lf 1112503470458011718) (lf 1695823) (lf 1695823)) (node (lf 974935) (lf 7674737337554715590692) (lf 974935) (lf 974935))) (node (node (lf 121506572230805) (lf 107213658980392) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362543157) (lf 990890333439754248) (lf 4362543157) (lf 4362543157)) (node (lf 1761431) (lf 7674638242969750470664) (lf 1761431) (lf 1761431)) (lf 3260675))) (node (node (node (lf 145138219417609) (lf 3522871) (lf 145138219417609) (lf 145138219417609)) (node (lf 125906229436579) (lf 864785696119324716) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341855) (lf 936847139119169562) (lf 8523341855) (lf 8523341855)) (node (lf 125909316706469) (lf 6051252713483388846100) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1342130966965354530) (lf 783712104586002460) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14027399367) (lf 1112496871911751728) (lf 14027399367) (lf 14027399367)) (node (lf 110621361574202983892762670) (lf 8117459189826991996954) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 101715631349897) (lf 139647641542782) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751733905) (lf 9298023806540972556346) (lf 106114751733905) (lf 106114751733905)) (node (lf 1513271053890756686) (lf 5460866824533992112136) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980598971) (lf 8117459201921619902512) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939732) (lf 107214464090164) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228358203) (lf 792710508217499660) (lf 4228358203) (lf 4228358203)) (node (lf 6241869851) (lf 8781587002582412951560) (lf 6241869851) (lf 6241869851)) (lf 3244301)))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 1106053) (lf 1106053)) (node (lf 18144022470681) (lf 116561319755860) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860085) (lf 720657312225951764) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556701) (lf 6051252709085342334988) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 147337511141389) (lf 3227975) (lf 147337511141389) (lf 147337511141389)) (node (lf 15503515811) (lf 98965710962740) (lf 15503515811) (lf 15503515811)) (node (lf 106115691323553) (lf 882803943993278496) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 7231970434992514236436) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992677) (lf 1134992876326813724) (lf 12684992677) (lf 12684992677)) (node (lf 876611) (lf 891816085010481203) (lf 876611) (lf 876611)) (node (lf 2007251) (lf 7674692299359418548256) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539877081226) (lf 878304192388087836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101716973625493) (lf 806229004821676040) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 8781316786604770230280) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549821) (lf 8781641078763290329156) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9463472261) (lf 3326241) (lf 9463472261) (lf 9463472261)) (node (lf 106113677893785) (lf 810733704497758236) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472891) (lf 891811142442729492) (lf 139101174472891) (lf 139101174472891)) (node (lf 17114456223) (lf 7231916387398939181068) (lf 17114456223) (lf 17114456223))) (node (node (lf 88520417976457) (lf 3359063) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318121824421) (lf 116557897007188) (lf 97318121824421) (lf 97318121824421)) (node (lf 1614019) (lf 806241101328810020) (lf 1614019) (lf 1614019)) (node (lf 1007723) (lf 6936696432321592819738) (lf 1007723) (lf 1007723))) (node (node (lf 10671546503) (lf 107212853870620) (lf 10671546503) (lf 10671546503)) (node (lf 131404458762415) (lf 7084333445201925619756) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925259) (lf 1112503470323793988) (lf 1925259) (lf 1925259)) (node (lf 7852564565) (lf 7674638258362913259556) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521677) (lf 837756396606275614) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515687) (lf 1112492471180820488) (lf 1515687) (lf 1515687)) (node (lf 16443416725) (lf 8117288043145546956808) (lf 16443416725) (lf 16443416725)) (lf 17114816751))) (node (node (node (lf 319495) (lf 3211569) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 86871083253790) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401632412) (lf 806234503587856410) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8634112179769926238370) (lf 8781541968785162420236) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (node (lf 6789194545579406164104) (lf 6862900449926877265948) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12027736546106338197510) (lf 990882084149420068) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138553767592108) (lf 7674638252865355120666) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 88520954929301) (lf 13423370384) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446953) (lf 7084360467899201519662) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731143) (lf 1071965574978715718) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161204) (lf 8781587017975575740452) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 88521223348365) (lf 109964250415148) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543145) (lf 1071931486091722760) (lf 4362543145) (lf 4362543145)) (node (lf 14430150809) (lf 7305757404690416893960) (lf 14430150809) (lf 14430150809)) (lf 3416479))) (node (node (node (lf 84122371432581) (lf 3195197) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229502117) (lf 94567664648236) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 1071955127940530202) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 7305631310497920057364) (lf 16443547845) (lf 16443547845))) (node (node (lf 46730922074131) (lf 3457393) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 7822230220953321111580) (lf 4094042157) (lf 4094042157)) (node (lf 13490512009) (lf 1112497971423395888) (lf 13490512009) (lf 13490512009)) (node (lf 1144045712696787118) (lf 8781641055673546145818) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 6789122479188201341064) (lf 878296495538143256) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864788446912512144) (lf 98416626425882) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 114912791199888) (lf 6493884492663606050824) (lf 114912791199888) (lf 114912791199888)) (node (lf 16846250171) (lf 8781641067768174051376) (lf 16846250171) (lf 16846250171))) (node (node (lf 1302559) (lf 107214464286772) (lf 1302559) (lf 1302559)) (node (lf 4228341787) (lf 882803942651101196) (lf 4228341787) (lf 4228341787)) (node (lf 14832853203) (lf 6051198665889813790732) (lf 14832853203) (lf 14832853203)) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 1597573) (lf 1597573)) (node (lf 53328528777241) (lf 126456924405862) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738221977629) (lf 1112479277846396948) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441811996) (lf 7305631306099873546252) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 112711552966797) (lf 3244363) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486285992611741450374) (lf 102264245846074) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559225) (lf 891811143248035872) (lf 12953559225) (lf 12953559225)) (node (lf 15369576617) (lf 8781496937186935144468) (lf 15369576617) (lf 15369576617))) (node (node (lf 7822230218758660702340) (lf 3391869) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1433647) (lf 6862963501421172195358) (lf 1433647) (lf 1433647)) (node (lf 1679555) (lf 936852088599216188) (lf 1679555) (lf 1679555)) (node (lf 1859795) (lf 7674728328156437577760) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477275) (lf 954848892238331932) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002857885867424759972) (lf 720650715156185096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 6936669400828223897608) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549853) (lf 8781641085360360095824) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 10000375941) (lf 3375401) (lf 10000375941) (lf 10000375941)) (node (lf 725166411895472272) (lf 954848892573876252) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 139100906021021) (lf 936830094340128788) (lf 139100906021021) (lf 139100906021021)) (node (lf 139652608147614) (lf 8781442889593360089100) (lf 139652608147614) (lf 139652608147614))) (node (node (lf 114909770817677) (lf 3490135) (lf 114909770817677) (lf 114909770817677)) (node (lf 11879653543) (lf 9664659552) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 846766897885577252) (lf 1613893) (lf 1613893)) (node (lf 16040943843) (lf 8117288053041151606810) (lf 16040943843) (lf 16040943843))) (node (node (lf 18143619768341) (lf 107213659177000) (lf 18143619768341) (lf 18143619768341)) (node (lf 130854635831471) (lf 6862999537914772619308) (lf 130854635831471) (lf 130854635831471)) (node (lf 1712333) (lf 1112510067393658948) (lf 1712333) (lf 1712333)) (node (lf 16980549845) (lf 7305757420083579682852) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569877) (lf 878296496611885096) (lf 51131384569877) (lf 51131384569877)) (node (lf 1466535) (lf 891811141637423112) (lf 1466535) (lf 1466535)) (node (lf 1761367) (lf 7231862342004387381256) (lf 1761367) (lf 1761367)) (lf 17047716032))) (node (node (node (lf 13355786375) (lf 3424565) (lf 13355786375) (lf 13355786375)) (node (lf 55528357437477) (lf 837761899331797032) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 792718204798894106) (lf 4362592315) (lf 4362592315)) (node (lf 1603345245797105732) (lf 5903651739295679725588) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (node (lf 3959791651) (lf 756690507358601244) (lf 3959791651) (lf 3959791651)) (node (lf 7896134315035445444742) (lf 1071946878650048548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574823) (lf 7305757414586021543962) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805780631) (lf 13087408224) (lf 10805780631) (lf 10805780631)) (node (lf 11216124835161333661736) (lf 8412580084404233699374) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1712335) (lf 1112510068198965328) (lf 1712335) (lf 1712335)) (node (lf 8389615723) (lf 7674692308155511570480) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506840682637) (lf 109962840858670) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639513) (lf 1112473779751305228) (lf 8120639513) (lf 8120639513)) (node (lf 117661972889752) (lf 7305793433487435923464) (lf 117661972889752) (lf 117661972889752)) (lf 3178761))) (node (node (node (lf 110512261177481) (lf 3375425) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412490009117514285188) (lf 837765197866680366) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 806234503990509600) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 6493992585651732906004) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190542357) (lf 3424627) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009357) (lf 8412553052910864777244) (lf 4094009357) (lf 4094009357)) (node (lf 114912455598217) (lf 990888681219186736) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657386792661942320) (lf 7305649331493499338784) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 32437539397651) (lf 954870333587488792) (lf 32437539397651) (lf 32437539397651)) (node (lf 483379) (lf 107764152983620) (lf 483379) (lf 483379)) (node (lf 5839167571) (lf 7674476113383164837896) (lf 5839167571) (lf 5839167571)) (node (lf 68727731888189) (lf 8781532987974186729532) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 2080595991) (lf 1135014320964337722) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221082) (lf 936825693676134412) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2056411) (lf 7305577262904345001996) (lf 2056411) (lf 2056411)) (lf 3293455)))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884652056) (lf 139651063988336) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95507501207548606221221916) (lf 1112485874916261908) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1135028616763703452) (lf 6493992581253686394892) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 7527046286980976582794) (lf 3178833) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26940786663433) (lf 1135009370343440442) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115288670369) (lf 936847139521822752) (lf 106115288670369) (lf 106115288670369)) (node (lf 126459139653800) (lf 7674737328758622568468) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 2080579607) (lf 3359103) (lf 2080579607) (lf 2080579607)) (node (lf 3288719399) (lf 6862999530218191224862) (lf 3288719399) (lf 3288719399)) (node (lf 1695939) (lf 990895284127760444) (lf 1695939) (lf 1695939)) (node (lf 2007157) (lf 8117459193125526880288) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069845) (lf 1035935127148740636) (lf 51129237069845) (lf 51129237069845)) (node (lf 516153) (lf 738665113665699848) (lf 516153) (lf 516153)) (node (lf 14295916693) (lf 8117261021547782684680) (lf 14295916693) (lf 14295916693)) (lf 14093884496544902529086))) (node (node (node (lf 13221666949) (lf 3506473) (lf 13221666949) (lf 13221666949)) (node (lf 864779649611399312) (lf 1134992877669023772) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 106115557073053) (lf 990873289868673044) (lf 106115557073053) (lf 106115557073053)) (node (lf 193520556802080) (lf 8117414146134136815628) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 114910844559497) (lf 3244381) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879653541) (lf 138548129792120) (lf 11879653541) (lf 11879653541)) (node (lf 125908377215173) (lf 882795694904606756) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980418765) (lf 7231862351899992031258) (lf 16980418765) (lf 16980418765))) (node (node (lf 31338296188949) (lf 95667175841838) (lf 31338296188949) (lf 31338296188949)) (node (lf 26941189365801) (lf 810742497369554988) (lf 26941189365801) (lf 26941189365801)) (node (lf 13758931085) (lf 1112519962998456388) (lf 13758931085) (lf 13758931085)) (node (lf 16443416757) (lf 7305793448880598712356) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914654638235) (lf 109964250382376) (lf 103914654638235) (lf 103914654638235)) (node (lf 1368215) (lf 936847137911209992) (lf 1368215) (lf 1368215)) (node (lf 1761491) (lf 8781388844198808289288) (lf 1761491) (lf 1761491)) (lf 2064576))) (node (node (node (lf 1122313) (lf 3408183) (lf 1122313) (lf 1122313)) (node (lf 10773348923201055662114) (lf 92368641327144) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4228341791) (lf 882803943590625306) (lf 4228341791) (lf 4228341791)) (node (lf 15369789637) (lf 7231817312605183361044) (lf 15369789637) (lf 15369789637))) (node (node (lf 10403094675) (lf 3506535) (lf 10403094675) (lf 10403094675)) (node (lf 7181131811) (lf 7084324429206577840156) (lf 7181131811) (lf 7181131811)) (node (lf 114912455614661) (lf 846775148047990832) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291503) (lf 7674728324857902694426) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10805780629) (lf 9664815224) (lf 10805780629) (lf 10805780629)) (node (lf 106114751783081) (lf 9298023803242437673012) (lf 106114751783081) (lf 106114751783081)) (node (lf 1958095) (lf 1112519963803762768) (lf 1958095) (lf 1958095)) (node (lf 8255266875) (lf 7674728336952530599984) (lf 8255266875) (lf 8255266875))) (node (node (lf 121508719730837) (lf 1144021519413788718) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953526441) (lf 806234502648332300) (lf 12953526441) (lf 12953526441)) (node (lf 14228717720) (lf 7674737322161552801800) (lf 14228717720) (lf 14228717720)) (lf 3293449))) (node (node (node (lf 7379454317793297612932) (lf 3178821) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154452519) (lf 95667176079406) (lf 3154452519) (lf 3154452519)) (node (lf 35738221944865) (lf 806241101060374560) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029808365639) (lf 8117306064141126238228) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10182981046451145187346) (lf 3309941) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 33538124849165) (lf 9298023790048298139676) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712329) (lf 1071953475719815216) (lf 1712329) (lf 1712329)) (node (lf 974931) (lf 6936768493214165762080) (lf 974931) (lf 974931))) (node (node (lf 10404368998033204142098) (lf 1135014318682636312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1532083) (lf 630578718045208584) (lf 1532083) (lf 1532083)) (node (lf 5839151123) (lf 5903624711100845686792) (lf 5839151123) (lf 5839151123)) (node (lf 1711436585662906428) (lf 8117504244514963456060) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 105014166282395) (lf 125357748936804) (lf 105014166282395) (lf 105014166282395)) (node (lf 1126004372998078618) (lf 990890333708189708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 5903651734897633214476) (lf 1810525) (lf 1810525)) (lf 3522835))))) (node (node (node (node (node (lf 548883) (lf 3293461) (lf 548883) (lf 548883)) (node (lf 12819095707) (lf 139651400097918) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311931) (lf 806229005626982420) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057749) (lf 7674539165976971395084) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (node (lf 11745435815) (lf 864790094165835828) (lf 11745435815) (lf 11745435815)) (node (lf 11806208974138999439392) (lf 846764698862321696) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16040911047) (lf 7674638249566820237332) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685025453) (lf 85769960816668) (lf 12685025453) (lf 12685025453)) (node (lf 745551) (lf 882808893070671932) (lf 745551) (lf 745551)) (node (lf 111830139851395718072385586) (lf 8781442900588476366880) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043492070650799079562) (lf 878297595318222876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 93091568025198314593337380) (lf 806225706286743560) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995625029) (lf 7305577260705321746440) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598973) (lf 8781541999571487998020) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1597587) (lf 3178785) (lf 1597587) (lf 1597587)) (node (lf 106113677910169) (lf 756690508969213980) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557187765) (lf 882803943187972116) (lf 106115557187765) (lf 106115557187765)) (node (lf 17114554527) (lf 8117306059743079727116) (lf 17114554527) (lf 17114554527))) (node (node (lf 148439304617990) (lf 3391829) (lf 148439304617990) (lf 148439304617990)) (node (lf 10920724719606218145828) (lf 13422952544) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1597507) (lf 1071944680231256096) (lf 1597507) (lf 1597507)) (node (lf 8255299691) (lf 8781641052375011262484) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671562903) (lf 83572548526104) (lf 10671562903) (lf 10671562903)) (node (lf 7449468967) (lf 7822257249148155150376) (lf 7449468967) (lf 7449468967)) (node (lf 1925315) (lf 891820490371940420) (lf 1925315) (lf 1925315)) (node (lf 8389566565) (lf 6936768495413189017636) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477269) (lf 878296495940796446) (lf 33537319477269) (lf 33537319477269)) (node (lf 93696104730989123072213014) (lf 846751500763291656) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832803989) (lf 7231844327605877866504) (lf 14832803989) (lf 14832803989)) (lf 2089199))) (node (node (node (lf 2617319431) (lf 3309867) (lf 2617319431) (lf 2617319431)) (node (lf 11208532131) (lf 837756401773658142) (lf 11208532131) (lf 11208532131)) (node (lf 7084401006900703232156) (lf 720660610760835098) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6913024035) (lf 8781532961585907662860) (lf 6913024035) (lf 6913024035))) (node (node (lf 936845490254913676) (lf 3490145) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12416589993) (lf 9297969744653746339864) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 936838887815667748) (lf 1630279) (lf 1630279)) (node (lf 128658162942124) (lf 6936768489915630878746) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 10330428896601853558792) (lf 105562781081664) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737416605737) (lf 864785692898099244) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465223) (lf 990900775847247923) (lf 5436465223) (lf 5436465223)) (node (lf 2089207) (lf 8117459195324550135844) (lf 2089207) (lf 2089207))) (node (node (lf 103914386186381) (lf 783720902490964012) (lf 103914386186381) (lf 103914386186381)) (node (lf 3825639465) (lf 1112510063367127048) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 8117360100739585015816) (lf 14430036119) (lf 14430036119)) (lf 3293443))) (node (node (node (lf 84122371432583) (lf 3359035) (lf 84122371432583) (lf 84122371432583)) (node (lf 99517413531813) (lf 109962706681900) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 1112503467505221658) (lf 12953575611) (lf 12953575611)) (node (lf 2007269) (lf 6493974571253223391252) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 1342130966965370914) (lf 783712105122873372) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14027399367) (lf 891809487940640816) (lf 14027399367) (lf 14027399367)) (node (lf 140203773452463) (lf 8781541976481743814682) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805780617) (lf 139651064135806) (lf 10805780617) (lf 10805780617)) (node (lf 864788446912544936) (lf 954865383637680186) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 114912791199944) (lf 5682227753418909384712) (lf 114912791199944) (lf 114912791199944)) (node (lf 17114816747) (lf 8781541988576371720240) (lf 17114816747) (lf 17114816747))) (node (node (lf 8117414157133615939724) (lf 1026927929504596020) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 34638710399003) (lf 846753699786547212) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107586587) (lf 8781641045777941495816) (lf 6107586587) (lf 6107586587)) (lf 3260685)))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 1138821) (lf 1138821)) (node (lf 53328528793629) (lf 1135023667417153620) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570860077) (lf 738671706172063764) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839366271999406669852) (lf 6493974566855176880140) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 147337511141389) (lf 3342663) (lf 147337511141389) (lf 147337511141389)) (node (lf 11745419399) (lf 98965711159348) (lf 11745419399) (lf 11745419399)) (node (lf 12953575601) (lf 882793495881351200) (lf 12953575601) (lf 12953575601)) (node (lf 9076870067985174806694) (lf 7305757411287486660628) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11611185293) (lf 1144000075715772444) (lf 11611185293) (lf 11611185293)) (node (lf 876635) (lf 891816092325429308) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 8117414157129253093408) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 878307490923020316) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 1112473779482869768) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 5903651732698609958920) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072797) (lf 8117504250012521594950) (lf 2072797) (lf 2072797)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893777) (lf 837755302262030364) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021045) (lf 1112497969544347668) (lf 139100906021045) (lf 139100906021045)) (node (lf 139652608213198) (lf 7305703363693911605260) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 97316510998665) (lf 3408215) (lf 97316510998665) (lf 97316510998665)) (node (lf 92919941079177) (lf 1135023663994601556) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 792723702357032996) (lf 1630403) (lf 1630403)) (node (lf 1958123) (lf 7231844337501482516506) (lf 1958123) (lf 1958123))) (node (node (lf 14429708439) (lf 86871083409438) (lf 14429708439) (lf 14429708439)) (node (lf 104465417232550) (lf 900815594528817196) (lf 104465417232550) (lf 104465417232550)) (node (lf 8634058124478226382986) (lf 990899676335603763) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7852564533) (lf 8117360116132747804708) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384602653) (lf 109964250300446) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515671) (lf 882803942382665736) (lf 1515671) (lf 1515671)) (node (lf 121510330671253) (lf 8781370829800298774536) (lf 121510330671253) (lf 121510330671253)) (lf 17114718399))) (node (node (node (lf 581639) (lf 3244337) (lf 581639) (lf 581639)) (node (lf 55528088969251) (lf 774711504548495400) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298010295745849426076) (lf 738675009270349850) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 8117504218126684389388) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (node (lf 3154485283) (lf 711654511084814364) (lf 3154485283) (lf 3154485283)) (node (lf 98531217821735768159698950) (lf 990890335318802468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 8117360110635189665818) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 116561319952468) (lf 84122774184073) (lf 84122774184073)) (node (lf 11215908654132681343016) (lf 810743597954924590) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 647239) (lf 1071965570952183878) (lf 647239) (lf 647239)) (node (lf 1693419988264583224) (lf 8781641061171104284708) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 103914654638229) (lf 954870334929666092) (lf 103914654638229) (lf 103914654638229)) (node (lf 8120705081) (lf 1112519958971924488) (lf 8120705081) (lf 8120705081)) (node (lf 14430052505) (lf 7674692286165279014920) (lf 14430052505) (lf 14430052505)) (lf 3514795))) (node (node (node (lf 110510650499205) (lf 3277117) (lf 110510650499205) (lf 110510650499205)) (node (lf 125906229436549) (lf 1135001673762045996) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325103) (lf 1071941381696372762) (lf 12819325103) (lf 12819325103)) (node (lf 16443547813) (lf 7674566191972782178324) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190509587) (lf 3482023) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288702989) (lf 810733701276532764) (lf 3288702989) (lf 3288702989)) (node (lf 13490512009) (lf 936845484885434416) (lf 13490512009) (lf 13490512009)) (node (lf 1144045712428351662) (lf 6493992592248802672672) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269787) (lf 878300893584719896) (lf 1269787) (lf 1269787)) (node (lf 864788446778294416) (lf 98417029079072) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912791167120) (lf 6936606350433440595976) (lf 114912791167120) (lf 114912791167120)) (node (lf 16846119099) (lf 7305793462074738245692) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214846491) (lf 109964250529850) (lf 2214846491) (lf 2214846491)) (node (lf 94905178124558541550665754) (lf 1112496869495832588) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846135515) (lf 6493920523659648335884) (lf 16846135515) (lf 16846135515)) (lf 3211535)))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 1138823) (lf 1138823)) (node (lf 53330676293661) (lf 1135033563021803622) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311925) (lf 792714901700608020) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053717661) (lf 7674566187574735667212) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 6346382602072256233604) (lf 3260747) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1384489) (lf 1026922979286351930) (lf 1384489) (lf 1384489)) (node (lf 106115557105825) (lf 891800695136108576) (lf 106115557105825) (lf 106115557105825)) (node (lf 15436906696) (lf 7674728321559367811092) (lf 15436906696) (lf 15436906696))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719399) (lf 900814494077648926) (lf 3288719399) (lf 3288719399)) (node (lf 1794253) (lf 936852084572684348) (lf 1794253) (lf 1794253)) (node (lf 1859763) (lf 8117450185926272122912) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521691) (lf 954870333855924252) (lf 51129505521691) (lf 51129505521691)) (node (lf 9002857885867424759956) (lf 1112477078017802248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509764628) (lf 7231817306008113594376) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16980549821))) (node (node (node (lf 11074117765) (lf 3408169) (lf 11074117765) (lf 11074117765)) (node (lf 864779649745649816) (lf 963856091828633628) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557138605) (lf 1112503467102568468) (lf 106115557138605) (lf 106115557138605)) (node (lf 139652339712158) (lf 7231970430594467725324) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 114910844559501) (lf 3539287) (lf 114910844559501) (lf 114910844559501)) (node (lf 11342766217) (lf 138548129792096) (lf 11342766217) (lf 11342766217)) (node (lf 1459221260487139394) (lf 1112492473059868708) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846282987) (lf 8781370839695903424538) (lf 16846282987) (lf 16846282987))) (node (node (lf 13745439023113) (lf 94567664803884) (lf 13745439023113) (lf 13745439023113)) (node (lf 1071961176731410598) (lf 7084360466799689891884) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027432077) (lf 1071964470836232243) (lf 14027432077) (lf 14027432077)) (node (lf 16980549813) (lf 7674692301558441803812) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569869) (lf 878297596123529256) (lf 51131384569869) (lf 51131384569869)) (node (lf 1466519) (lf 891787500996575240) (lf 1466519) (lf 1466519)) (node (lf 1540295949585891398) (lf 7305649318299359805448) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 17047716032))) (node (node (node (lf 13355901063) (lf 3473717) (lf 13355901063) (lf 13355901063)) (node (lf 55528894308389) (lf 864783497096069160) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 846761396367941658) (lf 4362592303) (lf 4362592303)) (node (lf 1603345245797105700) (lf 6051225691885624573972) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 5570256915) (lf 3408231) (lf 5570256915) (lf 5570256915)) (node (lf 7181017123) (lf 6420241642551826022428) (lf 7181017123) (lf 7181017123)) (node (lf 8486430125394151096454) (lf 1071955128611618852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897071) (lf 7674692296060883664922) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10268893321) (lf 125357412974692) (lf 10268893321) (lf 10268893321)) (node (lf 97318524526761) (lf 7084387492795500675124) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040730831) (lf 1071971067906097203) (lf 16040730831) (lf 16040730831)) (node (lf 8389615675) (lf 8117414165925346115632) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719763613) (lf 109964250431534) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526453) (lf 806232303625043980) (lf 12953526453) (lf 12953526453)) (node (lf 14363033752) (lf 7674728314962298044424) (lf 14363033752) (lf 14363033752)) (lf 3211529))) (node (node (node (lf 6198790635083801870468) (lf 3440961) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 864786795630952494) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 738678307805233184) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 6936714443421567451156) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801155093) (lf 3473779) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538393350181) (lf 837755300651417628) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646789) (lf 990890336124108848) (lf 1646789) (lf 1646789)) (node (lf 1007733) (lf 7674584212968361459744) (lf 1007733) (lf 1007733))) (node (node (lf 32437673615379) (lf 1026927927625547800) (lf 32437673615379) (lf 32437673615379)) (node (lf 417827) (lf 108863664611398) (lf 417827) (lf 417827)) (node (lf 6107603027) (lf 8117197971152999383048) (lf 6107603027) (lf 6107603027)) (node (lf 1711436586065756252) (lf 7674737350748855124028) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 4228112411) (lf 109964250579008) (lf 4228112411) (lf 4228112411)) (node (lf 1126004373065261234) (lf 936847138179645452) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1794203) (lf 7674512144379207122956) (lf 1794203) (lf 1794203)) (lf 3326223)))) (node (node (node (node (lf 1204363) (lf 3293467) (lf 1204363) (lf 1204363)) (node (lf 10625756967207516225564) (lf 138551552344184) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 95509714830349899919687724) (lf 846758097833058324) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1135028616763637916) (lf 6936714439023520940044) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 7527046286980775231620) (lf 3211601) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339370061861) (lf 105562780729408) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953526449) (lf 1112503467907874848) (lf 12953526449) (lf 12953526449)) (node (lf 15436677288) (lf 8117459186528457113620) (lf 15436677288) (lf 15436677288))) (node (node (lf 5838675991) (lf 3383707) (lf 5838675991) (lf 5838675991)) (node (lf 7449485359) (lf 954849990474891294) (lf 7449485359) (lf 7449485359)) (node (lf 1794255) (lf 990895280101228604) (lf 1794255) (lf 1794255)) (node (lf 8389599349) (lf 8781541979780278698016) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025421) (lf 85771236081692) (lf 33537051025421) (lf 33537051025421)) (node (lf 466967) (lf 1112479277041090568) (lf 466967) (lf 466967)) (node (lf 121510330785941) (lf 8781343808202534502408) (lf 121510330785941) (lf 121510330785941)) (lf 1720444884832141374))) (node (node (node (lf 13221798021) (lf 3162411) (lf 13221798021) (lf 13221798021)) (node (lf 1335331) (lf 1144000076923781148) (lf 1335331) (lf 1335331)) (node (lf 139101174472861) (lf 1071938082557026324) (lf 139101174472861) (lf 139101174472861)) (node (lf 193520556703776) (lf 8781496932788888633356) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 114910844690577) (lf 3277149) (lf 114910844690577) (lf 114910844690577)) (node (lf 101716168319113) (lf 6641530511643681980440) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172896167502018) (lf 1112496871106445348) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980418733) (lf 7305649328194964455450) (lf 16980418733) (lf 16980418733))) (node (node (lf 31337759285257) (lf 107214061830190) (lf 31337759285257) (lf 31337759285257)) (node (lf 62125695688749) (lf 9297969755648862617644) (lf 62125695688749) (lf 62125695688749)) (node (lf 1810637) (lf 936857579513495603) (lf 1810637) (lf 1810637)) (node (lf 991351) (lf 7674728330355460833316) (lf 991351) (lf 991351))) (node (node (lf 121506840682651) (lf 954870334661230632) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023591) (lf 936823497270362120) (lf 2023591) (lf 2023591)) (node (lf 14430134471) (lf 6936768480020026228744) (lf 14430134471) (lf 14430134471)) (lf 3162371))) (node (node (node (lf 1188972293469052934) (lf 3424567) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 10773348927599370608674) (lf 783720902826508332) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523341883) (lf 891797393312735258) (lf 8523341883) (lf 8523341883)) (node (lf 15369789605) (lf 7674539170375017906196) (lf 15369789605) (lf 15369789605))) (node (node (lf 14161191059) (lf 3539303) (lf 14161191059) (lf 14161191059)) (node (lf 1342104577880981538) (lf 774704905868115996) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 13490512069) (lf 846773494955343920) (lf 13490512069) (lf 13490512069)) (node (lf 110620845065368920025317422) (lf 8117450182627737239578) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101715094446217) (lf 13087408248) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751783057) (lf 109963243290676) (lf 106114751783057) (lf 106114751783057)) (node (lf 1712209) (lf 1071977664975962163) (lf 1712209) (lf 1712209)) (node (lf 17114833147) (lf 8117450194722365145136) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719730829) (lf 109963242922036) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953526425) (lf 738667312688955404) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 8117459179931387346952) (lf 1794139) (lf 1794139)) (lf 3326217))) (node (node (node (lf 7379454317793767399558) (lf 3195205) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 6912548903) (lf 1026916382216585262) (lf 6912548903) (lf 6912548903)) (node (lf 35737953509409) (lf 792721503333777440) (lf 35737953509409) (lf 35737953509409)) (node (lf 13208400242012121219110) (lf 8781388850795878055956) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10182981059645553156114) (lf 3252619) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 103915728511141) (lf 8412670146501176623132) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399305) (lf 1071955129416925232) (lf 14027399305) (lf 14027399305)) (node (lf 1007715) (lf 7231916398394055458848) (lf 1007715) (lf 1007715))) (node (node (lf 10404369013426501156891) (lf 878288799225069596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1466531) (lf 806221308240166920) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 6051198663690790535176) (lf 14430150867) (lf 14430150867)) (node (lf 2072827) (lf 8781587031169715273788) (lf 2072827) (lf 2072827))) (node (node (lf 10805829787) (lf 126457260564582) (lf 10805829787) (lf 10805829787)) (node (lf 1548349) (lf 1071933684510515212) (lf 1548349) (lf 1548349)) (node (lf 53332555817045) (lf 6493947545257412608012) (lf 53332555817045) (lf 53332555817045)) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p39973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x428e0ac8078a14314cc827509f8b0a184a437c8e310dd1fae43987eaa13b168c30d509b8bd6150484cc1db20b920ae471882a907f20fc487884a9177244445d50978bd61e3284ac4ad0a7a00e433884c2a127021406e9008a12303742fb8186a11f1d2c3a38638a11b1d2c3a3862ea117145428984ed1fed0afe15f807ca113075c11e5087822210e408a5061832641bc0689060903b238c40e50858b4e077430e478d8f4e18d23c1c7830f1a1c6a841c49109420f0a840c38106fe00aa83fc68709c2135a428c8c310a141f645288c10ac2141c307507b803e00442a1809ea0f341dc15b83c2a0ef0b2c0af807ca0e300f429c85af098141be0d28088a0d709fc7cb46378a7a027a319c6370a3e18ca81ac5210a5218c27d6c37b020a0f6c1cb49ab84823eb24d4c0610fdb1fb448787d492cb383c0d08f0492c3169c310489b913614424aec87f113d251e045856112871fac43988a48ea31d444d4492789fa15a248ec08b0fca018c3ecc8ff0fb11ede2c2861880431edc49389610042082c3d889368ea3269416889aa8043251c4938021041640d4042852b0a4618bc097820908e2114c4b2894312ba1d043ad83cf0f3e1d4442dc85b1239251e4a389278416020c49380c6a06b008429585230c690086010820b124d00861058083018e00823dbc20b124e1eda010c021128d24de29580850a4618d431785c52069249e28d80830a46159c2b684ff01811ede10580850106031c4a987b720de41dc493821120d641c423584a5041210f421583bd126e250c19782d1127541de3db80830416031c81085cf129540862958523204211b4317506f8106082c06387730a56146c495861f20dd1ede041820b018e1dcc4a380210f6d41be042808320de37fc83ac1ad1d9d0fbe1ba817307dd41ce1ba83eea0e302141d7c3af07560822837c193032e38ca836c91f123941ae1058083018e24ba834c0d102f9419e43c808aa0cb1fbc43fc91110fd418e2d184c0a0c305f482fcfb30fc1416e82d8088a0bb169c30d505b897221e63f58873110d11e644688ff0fe104967db80a4804721e443d891a8043082c04280230042003c00b852320b618ac23c8209024a254c10c8926a0b724bc1098952a0b3058403c4855920e2152433c91f10cd415e39f8750a0ab10bc80348538342363a3e6c7cd10a60e22829c65b0e3540e681c8388a0a31114363504f89fa159a826c16700f140ee1b987252075412e2e18630a093059c11b50478b321c6a81dc73f079640ea822c15d021d40be12c8c10a03711dc3754fc7854e0e9c7e388349fe307e41d38ff11045242e0da8e0890b3242c80d47d18fa221621c4c3730711229e48b88a69217039c0428083205e021404181a5032206a4704481386f610ec1eb8737072d1f3e39f88130f9e242c3a7485b923e2402155d03f055520ee477883a8fa70e9c42d87d312021d3a821c877120b241c48250418b7a18c280bd01712150e6e1bd839aa07f20ec4778908a07b0dec1eb8396a0771d3c1c39039a052240a81bc479041140d62358208a05f40bc0d9901d833a37f280dc0850106406c80e50339cb6068474950318fa221e280ec085010640c280dd01b203940c680d8e60a05f02140418e191ce2066475a480f920e203a0a4c11d029140b645988db91de236a478c7d311e21c1a815c80d2053245c42950278fa6216c1d34839920e20e246ac91f11a940960a283a71f8e202a7e4cfc91f5523b647788eca04706b472a414987a20aac0a4883b11de2042810c52b0a4602140118021002e003c3188125044e082280fc73b0731407672a81ad1bd1406e80c8deb032e37e280cc1a1032639c280bc7cf102540561be87470ed61c6a1cac37b07290e661bd8398a027005c007901182c201f2807c50300f522b646a891f10150cd648f88ac86670ccc1dc8334a01b05740e8823ca017220c402c8e3100940262f881868e2307f40fd818b06fa0fdc38883c287270dec1c9500786fa1d941fd43f586fa0fd2802c457090a0e9c7e38874a00707442d7861aa003075401c80989fff07347fd4ffd820e3fee041803501313fe624f848f07853fde2e184d49feb020c1878543006e026a440c8ff110116ee3a285ba9fe7150401a81db01313e9601c8fa49fe3241c42f44d7895e135a7f7c083007214f404d4fed8602026a092c127024a18c4295802a9fd70be404583510fc624444264fe987c23ea27d7c0831f5d3f9e487883e9fcb1f9c423c8e3117d1f263e488469fc705640874fe1895212ec12f8fdf910a20ce46188329fbb17cc38d4841922221027edc31f014d3f660538fb19f6221027ebc5f70a5d3eb67d6808a9fab0a847e9c04900c53f46354831b05c13f3e00d80131f9b0b2403d4fcb8b723f2638388af122e23ca444c90f11113f1e48f885a9f8b11a419c4fc3827608727e0c83f121e1f827dfc04f014d3ef629a85570ad53eee0538fb98a120b827dbc7e11f6b243c3f6415382a60f0a7d9c90f102d3ec648887ee9f5f14dc04d4fad84ba20c63f2857191fe20c22b7c56f0a2615c2463c8c9118d3eae2ba85b88ddf15743774fa98e920a241e14fa788e61dac1fc4fa58a7a130a7d1c459042612127d0c7470dce3e7e148868e9f3b190432b422b812608ac0f54f9b858e0ad41e14f99878a10042404f978c8219fa3a6c73f0e99) (ReplayFast.packedGroup 6 0x23a8ccc03d0989465e2c281108cf306e48b546658cca19e438d51958bee1e328c9c58d096d0e3601d838ca31b3ecc2f2918d02f946460d0918f9f6617940c0918d800e217a8c5c5e521a9462601882bb00ed461e0d081b31dae3e9c748518581ba061a8a1c48d2285460e34387a70ddd460629c803d0b5e13128b4d1691ea945fe2ad86870dd545f66e7917b808602928bcd14300ed056e0a6815b078545de32f86810c9945d60219173864a029a128c2510f7d45c602180a6a2df16d4265516d80461dea8b5c0dd022145a618c80a8a2cf0c6417151659fda3dda8b1c2c300f91dae31a84738ed611cc1fb51618aba15647bf8f7721e70c7c7df50af8002029284bc025021d422e27584d6a0ff1a1c26b507985660b141e15077864a3dfa835c0430fc23ed40535019814e000c1704ff79f6a3fb618c8fbe9f573ed47ccc0431f2f0c64053491f86fa43ca48bc02f20f11c460428710922b151c89449118a8e158a487c02f20ed241e2ae90b28f1b15743c648ff8e8641aa47ec199203123ee2ac8ff691f3020c7f648f78e863e5a33fc7430cfd12e625484b8896f12a425b44bb895212ea2dbc7450b6d16e63a285b891eb1d147d5474f8e7e1d3a3cfc7410f3d1e863a087a08f3b1d043ce44cf8956133a264c4ab0991133625584cc870f0dcc1c344cb8956132a479c4551f3123be1be90ae919f015484548c98ab641fa43dc55d212d1fee43d87fa90d321ec434481590f6205244ac90711291ff648387fc90e7241c46747cb90e61f2a424c873109120864398820901321cc40447f790e61fda431c91110c51f0648887c0905f244441748b5919222d2455c8c91155234647788d0919b245c47947c5922e1f12461c9171229226648b88cc81b3247c06c473191861cc2438c8c310e11f0e47f87c2911b23fc446485f921e217a3dfc90f0f7d1cc647e87308e0f23ec383489791f21c1a44ac8f50e0d224e47b87068a23225c2884891912a1442431c8930a21218644c851090bf224428843a790c60e9a42ec861074d1ff642f83a68ff321741d340d98ff203623fdc7fd01b11f163fd80d880171f1400547c18f82002a3e5c7cb00151f1e3e3800a8f871f0c00547bf8f7e002a7dfc54f1f7d457e01984c28c6f020c31b5009810a40220c4c085031106160428184831702140c5418d810a063226dc4af09b5134e25784d287fb0df41fe43fb86fa0fea0c3c085030d160e2588582813b020c04e409f8106027a04bc083012d130625684c081cb0e04072439786f60e5a7cfc7491f3d1a3e3a4868e89b312bc26c44d5895e1352326c4b30c9912fe25684be898b12b426244c3895a130a125c37f0495026e041809a8133020c04c5071895a41c27f9c0831fe53e962568fa4a2bb161430d438d8786056c1c6810ea2b721fc3eb51598be2427288dc55b0a5d17be2f7911aa2af13ac8aac5c30ba9454e25784df20e1427629c909ca2a304dc09f827d1fe1453e41181f8a29b07b42f5904b8ab2412a8a5c5130a3e186a472c8c311c9452632e866d0e35451e29c9145895a168c262513182b244c28a1c49d2269450605c91258a06449289fc04f09561f5c3f7888b00c2018c05280a70996047c230913d84fa44ca89dc7d70fde0184052813303da08d289ac051226944e6246832d06d944de33d869aa25f02b4897513580a60f0a898d131022144ce03180611f8f0f447e350018a72020c0599000a263006403b512f810615040ea802d01311f7e43987dea25344a42b1512d8b6a44ae09985d4a253227c893c7e3011144960b38081859201fe03f800d0101448e25685390b4600fc26051218b8a420a88fc2c304e909ee16083c284e709ec0098272a23b0f5c1ef810ea23717b438d5119800a060288bc50300f1445616583c2a1c344540d590e0a22b385c0cf8eb2a2271f2440f5111870a03fa432c3a710f62192887c3e9152920664888818a21b44340d181af1d65443679081951dd1442e0128114a2130f742525107920a1d327f4c5dd0d423fa434b51058d421a7c324868ea20700c4161827aa0c712b429c84fb0066418a880c4ad0a62130287fd0fd1c2238040cb8e3ca1fb43f40c981ad1db143f678781a11d5943ee3eb87e392221f8a87cc4b10a5d4246256803f09853e9e042909091c70df47d348bf917e238c44150f78bd6186a87ac5010add43ce857861ea1e343c40d58195035e3822878d0f1036e068c6fe50f19c32067c75a43f986fa0fe2877c3830229205e40b80fd121e1ffa876c47d06a541762f5905ca1d7056411a48d9920e2362874c57f0e3523ce4798706a1cf060400282e4a1cb0fa46cd50e3803609d2412c8c9104943860ca8e06a18f187c01380e30f16431a86fc8bb113d43762c28620a1b71dcc86648019222200286cc4fd0add435e07f880391fe200a86ac0d10301434e48288c4a1a3205c487887ca19f2314458c90711610fde1be83f6a19b1e9c3d950cb8bd6187a864c5f10c3d20b6439882ca18f14bc862c6b70d6a1c6a861c47d043d43061eb84a4a17f12b401984f9098542f6042852ea177074430d50b98a6615a285bc133022142d618c8a5ea1671e9c376497f92fe08a44c750b18f4e1eea801c539200542be3b283f6a15b12cc38d50ab8be24172436c91110d942a61ef84a4a14f100412d50a5a10608ea834c50720d1)) (q (ReplayFast.packedGroup 6 0x14fc8e9c78f0d8547462768476a3970c643548551011e40663f487e10f923ed480c51af8482023c7e08fd0a27311dc68a8d19017246bc164913923060cac0a984ed00fd46be23b8165031e3dfc3548325011e1fa43e482e1047e09048e88f36a2f319a48af40ab9c7611dc0b2818f1a2a3464255804f24823d5405c91cb1ee2023c3f487e10fca1f247da8881235e3dfc8bc8f370482477c3df8f7d059244e48f5836d062a02ac76b81b923a547de2c684b8a3d711dc05c8d151a321274116913500ee00bc8e9c4b90b1a3a428bcc30322f146be0b2818f011e1fa43e4847724823d543548325235e0b8479b823f23a30c0c15d9202a39714ec71d84770172474c79b91af1efe477c8e591c91d2102ae027854f05be05dc05551cb82ca063c71d84771efa023c3f388470d5e00cc29d84ad1a2a346407391cb03d202148e886130ee61b0c27c866109461ee426087a323e9477e120804f095605940c781d1037e3a4476b80d123ab1efc91e51af8d520c948d751d3806614ec1818677057647ec26251af82ca063c914508b8cd213dc7d24477a45607547be81cd1d22474c7b8858d235e3ddc6e7804303763b5c06892151efe1abc2ad91d50d0e1ba43758477065e0a3c84551d58d5e12a42a180b306123fd43638f370c9e09048f584b6a3a746bc7bb8dcf245606ec76b81cd1d2203440b292531eaa474c79b82a100860c6412091cd0a0a14348ef80a6a35f153c6e7922b039a3a440dd8ed701a207547be818f235e3dfc35791f71ee216348ea921909720b7443e8fb3231547de25580430072494c7aa8fed0fde1f0411f82411e6e0c3c33b827504f247dc1ec8396a35f153c2558dcf008648ac0e68e9103763b5c0688543242a3dc401c92531eaa46bc3f787c1047e090479b830f0cee09d413c84c507b21cf41cb52538166492e1848feea447474491186c2a48b23247bf5229848248a291ec7e1011d48ae925922b1b9e38ec0b2818f008649240478f7f0fd21f843e48fb5247a3d5418c9244a4a31384261523d8d5e0c0c79b8241247a45fa926c5b50bad492e9258f7f249a3dda927c03f0cee1312926c6af1c7605940c7808f0fc23ed44448fbf062a15742a78dcf00921bac33d84cca497373c71d8165031e492691b92479f6e023a42ec85d11fd414e3339052a4871e3c3de5235895e13ac47d522b9b9e38ec9158f71246a3d549218f7702ca063c04787e11f6a010c90f83191efe491605181ed0b861e9c319524382ca063c920c08f247f3fdc3f052398cae23444495235a46a3ddc0b2818f1b9e023c3f08fb50fd21f2491b8f7f0d5e156c91c8f3704821a1c375923d862a48ee7dc9170a47348d47bb8dcf02ca063c04787e11f6a48dc9058f7ea46f15448ba5235867605940c7808f0fca22043ec87e111123ed43f19230a467144c29086c6a463373c25d80491a26345c2a78fbf064647cc7e98061099a45f41928321054623fc08e885d91b62172917c03d245b19a4913522b9c76488479b824102ca063c8f786af1efe1aa41929229811e3f0417052278b561312912c5710fca023a911c7730c25488601f853b0cee484e27b84c282cb0ba40b28543242600b4056809aa427484c6e7521f8aa246ba90ec81d0a21484e0b281d51efa073474882e924263cdc1758f5501663fbc7b8858d095209040dd8ed701a2150c02192150f963dfc44386af096e486e32786c6a43312a402487cb110e12e2909c1651fea010c0598f55039a3a440dd8ed701a207547be85e50a860ba40c7831924263ddc8e98f710cd648547bf92178d5e1b1a90ac1d51efa154435491d4a3a719dc8e9521389563efc3f788190f820b540c05211a3de483635986b123eb166c2d4871a82cb38ec0b282f305d2345468c8f37241a45e48fa520f8bca06028bcc03101720aec1b4913906de0cac0a99178a41b063c04487e31b9e3cdc6898d1705de3d548f98f7724171a1c15e91fd8cd61a628f9c54f227d059671d91fd23e5054e0b28152a4131fac04452078972222443e52059fa6480612a84baa3fb3dfc0c791fd2401480e018866b04e948067bf855105d2063c17783251eaa47e415d80310cd60da41b78275091a091c19c51ff8cd61b1a8fec55105de0c947aa80b923f147ee13a827300361cf47d68076a3f3373c8358088a3ef14ec33986cb0e6a13128fac2ef1ea9472601985ab2391449e893888aa3e70bcc79b51f18b0a03f28f7c53b0cd21b1a8eed1dd025947b601b8301012d47ae3e58886a35b1e343d391aca3d31e9c317412d81a206740be412b878604ac096802aa3cf3ed405251e5903a1fcc05251e38fde02928f0c0ab23bf3ec41705145807215048a251dda1a2464a8edc24105c1476634384d2a3af21f42f2885ea3ab010c254818f0376073476b8e910bca0344431889b0fde20843e5918b05b6029a8e9c4e11f493f5e2ae8fd6a3a3177c8e7c55d0a5d47363df87d500c5472e2c291c989f213028e3c055005547162e184d2a387128c85851c18fde029a8dfd15b097546f611d813301f946ee0b3807ea37346d417051b7a26a01da8dac849113546ce29e8039013146c609984a3047546be0218fdaa35b14a43745177849245da8d5c5030bb946a646688d6a34f06e48c251a581720b241b651a3864a0b828d0c2470055467e2f2817ea33b168438d519b8366) (q (ReplayFast.packedGroup 6 0x4b2e06e802f2563169c0b08110a0ef153c027907701563c349638ed70be214fc87cd15d097141de0558f0d10fa221c7da87eb25611e160558f0d258e3b5c68a8d19031e02243f087e51f6a22047df878520ee021429f86af0aba3f5c25990f88f0b17c429f864f0cce196c25b85850c321e1438d80e3259316f42c1527da17a49f2963c04f0a9e4b160f78193258702947db8088a17b13ac85e52c1864a02a295bc6af1faf02147eb52b381563c340f681ef21263b5a930c5450aa214bc3578f7ea17b38ec29f80ab1e1a3ddc2a7804f217a13dc7b892b3256e3a4493087ef0fc621fc04484b90326161476b85f1230a037431092bf83164af623888ee944304ec51050bd9eee013c2a78e3b031e02243f08fb5111202942f584cb03da16d485e851d0c6142f6027854f0a7e02ac7868fb51f7e02942f5832503de3dfc76b86af0aba42f295dc4eb1eed4ae60218060a53b4a7404452b781563c342818dcf256b04ec03052b381563c343eb87d50fc63ed4958d06f1d2249860558f0d0bd602940f681ef24c14a9e0e28ed6815702ac9538f7ca3f7461c3f7507f8ab641fa08cc6691f4902ae055811925523cdc8b28f550a864abc6e782a10086018c3eb87d5108221fc7da92b1013e00d401c91fb1d214ac6055811922ca3d542a192af1b9e010c9548f3705d23eee18c82411f7549e6150927900c54abe01680ad01314ab612082eb04b603ac3e152a7815604648b28f55225e373c02192a91e6e0a8495352a98a860c3c01b809ea54f4a9c03192791eed4a9e08c912f1b9e010c95387ed00c54a9e25780ab023245947aa912f1b9e150c041921f0bd63dfc952c6af223545962a180b30612027208cc11902ce4592951c87923254a2640287e68d171a2c26c523f85f2022a8b2c119247e01548b28f76a47f4a8c8b28f77095e4aa28b2c11925464a947aa8e3b22ca0b0c79b82f92511094612880fea2cb38ec08c92a3254a3d549538f3705f2022c3f08fb5247e01548b252ab8b6a16142ec523f82324a8c9528f551c764a9c79b82f9011601f400a923f255323ec7bb51798a7645e2953c0310cd60c6403e801b00aa09d47bb82e925374a6c7df52a581720202951c5030231098604280dd021e098401552a1821e1cf4088529f81164a7643c84baa5371fbc3f1808aa5331acc94bc6b10e354a5608781110e7a0e52949c6c90a5e1dcc2ef8612a52307fc0c3528f8f1e1b22946c4cd062a19ec3755289a47e022a93fc2f323471aa412091a2a4ef17ec8c2525b8bde1c6c359852ea42b1abc3359276a407193c25d5197895a14ec29751878d52218a08cc1191c7649fc7be9197018a02ac51981a11dae02ac0ff9186a32f373c7be92031eee48547b880431a2a34648cb8f3724563dfc91b87ef0fe21f8c43f87d9011612ec922c25500c548ae357855b0d0e135c3758057065a3e6c34f5223852e018a8cbcdcf242a3dc4021866b057a465c34d81330d0e01847bf87d51f6a4a0a90ac53b0cd24a042618f37001a451c92252039b9e485479b925b1efa485479b833b245612b429d86692406130c25f82f31efe003c01e858501161abc74887e70366211c9115215849a4a0490a8f70a50314ec940527f82324a2493f528ba43e1fb402f52898a7e02ac68a8d1924ca17ac30d861f0b3216943c292878e361a0c34b5285804a09d2941c55122e54a0633b9090a4ff38ec08c927f25023d5292bd2571fa54a067bb9273863249cc7df527f9eee49ec79b833b24fa48ae9158f70a4fb14fc33485a3097d49ee33582bd0d4149e67fb87d4a463133423c8fbe823313ac9184113823200440895277a2ee43e293ac2411e6d465e3359196a4e71fbc938c7e324db0bbc0455197a32e3dfc25492551d2200ec055830324ba145c93681110b0a416c0d08ed724df07fc8d3526d8076373c021802501ba09d476b8297034247e692f8062a32f12a492a8e910076373c02180ab0aa20c948fc80a703421fbc76b887f01ba19ce8cb84b8897b14ec3308673097a17bc31086b90a5d49ae2fc871a91af190413f867f0e5a235c44c8656a1f314fc36187950f0a17bc87c871aa4d30c0c15e9267807609d40128110a4cb14fc333865b0bde187c30d8785208d11be23788eea4c71aa442f5261a30a3b5a92fd0fb0111497635783030d8d48c67bb8dcf1c7613dc7b892152462496e7aa925985f23f5492bd0fb011548c619d922b9b9e48ac179808b0fc21f943f188890fb2220491852558366163482d522b8fde1fc43f1922990fe1f64902d2050115485679b9215062a0c647aa8303057a128c1b352158a9e373c024820b22e247e43f787f110fe1f6444684bb097201847e984cb099a1904396811f01ea0f4432b8145102a234a901cdcf228f0bcc045904d8fc211de7da923682cb00fc33b9146815711dc055802d015a05947bb805509de41320b2c4ab015611dc0568ff51e6e150c016809b04820c247aa81cd1d2206ec76b80d103aa3df40418165031e345468c804f06321f2c3e188871182210c7e882e11efe1a8c2ae9203242a3dc42c6919302ce193c03c801d2445485625684c3098214bc33086730b0316042fa871aa40713e48fdd1f71ee147462c680fca3973edc7df5139a0f201da055ce3b08ee05940c780ab1eee015489c8f5523963dfc2ad91d120fd47ae3c4871aa3bf) (ReplayFast.packedGroup 6 0x26405791689a2f094448fc1c103da3e9a3aed009031611c448f40d7a18e3ddc2a7804f26923df42f280ab1e1a07bc2548d131a2e029496a87ef0fe2035406b881910fe218c446817f0eba4c829a5c1610bb94c8625c84bb099613342c586411f954aee281807e9f93094409a803501563f2476b91fb83824c827e4d3451ee2373c7e48f770b8602ac78681ef26923df42f2855909524aec26986871efe15448fd917aa5773f2495d534984a2426409a4fc981563c340f78043095204d41288d131a2e153c8bd87ef0fe2206443f87d9111a018426584cd027242647be85e525aa218c25c817f01ae1d74322858b1f9142662f59098a2f309b41ca44fb89f645e29a3c7a70dd14d161288135006a48b29a1c5ab26014c4e18f80a8a5f70c6416f52bd83164af40c352f7858609da969c5eb0b0a49863c78618a2c3015497d4fdb8aa23f6a09ad261026a3ddc863c055095e4bda323c5410392026209ad26126263dc47488251009e153c32380af1eaa04d428985170a823df48fb887d1f6a222405280a7099607b418f85b5268a3dfa09ad26104a2191c0578f5526263dc474881351efa34668fb8d159fee21f209ad343026a17c412881c9009e191c93080af1eaa45842a793131ee2345480481ed25a6029268ac5f104a207240418d151a32431a9a1c1350be209440e492610c8e02bc7aa93131ee23dfc18f8fbf25a71fbc43f90f8a2c33a449898f710a3e09448b087ef10fe47dc25c8f7d0b0a072430d46478a9e013c9898f711d22094432385130a2e15047be91f710fa3ed444484cb0b6a4d0c7bf92d3268b1e9c31c534384a2191c2a08f7d26263dc47489341a3ee4cfe43e933d9f6a4b4299dc3cb0e9d4b461928fbe8c8f04d41289261005a4c4c7b88e91013207247be91f710fa3ed432387d19fda3d5209ace911dae4c4c7b880ab1e1a344c68b81348c8f0944016931a826b07bc2a7804f01a2478c05287ef0fe21fcc400881910fe223441592d102fa133426585e70bd2191c25c858f119a1c1c45787d10b7204d407d8241070d4ce60069234a66f09043e0532fa65e03f28adc04922b54cce275907ea65f000403053238b0a12e2930c0ab1e1a3a446e793131ee24c8c0088015265e09440418541266617ac930533384a2010c0558f0d1d2204ec9998ed7039240240f69335935245ea999ce9101564c24786533183da45ea991c2510a86373c0558f0d1d224c4c7b89323265f4cac7be532d862a11ec1b6532b8086456e95a915b23ed4ca6238818aa64f0c947ec91a2a64b170c2e953239b9e02ac7868e9104a24c2476b81c92643026498fc09f0612032298ec8c30ef14c6e05793198612026a98bc32523c14c562fd85f922914c4e8458250a6230ba419291a3261f3ec47df530d8dbe23943fa530b808641da984c043256a1f5c3ea88191f6a41da983c1ef22f54c1606683e303154c0e2d1930189be13028f1c4ab009e07bc3e091e2a5ff00e429e85a309ee130297ec28d0c96092a97dc4ef20fd4be62719070a5ef13b447d52f583da4612972c033095a14ec8af84c10cc2483497291f4a22b0adc88a52f382d6055c1e152f18fc641ba958c0dd038a4ac2977c3db072d4bb611f8fd0a5d717ac974c53f0f1e187a973c5b509914b962fd852ea5c7071496dc0dd03154b66297818b0eda0fda96bc78f255717ac30c527d8982130c93ac65d23e90996132802aa4bf069492f92b4a2fb1a3c34c51638d520b8271dc5e70bd2164c455c8ab112d22a62ba86410b26195c46888a8946f15d42dc8593114e22ba3c2c53b2391094651b850304a23ddc25792d684a338ec3c28f7d146e140c0558f0d035a153c0278251005e058496e8f71095602243f0888909964aac82d425181563c3471d87851efa06b404487e11f6a013c9638ed70bee153c05281ed095628dc28187e51102200c0f58e91030e004400c80cd0f7e45f47b8858d232603f4128813322c63cda8bed28124e928de0558f0d1c76373c3c28f7d035a02243f08fb50fce211c3f287d9111228dc96d92d91eee12bc2ac85c311f6134c00c92e303da49f48be52e38b8615642fb818d25c311cc31c52d99c761e147be8dcf01563c340d680890fc23ed444487e50fb21f9c4238d131a2e4b6296fc03d25b94b66021806300c2010c2a780a503e2050496c52dd8a7616ac26052db81563c3402181ad1a26345c03080630272050495d92d98a9e3efc26580a504fa07cc1088865116e16e447a85e10c1d28de0558f0d1c76373c02187851efa06b404487e11f6a1f943ec8fb30186344c68b8ed703ce17940f792c702fe05f40518f7701aa116c2e18a370b7622dc0308063028209f443252d780aa23ea96ac5e503de47940be52cf8592031a953c15f2269058e0b18151078542f643288b6a1573ec40544785815614fc3c2818f1c763c340d28e91032642ac76b47859c7602243f08fb50f0a3ddc25790bd25aa3a4495392cf0a7e12bc2f580a524c2005c47d52d581121f847d98fb51eee12bc96792d4a54b12bc95252d58a7e12bc0558f0d0bd641dc76b85590b860214318926125a707b405252b3843a20ac3f952a781563c340f792a7256545ae0b0916aa02300bc80852d1827a086c1e280faa59f010447d52cd80b20f0a93ec5510d0e3dfa83bc1ef20d341a405247859c7649f47b8878520ed)))) (q (q (ReplayFast.packedGroup 6 0x3efa9cfc4a9273e308c60f8e9307da1f8c43f8089011612ec25c82e90c9e181436386a310c54e7e02484a9273e1f8c43f8089011612e407a80ef00c21f043ea82cf27433ed47df539f8952495468f8d1b00921f5c445806100c6133409f889901ea03a490c8241227d4dee9bd85a70df638449c5c1d121ed1bee07385fd0df61f8c43f8089011612ec0c7864f05d2169c84c46fb809212a43eb888b00c2018c26684cb023e0f440a28743101a0fb445383770df60de4382859324314dee254938b184637c460f83ed0fc621fc044937b01154e7629486c687db01243eb888b113e018403184cd0996244408f83d1028a09fc405881110760a9c179824101161f841f687bf0afa03629cdc0630c9e4e6633d9393852e1a629c5c04909524e2c43f84bb09721cb42c28589272238449c98e01272f06fc9cac5f10c354e4e5f58be70c9e03443e08241048a387c32b925d119638fc47885e9230d4e462c287e30112022c0c780f501de186c03087c10bbe1f6416b8890a717012425487d71116018403184cd099604fc09b827f2716226407a80e90972486443e888704821fac153808b106a0b5c19a938f90be4e362bd85b8a71738449c4c4a32485226613f84a90112416c3f2858f01da22048ea84bb054e3e7441bc899106d4e1e8e18e3ea6f712ec25c82e9031e4dce327858521331b1c294861a907b4dcc41e80ab26f613dc7b790991ea14cc601a81db013d4266024854709564e1c95a8e8d006a42647b9863b21be227c44e88bb1f6a4cc442f86a306121b2404f8773031e1842998c5df0bca3b4c0e0933123094e1e2a38d0b1a0e1f6445090df1ee64e162f583090f1e186436493838b32169494c519d8d661ac42d8919ca70317dc9bfc1c123094dee055883d09ee3dbc71b854726f63dcc9bed36b1286437a9bdc04924be3a349bcc5a725ad4dae0d68088a6a73df42b051e98be2062a7f8cf5326ae3c2a41ec83d09ee3c247f88f50a3cf05a40aa83c29fe302cc25187bb0f4e1eac184836f06d60a1c19c4d0983aa4592682c55d23d1231e8f387d4907b4dcc9b5883d118e13dc71b48c78156152c27b8f5126f23b4c06e88c71e1205746828d0b1a12341c7f8808b05d20bcc799866b0d9a1b1c01d92690ec21ac49509352a6f33c240ae8d051a123d4407393790fc60fb444f8910a6f30224045818f03420bcc7b98f330b4e4dde335926887db01243f487e10fca1f2444487d9099613347e983ed00c14dd611f87c0a52f1b343638761252d0fb608f827f07a20514405881111aa409c41d83ed054e0bcc12082df05ca1b5c355867ea52317dc948483d907a4dce27b8dcaa6e3204c139536f857a0c0c1b751d585e609048ea536d8f861f9241ec83d26d713dc7b7483d8156152c27b8e8d1c6e341c6848d0b1a0a20f476988c71fe2022404581b305d23dcc93285f10d9a1b1c30d87350b324a62463cd051a12063c7f88088907b341468480490956066406880890fc21f943f18fb311121efc3ec889f09960904121806100c6158408f913307a20fb4153918b107a231c31e53698f1e187c29486c29fe301243f087e51f6a22243ec9171014a132c030806306420c8c09183d11fe14d9e25181ff04714d96251836ea6c7479c44e53618c764d7e0f7935d8a964d542b0535b8fee22929acd3051db14d5e0598ffea6ab22747da917aa63f03448f1530583de029286fc63b0ac13df63ef88a49eef1f143fc4f7185e639da4d5c2f313553d56024925e9e6f090412e4f0d911a228276bd0df0c293a464a1808a9b9f1794431498fa17a16e215fcfb5109502ae7b88dcf218e02aa125c12f0056062c325828d08e2092c1e1815f057d09467da8f7e81af006403e40ab84a2150c0558e911ee2373c7bb854f009e4c7c79b8241131e12ac128802d01ae063c04c809f015e0ba40528f550fde0c6442087c105be03340ba83e31dae1f462fb818a81573dc46e7825101ae063c01680ab1e1a06a47be8541013202bc7aa809f05d23ddc3e887ef1082064476b85f1009e12ac18c92a926091f467b88dcf04a2035c0c7802d01563c340d48f7d0a82026405787d0a60b3cdc12082df260a1f029a9c59d0e353dc612885431ee14d4635786eca63f094406b818f25513dc602e80d7031e09440558f71006a4c7c7fd522d8fee226a87cc54f22f6419425d4f7181563c34748813b26a221fc0558f0d01ae064476b81a91efa17c49168f71031e43e29a8c0430fae01828bcc73b22f148b6128803926a248b4748535181ae063c0558f0d032206a476b91591ef94d3e2a18ffaa69b12ec442888710661f7c12e93498006018a90ed21d0301445e0b091168d97193c3b986ca87f31d941fc4fdf9fbe09729a2c29706d14c863279216a30f15348c351698b6a459e2c285d6a16f17d42f991489f9317d42974f7f809e153c0524135897204d40304d178bc617842658061023e4c8206bc0d70a8609424c7c0ab1e1a07bc68b8ed681af4d147b88fc92692035c7be41358b0a42da06bc13501ae3b5c9a691690fde22ec1288035038202640578f55013e03740558f0d0bee46140c5820707c6459c28786a30d523dfc7eb816112d2044408785850c1e0864860898ea2cf21041749166a69b037412881c10aa2153c7bf8f77095e17dc7eb918503161adc10383f6a2d3345c12880350382) (q (ReplayFast.packedGroup 6 0x4b446e948938602027a37dcdbf17522eb49c242d7815637342a38d6f0df6374416b937d1b490b5e055854709520b5c44088a1110e1fac43e808b0112158417482f30c0636cc42f86a323fd0b5e05591f71b0605748fb8d830972161425d864f0a8e12a444986a905ae0bcc6d99269031e236e0448fb725a1224e25c85870b1612ec327854717562e9c2548dd3009e497490b8db305d2194404582d70fc21ab47da888911263efc26688db064219fa37dcd6f2712369437d88870fd641bc0448d83112f063c82e4895a4c214a48e9483b8b064a5a407c6af23a50fb602780a485af022c3f087e310be227c2ff856082f30b5c2a584a902f23d4c1f6880f1ef2437c44f889d10fe12ec8fb864f1d1e00d418486c7013e1a8c0e0885f0bca3b52407cd0f1a224e121f6cf5309523c2c7f88e8f1a123de48fb858d10fa220c423830922ca063c0dd8ed50bca217c30983a18d461dcc364417982f2012425483a107da336c66f8e5b1ead180630088fe87db01241f6887d110e22047da87df11420184398c561042245ea1f6c049095212ec25c864f0e5a0fb486f889f113a228444487d9099a132c03080630e8604e430088ff230e215c1bb83790f81180646e88b511e90fb60248d1b1a3e0c2490b8f8107da4ad47498035013e07049ac8ed90fde1fc48c3888d1c7619f426643ed80921f543ec8fb51112228426693a312210e860bc804907423d5c300887d110e220443f8fb511121f7c45083ed099a132c0308063122204dc13f93a32351180625484bb097247dc2c3932907d90e860bc804909520e84442887d110e220443f87c911121f7c45084cd09960184031856112221d0c2da8133023e0f4413f880f07da46a42c686a90cfa1b5c42f85e30af618042dc88b3066a22d441d8901054e415c120921905c20de407582550e62225a407cf0f26ae02cc7fa91651d263ce40dd85d704823b642c280d124310e8602484a9097612e4327872d11f247dc2c383ed101e1f543ec888911421334265856112221d0c32085ff10be461c35686f311d622c444a83a111e94ca6024880f0faa1f647da888911423efc05284cd09962444190832525af048c8d4480f8e5a0124030806307a24b5c44e8561122217fc43191870d561ab437988eb11da203c0a283a50742224a96bcfb511123efc05284cd09960c84192812311ee22b40a248f99e1e4d5c05983091fea459474992171e7206ec7c082411db203443e087c5864a1fbc7df4705806e23e20bcc7050df60124254888510fa221c44087c911121f7c45084cd09964ad40308063122204e40a0827f23521aa436b88910af616e445988af10760a9c12087bf05ce0de40bc87c4a3531bcc47588d991b222c433f87030b71433e121828505c11c163828cdd19c23bf40ea926526d11c1625487050bfa012443e8887110222243ef88a1099a132c03080630ac219ec2da811f02660a5c8d486a9219d46a634c85d72352459464492d3990a49928d4c1d50c2e3c4435783090d91433e42f857b0c7a433c2dc5099866a23d2382c4b90b0a12ec3278705213212a48c385df24c1426618492171a123c425f5c7c117cf0904122c245048620da382c64f00921f5c4458063273213321e3d37504e90b5e16b854b078e12a45f38beb1c7201243828e3d1cb7437c44f889d114221fc44487d9097612e426680630e5a161c320885710c6461c3568d17a35223fa42bc0491a2d1c160248705256a4de46f847058fae21fc37dd2d309710f1e9be86fb1ef20f1c74785a725ae3de21e3c4a9027641bc0d2925f0fca416c00080470fb2200c440858f01f6019425d83c704ae0e1c153883b10ad1bee9be820b0092497c37d8e930e0a1f8c43f8089011612ec0c790fd05d2193c04280dd0d8e1484293852925b2226699491848df701242fe86fb0b4e1c143f1887f0112022c25d818f05d2193c84c4837854e20dc32b47058092497c25487d71116227c03084cb0ac204e410a808920b61f9451b88810e5a12ea37dd25f0df61f8c43f80890972063c0c98585272a396a37dc4a90fae227c0308561042a4b4c82d42d78952152c16b8f531c561bec7ab925507da1f8c43f8089011612ec25c82e90c9e181490b91871eb11bee02484a90df63a049bd804919c233743eb888b1fa601842668297027e19ec44c818f24ca1a6216bc54b05ae38e478587051d1e05749c38f79273e227c3f1887f0112022c25d84b9031e0bcc327858524d23cd29cfc4a90ac2128c3dd87a71ef61aa491b87ef10fe218c9c8c5ff09714e1e0e8905ca6f721fc9c884b88e0b12a492a93891ef10b5e9bd804909524e7c07382d717ce2fac7088e3d07da21fc25d84b90e5a161c382889d114222243ec84cd099601840318641023e0f440a2880b11aa23c447f85e3230d1c162b085ff230e4e1a1f6c0490fae222c0308063099a132c08f83d1028a09fc4058811066a20ec47a85b9054e15f4120921885af039c02484a907da1f8c43f8089011612ec25c818f05e6193c2c2872d0e0a068430485870c0a1584431889d0d560b5c44486570f82132c465837902420362382cf0f1e72057493443ed809212a43eb888b00c2018c26684cb023e0f440a2874310160fb419a87050b714e7e024939f1c2237c471e91f710fa22047da88891142133448884a30f761e9c71f93a38dae) (ReplayFast.packedGroup 6 0x108c43787e6a95b090412d54ab8a0e0292a54d04d0111043639e810d2079529e17989469fe3021404181e11fe207a2a52c7990d91490617792409fe30414295851b07b6075c1cb8ff10e7a18624a9c95512a600aaa35c0b128d541660179058a9471eac1018634a22717941f4946322264d62a50c1ad0119527e1a883cd06a543b617b90eca93b077c185549b8392027aa4cc2411fa149c6938889e81ab035408e817c808f011402354979f6a3e5aa4ac1c11ff50d5617b8354a923487c18f9490a9273e5c9f0cfb527c1524615f8350861700dc18550c58e364314259883ca91f1e4c0ef85412195523629b80b51ffd522e31d856486170c2c04f548988fa08827e1c1a91f854d663549358a90f0f8416647f987b60e4a3e6c7f90e5e1f328e2c559238952162e1941ca37702e48dd548380aa01eaa40d33d113951fe1f486a9231d51f60998220a82b45c413e8043014a018408e8461282951ee02581f1014951e60b0807ea8ef07b40998236a1c7003487148e78dbe2124473547580aa135aa39c2f324fe3f048cd54718a96010c2b18f7d00c551be4888f7d1fa505fe2f281ef02fd51b6179808aa8d700b47d751739f6a45ca844c497211151a628580070a1a518c1f49467903e51963e482e4a8c70fa40d18180a8c315040e49406a8bf07bc10f8829104e20647da80a90146141c000817c81c303840fd8186a8bb0f641c9545b835e430aa2cc38f04e1515e0e7849b08a119d633a86630e35515619293e8a73b145c9ce438d80760e3c13b802506fe091c1c6446588ca1e820f9c1f322f54ea62a793a88ad714d42b5512d8fca1f643f0888900921534030912d0995514e2da85d4a12314c484854518a92158aa27c6a724715136490879ea89719ac2a1830f242d4a360278fb511124a3405354498a860c4404e435588fa0d52a23c537016e1c12a1bc553286d51162f2819702f9510e27b85a327e94ea64448fb5009e4ea405285b52775491602192450715433e86788f6a88314cc2b345698aa613942b4543f809213328aec18f22b950f63ef8064a86b50d42a78ea0a87719ac36254398a62137426054378a6e13a405885689183184490488c0a86b152c752854509ca23e247dc4af09be23eaa19c881096d50c625788faa85f124c1b3542d8f221b127f2cfe5011950ae2f592618a7e4982a14c4e125013b568638e9c8b2f0f2476a439f824623d20a5c6070e52165a0a1c14b073e050a345c0590d154b3602b92cca84f14f4260539583924e52a12c07107c205b2a11c5b50266175aa10c5c309d6174aa0fc04324bd3fa62ee85d302523fa435083ab00e205b2a0ec5eb0ab218baa0dc2f501155066021854b0fc21f947da87d9282f029c052806300c20474230827d282b0f4481244c580721312a09c0430a964d4e9a98060a82301240304047808e409a885c03b221609e2a07c2a7207e1d3aa06c5750b25446e257911a8fa70a743e9540b832602228ecc55b23b1502612a82570849501e0168098a80b15542b454038a9250063788562a7ff07bc0bd53fd8a9e4ea29fdc54b0ac14fe60d88088a7ef0bf404753f58a7212fa9f9c7230e9d2d062a081df013d2b765a093f315b2100456e53f3968210142058b36a7e30c0c68848c78086231c03153db81a24f6c0c053e38d0e0cbc3754b4195b62cd420a8b40969330641c28cac968b0df41bd93e2967f4fc45a48b3f08022d129f8d3f11682103459b53f1880e105c59a53efa37e01829f6c1d10b5e00f408b53eb8a96029a9f4c54b1353010c4d480a6a7cf075c9f2c7930c394f8e0eb849b0f26112a9f0c89d0ac54f7e1ea80f70f9d4f7632d85eea7b720743f3808ea7b3010c05153d7868209f480253d58a9602a29e9c54b0ac54e169c28562a6771c9499d53d190ce244a9e7c5030bb54f3683384b8a7971d243a386e8a793010c03153c78076043a9e2c0db021d41968328fbea78744d403e53c18022003409853bfa18e03029dec5570acd04960218124a77707b431853b9a15e05f27f2cfe50c1d4ede86f889f276b21fc8fb53b38fca220425c85850c39188e02784cc8c3b187428b8622a6130644984531b805a4c6a9d8c1df060a02729d7cfb302f54eb60088098a75706fc80453a9809e132a9d3c5f703fe18c29d2d18b01fe1034309412d8bca04b294ac821118122fe25c88bf0c1d44e60ac802f091a125c24e9295226a036c89c513d928615921c5c04322e20294031806108c2047419e913c82bf057c1c5810ea27302e489c53a38fd2022a9cfc1b301114e6602484caa70b257425c537b83420222985c13b0322034407e87ff1f6a3ecc9855379801a00642f881c90316402404f861f08e210cc477531b8a864c6a366c7210e991b1636285190d991d8e2fb8188851700ac840828b07851d863b087630a5d4b7601e84df25b94dd6231879ca6b30c6c1715329895a14e429752698a82075430d51cf8ea61e723e7c7230f9e051282ec4431f593fc639b8fac9dab03dc0a24e5b8a96158c9ad80a69a231abc3644bab816e027247cc5350acd20f62f591ce8df70a6c08f91a885af3c344884179815620f40bc8dcd1b7e0b5c37d8dd11b7e23e45d54bad8d461b2247cc881114221f47da854721be369425187bb0f4e23e25d5d1f71b064d5c6d2863b0976193c2a38561113a3ed4184921711f3))) (q (ReplayFast.packedGroup 6 0x4dac3e0818f034206dc65184ab18d6348c6a5808501ba06141798cd5071e46840ad93c6a8d74e7c61f92fb26030bcc66a52fb85760bd4691838f0cee09ca86bc1a1036e06b46358d23194603741c78159278d233e04e8bff06ea0ddc46786a32a6a0b92467c41f21ae1f8497d809d17fe0de41bb853b1a6e12a4a9987bf1a96010c4678bc8a5f71fa441986c70c9e46dc8ff8cd4a36f0ddc1b9825e9f5f418c0198d5f1f5e13028aec09d17fe45743f487c9231f0bbc97d515d813a2ffc17790d7813a022c5ff4faf86f20dcc2c285ab187e4e7c40fc1b321ae1f92285c4b922ba022220ec4a920b5027620f809d187e00d4a71809d187e3ebc67e837506e6063c0e681d90382076c6518d2318d6357c23e817f103e21c4176841c868313e4940409d813a355c2a5837906ea0d040c7946b0a16357c0e481d518d6328c0f791e502f5142ea358341031e02746ab854b1f5e107c1bc837506e6002c69b853d1fde142c01c8bc9019246dc0dd850d095631ac6a5918f0ffe03fc2c293008a17002c69b8fef06f20ddc28580ad1a96328c255952e80170de41bb84a92a722014005450b86f20ddc1b9853d1fde53cc0568585194603fc31d87ff10061efc45e850b0c1d51ae0218bc9100f013c8638d4a8683107c1a0804317921f6e01694e2868302746ab841f0c6e34dc254854b1f5e33f41bc83770f861fc47cb409d9f5e33f420f837906ee51ac29b8bc900860d0431b809d013e34dc05a80370952328c66a87bf02760a843ea805e8683107ca358bc900863ebc67e837906ea0dcc0c791b7095214142558d371a9600e47f79439016a161465180ff261604ec40387ff100a31ac4388fb50fb6071c053805f1a460d0419e841c9f5f107ca968d5728d602dc29b8bc91f5e3fbc04e8043006a34dc61f84a9236d54b6a96804326362f22a96c54b083e0de41bb9537179202bc0168fef0136025c69b8541031e12a46af87bf0ffe54e4a968c3eaa730de41b9858d01fd54de20f9537187e54e40c791b7095234dc7f780b3194604ec8d288050fb60182a9dc63b0c1d46de1bc83770f7e1f0c3ff881b236d54e6a9b8c3f0a96107c1bc83770c6e34dc25487bf0f821f5495a8ca3016644ea31bc0390c6d54de2a5841f06f20ddc01a952d013e18dc04b85411a6e02cc6af84a9194654be3df889d21bd54b61bc818f039a076c0e08ca31abe4e8e96a8c6aa36f0dd40c791a5194607540dd952ca34b0de41b9813b01f5107ea978cfd083e2f2402191a506122ffa8d2c2e906f20dd41bb808b0fd21f843e487bf0a1a0b92849c1c52125107ea978cfd083e0c0c66a441faa5e33f498d8bff05d24e8ca978cfd236e357c29f931b17fe54dc69182e906ea0ddc1b988330f9221c412f82e505be193c351831506ea0dcc3618773083e108c23d81ab234a328a8afc4e322bd54dea97830719f954d63e493a2a36f54bc67e931b17fe2dec1b8830319aa54d40c781b7035a06cc0d08d23194630fc63580b9092e056401780dd0466057c0c281fb20f246daa9ad52f19fa4c6c5ff82e906ea0ddc1b9808f0fd21f8c41987c910e2227c12d8297060e348c20e82e505be11ec284831506da02f405c8d5721be328aa99c04f09560de41bb94b8aa63013ca5c552f86320ba497d87c90fea3efc6a5952f0086431c5e4552f85d24bec3e487f510860de41bb8f970a0a1f0aa96cc6b2316357a97dc37506ee4beaa95c37906ee3ed43df8505014954a62a3943eaa4f154ca3a41bd8be2072c3104185837a0fc40fe8184aa4b07fc2fb81bd030d548e188809aaa4314cc2b450a3805e428a8cdc8792335547e347869aaa3b152c7da92c0aa37522c4a194a0aa333f6c0018fd0aa2f156429755158ae2210aa89c31522e1544629a856caa1f43ec032550d808644eaa85c103005554260209234aa0f16149e655058b8613ac8ec532fa30a11c496c50ad91e2244c3bd507d896242b2404c63b0b1a04ec0d4907d0fbe2024997509589ee4252a81c04925695406150946ea9ff52c43ea509189e642429a2c315268942463389090a9fb13840bc5227807a489aa7dc5f724dd53e63349442a9ef14ec26f94f58cd212fa927c53b249d53ce01984e309814c0e29c9302a6ab152c9aa90dea9e321f444388811f6a1f7c45080a700c60d0c2b153958a824e527efcfdf0975539615082eb00865392a77d1f7028953b601c85a3284d53ae0c4818d01ba07aaa74c4f120e1539e2a590dea9cb018c7ddc7d51f6a1f5c4208fbaa173197438d446f817642e2219c43308dd538e2a1809ea43b0fa4354921ca9c303740c251a1895e01648d054df81663fd2a6ec1b303623742a6dc5c50c6153663ab877a8e5f1cbc1c454d7810a020c87fd0f121fd4bbe39e810b25dd3fc60828ff0a9ab0a1436b88f6a9a70f4c3a754d187a6415aa55c45f2955441e8838918a99f047c0a254cd91da1bcaa65c71f0e9d532639583888047008c3bc54c787ae531639b8394a98704140f054c1857609d249dc319127552fe2a58125824a0222a5ec19728bd44667f38fb305c60b7c2879118a157154485591a2a977022c418c83104bd52e69b6808aa96f1e4c30f51f9808647e2a5ac3d90e7609ac1cc54b38c9e4a72a55c75b0f3d0136a55817c8097012c02687fca4771f847da87e90f9248eaa58c54f251952be0cf83e9011e) (q (ReplayFast.packedGroup 6 0x463c67345058176428a26ec4e90a0a16c444884dd22c2317a26ec505112216c440f84dd0a1b458461544dd8a0a22442d8850d09ba30fe254804100aa11bc0d68c929123152c254837906ee013c44844dd8b6200bc26e808702c2277e80892cf00f114362d8850509ba05642868041009e428c05c8c3f1fce463c4ef4c3f805e01f43f089df247e41fc1618cc093bf41fc673450d8a9612a41bc83770f7e1f0c3f087f10a1a022a467c54b09520de41bb8043112116c6282854b09520de41bb85b111231efc237887d113a12e430485608b631374020804f008650c45d9450d814e02940f691a70bbe0b4c448450589d2207c6188c6301ba14140db81ad1a26549464d450589ba12a42378041009e41fc69f44e983424dec82f84e889bb137446781ad036e06840d9818f09520de41bb850d13be12e42c2860927f6227c3e0804f0b6214145bdc02f22d5277e1bc837710fa1efc02785b10a0a03742768d0d2a4a324a286c4dd119e06b40db81a10366063c64d8c3118c6344c0ac802f01ba14340878585071e4f341798cc6919f06840d9818f09520de41bb88cf0f7e1f843ea887d113a022c25c84bb0c124fec6188c631776037409a80630076095466348cf809e010c2758bb289bb12a426e846f0112207c02187e10fc62eec5c28fb3113e152c86f84e9100f2e44a7d8b8a89bb137433cc67926d61f8c44f94e709da34fa33cc4a920b6022440f85850fc23ecc27485050b6214342768c928b6313b4615450d805e056433c450589da317a274c37906ea483a26ec4a9009e11be1bc837726da02221f6d01b0dd10e3601894c0849721f425d409d871a355c1f68d37095202745ff837906ee092c04487e10f7e013c6a5855300862f2427487e90f9215ac05e918f19f9092e04e8bff07da34dc254838d1aae0de41bb818f0a0a30fc12587bf0fc211bc635850d03fe328c9b581ab1abe1374691450d8a0a30fc2378c6b031e3e9a237c09d17fe0fb469b84a906f20ddc1c68d570a0a30fc12587bf0fc2063c9bd819f1abe348c20fc5330f32432a125c18f013a2ffc5bd83710082013c0218d4b1792154c2749527005e107c6af824b18d6064c2378ca28497135401784af010a03742f8824b201114160c7809d17fe0e346ab81b3036206646af8d2318d6137629984bd8be252da20fcb7b06e2063c0d081b7035a31ac6918ca301ba061405d815902be44d403c43ed87da2f241c68d5709ea14c404e8faf17fd0fb61c68d57013a2ffc1bc837706e6010c1f68d5f083e30fc9cf81b30fc21f943df8803095603ec07f8d4b0266161426e85dc883f02745ff83ed1abe010c1c68d570a620de41bb803d097a328c9b587e1083e1efa25ec03d013a2ffc1f68d5f00860e346ab853106f20ddc25e85050a9e1efc6a587e12872137404485a10b62130c0d0880718d617d493744bd807a0fb46af809d17fe010c1c68d570a620de41ba8377097a1f843df952b0a1a12ac0f68d4b287213742d085b10986201c8c88c6b037249da403cb7b06e242e225ec09d17fe0fb46af8089034206dc6358d2301ba549220fc4ab2686352a1f6c38d1aae0fb4a748c3e87db02745ff841f194617ac1f6441f834a469440287e720dd0fb604e8bff071a355c84e818f03ae348c2d184f122464fd466a864f05fa48948db438d813a2ffc8ae8cfd071a357c25e8ca3100e34dc2a583ed187e233c7da841f06f20ddc1b990630b462f2402191710f7e0c542558d4b09be448c9fa89df296a1cec1b384970735233e3f08089031e06648ac8c6a900f02745ff83ed187e0e346af88070fc221f49fc80890972348c0c790d6900f457467e84bd194612a41bc83770f7e010c84444bd813a2ffc1f68c3f071a357c1bc837720de06943f087e5100646945e490631a6e12a440387be87db0e346af809d17fe0fb43f0887d119e31ac25e940b194512f64678c6b16f60dc40e890eb1a6e12b48c085af20e2400c8a5852b097943ae044819f1a4612e486bc58527c942268a08bc8919f07142f885a70a7e186a1f6c38d1abe152c7da88cf1a6e41c48448c6b038a17c48c281ed07da137c6a55089871a357c4678d370b5e14e47da854b21122f24983938b194542264678d37071a357c1bc837725f2352c255804f0f7d233e1c68d5f22ba33f404e8bff06f20ddc25487bf00862f2446790d718d6064c0cf8ca31a4602e40ac9088a1af063c96548cf86f20ddc25487bf00862f24017838d1abe233c9588c6a919f3ecc1c68d5f22ba33f41bc837502f607b40f78ca301720744875438d919e02745ff9301013a2ffc1c68d37103e30fc254915d19fa0de41bb803b23421f043df87d70fc221f4044937b031e31ac86b80dd026a2f228d0c041009e010c6a58bc9057613b4808481f86f20dcc9cf858d103d262601d94588ccb4a8c9cf438d813a2ffc1bc83730cca33541c68c3f273e06cc3f2880301fe16149274665919e02741798bfe871b233c04e8bff071a0bd4691438d8a9646843f7841f013a2ffc8ae8cfd119e4bec5e48043014a07b41bc838d031e073c0e193a319450e361c7837906ee0dcc1c6808913124db21c6c38f16f60dc40d081ad18d6328c06e918529c206149e3876f0bf205340ad8665055a0e328d0c8cf22ba33f404e8bff083e2dec1bc837106ee1f8c9cf8c3f007a51ac5e480430112) (ReplayFast.packedGroup 6 0x3eee9b5894329153ebe17a94ae9f53068ca3f43cd879a4f5a7d3c54f263d357e27b927c9aaf064483b4d4b832e4b526a3c54f23c5346e1758fba9a270c948554cfd85da444a67ac54126f133be2a390de999b06649ed4cb18a7e4da23e7c3d50f9d326e17791ae98c715748d64c5f8a0233f205dc0bb21e9315e2f2946282ff065c0bf4009801251a2628c7210e9d057e017815e987f0c0c8ff4c2b8952495206cc37901b11fee1bc87fa830b14040c24c1f8a86548a311c54f0c452f0e2aa88f8975715049d84ba18a6e2eaa5c5c5f32591257601e9342922f07fc8ca4897833a462a403c54126611ad62a0949c821b10e4086456b8876531a274c039284d131629e84c486e71cdc82e42358d6a45da050c5210d91002e05084a906f20ddc403800b05d20c1c04582350fc2010c3df423589d22e82005c0a1001615ac3cc895d0d89002e40380a1046a193c335800b0a7e1e643648529112e010c1b98b988017002c1b98ccc846b201c050800b09520de41bb86c50f322f0c02187bf08de1f843ea887d01160bcc66682bd04e612e4030838f01ea08d2403c4a906f20ddc4038b8b05d2022c3f487e10f921efc027891722c202741bac37506ee302635482e49717201c4ae80a10ad6277e3cc86c492bb193c335837309d232aa403c0a1060e257428c8529100e1e645dd86c50c9e225c0278373218e33021b9c37706e6277a44bc4a906f20ddc3df846f10fa063c86e84b6900f2574357809d0aa2002c2548325100e013c44b495d81420c1c40f800b06ee0dcc4ae864f0cd633344efc2f329752576050890f860e50b2448c8cf0ac5207e29f94a483f702e40c0c49706dd02862748181121e207c48b853f03f6028462880850be20bd49528890922f13a4673490f830207ec00584a906f20ddc67a82fb01161f843df804f0086351c8638bc2919f257425d480786f20ddc3e187f1014d13763f486a928c906060fd80a1001612a41bc8377103e13740c082e90606022c48b88070fd21f843e487bf00862f0c5c5853f010a17c493f92a50139060626e81fb119e14fc48788070cd60bd4a9a8180900f12a41bc8377100e2e6248bc4a906f20ddc5d98cc100860bf4a5c48cf801612a41bc83771786201e021880689bb207c48b82e90606233c04581fb13be137432787e90f9214fc1ba837705ca1a8c8e948cf903e233a48bc91717770b245d3c66b170b140c3504917903e233c0fd891713bf330417a91611123022c04e87e90d521f2444849178a7e07ec487c2fd09ba022c32787e90f92060226ec2fd09ba022a467c00b112f431c6a3489186ea0ddc17a82e4903f07ec254837906ee013c403c7bf0fc2506a2e3c0bd21e907ee050800b1a36315c29f80850be213a466d81fb05d20c0c65885c71a1a4a9404e8679aa6a49fa2e3c1fb05d20ddc25483792a6116c60e292ca83f7002c68d80a118ae17c4042853f09520de41ba837703f63434952809d0d520c9417388430f86010c8638ba683f714fc254837906ee013c3df87c310fa210c901818186ea0ddc36392170d4607ec04e40a1801602840cf8d1b0a7e066444b8234814312a41bc837506ee11bc04487e90fc21f247d9817b0302028428782e6897b14fc25e456b801613a467a450d8be206fc30f44e9a31e3f049364261817a15aa11ac261170a13a411a41bd8f3206f2282d271280513a6254837906ee013c3e188430fe21efc3f0800b187214fc2748c0f0116463c17a92d1182e307c04e879927e113a61798261170a12a41bc837701161fa43f087c90f7e49fc027850d013913763f48833236d0986254837906ee010c3df87e1011609841798c0e84c3098460b84a906f20ddc02187bf0fc2022c3e187f1001630e429f9237013a4fc43cc82f5183d0986254837906ee010c3e18843231d08d68638c2a84670b0c03f4185817a3f3a005c185046a058400584ff005e12a4863823326d606b43f4846f0f9201040278079017a16c2119c235218e002c0c284ff09520de41bb82610f861fc411942618082013c282423389ba4a0c04e4185903e002c11a84dd013a1544254837906ee431c615804f0f8611bc3f8818f036e06b47ed80a503da3022005c235030a431c0058891103e30aa005cc311a7e06cc027800a83f70c94173418583f608d426e809d0aa212a41bc837702c2061469f804f0f8611bc3f8818f036e06b47ed80a51a26326c67781ed092e02e4119418582c213a4631802f010e0dc402a84ed030a277a0fdc235005e021c448816103f6082c0d68c3f0cf2277a0fdc89109d2137404e81fb192653ec62f41fb80aa13b4808829702c200bc03c808706e24b3c05c818518a20b0c18f86f11fd6312a0c2c05509da40442578161005e03740dc92a104c2043c4878395030a201c2e381fb0261201e02a890f122e3ea43a584d8846b08d4403881f1862233c5c2480789ba02742a88d4b17764df44034d4b89ba0274254837906ee352a403c4e9100d08d626e809d09520de41bb82351a97010c3e187f1246d30266048c17183e02fc24b8238846b34dc5d9804f09520de41bb87c30fe21efc3f084dd013a154440f846f26d63f6c0528b85031e2e445d081ed02ba02fc11a4d378a6a154e27285530acd02060b080808a0b14146494d23805e445a67ec0bd1f99137626e85578aae31ae27e88f88b63))))) (q (q (q (ReplayFast.packedGroup 6 0x29aad9c2f31e9556c630182d310bd4d8e9fd81ed26c5214e4298dacab5f010c9ec80632b5b0c5414b8366aae721fcab9886299a336ec668838aa54f00bc03d92a700fd56aeaca8ff906dd56a633d869cab4f193c5c250cf8cf6433a46ec62327fa3dfc7df828511ee474446e432b87860cac1b695a588da1bb2a3cc50328f1568e25d84b90c9e161493355a180aa4b8aacfcfbf198556462a7855d25190cae1959590aa5b0e04a96534b8a064d2aacdc64f2b35567617f9076ab370b245c2559983864612acbc4990f7956561bd837f04e1564e3a4869ea80b13fca024081817a14040405591865a0f0aac7d4e71287250c9b5558d9f7e1b5c31148f58a9e188c9fe92d128f623d2ac5cf9b0d41562627e9180ab0f16148c05585823e28daac1c4fd0d41549e1bd95268e63022c3f1889f0fc23ed42a5873121f5560644487e0a847508c0305005a00a1092abfc49906cd55f637785290d123fe42e28d04aaf7152c44f889d11421f8c7da87d9011245ec10692b8aaf317dc8254127824e05b2abbc1b7033e3ba2abac7730891503e1e9940eaae7181425c557183fe412a638cc6d18e20f0aab7c54f2a0a3772ab6d543015555ae2c2818f20b5475e8eb91f6aad355240445189a286462299ac04326694fc61c793f0aacf10bc0c5524590fe227445084bb1f6a1f64922438b8fae1fbc1c553f1a7e22622ab2cd892336378aab1c5eb275155860e89130a1f7022c87d92b89f830bfc7e0555f8c9e4a7aaaec7470f75556e2a591b6aa93154402187e10fca3ed43ec80a5014e55240305559a59a50c2aabc8f110ea1212aaac31506cd55163cd9544aaa715441929019a032022aaa8d1e70bb5553e875818ca90713bca41466f8cde1cdc139554d8d0e1a7aaa5c1ed046d552608e8461064e44caaa3c6870d3148f61f4819f223248f2aa2c67b0dc9550e05f90d88adb147428a856ca08f169482355418c32187c2c2818f24a954fe6c6858d1bcd4a3e1c7928e8917122ca9ec7ab0f75543e150950f247d54e61c18272a7cb07749f25537836e02aa71dc5e51c7554d62d3861caa67119c216c42d11dd54c62d381d10c3951ae0ae85a728d54cc69988060aa5f12cc124802aaa5b0dec08a53c18b8a4f3a9bcc5c5278146062ee91810d413a467488910a453022c9e687e10fca16149bc48d7913e228491488d6aa572224a94552787ae0f0a938d2710ac5541ea8385dcaa4749c448851dd8bca4772a77c3e926b153a60ae94c7839a043a931c5e50952498aa60c005237152ee2d6839102291b9e3738698a52b52ec94a812ca97717942c6819d0c1d52e63a587470c6552be18d86a9048246e2a52c1cd0479498e8fb926310f9527688a815300fd526e8fb8dff29f637baa3fc8b7102a53baa35c1d1022151a624d90b0915b23fc45694ee8c0301243008062a6f31f6444493788c034e642669411023e1802a31cfd522d31f5c3ea887f111212e48b49398a89f1a94a275459a5de0e5c39b861ca87304bc2ed54278266044aa0dc4a91112215c42f53f58b6a18c29f8c025278d474645a839e9f97162c2c38fcaa01747dc80591d081bf167406f50cf862a1bba47ac8f5205a433a9edc76d07f5235e0248547113e2274450887f11121f6425c84bb287e235c03140df81be2e2a9ebc19b22314ec614b946ea74709243265379a732508ca08536d852e09da862c5bd1a091e2e3c0878b218922ae2ba88ab28194da623e831b05da0d4a9a1c117004a09e2998c0ed0f7d4b6e0e092daa63f0cd42dc53018dc219042bb875924714bee3968f9d9f3a23dc46a88ca8d3b140c34e52f986f60dfc13b52f58ba21862973c50314cd17662ec867b25cd4b8e2819010829f070c0c54131824e0f0a06dc14f01b604c2951c2ed25454a163549284a3a3065c09d80d123a14b2e2f292caa5ab0c6c37052cf800a03fa965c1970c1d4b262a0949aa5630adc344869e85b70b6c44b427b856209ea951c47d032a0fa41a9911910954a8606e81c102214a3e06e81c3278d42ae2fb90aaa50b0c6c36f528388d61292811c61f0c3a16942f748fd8be24b8a137c8fd04de06940d98eb484df23f48118e6084cb09bc132527d84e6204c1b7527780224a1287ed16b0316038c94c50f1810e43c487e526f835606dc790526b8a2e14a43644f0f9e1e06dc0d98e689e1f3c3c0d88e70a4b73c440db8f24a4ab023c43cc879097113760cf83e909ba023a912c2f305ea3cea868d1f721a204b2901c5490a8e37828ffc2f319ad127624e82c706dd478e18389dea337466c8fb51b79d22158a8d7ce6d23ee3c728d6c5490a8e3c7a86ec53f0f3243748d3c307103d458e1209162a34b14fc92d51a18a7e1b0c2948618912b14fc44a40a18a2602828cac54d2731464635790b2a31f0bd46e8518b85e639ea885c38f221609cc8c0c133052e01928bbc37b06fa113a8b5c38106fa062a8aec5492869456677c81a11d5143263c790c8a247140435044bd839612f288bc64f0d89444e0e192f4a1eb03740e1803b071e045a875c5fb24d54376294861ea1af161493050b990922292855c0dd0319428e23388eea1131cec1ca412f8e9604bc1e1507f8e921a6283bc66b26de0af4362843b04e5417e3d88366a0bb14fc947501b8cd650b2801c79129661b127f5c53f0f32075c8654fcd833205ea7e0c38f04e5) (q (ReplayFast.packedGroup 6 0x3ed49e68fc12ab5107e16495a087e33ed44448fc087171aa4aa942b5805e02e4ab0420f81161cc4a0c4181a60e07cc7bb4151823a118481240818fb2562203bc2f500ee171c17480770a6a02040a884a9041e416c94e80890b0a193c3f092170d8a3ed444482b500760af493b95950cde41fc0c085b527fa0e2c27386a08717373491b8f7a856b489491b9362841f14d410582e9031e0ad415e866b287630fc93b9233273a41fc337852d0a4e083c878932f21f90ad60d6818f041e0bcc79c4081856a020403b42c7831e52ca15ac15100ee0ba42448297057a0ad41638535083e14d4174838b279247e43eb87d5031e064c0d6887f1f6a12ec25c864f0b0a485c9ce86c50f2e4d2c06e916b029e46141f881ed025e45ec0c085511ac5122603b815105d214d465a8489083f107c0c781ad2aaa0ba44ef8799234e199c8bb926b0c42167c94c82f3173d12260a88cb505d201dc29a8489253a022432787e120fe485c3628fb5246e47fc3cb80df252d122627e95830c9e12ec43e88871f6a1f7c95c820d22f6151447c441fa53a193c9198c6a87170774107c4fd0b4e06168a5944082a301dc1748151030a02f405d8c89190a0b24280836906de11a4953418582a2083c0c282bd2b89083e0a8807705d20cec0c28da51906321c29a820f031e4a748fc80890c9e0954aa492171e21083e03b81510a6a321c64182e92b8a093433592171e22154419289a9071604cc43f95a2830b550c03b415180ee054405e802f05d20b2405d8501030a317c1b7959313121224249913505e631d20a8c0770a6a083c0c781cf02a20af420f420f8a6a083c0a882bd2a86107a0a8c53505d232d40a8841fa53a0ba4005833b0c9e485c1798da118ee55a477d420f883e14d441d82bd2a86083a801c64f237d20ee20f853505d232d40a8820fa84e083c17980850016368463b883b0c9e12ec43e887f1f6a0e2c91b854f1df63bd435785f7223520ee63b82e9001612a490b86c71df61a8c2a895730715083e179915883034e7441d4151817e060203bc15100ee0ba407384a9200602ac2a5958f041e063c82d929d01121cb432787e10d8a3ed4444947b146e4ff43c795b0841f563c1749373041e02243f28881257e3b6496395b0841f563c10590f1257e21f44408fb511424fec1078f7f2b63431c7bc52bf81ba12ec327939d0d8a4afc8c2537385d212a45dd853f219256c40c9905b26e64a72864c53f219156c61798ebaa0070b2401782e90952400c0c7905b253a161432786c508860584adb8114a0070b2465a802f0952400cad895b320b616140b081112b6f006497155b3835a56caad8c2e913be1e6429f91a70cb6199c8bb926b014214b429386210b3e46941798ccaa0070ba480182e921ba152c1648cb5005e064c0d6934b2b6e21f44408fb511424fec10795b1014956de06e84bb0972193c2c2939d0d8a062c2178116a6970bcc76151318b0a4d2a03bc07702a13f06ac688dc83f70584087407785d20b240fd80ab0a9601dc5dd95c480ef00bc05c815906d201dc18a8041014e1fbc3f1887f011212e40c78585226107ee16482e91f8232d40fd95bc9f830ba480182c905d207ec65a854b0952063c86e94271f82572444f93fb0c12180c25c887d2b6e217aae4c2c9095221fc25c860510c656de16980a72b630104971542785e63be27e0c7ef1f6a21fc44e84b90c124fea65ac66b1f81258694e808923f21f8c12a838a82a3021c65a820b01860ba44b0803b057a5654335943b26de09d483f866f048e09247fc877f0e3617040a8859d0bad258665a89610156021c10580c305d2152ca13929d0112193c3f087e50fc61b147da87d9113e4d14a73878f1ba1509e9b190778a9655ec9bb856092c3021c10580c305d241dc043820b018656c4adb82e90952258494e808920b647e432787e50b0a0a5c36287d906de4ae421f843b284d25860c781ad2b660ba44b055b185d2334480182e9031e06b44b0955585e636ea4b0c7990a7e49ac4b04cd185d2002c2a5957b26fa570c9fd84bb26ee193c04491f913be1f8c12a8cd0a6ef083c933c2152669482610886109a3f4e742fc9052996b56ec05582e9010e32d412682bd1a3e030c6d28c83190e152c1c583692b861f8c18a84b901124fa42c2818f02664dda68fc2bd05d219aca1d923321c64e7468f9209031e02243f093a9246a3732904c03b05d219ac13a82490cde41fcaca815d24ce1674ae34d1f857a00ec17480ab0cd609d4123907f0a965654aaa8d1f031e02243f087e51f6a1f648b89345062a08bc1b34d1f80760ba4335927700160934055946b2b46221c68f9208aaab056caaa848d06dd347e2a584a910fa220443f8fb511420e2c8b893fb2b62347aaaac133046255549f455c78efe1c6aae2c2f31de1570e43e88871f6a1f7c9a24cb5ab7602ac65a936385e636ca65ac00b0a96039c021936309764fbc43e88871f6a1f7c8b880a5279209f4230811d07a20514405902705e632d29b1c00b0a964d8c0c7808923f21f8c12a8cb507154d8e174864f273a002cae182f30086152c65a8f3907161f8c43f808926f612e475d860926c64612ae1c64f1961570614b93c8ab7f0af43358272a8ef4ae42a59477014956f61798ef6ab771264adcc7910f794d169e4934522e156de1798db8ab6b010c9e4854b268a) (ReplayFast.packedGroup 6 0x63c0d281b125a523d6174951281df03a45dd807713520b1c077480f8606462a3bac5470ac110be8a080e885170a2c14783c2874b0af4ac140e9a23603a2077c2f51ee103a6074807701161f9444084bb0c9e0e9407795650a7e0e2c4078de481df0e94074808b0fca220425d864f0fb21f844448fb5279a002c03b84a9010e0cec87d93c901de23d461a8e9d085e14fc9b981510416030c3ba442f81160e2c75286af24ba45fc73d8315048248ea1d2c0e901161f9444084bb0c9e1fa43e4800b00ee0cec24483a5135210bc8cd8bc5178e377c275922b0d420af4926442f874a12249e685852842361a1d2c08b0fca220425d93cd095203bc1d242cf897607f6327914a81df1cb404587e50fb247443f040e981d256ec90440e992c201dc1748087085e03a4061918b01de0bd49b140ef8676010c0fe925f03625712074cc2b00ee03a48c78c2b05d20cec07781fd03620bcc79c82bd0cd64dc4a1d41fd89524622074c2e901d239c429f82e9031e06640d88d9526c617c40fe40e989520cec8c480430a9612a40c78cb10c9e12ec9f7887d01d23ed43df82cf22e110be4b08c2b00ee0ba404382c7085e030c8c5955505d2462c21782c718563344a13442f85d20b1c615849701de0bcc6dd82bd0cd650ec139927721c60d9c9ce8443085e0c540c58d9d033202243f08fb5246a3efc6ef40ef85d212a40219477031e31ac077518b857a19ac93e943a9ce354dc94e41fd857a19ac93b81fc98470d9c606c3ad0e21258603b80871846030c4b08d892412303475193732659303617487992876462a4b0c00b27b24cbca1a854b1ce2563c6068f0f12c14cbe2a582e9265e570c25d95378c9e544e3c786c4a9670bd473453d9858e4f64a1acd7d2b1e362a9ecc2e90a96570c6444e718a9630f4738907712c10b1e8f182c721b9308e00593891846362461a8ea326e625849969536a6e7153c2a894352a0a3a72996cc3505d2002c4b0818f0342397c8c59245857a4f62611d32d265e152c174800b18464fec9b982f524894dce2519476a48b063c749860909464dca611c89f248a1f8c6118c3d036e0222a3bc54b23f2022414b87e106ce3ed4a89544185ea3a4a9ecc66b287609cc93b939d2acd4dce63584b8a48b491444f534b8a7e1b1493582c70c3d4cbe17a8d82a65b125cadc52058a8e158446bc547113e227445087e310fe1f6490288d7097612e4a0d872d0b0e513a95fc7e511024896ad384baa4130bd40555159ab4e4a72077c4b901ea03bc95c915927d1474687d804327920f445f39330a3134a7482d80890fca1f643f0872d008647e495c933104aa04fc12251598fae0b3c3e04c6b808621f44438fb50fbe51da1e6c5e310bd01de1e6807722610f3688d83cc977f1554ab148f5a7920f442a793fd287e3dfc7df8745023e09fc23091d1074d1c461d58338879b002c03b80e7010e45641e680c30e221dd45df8dab1bc606b404593cd253a1fa43f0864f0f923ed44449209060636e4328927f1bca1abcab78c6b28f637749fe918911e948265338a6b09d63f046ee47758e22002c87d808b0fc21f949e68fb511121f6444093c909761cb495f8303060e02ac93790fd244a4cbc90487730eea4cb42a793fd287e047c3208fcaa65b48dc8668f90a413022c3f388470fca22043ec87e111123ed4996854f10ae3dfc9048150a65b0a5c3f488711e8a093ca04932d24754cbe7908f8f027228dc9fe52bf81161f9444084bb0c9e1f649e482970fce211c3f08fb521f64d143628a6706d2141c2a7877309d60c5478d8f8f27b206b4904471180160cec04584890fd21f943f187c91102227c25d864f074a1c442758a6706064afc3578c6aa57f4934a738da124fe36ba926cde724fe36ea388cda92b1e377a1d2c73107490f368ac80770e220f349e64c6baa8e0d5c8bf43cd879a05742c2808b0fc222246358ddd249a4ff28c4c6ad1f950f36105800b01ce43ec04581330fd21f843f293cd0f923ed444487d9110216149e484bb0c9e462405583cd0d8a0c0c953922502a214242a78f45049e53ec17283e91dc54a9e099915682a30f440219171014a09f40a843cda1f604cc9e6808b0fc23ed43f287d9110212ec8c480ab2792161444487e910e2082c005833b0ee6128c2eb85dd0b6a13ac9fe92251f1e06dc1e6855121623e421e6c04322e2029413e8461023a44cc1e69408a453010c8b880a504fa118481352258e86188c6a15189860e073c24b954b2b5d1c461059159001601dc073833b09120e94388518589461ef2388c08b279a16142a589470fc212a4251815d0bba13ac6ef85ff10be1aa48588de08dfb1c440c343a5a79a022c3f2888109761cb43ec87e11f6a152c4a3955b095243ec9e4820f22e20f441d286fd028a204440688ed114e164c2ff86f30da6217a8acc0771351452e2c28894a27314fc9c551378a0e1424873513181161f94440959b097544ae18386c50f2e4a5a88dc4fd178543f604587e50fb24f342c284eb0b8648d4020912b00c143c63688600a04b151c9144c898976193c4874c87902a0512641c58518d705748ab4c5f9222151ca9486010da2506a4d4d3cd0b0a50aa0fec187031607f41fb88ef0d661b0a41dc3152479167e29486208a8b05648c4913889cf193c89b4493a2624f32244c08b0fca220425d87e11112))) (q (ReplayFast.packedGroup 6 0x2a3455187570e5645b44794aa38f262ada225ccdd06fa0dec10c82170f2617ac2258449210a072c1748c1918a6023406887e51006435c07e4a9f99ba0df41bd8a91150e2a7c31d8cf70f262a943ab872b0ef62464482933b154528c663e806d06fa0dec5188a91150e2a7c206863b154a1e3c67b4a3183f62f8c63e81ab00da28c41098ae9183241bc3f08fb5297e3dfc5d190c719d12ba663e806d146218ec71d8cf694630df41bd8a9508022a320fdc06d18fa0df40fd8cdd14623fcc67b863b269e07048878c52946307ec66e83b3075212940368c7d06fa0dec5188cf70c762a545468401153d28c603683b3075207ec2528cdd18fa30640d38405076e0df40e48a31152a2a441098209148d28c603683b3075207ec2528cdd18fa30640d3840503920fa4629440586fa0dec5178a2d080228c20fdc06d18fa0ea41db81fb03be3fcc2a084131832501c6298ba302da064451041fb80da07ec0ec934e83f731f467b863b00da1c3c38c8c1903f6338c2d9858d155907ee63e802106fe0e0425691b3007200ac0e3804118a603442a58d4a80db31f42af806d080a27d40fd80c89593076401a8abf8622538a0fdc37b070200b455f81d903f52afe2a5802d19ee18ec0108c19157e01045608c53158f03446a54ac18bee071c8b54abf983233dc3878719220a420467185b30b1a28224fac55f018d104e2f8916a881f077c3cc831122ed1016036855f0bd6523c5f180cb20c614fc3cc8ce30807186430f84a92ad501b663e855f07520edc1bd8cdd080a18ec67b840f042e084c10c806d0802101c20184130196426c0b68abf01262b02209c5eb06f6418c67184130a821e3c56392f516c1104e4d48be280db33742af837d06f601b458e8ae9018e0ecc1db81c9041101b62f58c7d0042105c1d4837f076e0df41c0878f19a227d4564816d00da019c015440f98fa101431d8cf70bd633741d983a9094a157c1be837b081e2d5c29f878f0c3e2d9420c8412881f31f4202863b19ee33742af8aef0bd60ecc1d484a506f614fc3c7861f16ba103caca8b3695df31f4202863b19ee33741d983a9094a157c1be837b08161024206878f15fa104eaca8b3e880b33741d983a9094a157c1be837b080a2d6c5b1840b08122becaca8b46880b0df41bd840516b210542098af32b2a2d0a202c37b080210142018b3d15de565604980c6ab132e8c3788bca89bb0bd404784dd0fc200147d98c56aae70c1c15e866b2876110c139556f8a7e4a5c3ca86c4aad3199c8d2414f81ba0fcc0a7442190d6108298fc03f2605205e40b812c8b7f06a472245838b7e160a2bdc0490a9a12ac48e808b236e1f843f288890fb254a48ca80610da2047c1e8885f028a15ec98f880a996b32d417a8dcaa7bb199c9ee55678cd645f6358917d04e9559617891daa44f14ec91750978cee14ec9134989871e00ec0248fd300c20a5c0999097131132d615e8cb498130bc43548c088ed717dc3b590aa9c7717ac66843fd8d660ff2604c3e91812210c3e4888110c212ec25c86530ca238eaab1c2f114c1558632d86670b324692167c2cf097145f6123917ca37b09048de47678c5e1d9c6af458381c6160aa2cc3db28b1557e4098366a86750cc3f255558b6a176aaa9c5bd0b65552e18195378f1e50eaa7ac0e3171552ce4508910a8ef0c0c9085445857a5106338943589ee1a829ecc67b27b1509e3c7902505d24d2a9cdc049113e2274450887f11121f6425d939b2a5146863c7853f23424e0c3614121824228daa10c2e92423484495f53d989ee1a6a9b9c04909ee4dc403182970cd21a829b8c4f70faa2224a94867b0cd21a5a9b1c049011624743f08297111254a49a1c67b26594cbe2d19260a65b13dc334869aa63303448ea52d38cd2243a895c53b0cd24afc2cd912aa57f14ec27b94f4a4fb166430c524d860e1e644ef91a724d6199c94c859924c147462a19318a37b03441f487c3108630228c4c2f12311322643e8c88a33704847e54f7782423dda8c7c3e91db9462e06e814ea3130fa460451598cf60a5c34f514b800a0b9a898c3d3054d445e0e091b2a20b12b40199080a1ef1124223879903c5239e35488e722c527464e5825713a130261208c08a1bb0bd41798f32a1a30e1412f483183620e14418808e97ab2f545e983c2a19700c4aca50bb85e22fa2857c5030d3d40ce0cc8ed89f9b40cc0cf81b71cc13ef643f80e89ee3077486e4ed58a7e43da738d089298a1b124a1c94319dd33462d39260986b03447e64bc7a27a022a5dfd593220914061c7850090a7214c0d681931b39258663a81ad199d23d629f90ba8a0300ec280450b8a662efc3f0887d0a15160e2cc8582857309cc93b9566855b0ae415683c28ad307bc85794448a0312ec25c864f0b0a4d0a217d27702690b1e215818c84c347dc44188050b1a434406881ed237903be3c790ca81d3445c25d407781d20b2403b8535017a14042b482611f7a03bc174955f0d4103be1b492330cb63e7c34f407781d201dc21780ef22620b1c16488f5034a456247ac2c9174e30aca1342c785920b1c7518e6f035a4dac94e87e10c9e2224281869b0cf6188c76a42c7858e19ac48794b32b1e5102163d5bb058e563c73e82fd1d250b1e73282fd1cd103be21780e901de0b2416392bf01150b1e16482c70a06564c47a864f253a) (q (ReplayFast.packedGroup 6 0x2274a73487b90f62b6259fc5f722d52c763c88d1090f741bc3f08fb510f61abc2ae906f0fc23ed42a580a9062a42ca43dc54b01523dfc5ad83251a9911263c884488ddf01b4338895d15b20df41c0887b082617c40e5818d03da1bbc58e932f17da34e4683854b064a1aa417a9018963b2d1c59f8b1c96b7152ca8480a4967f152c03b8c01064a02a459f8b59a18e2dfa5a3cf7f0fde21fc5a34b1d97e2343c6a68a8d85ea0e2a377c38106fa17c40c681ed0826063c042853f0d5e2a342ae8fd72652129c58e86ef0d5e52c443e8b47a1ae12e2377c6ef17e12c765f68d2704a241ba43dcad9076a0ecc1d483b7041221ec5ea4a2187660ed41db83a917aa069407380c302da28845c64aab86062aaa43dd06f0fc6227c3f088891f6a0ed41d983a9076e4f4c2f5887b209631c4ac68c6095b32b6458e837d11fa2db41d983b5076e0ea45ea855f06e2179c0618b8d041e41dc1748b46963b14fc1be838117a2301c2a58085082617c40c781cb031a30840f682f5011a1f847da8f7f015230b419292a51881094612887e095b32c745ac8ad92b1e2f146988785187519de1bf837b0cee09e256cc54b06fa2dfc5e98bd117fa2fb404294e7220a22740208fb515b12d661be854b00ee2dfc5e98bd117fa0214a73867d113a2fc47da804f15b32b640524b1d8abe01740618b5905d22c743988bfc96b32c745fe9077168f2bbc0444b1d86fa563c9aa8bd317a22b660f690aa92bb19c403683092636257456c8b1d26120c2498d8ad90276150c5a38855008651549f7932118d92d1e404813b0a964cd40f68b46963b2d6c5ac94e3163a2d7461d8855180d2d7640381c118d12c765ad8b5929c60ecc1bf83b706fa0dec0b78209163a201c0ec8d1d0a9607bc1f488c7162a0a5c1788271199d2c765ad837f06fa0dec61d854b03de4c1c20788c70fde308414b887f07d209c425d8b15205e2c725acc3b3076e0df401a8037187630442078c2105e221541048c0703de2d625adcb5d26c22d6a5aec37d0702112c9aa4b5b8c76301ca739413006a227c099887f264654b256cc54b15b22f149db94e7170e227c44e803510323ed4a71856903822e3256cc37d06f6103c4038ba9170e069c5ad8ad917352d6e4038b87081e2ea40d3837f06f600dc95482790392193c5c684bb03de03441f493af10f92ce61c282f116712b661c282f115b22cd40e483e917192d661f48b1492bb4c6c184895d175e152c0218b5722f64d543f88d310fb2201c95a8c2696af0df41c081ed03de0f1462e495d8a96257259bc6af23dd257601c8083095a420402083090c6e4c6c1be838112ba2cdc5c681c9178a539c44e8fb50896029259bc3b5076e00e404184ad2102016c02081ef014a3ed444e94e726062f124aec3b5076e4c6c01c8083095a420402d8041061218dc2a18b3722f64c1c05381ed12ba1f6445094e7168e07242f58325254a31b25a3c37d07020f14634495d8072020c25690810082150c1be8381256a25741e28c06966f0ed41db8039010612b4840805b00821fc47da87d9113a4ad4a738afd12ba30ea57ec039260519c63388afd2116323257ec67100da4c6c5c980430612150c2a584a9166e302c01a880729c632840e08c450bca2bf43f7887f10c612ec351921a966f19c4036931b1726010c18485430a962cdc6508b3f014e0c946528b438f1e344259fc4a900861fbc3f8887f0fb212e425d80612792163c076813f17d52cde021854b23ee21f47da8afd814e0c541928ca515f715748c84af38bbe412a55ac499089119c60368ab5191a13ec0368ab5191a0dfc1bd8af318ea00fc33882bd04ed2bce5eb8b930086152c5b7837128da1fa43f087e50fc61f247da87d9113e029495c93c927a60f4408e8af1a45223a493f86f295df152c3f087e51f6a1f649a24ae981121fa43e4927e956b01dc5eb4aab8576432a551c4f7099a45640314a9f831e06cc0cc8ca10826311254cc585257d1bbe86b905a8c5718ac3774a8d8a7e4a92518c37d06f62e345cd8ba910ef0e141f48a8490eb0dfc1c084af238d21560e484128cfb12bc1bf8381005e471a2f3c5a700dd112e0f683c58bee06320fdcafd081a2bc209ec1cb082501be01781612a5901a6034806f210101b663e83b307520dec03681fb17c60f14252844b0c7633dc3c985eb210a30640d2906f0fca200c09e8a2d0396314c06890d701fd04f663e81fb17c60ecc1d483c5094a01b4225863b19ee1e4c2f59085183241bc3f08fb3034a0ffc5b98717076a0dc41be813d145e2a740e5872b18a630d486a81ed0bce17a443d904b215a33fc674868f0cfa2a6209ecc7d03f62f8c1d983a9078a1294036844b0c7633dc3c985eb210a306483787e5100606941ff813d12320e1c51e843d155613dc9a58ce2870f1caca6c413d834a2154482933b027a10f451d413d8f262af41ff91770396314c53680d1034a1cac179838724c204f48f8444b87660ea425283ff17c631f41be837b152a2a342258ab70eae1cac3bc8919120a0dec546933b1569112e3c9843f19ee06b451c43c598fa07ec0368a3119ba2a7c2258cf70c760f143c88ab6878b0dec54683c506fa2a5422a8be318fa33dc0d68a3911e61cac3ab887710ea2154433838920e6039c0b781e2889731f403681fb17c628c454f8cdd06fa0dec2fe844b152a) (ReplayFast.packedGroup 6 0x22c0c793b2917f14ec33486c28f6f01b419d83b50cee0ecc0fe83308ea3193c79b42bf857e0d3a33bc06d06760ecc1d484a50cee01b4032847d03b2157c19d83b50766031c197895c8cef0764036833b0cee0c4c032855f17d21d443db8d0f2482063c0c98b3f18b11ede018833b076a0ecc43a80c7065e24ea3a8c1d917d201b40378ba901161f847da854b1f3119de2af806d03b201bc19d83b50766031c19790b480df0764036806f080b0bbc1768be880df0ba40ec806d080a0bac5ee81d900de2fb4254806d0cee2ff429f87991a2230042a486f128a21aa444f889d10be21fc2ef87b7097119de0ec806f17da2a940c7806506fe0dec2078bd10076269a207c63b276e163428388be880b0bbc036406583b201b45eb82ef00c901be01f830d0ced01960ec8bd701161fa43e4806f00da0dec03281fb18ea09047e88ca503fb1e4486641fb861a19ac881406583b22f5c0fd8c8d01161f8c44f87e511021f64037806d0676157c1bd80cb172612e425d94030b0a193c65281fd061a09cc8858a61052e302c07b806483fb2e4c19d83b5075231d416692592a8e32520fdc1d900da0cec2af83b5075213ec27b80cb17264a0463a82cd05422962037c06f191a14ec0fd922f181507ee073840480df321403681d917ae0bec0fd808d0fca22040378c0b18564f3425d81fd194101be0ec8bd700da321417d81fb011a1f943ec8881081e1d445c993cd0b0a01ba3a8c1d917ae01b41bf837b097212ec2c2864f2a5a04cca87806526da31d2207c1d917ae01b464282fb16de0dc420280e7005e083c5c94405990a01b40ec8bd703f60cec2af80c707660ea42528405248607aa0fdc37d153e06dc0cf8c0b194223f462241d98ea207ec0ec8a4518e90766845875103f605bc016854313a62b04188840f013e076452b8d2718ba34c46138547009e2b1a52bc54b148a333c9db8c10949f151c9db49d380da0cec1da83b30ea207ec19783a9094a0c640418a45196611f44e98b5300d229da522c02d06fe0dec52241fb80da422c3a881fb02de293c64a8fed0fde1fc443f888d09724ff42c285b50a06174a527c06d06760ed41d9832f0ea20bac120816f0106295c18c8a5b14ba024c5274a5d86760ecc1d484a5076e0df41bd8b3f0412297423e8b51169a102c5704a5d86fa343c62c81ef1a8e2c640ba8aca94b7140c53c4a5780da0cec1da83b3065e1d440168083183e0c4418c8a4f939224c60348b2e83f70bac0b7833b076a0ecc1db8c8d1a4e0cbc18c8b571f7e1fd442881fb15820c441048b1283f7323419d83b307520dec2528d0708fa0d3c5a6825703f51d463a883110ea22b3403689ad21161c3c38c893117362ebc1758c1f081e00d45e28b870b66163453449318ea22b341d483b500da0cec4d682cd2116293c60f8aa5081e00d40e38ab48ea32b341d483b500da0cec4d682cd0ea2295c4988cb3149f0a841758a4e94af0ba4036908b135a2b343a8833b07520ed41668543126232146838cb3054209047ef864f14ba1bc469286af0d861e3c68e863b14b524c603689ad159a1d441d483b506760b341be837b126211f463a82a114a6100452a493180da422c4d68acd0ea20cec1d983a9094a0ed4166837d06f62a1c5488a5708160fa4150840518ea32ec62688550382333c9958c108ea30cec1d983a9094a0ed4166837b17262e6c5d482f708fa29943a889310d7e2a82566c06d0676157c0644ab598ea32ec6678c4d20163042552c37d06f6291e3c8844e948b0c3c4d34a4387d231724d6c30f006e0dfc1bd89a78cd609e24d2cacb012629121d0c3a10c21257618c8a7692630df41bd8a8715221034552492f97960a8466b487b976a0a84661475194ae095c54341fb86fa0dec53b8b2d16a22d545a680930d7e102c0fd416f810605ba377c083095a00e4840467d8b5613a2338d1611a4d179e043854b0abe0174061957b15de15849bb808885b3090486842d3a16230020eed0db180105be016887480db19c403683b3076e0df41bd895d0dde05bc10481dd03de1d4416982d9060e1e6455a42d982de0df45f483e9032a2b342f381e085a72aac5ee81ef0a9605bc1be8bfd0c76065c2f2867d05a60b641f48be9060e26944d3887a85b32c54566830703cd0b4e2f281ef06fa42ec16c817f135a20743f9851105a602a216cc2e90bca065c0f7837d06f60b64168918d28be22e423d95750c2119f61be8931125e291c51281e303ce19f41838bf114863dfc16c922c8ea307740f7854b07660edc1da816f0412157c1be80c316fe24c4523917b07d21fdc5f4830714860b641688a4506721abc40f8bfd0bca226a0eec19307660edc0b782090a9607bc0ee875105d20c1c04687e11f6a3ecc7bf80a5000205ec1f490c71a1d1d460f7854b03260df404487e11f6a3ecc05480a5062a00043a8817b05a2269c521887b80d22c5a0eec19303de52fc43d83b3076e05bc104855f06fa0dec0618a25148e0fa45d4830703ba126487b487b8326152c0f794bf011221ec3f08bc51f6a3ecc2b44a21860619da43dc54b03264b1c04487e11f6a3ecc2b490c71a911bbe4ae806d0ce2157c56c80e70dde21ec5ac8b5d03c631a45108943218e31825aec1ed16b70df41c083c496b307b41be8381078a2f4a43dc87b17fa152c5a3917b1efe2d645f84b479f6a)))) (q (q (ReplayFast.packedGroup 6 0x56244d4884f14ba4332543c2411fc129765c3870f0e320dec3c787910b662f145d48c2b0b1a06d417b838516fe2a2c59d809315d9213e5da806502ba0d445bf806d09110d461bd8381006a531a0b7c06914ba0d440b7864f159612ec4278bdd110e1fac56643518cd605be1bf837b02de00ec5608279052e0ba4187947117462dfc04587e910a20d4418a831b1796460c7488bb482df2a1c565816f17b92a1e565884f82de2dfc5f18a8705420bac427831b13523002566c06d01152b2e032837b070200d4a744ac186fe0dec01d827684e30dfc1bd8037061e09c252fc30d134d213e1a8884d109e214442087d91146018c2b180031f7129760348a5d14bd2a860e9944894bf2a84254806514be2e8c5c38bcb28061524354889f113a217c43f85df097247dc2c292691789297e5608a5f19fd2b062a49451113a2ad67da917495432a846008b7f17c62a96a01935b243d2a865508aa519fe0bbcaad4aa586f615248db82e900da19ac139829728e12a865d18bcb153f0bbc1c54a5d9352297252fc54b0086524a52ec06914ba01941be837b14be2a1c54f8a4783a60c445234a9f80d2297c1d483b5059a0dec54f8cc3185a21ec687838516492a7e36780690a8e158c44e8fb5153e3fb45d14a9f8a8e158c44f887f097212ec45087d9113a22243004a8796fe2f8c5f8950117b9297e0348a5d0d9e093452f830f16fe2f8c5e88bf128de244414e889f113a21fc44484b9097654a4532c58f1f39297e1bd866b289609cc5bf93b117e129760b789a92ab619ac1bd82e904e60a5c1778ba328de33a252dc32f22fd26a62ad86af076a0ecc9f1416f80da556a034c16f00d120f629f864f23a505be0178031107a05ba209c1bf082520f6036883d1856122486389a91a9120f6863848918591756357853f107905be0b78bdd14b645845f18bdd06320bac2ea4a5b97c630044ead40310eb227c0fdc84103bb0bac8d1406982de01a403281592a5a16141c0837b021e06e40e8818f0952416c5f18bfd17a6179425c88831102211c450861328060772034c16f076a0ecc034832f03f627545ee8be305d621d24eac1fb02de01b404587e90f920ed41d9832f0912296c43ac3190baa13bc4ea887494b732b4674927f22c233fa0fdc37b03f5274e60c8c2b19ed01a603489c986fe0dec33592f68bab01942ea8bf1279a271e2c2893182ce46aa2eac0651f7e1fbc3f8887f111a12e49fe85850b6a059c28185d480d305bc1da83b306f60c4c19789c7010a24c46568cdd18322f8c1798b49167229844e58068938f0ed41d9832f02de0c4c498831306fa0dec6568cdd18a62f8c1798b4907d22cd2498c4050632297c4e489c7126105be03280ad225e00b42a1816f1fea307c7ff8099013606ec1748a5d13a6296c6678c691a3a076461d49d3815a3fd42a1802d010e274c6564a5d9a1e330c61681d918c1296e52d87ef1fd9296e420887f23ee30446108c07063209041f482de94b33ed43ef80a500c207b48d8444986fa0dec183844893a72f8c0569407183e3ffc0dd89d292bb14ec4ae487b90f633a2518ca31170d274e66e8c1903b2314a23bc4770a7619a4909495d8cd24942037c37d06f60c1c037447793a6257401f8033007211dc18c83250cd2243c334853b0a9601942af80c500da33fc5d1808b0d5e485c02187e3117e111489d4a45892e0d9a23bc53b007e00cc01c800d0abe0ed41d983a906f611dc33488c9242e0ba4183808b059a031419787e114a229cc53f8fb504ae567a23bc03f006600e41d983b50672152c032855f07520dec3348477059a03140368a5114e629fc80c82570d52335a23bc37d06f60c1c24b91ef088e1a8c0c7901901120bcc8ff87e108ee2e6a4aec54b13a600fc019803916fe2f740218a45014e1fbc420866912ba30048d182eb121e2f8a522c325063230045f186af060e47ba4e9c9d300722914021854b17d200f45e88065076a0ecc1d483b714b2300419280a70fde3ed440c8a5b03da19a4a218bfd025a07fc5ea4a5b807e00e45ee803d17a20e141da83b307520edc1be83810ffe19a495f94430b0a2ff40da80ff01a20f145ea4a5993a629643ea866909ee57043504a59948a274c021854b1f6a222405380a506320c8401c86cf007e2f7401e8bd117d20e14006837b09ee23245f8952927fa4b5c5af4a4593a600f401f8371148a2dc46088cb30a9606c404487e10fc63ed48b88319064a335c89f803f001a23246614a5783fe0632522c9d30a960bcc04587e11f6a1f943ec803d00ca082c1b88a4516d64f240a890fa948b003404587e90fc21f24522927f1a4a1abc464855d2962343a522c08b0fd220cc1c294ad048220c432782972869274e01e803f006600e42568b7f17362e1c5d4853b05fa0e1404587e90f92274c35782411062193c36187731f5e3f5c5c649d3a4fe2f2a4d3c37d06f61e640eb844e92c31e44189495d8d5e21de3c888be8f6f0c6c33bc83f06a107661be837b10ed01be24b844880db0bbc1798cac80cb0764036833b0abe1edc4d3895d00ca01b437889d300de53e44d48d3880cb01b437880650cee1f8c44f895d29ce358233bc9d30cee01bc4b0806c93a7076403689d30de2257460049d383b21edc036833b0abe269e18c80c715012586046923f031e25841868aa492bb07f433b493ba53a) (q (ReplayFast.packedGroup 6 0x1f0c40d8c5680df3ec48b14045808a11dc032806f17da150c0488ce3080a2ebc05692af1fea2a847ff81bb1976341c61381d918b90246048837d22ca0c2405981d30376298c5218d06880b26b4a728cba8123024467182eb05da32ec683817183a64aa2048d16529be074c65d82f11a0d01be022847700ca024417782f519c601bc6834091808a11dc0488baf011605c465d87e90f921f8493f8d390d5e5644338409188ee0114048955b0116152c0b88cbb0fca1f643f08fb50fd21f245ba8371279243ec15082a3026e2bc20b8c171175e00c44e44171849a024404587e50fb21f847d98fb50fd21f245ba806506e205c42098c5d0332297c68383e9247a44dc6668c3508c2143c172800304863e5c0fa913282e3024404587e50fb21f847d98fb500ca34c41ab8c5d01a2315c683830d00ca152c9e4917100863e5c14b8315148a338a048cb7500ca082c1b88c27012200ec2028d390d5e022c3f487e10fca1f247da8fb30fb205c45d784211a620d5c62e81a1088e073c6838c5707d2000489b806102a22472223c37b07024112210c065070251aa202c54900da338c138c6f1236d024665d808b0fd21f2404891a31a71024665d827119c6022c3f488330122193c79b86af080a05c45d744058fca1f643f08fb516ea01941058371080a349c2a3804902a20182202c6af22fe0dfe18a82d38a9645c2138c08b0fc6227c3f287d9280634e43578171175e05de15093c882e3022c2ae87e10a96431c9468d2682df00bc7f141138b4e044a048ccbb00ca022c1ab8c5d0fd21f2493f8d390d5e157448787a71a0e20ec3764045808a01dc032837d06f60244169816f092e0c1c223416f8c9e01b4138816f17ba2f4c16981710482193c1be8be921760fa47f08a63145e1afc20d8a9c82e30904254806506fa02e45bf854b008612ec43e8c6b1f6a1efc24b8363014a05dc85d817115b50b4e036864f02de2f74120806505a62ff40e881d717a22fa485d83851fc10b4e036864f04e205bc5e984a900ca17941bf822f0a9612ec43e885f0d520b4a1bfc18f00da193c138816f17ba2f4c032837f092e073c1308bd086ff0df41bd8be921760fa45318a850d7e2a7420b84a3152105be0328309016605bc25d835b90fa221c7da87df2b6909c61ab8064812301941da83b307520edc048830904e22f541abc5f706fd09c61ad827100da0c245ee830717d20df41bd83e9150a2a5c12b8a5506ae2bea1bfc37d0702295a1adc27100da0c245ee830717d20ba42548c010a920ecc1d483b7076a3004354824106fa0e0419c83251a2629d48dc81ed07d2177c0c68bd484e30c240368bdd05d2019405c835b16fe152c0218afb264e3002048c3b507660244138836721620ce2138c4a300c902460368065012209c48b28543039a02cc0e981bb242e31046928c6d03b2335a138c091052e3004357923305922dfc9e487d5296254145f8416fa2ca4c6c0e680b303a606ec51840918d9e01941da83b3012202cc251833906d50246036806506fa0dec5ee84a3121e2fa485d8add2346210c4408b690a9212a403283b507660ea41b883b70972161444a8bfd23ee2f4460481b917a901b61bd8069860656fa022c47700d205bc022806d0de209c43358091080a3002048c37f06f60242202c6af00ca512c8ef8bfd0aba433485887a7122e1dcc3c8847b0dda2f4c5f48405062a068c1f49119084109c60b7806d08ee01a4022806504e249b4177866b0fca22049e68585112a2f148fb8b8702ba00eca96427180da0bbc138829700862472138c06902de11dc022866b06f609cc56082e9279a161444a86a1204a13ac6168c2b1a9101b623b806902de0114300827117c601943358ac100da30649e68c2b0b0a225467b460197460dfc1bd866b0c022f8c048cff5061e4aa404882788c0319ac14b806500da022c9e6891d0fca161402487d919d20d46275918080db0dfc1bd82e905ea09e466e803b134e274a022c84f07520ed416680650e2e05741a886010de2011466b8bdd00da40940238cc2808b01940ae8351008a30040238bf10a8e518a023c4eb2a990116150806502ba039c105837b00da2b3492c950f279a24743f487e10b0a000c02288331f66044c7ef825b0b2e063c0e881b90792202c40690290e5e455c000837116ee3524630804707ce483a300c06502ba0d44073820b10aa2f8c674806d159a4f342a3857b0fc21f9444487d91102180425d4717909e0ea41da82cd00ca0df41bd871709d6215437886a10d3e193c34384bb125e310466b888716421fac1c28acd1a4a291c600485589d61a8434f864f0d0e12ec67f887d0e33152455a4717909e0ea41da82cd0e2e1c64347885519fe33a434c89a98c9e223e25d887b90fa21b67da88892b19215638b83b50d1e1bc466b8d4d1faa400c34c47198d5e213c387871910aa16cc2ae90cd21621e9c3b9879108f61ba433d887b0a8e01249cd85612a52222c447886d10fe1f7c25c84bb00c626a467b8fd5199d26a62c6860918225024610487b87520ed4166837b185a330c43d8d491a1e16341c28b2290ab019429f8b450f1e1b0c364864f05d212ec43e88870fd61f7c56689a9195a30446618cb317ba012442a8063189a0d0c1f493d6935312ec44387df150e26a41c28b491faa30b24d4ccdd1faa343a427cba31736) (ReplayFast.packedGroup 6 0x3d4c2a78fd31856505265dcc2b29f63a0264acd371ea531061018c948e2f3ed442f80a50bbe4eea272c4e51c5629743f1887f011212e425d85850c9e4b447da889d148a1dd444a86031ead13967fa8543005a026c9888f26810302047a984e50156563c7ab80430e2e497c0f681ef188102067aa8e8100ba1d540408f570a6613f42d393bd038a3d64763912d2815020602e8755035a4dac94e841d0fca193c2c28080995b169c7ab44e589ca32b47ab936b035a1f943ec929d0c9e561c20e4cad810e082c9df9520993b15548504c419d02424c763450b8bd6142a3aac7551b7e32746204ca58a7e4e5a620c0ab1eae32947158c2b1d02151ca7d8ec726f6068462046d18da250fa652c0ab0a8e3d5c10580490956328465287d7111601849cc81330b6a175c2c282b2994b206443f84b923ee16142ff86091d020734a7d815d006a044476380cd241e0b744314ca18a8e01243ba8b25113e2274450887f11121f6425c939900c6161c08f83d128fe16e23aac0ab0a8e36fc0248cdf19b63bf46508e81194a3d5c4a18cef0c7638ac44f889d11422c9401a88bb10fe22243ec8133027212e425d943f2732215c2c2864125423b1c0cb941b0c221d547e54ca5993a36fa650c0ab0a8e4edc7ab8c9d81560b3c2f58547009212ac43e888711021f7c45093c9275215741624b59809e153c5ac4c958d165542642d0b10bb64ac48904c7d9f6a1f640a8806298eb099c1ec44638db2118c3a7885b0f41100e29f85eb0f1e100a638c5430106156425785eb0a5e498435885990b4a4692130c19d04c12bce8fa86810d2d1e2e3c788be856712a425c887d110e22043ef88a100c60b1425c887d1f6a0aca162c56311123ed405380a5068607b47ac958d0da63d4c579885e856715743d386af0dda0c5405341bf8c763b5c86f40e18bd6170ca18904b283a015c81b407d82ce46ec16282b300fa080ca1c407da376059c05c94b90476450c246807926f241e200cc5eb037e059c0ff878b01c208dc0c480110032119c88a807c98db1eac23a863498d71c9499d931d120531a663492990f12199c3624c698d8e1b24333865b2b8d2a3e354931692470fa4757479d8e6e2a3a37ac6d90f3a1bd4476892296ff0fd41fb80dd0bf62dfa630c3b907560b3262ec53701625012629c54b1516539a626c5c302ba13ac2ed4c41922a107494e8a750fc21f9444487d921e250fa5f5c54717d64dea61acf7f26b61dd2616d1270c453086357855d232d0b7616e87c0983317dcab84bd7870a2a2235bc0390d6e14f42ae8bd6982301245924c0ba752302629494b0980f15542b34c01a8ba2a225fec6830c992fc62a5808917d7107494e912907e30fc43f04be98b4a4aaa5f1c51717ad2f7603f807b00a64bca5ebc4ad1f92357a35bc5190d6d2f569e8907287b30f64a624483890e0e7424147718a3e14843b84bd38e4a2f4681c933a978b12ac02491cc976b1bc4a374a858a722a125d4c1ad034a3a4a1c3c40d070d2e8e01d94ba948b12ac8c3468d8cc61a3244cc0dd113117e62a18a448893126422445838bf2160a06dc05101b52e6e181943a97270f4ca654b8780ca32723e9c73f0fa52dfe04292d8963b153458e4b778fde1f8c91f4b758aaa413a5b9cb5701551ede3db9498888f111c2ed4b7189be05742d5915496df010c5b6c32527d52dae2518b6982ba52925b2c5eb24d12d8e7da888911b92d862fb81ed030d13b6276905896bf16d42c2920727f92d7602787a70aba2d6637686e9062a19ec9184b57816e43625aac1a10aa207bc8c687e126d52d4ea7d8ed2846702b40b3850304652a2e44f8a8b11392d46164867b215d2d3615080629693196cab44b4580722572346c2490d1a19325a1c46122a11ade35b8d5e967713ac9154b398fb2220490093c89193232459ac00d12b92c962a3935296470c3c3634b2187da0cba58ec4ab097212ec7ea88570b0e162ca27889a963314843614b178b6a4f3a58ad04d26d52bc6192930e959b00f45664aef8aa24c4a23cc47927f92bb6008801900f52b76234847504752b6e0278e4095b350cc04741d18a86074215fc319057e3e5a566c4f10b564402449d2f10fdd07162f881c50c35053e2fd814e8c87190c91c41d183764aba089d00d03a2044c2b595348aff1e3c935861e89ab1acc290805529e6224c2bf84d495973f0425d4ac1886207aa55ac5f7010a12bca8b4a979f620b9a548c31116812a2e40c8fb50ad12a1e04292e494eb12a42f28a7494bb1fbc445889f14b92a162d7938a94eb217c3f0937a94bf1f847da921f2a912976ac693d294af160444d478b83fe4eaa2dec5eb1a0a1e9c2de878b0f65291e47d800d260529161888b1c9487190c3aa923894631bc42a4856494431614896430b838e0c2a4e9c1ef1efd272617594ae935b1d0c3208d16934f269c17d82f91e65269e7a882fd1e5109e601d838f04f124be71e8df1033a3802326c6b10c99224e8a4915e90ab14fc5a1484f8976221c3ef82a126920a847ef483b839a4aba398c1cd01911cbe0cf82fb011d1c5e2a594bf2af6499c9fd467183de4cd22f3c5e705d21cc2300c03711251606410884921cd11de0328d2a85af0b5ca944447a3ce080c2c0904a807f00fc510442183da1e32209c133080b13dc2ee411383a2057408941d98a7a3ffa048c0d10482))) (q (ReplayFast.packedGroup 6 0x13f427581090186027c28985150a320a4c64e805b0dda0204325868e80d7128c035432b82ba09b6485826d1f9a06cc819426d921624ba035c18f0eaa14b428b806b0316040c18187f880d714b428c85150a260d841b1851b031e04641ed837b00d643fc8f687f921120e5483f870b0d320a4c97e832b01021344347406b8a5a14541b0851b031e046497783db0c3a5164a62826d04c6020403584eb0d320a4c02d452d86c6063c30d8ccf0a5a43fa667d1ed1ff61fe2296c52d031e4bbc30e461b82320f6c30d8ccd8a0605b230dc18f0eaa040c661452d87b60c0ca62451b8a56146c0428083031e4bbc30d84a321fd046697781190a3614ac7f88ccd046214b430d94d68a5b33341af836306ca04647f8833b25de0f6c4ca8981130a14b4a62824d0b7a267a296c52d0a361b22666c94b0231289e5138a35145628ec2dec27d0b79330ea708cbb844e3102656c1b31d19167e28c859e830b4384055411982321cec384837b0d42123c7cd411987b60e5c0ae83db072a046415e86a10d3e09b464a836882330f6c9778fad023232b40c2839706c6201c0614cad87b605841cb47d18e8e1eca08cc3db072a0af4ac983db072e05841ed839702063eb43e8839502120dec7fc8cad023209b43504119848e0da413a828f125a0462656cfad07b60e5c1ca869f0526147428a904f0c02030a3e8c3db072a0dec7fc839702063eb43aa8cbb195a1f4406186010a2a0a4c34f47d1815e1f4265dd1ed0fa132b6a2387d18fa243fa620c46b188132763a3846d2a4d325623487490522549a620c7d104111236235848d29c243fa5f5c22d020a05b25b8c70902ba0e5a553c10503d5242e553890b1bd2068c6fc490b8336242a553c1b11f9903961cb870d01c90a4e1468292954718343058a0885270a4c04048ef8c1a182c556450ba2621c7c285475588ce11cc47787b28b7b1c8ca07450ba07e1d32162c2b31472181c51a42b3947a2abc3048ab683b31b5c7ce411984ca4222040c1092a15006615980811dfa0764055948d1c5604647a894fb1d8e00646df8cc3192a3d5a0ecc01902323d440408efd0566157c3aa8c4d1ea504661598119159a02aa08cc54b003236fc0408efd056653ec7638a851eae04640ec8e2b26f61f943ec87e111122dc45518f5285673a0455380ab0032020477e8ce119ba0b147a887551ea60acc7ab84e58bd613ac2de42b38a9600646df80430b1a0aca162c0811dfa338466e82c51ea623ec26f800d0b7a145c2fa8d5e858b13dc8458e2b058a53e47ab42c5803236fc7408aa7015612ac0408efd0a96010c08c85fd03664e7c27291f90fc21f8c2ae889f0589139604381b3011228cc3f081e9111245bc9d3401989f6020477e8019017602aa00cc50b1c563d440408efd218e3d4c00c8beb1d0100668638f530a1638ac0408efd09ca00647ab48dd82ce4aea35bc0830d6d142e65681190a1614dca02450b8a1602aa299c50316c1142e0408efd225e3d5c66680811dfa04642728e810a863ffa272c54b23ee21f44408fb5111222847bf8fbf27fa188c2b181ed0b6a1b5c31987a71eb10206105850b1eae02047a985331ea2310405584e50ea914ce040850b1eae14e4831853309e205e2299c50b1eae418c6df80811ea653b48388e2b1eaa3a02040c50b1eae336c46e850b1eae02042994c418a1632747ab450b8a1602ac553c11921b119f6667867c8a1704642858f51154e539c629889f1d8e1f8c88b936b1c552f0e0f58a3896c344545ee4aa796c23d4c0278e810a163d4431d811929ce22843ec92b51b7e13e45534b618a163d4459a850b11f63d42285c54b0a164edc74048dda18e36fa285c54b29ce046444f889d0fc620647da936b0ad238ac76381c1269d04665e1811911ba38ac05880ab0a9602b477e850b1eae31047a88cef276e314c44e8e811d8e3ed40e080dd16c23dfa46ec8dd17873d4c863811891bb046446e80ab09ff13fc5e148dd98823d4465d87e10fca1f8c444888114ba12e425d8fb511b932ee6208f510a163d5c6158e81010e157c063937b29f63b1a620c4fb0233046462080c4954701245514c419b7e31047a885310a163d5c08c8e2b09e22b34740939f0fc23ed49de8cd6988336fc08c8e2b0a163d5c6208efd198632ec7634c41823238ac0408dbe823304640558b758a6e2dd208ccdbf02323d446208f590abe1d547a980c90a163d5c2a48043056616346268e809883020c08c8f510abe1d547a98543254a3104357855b0d0e476431286e882330464620c4fd1881333e29e84f129f9142e2858ccf0cd23d42285cccf1ea2142c8a28e2a999f3274055850b1c56333c05684e4999f32743aa8f530a1614ce7158ce119ba31c2285cccf19a2142c7a884f10a66301a66dca471ea1335e91b8f5899a3021c0624ccfa23602ac6678cd100323a02668c55f010e031c29f938697d73d44a7d8bea999f157c04380c689cb418c7a884e51999310627584f71ea61d547a845bd8b86310482544e59dfa00842af8ce119ba14fc2de8f5909ca031c97580932856166463445bd8a7e16f200cd0c71ea6338466e90631ea22fc40cc8ec70a060062666d0c71ea532b627d8f5097d702ec0558ec717d6161420e81a119592fae76391391eae06845f54c959c56142e2858c949987337c66d937b0fc21f947da87d91a6e) (q (ReplayFast.packedGroup 6 0x42404b838f02160abc213843b04c6089c5348a2914de298c5368723220e099a157c09500ce10e421d83db0c3a042c15740958c0219ac04a460d8a4e16f225bd067096d182e25884ad0a2a187c2d94601812a0f6c0b0901e8b7f17dc8c545bd8a2a1b222cfc59f103d0aae5c983d3055514de391874c844f089c17782f31e5d03061928efa813f032404f80c08a5b3d341798e50878b0f1470985bf1be5114e13784531c1237e40c88e188a371da47ee42a980620aa222fc319297911762a5933488a7114c80e8dea88a706a40cb8de887df06746ff43c5878a3a640d28f16878b06b40d98e6a858b117c3cf409f8a6e027a159c49b00cd0abe24d816c85530abc1b0426385660b12113ce3305d6389a04ac067087610dc362406b83664e7c944810080cf01ac1ed80670772129404a815d05621fe204ac3db00d6019c1dc84a5012a0574409417392b624fc1a18934812b0f6c035806707721294118875504c605cc54e83db00d6019c1dc84a504621d5454d809507b601ac03383b9094a08c43aa8a5507b601ac03383b9094a08c43aa8a9500d60f6c03383b9094a082c3068119078905ce13183db00d6019c1dc84a5012a089c11882a90c1a1ca4208875704ce2464489890510ce0e740b9806b07b6019c1dc84a5044e08c4526439d88ba0fba0b9c3c527e60e74839817314810aa61ed806b00ce0ee42528231156e0254131806b07b6019c1dc84a502ba01ac1ed806707721294118820b072e1c7430481e11579098e1ed806b00ce0ee4252823125de2abc1ed806b00ce0ee4252822d25de18741188aad012a0f6c03580670772129411682270eaa4bbc3058263163e2d9c22e817308221d5c8398ed910d2538448d83970e3a099a131c0950c160f6c035806707721294113875525de1c7c13182310c161c7ca69890311862a4c133c41129b1098e5888b2708ba05cc208875717aa536204ac3db00d6019c1dc84a5045a08c49778a3507b601ac03383b9094a08b404a823114721dcc2de820b0c0e28ec0f0c74d0233434c31e409580d6019c3aa83db07721294118822d25de28f43d886310d9900ae4c889930055019e04a82630a5a019c08c84530776078464e806b0eaa4bbc1ed837b0a36531412686010dee20e484182670c621bd4584826b05511bd697786f704ce20e43918b0315fe52ac135892115a62414a684631946a1c8c51d460180d6146c409809504c614b4033811908d60eec64e875506f61804841863102c2032c27e8247180d192e36c93748c6318c4517460180ce046404a82630a5a3274587875515ee1d6c0f08ae707b6146ca62824d08a60eec035837b0c96420c58586f50abe180451d82970551192e57b8ae710b2192c1768ade8c972c3c3ad83db298a093463a864b04620aa242cc01905a22c2c56f834318ea2b5241cc7210e5a2c02366ca2f0c9728ec318c4d1147d186e29d91988c0328ec56a8071019516f63918729161914b611694c2878b0f4c9f9426387b6146c1b9826285532c3c5738b0b15aa52ac13e834312421bd441c855f05520174064426795f22bdc3cf8921120a1b34a688af504d62b4204ac11908d61d5497782670a2e06240c6822d1f5a0414296873b0ff2025493081ea812b0254161927684cf0464235875525de16f411683731f5a0414296873b0ff200c43008aa704ce140c300861b045649dc1e2426784ce509404d461b95da0f12300c5f10c3116f63aa811908d61d8a268c74d10b652aa246c5430d85019e0c7811908d61d54977848d00ce53842688ed521fd02062de80811e2e065476f45bd9ee63b4c0cb8f0889a3134428dcc9d0f6513460c783db04c74aa4a624081835e068c7574067891a04642358c9d0eaa0f6c3fc816d0062063ca2c885909a2019c0c794590ff21d8c123808104da027c131802b0a3a149431a44d18ff20f6c0b68031031e51643b18247013209b2246c49102310ace0c788ef05650f6600c81b11d110a4e00c81b7034637fa123c5130a2e18d208cc3db00d604620f0c06b07b611a408cc4a516e2549a081c64b09d61a3a072c2f5247901ae03585170232173c289875503c213440408cbb0c6102061ed810301c901ae035856b0232173c1ed83950e120dec7fc848f211212347cd869920420a4c29386c280d701ac246815d0eaa040c0f08c4080d70f6424681190b9e186c126810303c201ac19d92ef057a16f428d86010102091c497451b86be325434c892b04c90f6615e824d03c201ac19d92ef0a36438c1b183d88a3712340ae8103021207843aa83db22f2146c1af828f2b563104a5c451ba5de01ac0f0824d091a05840ae81190a36242c27e80c2925f3274319490b8676289a2dec983132e16f43918c95281e09fc4ce45bd930e260c2de89968c371234035875503c2046457b92ef1602173c5828b0702ba040c0738c41159e048c1cf88b5124a52ac58787b1161a1ca43038a368c0326544cf89810b7a26120f0c4d1023208b408281e50a5a07843fc854100e61c12296c3db17d5146e667860106c61fe4084809e89a31d542468103020a330a246c11907b6128c66643d986b2289a1b0c24704e901ae03583db06c219ac844406b80d6063c3aa92ef07b60dec1b282bd07b21fe41ca81090e12187404b848d1f350d8634c806b0a36063c08c83db192a0da4118807302da) (ReplayFast.packedGroup 6 0x1fac3f088890fca1f6444093cd09761cb41ab8eb50a7e13f49de83da86af12ec05b8eab1886311c58e8f9d2a520d5a1edc3db1d6d15360bb8ea9006e079c75884ef1b1e012405b8eab0a9a1fbc3f888410fb2018c14b866b061e512c13a92ed1d6d153605b8fed1d5513be0bb8ea907170b0c5d341e783ce458475b838b03ce05dc75480310586520c27791611d6e02dc755831f018e0c3c1998b2e83cf02dc69b8eb30a9a032c2758dfd02ee3aa405b8eab189231140458a6712961f8c186889f03ce500c75b855b2429079e0f390ff1465153669b80b702ee3aa40648ff482ef05dc1abd11b1d6505de2a68eb702ee37f405b8eab247e1f943ec83571d623f546c784fb09123aba1abc0b71d5645849998d8f00822d320bbc54d1d6e02dc75583571d62460c8b083151b1e010c0bb87ed27d50d5e1ab908b1d5d0d5e2a384ab0a86153475b86af016e3aac621804f06ae12e425d864f0ca6485c1888ead04823fb418c87ef0fe220bc42087c1111a476c16f8579099a1ab44d690a7057d153605b8eab03ba1f243fa854d1fda3ac22a6c0b71d5615341508d8f09de1684378838b1d6516862a880b71d560c6c473867b0ab251d22a6c0b71d56153475986f10f6d154e33b81dc8a9b15346c780b71d560c7c2a98eb1253631746fe45538a9a363c1c5d437071637f22a6c5a10a6a15342a98eb08d9b010c9e487ed1fb5168675980b713aa3aaa2a6c049016e3aac1508d1b00c5112e3f487c903b902de2258eaf0d9a02dc98d8d8e889702dc27d8d8e816f112c05b41e3808622747da8b6c816f078c6fe80b71d5e00e429e8c49188a0c24a718c690cd2131448785a103c9112e0f18dfd016e4bfc75740b783c637f42258ea9016e0c94122d44b1d6d02de05b8eb303c637f42258ea9008615342a1833b27d24fac3f787f1108221fc3ec84b909764f2461f872d07a21a8c12282e0889715340f18dfd0612150c05b8eb30086112c9f587ef108221fc8d184bb26423ada225c315064a3adc3579183242e112c758454d83c637f405b8eb30a9a1c049548ea905e2010c59c8ead0fe24fac19285f91d6d1c060f18dfd0e022e6c75482f12b2e3ab2380c7010cd63aa417887108e031c04388c7911d591c061848543242e0ffc17881e51d521bd601d859f857a15fe13a83610d32040c350454d83c637f41848543100e15fc0ef8ead05e23aa415e866b173601a492e80370a9a19bc1cb83610e2115fe0f18dfd0612020c6248c4529c64aa400a8ea905e23ab43cc91e30b3e0284ab0426f8a7e15fa0f1c1e300ee3aba0f1c66928861bd475480871892311427b92df22564afc72a826f03c63ab42d486f7870a0e6c57546f598923114a3b46efa73201842da81330b46175a05bc5552a2223e405b84f11d5d02de05b86cd80ee37f231ec04929fe018a23ac0f3028a405c99d412b88ea04aa098c475026118ae2fa862e8b2f1bdc3808592877b024c0f5415b86f6019c21b83bd07821fe40ad90a8886b0474108859687f310d41fc456f8e021dea2a6c069057a557c5cd453185da4d6227ac1df2891054e0a9805300a252720a9c07900f60adc0a94449813e00fc08580452a8634aa05ec64f096d028e354854d1135027e022911b02160dec0348cc900ee2fdc224830901560bc488d80450216028c03b8bf70a860ed41d980bd062a0ce490b864f09ea1fbc7df809e89eb21fc25d40bd80860dec0348cc9017a13d49938d5889eb01dc5fb854323061abc90b8d410897193c25d8357ab2221f205ec54f0aa218ac6a040a3808a028c88d8bbc8147042c5558357017a028c0228bf719920e06179838a86af4c6c0854251864a03ee1799018817b042c1be8381008a028c6ac931b15562fdc66482f3218e35048a080bd0bee063404581ed04a102f65c3806518ca4b1c8b08d408147171c085403f821600fc02dc05b01464504831837d070201945c38d5326d61f847da90c71a824b1c7bf844b18c9028e05e84f50add00fe279810b01460d5c08580450146016c5de8c65007e332407d8d5326f61f847da923705e6090491d8d5908270c5457d413d8ee6427a07dc03f1992016c1bd838127da30cc0cc80d10bd602243f2880301f6075c84e40fb86f60e049f68c3301560e1407f80fb0b0a104a051c05b010e01940618b87177a14c4021803f031e332409e8c65014618f43f082f3011d18f67da8fb313a6355c6a091531865028e5c3806518ca07bc0218d5326d64b1c3f08d411f6a028c98383150aa218ae8c18d58827b01945de8043170e021c0618b5b03da04f46a9936b0fc23ed40518f7f014a0c546a0855109c235648ec86870c5504f60328bbd170e0ea41db837d06f623f409e816d186602ac09d8385144514c60328b8707660edc59f8c650412064c0f78a24817f02fc31e405b808a016c5fb84f1008a016c2988bf68c7b13c42b7405b968a1bbc1da83b72636016a318d303001a4cca085d11b021513ce27985318a62301a30ec0b31fdd180633d88e6887341ac04543db94424f32159c1dd0f921fd4879404b809651320b7c37b070205ba157c47d14ed089e7d893ea8217011467841099082476a04fd5051a81025e230811d204d025602193ee80cf0f6c0338439086e025c04a823102da042c084809e82171264033409780ce12640338437087202541ed82b302da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bc2eb90cd0f4a1a3c38d87390d31274600a801d201d179e36b8a1889031b544ec445588aa101c24045458416179a0b7c16f0a8901b603694768ff31acc3fc49c385da53ba434c1ad10d1146e18889de814712ac051439d8e8e146a146c4110739040e146810290af00d49504477813e11da3e9c09f19c5141e283885683030de40c042a5854a1f4a2b8c571255926d62a78b5c93630bc48de44d58a321352418c2fd1061151605c854488df12a4237491989f22a1a26ec19f09b9103e0d4840e81e70ffc4a08939123210f4079892c84b327444e189b904b226d24bac9e501f22822489c91313c603cc4ba4979936225e450d8a0b13d604749ef4a4d88d25692524c7350b65279e8c780aa93a32744129825513cd09de01480150cd609da141c3250505290e0228d2a94830bac4da4a3f8e8e1d7c83e4a3d8c0e266251dc2ef1c81269e4d38e371c5a0bdc7104a3981161f8c8f94a3585924b8a23bc44908ed28be144868e9453256436a8966944f140c0654a258a2a005404d843d0131216631d885894472a2ca454a218a4e14543358b22882f25244b18417128126b62a784b9279a4e1443e833f2741267e396829d1112227c1ed499d84820a845e2453d833614f24cac32527a926060d893f68efb07fc3b14777a1e64d6ca0145978462175a277c98109de06ac0d781a71bf10f868238b8a85070c647b0428185060a043e1413187c204c21f7c9031186229c48488d10f7a1df43bb83d707fe1bfc2cb865701ce2652136c26d07de38ca4cac24d07252646224809f007e32324c3c46906be261247ec3d511f9261611890a8930739ac0d88e1293033c3c2778deb036a38624b7cdef035238ca277c4ef175221a471e44ef9e1e38420ecc28503b10fe61ae84ee8307060c23883f88883110463a492f845a42a222bc457090124ae1eb84370949247e85483ff207512161e784852086314237cc3d5023e533c4058815066a24342dc86f90e9d246e96684da803f007c007810e92330f24a64443592d225fc4c589a3132e0f2421a80f720565322489c0f901ea25ba485c9831316095c4cd440b881623f639280f317a123be3a4829107850ebe1d7928291cf1ba414886ec90d306a40d78df090b70bf404544c18a76130242cc54b15161592429c7a7216255f448348398d5e1ba2404d21f063e154498647f98efe1b0a3dbc74b0bb504c614381308ef7147c6bd877b016e214c0d58d950b4e4f9230dd19d0c351dee3bd8d9d036e187c6ca479f871e0c343c89456880b05742d584048f2f152c5e3477b971e2e340c784d68ed344f491f40bd8b0a02f2225c44b247d09b60cc81a504da02da269c74b0e92134a3b3cfb71fb5147e0cc81a5016e147c136c08701ce09b430fc49b2b71147e0cc81b10ece063c62c8c5b09af4994658401b8a7e1e6493290230c3e1a0c28f864d0036135a3b3c1a503323fac05b475d913e0ba47de46bd867e4fa235cc6f124e117b635c86bd0a5d14ae2f6852b0a3e2d223add0b71841191e29385150622191c36447558a2a14748274711861a09e233ec3cb17a519263bf878920f9191e3c3879720f916466309108872f1cdc1cb456f85421b3229ec0d10bca16348fb887d11063ecc4028847274913a62a1803523f511ae0e383050c6d11761798d12820b04143fc4447914e230c2b785908743152c5a380a481c3038467a923486db22ec1d0886282570c24a71407b80f63ce45ab80ab196e32cc19d812b015e02cc6d98ef1008618ec1b68f330a7a00e433e8e7702764c245928ebb1e6a17dc2e185590ece2ad21b6c63b10124d7c9ae87111ced04ae2a18b57015601ec79c931b1b660db477893571cee04ac79991f710fa221c021854b14b104ae1b68ef102563cd465b8cb309be3e9427487390b86471447d864900b2111a1b6c36d24963cca1b6cb5701564c6c6d9807b1e724cac73b949526c23aea095d31b1b66422c0958f3282d74e6c677412b96ae02ac2a3807b1e7204ac7da888902d63bc49ab8e7723ee220445085632b1a19dc79d416ba60e4cac75d94951ced04ae5ab80ab00f63ce443e889d23ee539c73b93571de101ee03d8ef10eb655b203dc07b16e501fe32380110eb901ee03d80af1b660c243aa407b8eb63bc47f98e7700f63aeca3081c90c8e36cc008813b08b901ee7f98e770eb63bc465b8cb3010607bc9848db3005a140c1648fcf00fe01ec5ee816b003a014c524812b08d60db23adc54b200202cc0ea912f1e6636cca86887f097216145b24755900e39dc09d93091d7607249648ba1002202ac22ed00903da1172388c91f1d751c062fb818680fb13e403e46778aba21f4604835680df0c949f5817700dd1686021854b29e115364448c5e873b1d5c1ce44ef87ba0a1c1664357a75221f2122c727148505de0218b390fe24faa05bd11b1d6602dc755817705d63aa41778dfd28963adc2a4824505d200dc1768ead16823ad45648e550ac6227c845887f23ee3aba0f3d1bf279105de0bb8ea906ae3abc0f390951bf9091605b8eab0de209120f3c1e71d6205dc75483571d5e13bc6c78049123a0a5ca20435783ce3ac42778d8f02ee02dc755854d1bfa4f3492b808b053a1f843f287e31112220444f84bb0e5a0f6c1ab8eb287b7500c7ce952886af05dc0f38eb109de363c2a68dfd016e3aac92b829d0116) (ReplayFast.packedGroup 6 0x1e425984af020e27fc7d089d70bb608c408689bd068609f404f82ab00ba060c06586472151060e4eb807906c612644e682d108e627ba083c7b30a3a14542b3846d020e04342ed412787fe00a400a801d004e24ac21e89e111fa00aa086c07906ca149c28a8071046242a406583110d91041e33d869e81330dec39b871a80f302643c780788133041c0148027002a00744a9810d00f215b4aae8183021a25240938079002a145404d8099088a0d34200835c820f041c0148027002a00744a9810d067601e4093818392820dec39b832a824f04344a4895f079e01e499d890d20623e8c4798933128a060c4968217082a120a083c10d12920434aae856d024e01e41128445020e0d760558269808a1922083c127044a041c1058269069a01e44a281830d7e24cc4ab8459090a257a1a6c079128a256c2198345127d09a6086955d00f21004324837b12810896086955d00f212b411287d30c91041e083895e844b24e41a5895a820f08940838269021a01e4195ca3f0f75041e03c8127021a1b5c083837312aa252403c83cf0426253c4a093f312661c8c481818320522514200838901ce1e440f542258f1201e2093c0790f12043409386d7047a09a403c85250a3a24b484684b309621e0c112871a84d315b45c34127824e1e4403c412780f2149401392bd024e0cac4964127a1fe24b208cc015004e4472086c26900f2253c093820b070e043497788131252039c4af86f912a2172c4a6410d8052009c00a801d00f209a44a7810d0e6a049c1a689530bfa2504105811906b90e1e093807904d2253c39a810d08761e641a6c4ad002a12c401390450b65049e03c8269129e1cd4086892d0a2a005404c834d024e10ec4a083ff095a12c43c9895f0b660f2c0738bd2824f12cc258822506b21c6c1d4812686b30ec41dd84a4869b145400a810d013209a403c8525096612b4258851d0676128c24c856d08ee253c4968735044a423438d42258a4a009c3b28781031643fa086c359044a01e41ca810d0e6a0d341c3895f01ce24a44a0894512720f542048bd2870f01e421f90a286b301e41348358844b01e4134822506b3253c083c107070d08961d18269044a0d644a7892912b6257c49f810d07aa118c3928940844b01e421f822507a612941d883a90c910f4e1dd83b30c910e8e03c87b112cd0e56134894e870f1cd41a6422d8e6a28fa112c225045a082c03c8269129e24a4499810d0e6a0d3408e894101ce0f240a28815121a0d7699d895e869b12b425886170b6509ae4ba899884d309a403c87b112b6259c4af83d30e46118c268893f128a11a4216426980f224d413487b113b2256c514895f0e461d3448088d520da278c4ec895900f21ec44b388f707461e82134c9350a4e147413486930dd109a63d8807882e705cc2f38a1c82e71b6436e8a12825f0bd400c41278766129203cc7bd0a2a149c03c8127086e1b22093c07907ae03ce29385150d8645e4364407981e6258c493807904d21494013893512b6257c4a094d30692240c49c88c3024e19f4073812f144a126c21e8429125a062c4a284530bfa0e1a097c95f12c62504093835d08e6259c3a98c6a824f03cc03c826902e611a44a08963025e149c28e83ff081a2514239832f11ce0cca079c079025e27941a6893512c6256c4af894104a603cc494812707fe09ac20b840d125e119c4a2412793ca0d344ad895f12c6249c03c89351282094c079892917262434818893913a20f4c09784b3095e006433e81270d3e0e543da89491f42115c49f43958a4a14540138a25087a10a4496818b296e09b2093c079126a258c4af8b931206229c48083350052005400e80270f7a254c24a849b024d03ce03c893512c62e4c480906d072a0aac4869031120640a448488ed07a62504097894d0d220fe400c867d01e604ec243894887f325044b184b3096210344a286670de64054514434d80f224d44b1895f12824cec480906d072a142a135c9631282106c4964269926a256c1a6894882b71e8c82940798f7a277c097826907f211a44b185270a2a005400e86c30d921a544af807902b6250413583ff08520d766358757128909ae2348015003a01e439f831284d3258c12689e504d209ac4af893906ba25024f2c5270a2a1b0a4efc963127e256c4af871f13be27644ac874d12022354a6a89e392ae1a544a649df8a4e147437586938d2625324ecc4b3095e28ba3a7c3d50e9d249e395871f13d91cfe28a80150132289449746d78052005400e80271292254c10c8928866f0a1c630833686bb106481d412f929a04bc4b1895f0e3e1d3448088d512b61a54349895712b2535449f835d0f790e5625984af074609f413f89df127e25644b38f9f0d9e473a097c963126a257c5c9871f067600a400a801d004e254c3de87b30932127c4a689df281e0934097869112ae095c4a083950e7a253c30383ee825f258c3de87b312be0cec49a89df13c624fc28e801d13b224a4247849f12b62e4c48083d30e7e12b428a892708ee149c01489590dd60a5436b809d012e04bc49949e38a4e14541ac86c893bf12cc257827d04fe24fc7d0895893b3258c3de84a3093e00a40138015003a254c49a895f1726240c4538901066a1c7c4e8894d024f17442e7894f12a2181c1cf940d1266039c093412f8f661d1c25984b1095e)) (q (ReplayFast.packedGroup 6 0x52ac490890505561734501897307aa415a112c11504ce02d411242678a2a14742b3415b803a12b40ad8f8d0de23d7c11187bc84b31cd439c86c2844b41f43d287b282b71e8c3d94119895a12c439a85b30f0241f208aca01003a149c256851d0e921d1c9e589ff140e1b5469e40b5803a12b4521409f8a8e1dd478684cc80cf151c9cd8560803b019c00e87bc8057140c6c1401d805601e400e822f00ce18341b18093005301e428a851d209e289a00ec01d005617440338015004e00a4086810f023201d60798527086e16f2014c06713c9007612c8067016a0b3400e8029141e28344cb871f0e9a240c461826713e2109c239402984b20c5c03385250a2a1864014846d00ea02d4166801d06f6027c25984b10b1e04544d189a10a6e240c1f788c313361cec80a903d07fe089208ac0f512f614dc4be8903118612cc258872907de25dc133873b202a25c204fc02b0e8e019c2938515096214742578e9f1d12413c2818ea31b164e6ca01815a803b02d412c846d062e00a425784b3003a3e84033811507fe09a404f84a507ba09dc34c41838306265a13bc747096209ae3d2905284d30ffc23680750a4a145430c874700f2149c258851d004e082c1148979030e238c198818318763a248278ea30de2056e753815b0d85060e489896901ee262a08ac0b504b211b418b802900ea019c29285150c3211ec03c811509363a4c489843504d5045605a80670a4a145430c8317005601e429380150a3a0cac174904f0a06032c3618a21157e193c79c8019109e374205ac25908da0c5c014807500ce149428a861900f2149c117834b0d9101d603c8015004e060c08a402980ce0c5c12c846d00f2149c28a8028803b019c18b825908da01e42938515003a00a6118898500521b2400a8027125610f408b4029805601e4039831704b211b44c283df04621d1c28a84b10a3a05b482783b701960c44634401d80ce149428a8619062e00ac23d80790a4e00a400a801d0a3a009c19586c30d2a1a4433586eb052a0d34105822f0452128424d86fd02220d14079831304ee25e405a826912263a9c03a86f11d450d3628a802b062e01e428e904f0a0603221a5c43d07790d165078a1f136625f44d1811d01ea1f3a198ca0f132e10444f8432b80ce183218bc06704450b3613b8a0f134618245084277954628f44cb426992fe25a408e8268844701e4293851506c61b2208ac015004e045411190c084d326844b4899727be262a12cc0670f65088e00a8027210d060e117811080cf019c27e802a81333db40d18ed080cf026403385250a3a1eec3c883d3013e4234324409f8752027c19d84a482eb04cca08409980ce01e4292851d03061eea03ace590032068c74440678e8e019c19d809f0c91019e3a3802b00f2149c28a806700ea1a54363864905d20a5c25783a9076a01146a08bbd059a0c3c92b8bf680cf00ac0ba8503005617441168045095e35043a3875f013209dc168809f096612c439a901500f22ef40339259054209645fb89bb137225ac4e280930792102c48541758e8e1d7c04c82770656088c01584af00f201cc2e787470ebe026425980670d323e84324809f008a096403c84a7095e0df41b88b791a822ef40249259169a0a845fb87d7137626e44e089bf138a26dc12080930f820f2c2ba831708b6242c07881751eed019e03386bf013e01145de82a11481088e3a3875f0132005401381150662088c03386bf013e011461982eb139e272c07b896c84471d1c13483310f1e1d1c3af809904b2009c00a81150446242c4898c330c91088e3a380790a4a009c222809303d207ac111818d06fa1922198c7470ebe026413b832b8c920b460228cc88557149428e87a50c5d0a3688680aa84fb071c55f4225931a265c4d1858d29b1085e18f929a830708a431a41298e96174a093d1150d41026625984b1013101c60389486821b149439c860a80cf1ccc51f402b80561eec033802b0f79041e47486f280cf019c015955d0c91019e01589f7140212cc257809f068a0d2c4eb89cd1f421afc34b402b80ce1ec4083806700f200a400a801d004e280c3c8810d06f60ea41d989e1130a12941e58973041608a411789af0056047423a410d80ce281c5008a030a4e1474086812713ae1bb436c8343067e26f44e689d9088227fc4f082852676240446a906d0cfe1bfc325412780ce041c5008791030604a41ee81268253085c033410d80ce281c5008107021a060c0948217ab2619220c1c4b3095e1b3c36a8f9f13fd04a61ee8527096612c428e81270f064f2c681412788d2280c03c8987094a25cc11483d520ae26bc480906d08c904360338a0714021474083852713ae1bb436c8d030c91041e033807906be0d8c4eb89cd2a660b444f7406780f21ecc033835f0305019e3d987a70f66019c4eb84af09663e842368331050e1a7a033ca050f66280c38f846d00f2019c4c289730e9e2404433810d094a0f74083869e821b01e42928029002a00740138229045e26bc0158187051a238c4f74107896612bc1d687a70d1d019e3d98a030a2a11b4293849b00ce25cc09386c880cf041c50287b31406280428e85150ace11b44fd8525095e04cc2e68129021a27e430c8067137a181c4f0834304fa3d9448f8257055601249f74107940a1ecc5018a010a3a14542b3846d0e8e) (q (ReplayFast.packedGroup 6 0x459c9c24267845e3bcca258f18845f224497d9384844722b44484173814a08bc0b9826704460cac02e855f019619a46408e0f0a76019427b9227257e483473381b3146607ac82886c286574dc47ea4267814a08bc0b9822304ce2cdc174866900920cac48e808b052e1f8444493d92a510cae9108e0c84cf13dc91392811cca052c70681b31229088e70c8f0524b2488477c4173845e02940328267065605cc1988e0f1dfe32046158e670aba1e9c06f822286631b3c92c8fd51c261f5c3ea887f030709dc25d4173814a08bc195826702e6383c7778eff1856399c6408065030505ce052822f0656099c052833100ca0d146488ef3046a15740b9822521890d16032834b0fc221f41a2434b814a012403288892a5219ec1a587d700c60d249c9864f0cd64a7c706434b8fc621fc1a2d26d23ee2f647068deb030708d40c143318456548c709432b80923c5c70c8f0524da0bbc94f92590fc21f8c48e899f2799099e11780a50a8e099c19582310662383c7838c2b05e615ea198d25905422ed470d432b8a8e099c032832b1c1e3bbc77f8c811e0e30ac3358e670af6037c17486c518d250b43bf87890a32006438d81b72746022433d952b0fc10cae0248547055608ac3788e1b1946329c93682ef253e235c3f0891d279a1cb444482cd853a0f6a155cf190d72384a133cf251c321ae4782422f845e02942a1808304ce005464086af04b3019412c426784ce3f543ea88892a5219ec2ae87a71071099e00a86af0a86020c032944b18f209662ae82250a5d08be84580a5045e0964118cf1904623bfa12cc0a5045e09642a1804904ce0aac378831713520b3218bc2e9044d0b36640806518d24e7491980df06ae47dc73342ab9e0e0a567ea82a10b421f540f3827796c612e2134c87f27222912133c91128de0b5c44f889d11420a843a1887f11121f647838c7b0a0e291212ccf251e0a08c61508bb4845f029402e855f01923fd477c8ef3029608ae2a3891128de22449c282d7113a2284396858d0c8222243ec865727325044469811f07a2321a0a5cefb0de23bba081c1030d31041e2a3891111224e1416b889d11421cb4320827f11121f6432b8f9d232a5044465811f213102960838f1329f2041c78980a5045e08ac0a5806509ee385477a8c990d5e489c89588bf257e39b47878f0b03d61cd437b4107814a385403b822a814b08bc11586cf0676052c77a8c971926150c35783090d8e2cdc3278f13012a152c02188910976079c43e829b05463ed405280a7012e041a117c14b1dea3c7c11791471c2908be8458f131e3e010c0a58ef5045e089e1928227234508be78f814b1dea0c940bb422d8c26177c610422b9e02052ca728ef4844b17cc3d3822382e61a0441c41178de2045a0a5c22324423c4c0a580771c29088e78092211e26052c70a82ef253e193c64c806523424884789814b1c2a49b43f1889f28063c7c11a87e51102326403291af0307037c0b9d0cd0efe47aa03cc5dd00f2176a0a5d22102963c4a0adc0430a9622744508fb50fb2029c05293c925720c8c190811d1f8d052e01b85430cd60c3ca2591ad1e3e052c15e917d187d052e254824d192e324c78094030de2227c4518891270a2394396831b0d524a1498088628233179405b411786360a841758552821f09d413982490e7a1c6a086c37706f21efa07ccf3d25a23d0a079c803259d02d629f934b05d2550449d8529107901e639c90e880eb1794830407389c6135455a40298a7e0712013c01d032641d200ec965016d005600e87bd002a007600e80730c910076292851d211900563d985150a4e1b0c00e8015016a12cc25886670d22405450a8a1713d227cc3ab840d18d500761eb8074802b007429385150d92007400a802701e60f5c3de4027802a056c00ec01506f619ec3c8864907625314335814b08821a6200ac027002a19ec00e80790a4e12b428e87890f2201cc3248a3f279634f4aae802901f101ce00e8515095a14748278a42805308bc1af8358804f00543068079012602d43de8223045e00a200ac073016a005401381170ba2043a039c01d0a4e145425684b100e6309c61486490d86199c08c810d0b65046600e84ad0a4a309c61486490a2a18841668e98821b046428a84b3204501ce29384ad096201cc0b981830b66477c3c7810c8307149c28a825882e7244c0c140738a2a12b4258851d02e61dfc3c787890b66413c05a807900e600742568a43147e41f42e787bb07820ec42cb816c82e702d403c80730a4e145436487bd0f66088c118846d0eaa032c188898482b710dc3de414b8a4e1454363411585063efa07cc17313b605cc24089dc816b089428a851d13f2045407c8a030e46159c05a907d029628fc3b28a0709a227ba0a5c9fb01f204545008267016a41f411289f9003a149428a84ad140a1864303815b1f1103e6501871d0e9a240c453890911a21c7411289f9003a03e407385950e0608ac0a58a0484571c7400e87330caa27f207cc70f022a192448188a7044a27e400e8a0501f2052e0a589fa81f32424468822513f201e42928515140a186411683ff04d2278407c80f70832264c4b9822b139909a638e801d0e7627f432c824d28ba1a82116c01d044a2814481871d13f2111c30389fa844b149c28a8259022a099c05a907d044a1d944f7822d140e) (ReplayFast.packedGroup 6 0x21fc7da90f31e3247dc73943e19fda1fbc3f88fb510fe223444e93fd280616d478c91f7279e058473943b7a35a0edc78e43df8a8e4f847f643cf879e088c12cc01519321abc2a1808304b10f7617582ed1de10f6e1b687ee87a7151c7ef889109760d0c83243cf816e157c06483d309f60f3a1eac6a906360bb467e85e5001253021e9d1ad1e023c1c78284ab0d524b442f2922c879f46b41e78f1f1e263c2c78e89c30d5212a42f291b4879f0edc1d982ed07970fa418c8fed0fde20644208c57000a0b7a1e3c7771df50ece1d98f10877b47948cf43b79e4a0ece879935b28010eb600a80830ba90ea600a8543256d0e8e3b783fa870f077485c940086fb1dcc24643658d5217941f48581014508c67fa8eee82e70124255889d021a052e44e836511121d0ca9441038fc21f9444487d90ddd03061be80c1029602940b986af234e040c03b94f90d5e3c2442d87e10462148ca58410386fa05cca7c8103014a384c1c383898c9e19dc25d43878d5e477c1be417386fa040c060814b014a151c1c3817307120e5604591b710da1f821c4c2f3070d05cea7c8172870f157c02e80c30092386c18b8e1b06b60d5c32786690976384a1bec103014a0df4111814b01820294024805d0abe030c1c382e9060e089c0248e1b123a496c14b934318590e1e334806506ae32a4908437d814a088c08180c102960294024805d0abe030c0b9831706b60d5c32784bb228e384a1abc0490d8a0d5c43687d500c60a5c1b4836f062a1ec49f587f1111a54a436a8a7104aa2aea1abd46f14d6095455c41739c3601dc78c410382e64bfc081417382e6040a0f3c89f113a228443f87d9097612e4031824f266105ce0a5830910aa00540a583090a820304052854700ca0df42b181e710da21f4a89864f097632440b942cf85e2089a0f3c0150612201c024854700ca32a478c8e73059e193c29592650976079c0c781c910fa0a5c05b8fb51f6622248348fbf27320d5c0f683150b6a028482f8632859f32a4167437d8092151c255889f113a228443f8fb5111204343ec8fbf1efe54a49cc8063050a1184091874305460e9c43288b511be0df436d938e86fb3c6447f84ba86ef151c255889f113a3ed4444886d1f7e3dfca94939928de0c9c36d832902460a8c1bb886286cb01242a384ab113e22744508fb511121f647df8f7f2a524e64031828508c2048c15187fd10ca208c46f867f0c8a218c2f281f88207422c08142d985e20b62081c0a50206088e35789b482ef01242a384bb27de21f444388890fbe54a49cc86fb00c5040e052814b0182088c081854302960c24060833b014a01242a3806504820d94113832505e205dcadd8f0886cb32a478c86f311d631a4458857301be39cc8fb858d10fa486444480cf0b724e62081cf171e4a0124081822716721fc2111c91128de227415182231f6a0a5c18485431a223efc1b2831520bd088e845822286ef1ff42f2914e8447151c488889d11124e6402488a10fb2018408f8fb5113e21fc16b946f02064b441118f1882074b4479240c18182040ca22814a86e7425c4074103820638340528c7718e6052c19d8a3905d203040328c7924210d960248fb511124fac86795288207422c060c0c102063bcc0a580a506ee384c7798c8b191e01742af8f1706ca3c640618a5f2b3a02240db8f088207040c060814b06e602921bbd54b02950dce181866b00ba157c1b2837181861bd44074365860619ac91982bd0d5e030c1b486e716b1040e060814b00ee3832060c14b01820d9401b830924f60af4a25866b020609d21b2c01518f2150c1848065234205ce3c78c690a5649f2060c1730a86052c18480a506b203021b1c54706c64b42060cef91de6151c19d80490182193c9f784bb10fa221c7da88890fbe54a49cc8063023e09fcac691a8818331dc639833b0a8e485c77d80c11f7e0d8e0ad87ef04d215820b9c54302960c2419d80a500ca05cc1ae8c911de630fc15e866b2ade1acc358927707c10d762a38891270a244416b946f0c821cb4450827f0fb220dc1e8941082e7052c052817306b300dc2a18309187e0af4a25956682e73be41158ef28297052c052817306b253e477f435986b20d748458efe86bb0054041835d06bf1754783435d82ca26a464082cf80ca46820b2c0490a8e24449c2889d1142161444487d928464e620a5c14b02e6029492c8fd50fae21040b282cf03ba386c357878a859f059497f817282cb052c052816502e508c600a85d482cb3f543eb887f105e0a8416782310d5e21548ef82e90ea1052e0b980a502963bbc1ae81651dfd0d761a58359a84e383a1a5ceef06630c3ca9b42678092151c255891128de224444f82970c9e0f1a0a5c0a502e6099c198834b02ca1e3c0a5434baa46059470643318696151c3358331069a1abc8ef434d8de20aac2018e1a866301242a38911113a228444487d9273201842da81332a460cc4709434b80923bcc706926d05de1f843f1891d279a267c94f414b82961abc45f4267814a05cc84582670de21e3c1a5830f28750d2e7798efb0d5e12341a2c64f053b168425d42678a8e244416b889f009212aca378297053a099c1a28037061e1ad440392c9016e0c3c01b88410cd609d411f87c101a2270c73443458a8e244444e88892732012445087d900c204cc2da8ef30663)))) (q (q (ReplayFast.packedGroup 6 0x13ca4b401d803a3bfc0fe80a38a8e0aaa00ec1fd0a8e0f7461583c700ca157c28184110de2031c6408e670146348c5f8802f0f2201440c7801d24d622645b040a38a8e0ba404593cd128e1fac2ff80a28823140c7838e7305de0584a8343dd9e0a1ae479243c78a8e548c9c289151e0a16140c7801d03662dec73342638a8e157c6d18da701960bbc35c929f279a36bc3278585112a1e44a168dad04c610f485843b7828608c40608d6907ba384c1db83c710da32221eec23107ba38341f0c30d20350f760fe8e1b1c1e0ece2a38386828703040a183b30716369a1d9c143046203041d9807707ba0f8420884150832006473381b117e110562088419082a006220cc6af05de20f494f441188223c3c94e834d8c9e0d32208c55f07e30b0c063947887c3100c2a383e10d72006478281b717e10f869398f0687bb368c1779523279a49b41f8929e8767050c11880c1071635a21a6c2c317090d2e15d83030cd64dbc1b482a91f89050e1a582311c263c24779814313064fdc3f183dc86970d2c0a1823100ee0d34706435f85e2468a1a6c04f1c2237ac1c2834d08220ba418b8e1b04821abc41e8fe0869b37ac2a38e190b1a47dc9c2887d10da0f1a1a5c23106960d342a3831307650d361a58eff04623bcc78481431cd60e144c180c11b4e151c0f582ab21624334281856b15d50d2e0a1823101820d341a5840303d63c3c032929d083a161432785031fd228ca1a6cd691c1e0d7c1a6831310a90d367068e0f069a0d7e7088e0d1bd60e1417b84ef1c3216348fb8885110620cc40280ff000a3f8412d864f052e2e120a1c015046203041af83e10286384c6d38ef31e120bf420b8f190baa005c51a4417809e089a20acbf1033e16c405b4411809e14fc17882270712386a1f0c2310286384c7798f091e2e0bf40db93f7009e1f847da8fbf062a089c57d8f1887bb29741e7c2231e31050e118835f028601dc706804f062e0f1e1118e1a82870d7c03b823106be38447068231018235a4073816102850ede2a389111122227432788890c460b24ad441439ad2013c17882271c360edc19d85031586050ca668810876f1abc2a3891111222274327923329610ece77f885505550d362a3834d1c3621d4488435f84620c4c1a5835f076e08c41d982f125cd0ede11889f48767384400c8f0905de124a1afceef24e638321a5c2310182368c6d38da11b4a35a417b848884b312ac19286a9243a028c002884905cd08c61a58231249609641a5823101820d7c98d8da886bf2eac2a087052636369c6d28da1009e0f1c1678dae84630964118906306bd0eb637883dc846309641d682590a820d2c1af940703be08c478983cf1e0108c612c83ad04b215041a5835f280e077c016809b076608c478383a9809e0c5a1afc01504b2020c0608da91b461ddc2ea8dae84b30ea41a5835f005a47441db8f01063209641a58f011e3e0ccc3788a80876f088c027834b06be00b42a1809b076e08c418b8f06876f0edc1f0835e876f0edc78243a989f60d7e1a580c11b5236b41af82231b5d0d7e1af8da700721ddc8e88da286bf152c3bb8da323a200d420a8d7c869703041a580af1b520ea41af830503be18dc6d383c71b5e1e6499f80e8878f150418483898712485a1d4c0c1069602bc6d48dad06be0c145cb808300ca150c5648d7d075236bc90b864f078e1d6c6d343c78cee464a1d4d2d10fde21fc52285e5016e11ac8fb8da686bf0d2c05780c11b4a0d2c05780c11b52088c6d7834b015e03046d492d1064a1aa43f78359108255946d0434b8abe032401683a915220f1c78083a900320d2c00a804f01060bc4113835e878f0ea42af80c9005a2a441e343dd863e396a1e3c3a90abe032483183a9075a0f1c78983a90abe0f3c0644105873604142d285dc879f3c7c18f86f10a9612a47858c9719260ccc02580b7039216c49ca85a51cda3c2c9548ef507360e145a7404b85da1aa418f89c30f923f9c42087f510c2212c4708aef1fb617a4a4f86e103ee012a1e3c3a90abe03241d983c728963c2477982f7009e12ac18c8fed04821fbc42082df07c6248c0e485f10822062a1e3c3c7061e21521e3c6af078e0f74120883d07a50f1e357806518f221548ef809324c90ece2a383b3005a0c647f682ed0fde206442083cf078e0c3c95488072592063c05b89c307d239cc171850f21a90f3e7f687ef10fe21041768319009e089cab28f190d4620f425d43a98abe03241d483cf1e0a17e47808f070a8e2b2427d8e671dfe10562c6938510f612e21e7c3a90abe0f3c0644411819a1f02204c39f063a40b447b43cf89f617e40168abf038e02dc0c783111592150c03291ad076e17941e78c991e3e3c4c73683ef0fde2bbc0f6879118d20284935904087df163425488bb10fe218c30991930d461b2a1e7cac9235a00b455f81c7016e0c442a184ab07de500c78c8e7323ae1e445d643a98abe03241e783a909f600542a192b7002a3c0477f85431e0a151c78384090ac621b443e85f723ee399c0e0816125b622649bf93cf0c522dfa204cf0729023c021d4c3cf07521022206c58d0c1d10262af80c909f61022205c2ed07f110262af80c9076e0f847898f0b09523c7c18f86f1235a0ccc17683f914622ccc049830f15ca3bd430189c887f3227c44e88411f6a54621f7c89f113a) (q (ReplayFast.packedGroup 6 0xc4407694891ee9106e69e854315923dd40d780df18d20a0c1998a7d0813024c57142b389f63e347af82b31e810f360fd87ee822b22747da84fb02290ea604b801d0abe0ea406583cd19de157c06588a10fb210247168d6d0a7648bc02492b51bdd102645087d908123f546b88d7909ee1bc455444099ad63884024853b245e4ad46f643cd9c8a10c427b8aa88753007484583a919de007484583a90c76157c44e83cd1ec203244368ab2879b007420488a10fb2227c42083cc881322843ec88a310a236d47a180490de24ad473c8ac926d23cca1e6cfd503ba376a1d4cf5f1e823e3408b8dd8873312ec25c872d0b0e190a1c3c547113e227443f8fb5111212ec25c947b27fa194c51b42b799de0a7eac8889c812f088c04b41079ad6041c713427782761f5c3ea93ef10fe09da14cc55d044a0eda122c1af032e365208ec315120d041e677889f10fe12e425d872d11421f6444e88890c7604740834097812e00741228299149e33bc44f884110fe12ec25c829f056e0e1c0ee8dee870f007404b829919de227c43f84b90b0a227444481610a060d56a2993fc8597179452242b799de227c43f84bb0ca212e444e88891f6a293c2a384ab06aa0adc60d8c1728f63efc31182cb27f90d56677889f10fe12e42c284bb0ca2058442b82b719de227c43f84b9113a22247da85470956314c027947b1f7e188c9fe810d18aa0b2e36d83cd1f950ade43a8cee853f16143278cef113a22245278547053e37ec0b085030bb21a5a14fca4f056e0a7c74542b78b0a33bc2a3816110ae0a7c5458ed0853f33bc44e88891f6a013c1d08fbf0c4610249fe4299803a025c122854705320a7c1c38e32853f151c00e8065053e0ecc15b864f111e224215bc5031d1233ec2a1801d00ca2e1434b82cb056e1a3c38a870b18d20e641888019034e0e14575809315110a7e2a1829f280633ec06f83a918d10a7e0b0889f113a210443f8fb50972161442b81dd13a63b3a14cc01d012e091425a80651ca63db414c829f0c9e345425d429f9d4e140c2a18d63170a1a5c16582b70d1e1c543858c690b660e641888fe917ae3e0214cc16105323dfc3f8888d162e4ff214cc1ed03de4e0477642458a8e12ac1108a4f0c7633bc44f887f097612e42c28587048a1ddc5278e1d1cea058462988571d71091645d8e2919aa336473f81611592215c79d8ec5035e17946e782450c2108867a787771e5d03064289368812f007403280c119de227c44e887f097612e43278097085608844368dc88443161467788a5105a227c45d863b0a8e12ac3788d792a7e2b246e981af08fa088409988571b3e17946e786110d460df208ec049182254a403181410c8209fc7ce86f1106d025e032801d018233bc44f8841149e106c21580971b1a07746c0409799de227c42080971ada07746bc409799de229441688a310a2227c420863b149e2b2404b8dc9003206bc08e82e92345047601a85430a8e12aca7181c11b2617941b640979592077431d8bcd1792374c0d7847d06aa43b4a2d8221053e0a6404b811d1016051a215c16b0039106e03280c119de227c43f84b90b0e162c2c284bb114a20b431d8a4f0a8e12ac0838db11b7a35ac5cc8b9d289e373c6bf8ac91b2236cc42b81af08fa51f2083c10728dd0486a2788628183030420d8431085a048421587d70faa21fc7da888908672b2c25c442d9bce1bc46e3412181ce150c024842d05d204841138f6c824301242a384ab1faa0a843eb87d5269a21fc44482410ca612e49cc81210f7d10c671986f11ca510b62188cfb085910c63788d63085b037c634441b9e9e1bc479740c19222227c45088410fb2030420d8ac90859106e48888a10fb2227c420841b085b08c4216842b80923f5495a8e888837244444f8841083610b4073842a885b379c0ee8dc68857151c448891111421f6444e8889270a1cb49cc95852821106e48888a310a23d3c79793691e7108c66dd95031cf903067198e271faa35da00ec01d018236a420d82311c2a13ec03b8f128853157406f93510f5a1ebc8298126883708c400e8e151e020bbc21480c11b52418c7898c9900ca106a214c429003a03046d484fb1e2510a600e82311c2a3c0493687e511021f847da854b0abe031c0608da9085200748d744299a4601047cb44278a064ac497990cd044a4f0400a81268837468432793dd21ae12da163c3f30ee10aae17a808c828715740458c0b0fc1007600e84fb028508b60c3818d03d610c42158366828700740a19445003a0aac0608da1058e0bcc04587e7108e53e4913822c858f007427d80c10abe08c46d780c3009e03041188d69028600741b98da105e6089a0a1c2c70182050c6d142c7803a53e415582ef058e0074060922701161f9c423822d89ee13ec29d86af0cd24afc6d68d7d09861b0c2c281b3001e1dcc11644198c4e1eea00ac0150bd90a2e00a828a882b005495b4265802a0992208c01523490f7600a8760879f005494943c7802a3f5a1dbc0150a5d0b1e155801d018213ec2a38da30d7236ba155c231018235a40a1c4fb003902d618a8852803b030405a8da7003a0edc0a183ce84c717dc163870082871f140a18bbb1de5050e420927e816b0edc03b801c814717dc889401d876e08c40a180c104c6151c00e8799016a3bfc05186af103e0c34779923f0fc2) (ReplayFast.packedGroup 6 0x8c62a391688423012493c8f42812b08c400e824b012e08c4a258095071635da04ac0970462512c00e804f0d9e093435795910faa21f495a8df9012a489c722409584c612e404a872d042108c604b922104610d667f68e348463025c1ac801d0cd60dc4118804f0c76151c7238a4f19de30d46298dfb113a07b47058fb5111242ac2fb8f9727fa566471a85b508e60c0c919863886e3394c3bb8e3306060af41b8838d0552092422943718606157c1b843598abe0d64187866b055200dc04182c321c649dca9784538d1e1a72223c7771d110d667fa8359019110c62188d78888b0c34a1640c18182228a220c6a91b9d09de7c686f11ebd084613b92b9042204e47bf8a3708f110fe1678e36887b0b3c6b7443ba9f2391a21bc64f074110c627d8e46821304247f6442b8f1e1f448d087b30cb64f743d1904724c109de02782772569025e116809687bb3d0c27d8dbc878b21448764387911e0e1a1d0c78f0fa246821c3c54711210cae1e083bb041252e214fd26b0d921f449c186188523422c7b0426b8f2a2fa2074c799062203a2131c0490a8e1dd404f8c11113e227409d887f111212e425d84cb0e5a22a2116c065041b1e3ca1587d10f66166413591a080f701ec00c40db8b8a036a084c2eb063204243f741fd891e54f20b5c7430e8a1322083c6ad10c5025687c82110129025e04b81fd020e4c6c00e84fb02d6388456d820d02d618ec2a3806509f64c6c164822d104e0a7c6f98ac71c06105413186c11709098e04284fb26360a7c1e2855d17de0a442ae85030d5e0b2498d93510dd60d9c3d7868908f64bcc10f80d703da098a15bc55d0a061abc164931b1efe3efc0f6831526a21bac1b387af0d12098c97980d6853f157428184fb26362fbc16492e3202601442148291865a109a116c55d0a061abc27d931b17de0b247da8fb3111215a47bf8fbf1c0607b418a85f726a21bac3d7867b0d12133c97985b5042a08b406bc01101ad098e380826303d5085628180db0851083698d84fb1c8e2b6c1648503215e2efc14882cf044e38dc174957e82d733bc2a382c90a06013c10a4107812e07f40b5801d020e0834125c6af056d0836032855f041a2e0c6b58d71225614ec91792bf1ade07ac4348d650b52030c1c2839b145908360248cef113a22847da88890fb254a433d8063052e4cb49688e46820f00740fe8cef113a025c0b58107041a1abcac8420d803a33bc44f887f0972092c328889d11123ed42a384ab08562df45c08d791f7e51ec31193fd1f961b6c2f1886282d708340b5424b919e33ba106c5430612485c688873300ca1abc041865b043105ae184801d211605ac1068ddb0463151ca4090de841b150c31d854709560124677889f113a22847da88890fb254a49cc92b50e8608c46088063028204e414d83a103e60434106886506da22dc2f085b88463157c73c8c5309d23af20b5c5430a8e12ac5278cef113e227443f8fb5111205ac11884bb0972193c32886c70d46013ca3d862327fa043443187430bc63f2a118c55f1afe314c2748d9083fb025c0fe931b09f639141118e53009e0b242a38503042a2444436887d2449085644f889d10fe222425d84e7099907f604b81fd1c4e088c6bb8e53009256ec1678e3c83fb0cec00e83090a8607f490b864f042a0194845832a843315741ee8430842b1abc2a3829f122210dc12541fd803a01940fe85430612422c7c68d351e8237640248c69042a3dcc06f8e99034e4ad4984813b070a1f5c76f880101c604042c28b8a842b2b2474c813b28a907f600e80650a860c2419d854703fa013c1c389110eea08c421b87d510d621f425d864f0d8a1dcc21a93c92822095c12a8219042a109221bcfb5111221b47df947b0c464ff414291a88463334c20d87d518d2037c1184387809e227420d8387086b0b3c6f3441b9e9e36ec436835c870f01242a3889f113a228443f88890fb212e425d939928224ad4329958483fb150c18481fd122256ec6e88f811a4201244368c690faa037c95a8e9283fb22744508fb50fb207f40278387256a4b446f341fd80f62b24118411d870a040208ac6810c99025e04b811503fa007408e84fb0836391431d8e2d0a8e157c71b89a708fa06bc0638adb178651e414b82be886315749e58fdd076d106e3578065075315749e58298865734d414cc54301061abc14c411d8d5e151c032811d06560ea4716853b245e4afc45f896f0b0a1dcc0df43a98c76106c27b853b0cd248bc95f843107522e0c3fc8af2886335ac6f6842d8276304220dcd7107523882195ce451aee389c1958e32823b157c845811d0c76106c6e08c1102763a0c2748c531d91106e84585430a8e106c1d4842d1b0a013c20a8ac71b2d10b631d908b0abe2b246e5847d09d2117c6cb441b8a8e157c6da804919de227c44e88a110323ed43ec92b51cf213a42b48ebc823b1abc6ec8f5f1e823f543ee8851023a17e47b9411d854211f417b811d069d0ea66778f7d1fa9045604b8547003a0ea427d81151c4238b47228e470c761bc4159c8750ac9045627d801d00ca0454159841b1e523d842168e83009e090411382cf1f4e0ba400c8ec9038e1f6a216c04f15920b3c00c441b8a8e18ec27d8a311e86106c74d81a9009e150c25582831f7e0bac12087ef0fe61f0445d88411056476c287836d0c1e))) (q (ReplayFast.packedGroup 6 0x2640e690951d05073604c802b009e0eb484a944b1d35060e8458262824702642a384c70246007486f8c53113a3fdc72c41238056048c0278099039a0eb40c141cd83b21fbc056802d0132151c25585431542060c04d82e9039a373c1e586a3136a3a520ecc0991fda060e27d8e828247082c01581230132151c0c181d90ac60b5c44e87431f6a487c73a8c1706ed076604c86f121163a0a0c1d08b03b1048e04c908b1b0900ae04384c70056025207bcf7f1f7e188c9fe8461050a048c0fc88d9104500ae01594df005603dc0c1821104423b3c3bb944b1dd90886187803701a2099c2a18049095608841c48f6d10da4b44a2a87d510fa1fbc09f8063097212ec3e0858f17cd0886126829884230264223944b1d4d060e04c802b01ee060c7fa80ad1b8e090c6ce41838466362a07bc02b29be00ac07b820b049a08ac95481d3030647dc0f0c87d111254a402488870fbe018c13f80610a8e4e6408f85a110da46a20c1c24d2552063c04c8183053239620c1c5e50532006402280990a8e0a641f48259053903de01580990a8e4aa47fa81d3015a084407b8d7b059a16341b8938481ef151c07b91f70b1a14f443e938510da19dc6e940f78eee088c6c6402b813208a40c180b30056398476183091542078476c402b830602cc114802b041603dc11041e1893a0e14178839314c103de068804923a20044184854306760174022835b097212ec2c2858f0c9e485c1ab8cd308361f5444e8b8b00c21dd4362929703c203dc3ce435786120d6c1c6422181660c242a180991cfa0d6c25d864f242e0d5c7534183845200ac1108ecf03063b0a110c02b045208820cdc19b01a209041f487c310364352110c37907a6088c11043d381a2012425581e712220e3443e85a110da19dc7b6438d809212ac25c84bb266e0d921bcc0991cfa3a240c1cfd505421f5c3ea946f10fe1bc40c142298056012411480b306f247dc44387df00c60a5c184936486f302cc04c83791cae150c184835b0976193c90b83571cc50de6059854306120d6c25c84bb0c9e151c25583651b9e1a8c36343658fde222c44f8fc1122108a6015805d096a098a015c02b045245040598dbb0a860c245508dd1009e0e2421a4229805602cc2a3822923ee16349c2836526360dc643e886d0cee367a1b2c4a304c108a60159141016602646bf8aa1009e360c11182cf1b1900ae04c854700560d9401680ad04520dc472c91f70b1a21f49c2886d0cee3b42114c0ad01323a247978aa1045200621b8c3710a7a098424d801886e302642a18aa101360064174811104463a2a1b2c0990a8e371c6c0821123ee163443e938510da17e46e44229870a140c60088dc80571ddc015822904463bb2114c777013234640e6c2231cc500ae114802d015a00ac0e6824381a21ddc02784ab1fda1fbc3f8887f0f82223425c84bb0482090c5328622839b026473e8c39187a150c04d82e9039900ae68c8167008a00aa0a9c203214900ae056802d0132150c550809b05d20f2c18c8c250056054c56e8a7884531ddc11482231bcd08a604c8228859b35ec8fb8d9c853316847f684b909761fc47da872d0fb2223444e82cd2791026684d809884d316d40ae85d684c7021c26380950132033a108cd81003214f46c940d383764a42067c5430416151c25580cf01a6076496883250d521fbc7da8dcf10822274a018f291d92476c0dd81ff05d241ec38041d9844608447b040d3809e12ac6c28dc11b6a3fb408482410fde1aa43e08ddb01a20762067c263019e4b443f782691941033e02281731222033c06991f70b4219dc79840d39cfe305414c40cf8482539437988eb11620a748fb858d10fa486444480cf01a616e49fe429d983a0a647454263845236049a0826284533fb411487ef276a35fa131cd811b9219dc8fb42298482013c2558fed02121fbc3f886ab0d5a21fc3e0888d23ee12e41bc93fd1712466a0ecc4151b2d07367f6810904821fbc3f886ab0d5a0f4c43f888d0ca612e445593fc82e7227c44e817310fe3ed4444822b097212ec7df86230b16076204cc087098e02540e6934f008a026404384c7012a42c43d38229092212843c6863318c614a42e288ef120d092e2ae82190d024d1a118c0b316d505d62fa83b68133021c26380950132150c41d414ba9f63b82088c1a306c9026601a8087098e02540e68543255204aca7182e9013248bc0a587770221052e2558dc91bb636f41208fed009e05743f787f10f8621fc06686728223105c6d84099806a021c2638095039a538c174812b2552422c04c864f0222052c0ba8f2904c63cba0bac049044d044604384c7012a07349548035025605d47988f6102ee04420bac29d04210446488946f114204443ec81748133012401a8087098e02540e694e305d204ac9548099029608c41138f288463021c263809502ba00d40e6812b255208c4125822104c732ac657836284970124031829709561a6433d9529111621fc09a84bb019a093c3e041118092151c255891111224e14450824f0b0a044406687c282970ba41fc94028133021c263809502ba00d40e68ac902564aa42a1820b013a092c7988f6d00323d84118814b25724f2448883d102ee1bcca7d88eb0ff20fec7688099120a0fa46288af6849701242a382110462018c14b8f970d321fc433d888d2a51) (q (ReplayFast.packedGroup 6 0x3dc08181ad0c764afc2c2953b0c2a177c3b988bf0a42423c90641438ba61e948fa4103a58e013c27d853b1b3a10541138de681ef022c3f08fb51efe07b47df87e510061fa441980d701320cec01f84c7003a450495f92270b0a0864a5c912b0cf236346e9824106420e14081814904b5035e04c80d701e3151417980f681af026409480d705e6022c3f08fb51f7e0c540788143098e00742a3947b2a3606b435786cf009e12ac444833b23aa1574375867b099e15f42dc94cd116503c604587e11f6a3dfc0f6804f0a8e12ac2638199003a06b431d92c728f6022c3f0810d0fd21f2441982270482475469d8ee1019a17dc0c683e305ca143c35586ad1fca230439485790e0e23c43fd88cb01e20a120ccc08b0fd21f248a0927f1bb5035e6ec946d098e450400e92c71dbe140c1648d350abe0cec23b804f0056151c3f487e10f923ed44448fbf1efe0c540f685f703321abc2ae86eb0dda19ec34487af099e4bcc2da80d7042a1c040c68ac1056d066693f8f8c825304a41164143a282151c04587e1236e21b40a18dda82534e2404c4103870a06c408040f7809e151c255808b236e1f844368fb5111204343118743041e03dc0cc931881ab01242a394430b4613dc336865d025217bc84e818f0206022204cc02b098e098c1178291012e387404c8e33005609a414e8d6d0a8e013c1058be517c212ac03381e1044612e425d91f71c6a162c2c386090bfe19441b28def10da218c40c94fb0faa1a9c6ff80632822233406a82a3101a0512134c02b0a8e24449c28269113a16146b688890a06059c1aa42cd884a108c1f583e72aad0a56255834284d300ac2a38911270a22742c2858d111237bc1349398852308bc13184c705222fc42018f2f2b1e06dc00e861f00310a4613182f3091108be117829104c608bc1d982cd00560a5416bc2231af10b3613184c7045e025c14ec16712622d7c9e7422f84c60b5c14e82cd045e1222166c26305f21222117c2fb05d226b45f8822f067e3efc3f78fb510fe227425d87750c9e1824a168f38845f151c488889d1f6a22247df8623063a08ba14ec40304c700ac14e833d04c613ec9b98d6c84db09b47444263853a0d5c1b8833d0446131c166801d1286098a166c4f70216151c263853b257e19a42cd82cd0d421a5c144867b0e92479c63485db05d216d404595810991098e27b853b0cd24afc2cd85a90216371c67d804904c64a5a1b8c4fb06790d5ea7c833d80560a747168f2904463d84179833c8687217c44486d0867b00ac716854707290b763c486670f7a1ecc2368126859b0ee46308bbe853b088c16e829d059a151c91f87e11f6a013c14180a685bb0a74166844b053a0b3411184fb24b22f3c5e5802b257e14ec334920d0b52166c45f8961252d0b3614e8223059a0b5c7a142cd853a088c16682d78a8e1ae2166c4f707ba53e4913866900923d3c73f939f0fca1f6491186a0853b0a44111804f075a00aca728430852300ac11187771c510a1632a825e84cf03348ea42638d420ba414b891c822b13dc02286af257e14ec33488bf0b52130c007811484b31fe438d4243808a10aa119c5030aba089485887a7046624dc357855d120e31b4213423382ce321210cc6690a7613dc261800f0d5e14ec33488bf097e130c39a81158026045410c4229a3ea4afa110c3432395079e2a3946f122246dc44e833d274107467da81ed014e0c543c68529120d07368fa85dc8133042c106402b805607340e490c8805700ac04c8087098e02540dd92a88133021c263809501320734067c1bb01664d9a04cd08b019e08cc0e882211eda3d7c797838701323a2402785470956079c2b1886d0faa07660318255044d07463bb8229019f422c0e680cf03a20762067c233009e073404c81d1075a033c6f34233922e0732114c221045253947a04229852a0a62110c05d04c507661318dc6839b0114106802a82f3011426b4123a08e4aaa088cff51e5d02b6027819b01231f1c28794648057422c04384c7012a02440158edf01323a6408880ad005a4c6c1088ff51ebe3dcc7a084ab009e0424287819a822302440158dd9005602640488e9900923b7c2558543022202cc18494df15423d047b9838505e226c41f48a611f1a298c82a8d10822300ac04c80911d323b7c0688f5f133a3d041ef944b04ed0246048802b010e131c088812306124c6c04c84c71cba365c0ec801d0166537c5508ebd1da60e147698ebd093a39c4ab141118122021c26381110247494c04a41118122131c08894df18a60072088c0910612150c0158099010e131c04a80b31542044406880b322ca063c55083092636048c02481cd01662a84184931b0a860cec2af84c700f605e4120849d14ce2f1473882531511073606885e50a8e12ac0cd921d04463d0a091cdb51b960bc424e83851ce22982088ce791d1a0bc41f4811114c63a6c8038d1081230244091802b010e151c25584c7012a073401b82110032088484a8ec88443179406892a9031e512c90e8290839b07347fa80ad212a365ca258049075a3b820ecc63b0859060e31d801c8123076404384c7012a048c015818309f600b410880191e523b24255804f012108460e98abe83b30764015818309f6013c1d682231dc1076609181cd81a2013c2a384ab1fda1fbc40c8dcf05ba225a091c1230056) (ReplayFast.packedGroup 6 0x26b42448ea701ea1af2015c0510016059406c8bf1031e013c007802b0d5e03c467c809f01ce00ec10782e9246618f4a5882970faa21f4217409f81e22fc404f83d881e31abc24482e9069248cc31e409f8d5e2fc40c7830d24664e74362863d052e122415c834904d901260de8051011a012404f80f0809301440448915009208848fc409f8a8e014402784ab17e207841258fb5021a3efc2a3805126fa003c126809f04560cfc0b5408d81da01440468dd900ee014407692731b8d02360768199044e37040078051042a088c6ed8a5d0fc64e7c0468cb51b09089e007805101da06649208215898e06dc0d081b3035a372c6cb8d85042a00720ccc05100ee151c0288bf103c206dc61580ed0332089c9398018849721f444e84b90c121dd2024c0510092003c1268547011224543f087e511121f649cc943f00c6018413f83d1023e0a9c41a88d5066a16e438185e1052a19fa0b5c0510a8e05ac007824d128608ac3018609097221f44438889052a1f7c9cc943f1fa6504408f827f235108be02487e50fb2018c14b87e1111250fc33d91fd001d08b6112878c844f01440c780ed001e151c26389430342078400e82e90a02221c3ef89890ef608560ae928e813f0124028809f0e8648120f0d3cd0c12251a0ecc61f003906f61f0800e82d7151c02880890fc222240b587e3113e1f9444087d9253a1074024846f0a9906661778d8082eb472c8374173871e073c9e3415f82ce176a078c4c7035a03c400e41598b4e0ad20a4c1ad03563e020a2c1b12481041e201805081e306dc0d981a116a63a32076c38b001d0366335800e812b14fc0de4051812a03c40284095898e0144105809481ab470c00e40518446003c01580510cd6035472980d9001e09340158e35020e391c076802b001e19ac027854705860d643f8888d2b521332083c4b508750356263801d00a200ac6018bff001e09342a384ab01aa05d46bc92211c8e05cc1158775020e07843f7888b08650356263801d00a200ac007824d1c6a052472380d501db0a646bc40d58056052472383590fde1fc443f888d23ee4ff46fd85b502b24f3a028c0d500a10366181951280a3003c33584c7003a09342a384ab02920144024815f06760c0c919939d01ee0664a08835d00c60f44436887d097212ec396836517ce1f042bc80ed023605144058811101a036446888a70cae164c3528dce833300ac2a384ab1c8a4b4435487ef0fe2373c4468e03273207fc9fa415f898e0074028804900560524007824d075a38cc5f08be506c638b2028c02b0292003c0af81751ae235dc015854709564b4435487ef1b9e21fc6b391f700a105de9da87ee82eb02e41a5415f8056151c255804f075a38cc71692d10d521fbc6e7887f29350526910800e8253003c090c66b0741041e43f809909720e642ff886281f31acc0ba40d78d524b5206ac00f0cd601141d040998bc6041a04bc1ed2a9d019e29d90be80cb14ec1e3400f898e003c04b80990056019c03291c31c510196015800f00ce151c04c806501aa2f6c5ef833b09560d74436887d113a12e425d87750b0a1cb41b2942b1c4e17fc2c3812081ab0264015800f00ce035471484c72386025a06ac065001e00ac03380f71c420124263809701ae0262033c065098e003c04b809901aa04a407c804904160cec01582230c3e46149cd8bff180638fc72980670ee624440bb81e10ca2194c25c91f70b0e18245b18dfb0faa21aca7d80631c160a8c12a8257059903e6024838701ee076206ac4c7001e025c04c80d501f214ec33484f70986040c19d8449094655743dd87ab2b15040e0aa820126f103e601582231c8d03560328099098e003c04b80f909ee012419d844901ee018409987b701a903e6024802b0c3e10fa06bc4f700c204cc3db84a30f761e9406b40f78faa1f6443694b281af13dc19d844900c2018c09982970bba49d4a1a40d5862e4842032c4c7001e025c04c802b00ca45046b54065898e003c04b802b00ca0b5c015804f0c3e10f2032c4c7001e03dc04b4051a9f63592007c09900ee026419d80d7001e082c032805101f2250c7aa810301160ba4a7c80d4820701242a387e10fca1f8c44487d9113e50fc9cc806100c6158c08f814104fe0a9c8d48835052a0cd49c640f98132035c00780510416019401594f909ee13ec5cf92c70cd24afc29d92272256364490684c303d617dc45f8011257901462a28cbf041601946da82c901e23d040d692c71d7a17dc0818e7925c6037402887ef0fc6528486e81c31132057c89a405185924b8c0288503197e131c7df8315085203e2081cf41009e32fc032802b0a8e131c073939f25861f840f68fb51f7e0c540818307056e03e2081c1eb0ec603e4239855d26a103c6105822c801f035c00780f081ab334c73e86690c3647ba007c09906762644263801d001e03542a38099067605249b182e902064e7c9138c152421052602784ab0fc21f8c444810d287e1d0c8f9400fa9f213dc8a08b9f1b7619a495f853b244e16a490684c31afe22fc007939f04961f8499e8dbc8207334c90840f1898e007406b8099067632e465e80f11e82040c6da91f30fc64dec9cf8ebd29f639e2081c4c7003a03de8a0809881e3026426393890039035e04c80f105e6035c04c833b007e04a404587e10fce3ed44238f7f03da))))) (q (q (q (ReplayFast.packedGroup 6 0xae405e82b125310bf630f82fd0156011c863830d00660d0403384f90c9e13042c2831505f6023c3f08fb521e63a740798f44862b3d340798ea4861b059c28181570f6e057c38782dc85fb02ac17d8785218e011c17e924705710bf64e39254842f085c7c7416b82d653ec10742f39dd653ec75242b99f160ae47c142e59dd6085c77142d780563932169ca9f1e850b362c69110858306dc65642b9a1e63d7215bc74909b10ad628182c30cbe1a82158d2731a810a9e3f780a8854b1ef423687b2851300ac72040718d2e1a8433d8289099e01c4aaa42a3815603ce0d880f2853b569c8c942298d621acc11442999e9239343b48f6683c33d247bd83851d41066e0cd914900cd046e18488070f32469c8f186b503be046c0f083fc852b15449834291861200dc147c2bd04c90a160ee8e2284f700ac7ad427986662a0213bc64f232507ee0fd884c84e30ccc572426f808a075c00d426d80860b3a135c55104821aa419282f1237109a67da885f0da645c20afc5dd2aa6057a132c66b0afd098e18d8a80827b04f41fa8085076d08662898b18808f1abc2ae90b1008e1e9c10c40f7832e03da028d4dd00a1009e043802684bf152413840e189d603820a4c14924b5055e0ab93c0848714fc135400f849a003a00dc4eb003508d63a28fca84471c8415241658952475a076c551151d011e85880470cd60c0c9198165008e01a433582bd20fe0c0c5cd881300760d84a93866f046a088c07682430efe1c6c0b1859d0b82175a0dfc1bf0039090e0228d40845b007478d4225892212840b393c2842b085400c82ef1c71085617682f51c5d03b602386af0ab61a1c1f680ed042a0dec1da806914b508562ad86af0d0e0fb441c93cb0cd6460c34687b10dce0854160827b0b92246a076c6af008e19ac5cd855b0d0e03b415895468433293410c420f841e02aa10cc8e7065e1bb210ac7bd0f4647aa0b5c16b0155083e1078e4f036a37da107c1b703623a8a0b5d57702d6393a0f3d0eb030d059619687a926a104d62e1863880cb09941cb86c4808f04d4023822300ca35040b241e182360eac233901f08a1046e227844d07ae407a023c0650ab61a1c35783ed2796046c19d803f008d04f63b783f6826b019402281648237020c2a192a50ab61abc08d9182825300d42a194e30e62026a08dc68702360a3c076411b8ab61a1c41c862509b5023601a81c129c501960468065044654147a2408d80ca04a411195051bba39240468f6301d70be404580d585f2090418c923a811b088c03295051c9204a46ee8d431a7e03541838b371f0612a41ff804304820bcc04587e90fc21f9491d88330f7e1f6418a8323064203ac14b8369011a0d9a075c2f3048226ac12d805f01d60f2408d87cc81ab088c7248ddd0156216c17e8241082648ea05ac53b0d8604f425f4065848604a403280b5044654146db40b580ca088c05a8f471c4e03547979183062a045616987ef0fe23ed43f187d9113a022c9e4834927a503561118f4700ee23247a040b580ca02d411195051c4502d603282232a0a02d46608cc5022a3cf4615958f041e0074a3481e0816b0194111950500ee045479e4065aa0a0192023d33300ae3e6c02340a5860e50ba032c129044601940528223025202d409a923e816b48fc3f08fb5008a2ee42ae8afb044a0c540f3878c814b01145f98d730a960a8446381ed0aba08b2032c129044602940328f65022a01dc7c240658252088c0528065016a002c03b8dc319d63b2c10a8c2b28324dea05ac129044602940328223008a035405a937b026b1f847da854b082645c206ac0450432375205ac2191db50196111806500ee3d94ac78c2b003a53ec742406584461abc05a80651eb502d61118045026a34a46ea82f30a96022c3f08fb5016a45c2052ce2f1c9635cc0528e0518a60352052c5f7122e0294210935484af13ec7ad4129a2c204a2125c829104e20647da93b8837b0be43cb405580aa13b2094c1bd008a04a2119c63b03de4a52117c2f71c7108ae2a58f6514463b2a113cad904be16148774221805a09f210acf6518a63b2a100c2011e560bb479a420185e20bac00c41e783da4f520f0c2f31e560bec79a41bd844635146a08232833700cc27c859b0981053601d838f039e05349e241999c62039476640db8402036a079c385130220c407987e4812309041f482f10336034404841738bf6347a07bc54f009e03da056c0d107d2090417880ac807f00fc23b416b8346381a0b2c6af075102f629f86c3017a1862012c30d02e6009413c412f85423e5c68d812f0fe104d629d841482531abc2ae8128825f15c402f4129a79608ca086c1d322c9041e95487311fe903de0f783bc81eb08440648c1e81e3068472f40ed96421baa06cc2ed1ed1027e1768f5c80a3360c0db8d8a8057003c910802a80930bbc097402b805601242a3822e80570144044808b05d2063c137802a811b125c0614049809203b40158baf02510126083802b809202340158d331a5e0144007824d013e0cec51c8b9b05ea1e447b9409f811a012401580511ebe079c11182768057014403b805100162fc40c7804f001e0364015809f01ce00ec0788cf91eda083c52e80f705d221fc7e98135052e49da078d27300a1027e015805102ca03645f8800f013e3a240d884450031027e0288bf10eee) (q (ReplayFast.packedGroup 6 0xc2409584c50d8a063c2c28773037d06de015908b24424b4c711826d1c7101ae152801d0abe00fc13c8405005601ac0cbd39f00f31c643f0406b985e44ac7474023800e422c0118079013a01ac01580e31c9901ae910820b00d6157c01f84df29ee19a42d4859b094646143bf955d250d05562ac88fb0b86412c0068017206a2f8a035c02b1e92353c6a8855f007e4afc9138229242244ac2c28ea1117e0ba40f08f7b03664e7c120877300d61fa491d813f026e21c4190900480f3008c2af803f0946557427b87bb0f521e8c0cb865d00f205548f38f9b0d124cb20cbc4a30f761e8c3d484f72aba562c34b81550d0207320a5c2ff27e1008e845855f007e008c071801c80470b042a5937d0045038e59a88fa8047010c2a5802b180a393429d92dd1bf62b1c70582291569001e0a581b70046038c003417d90de108a071c549019e365ca6f810d1b6a02946e540079b4e152435480e30bca07bc0cb89950fde20646e7800702f9038e18480e31b9600ac6ea82dd1b6a0706a8482ce81c7365c2a181c7061641ec6da809784820c9435485f70e02062c0f683e3152e2652011c1b70296025c01140a58bca1aa48c482f10f9200244304097819e0434059802b29be47440068b6f0fde210404b8081246a3dba04bcebd06be3b4a011c55f007e052c0db8097004602dcadd8f09010317942a486a916de1fbc40c8863000e315a011c55f007e052c0db80970a9256ec011804301020a546a587ef000e1102040c2cf1da5008e2fe80810c76152402180a5006a038c14a85e503de352c3f7824b043e0ef410e8007117605046e792cb0c2211543538729080e008a071c6cf1d7a0c2414740a58bfa079462992a91d79025e05281c1012e09b478440978abe13a40e080a50612150c021863b0d5209045b78325059e1fbc3f98d0b1d1a21044158c6905ce3f0c386871501c60f8c04b41c18d9e07041488ef28383079c0e0863b005617f416e8f3d1cf22dbc3f9882b05690b763678290856b3f0c10bc1ed05e5079e31d855f16de1fcc41592a9197e0c242a184e920f631a473c870d0e2a3f0c0f681e6814b157c3678217049a071c18284e90f22243c24c8451203e52d460680a4842f071c2a48b6f1f6a227486f92a91de506de2af803f036e0ad46ed41b782960b7410b830d008604348b28f7503763b840db831585e20022186d1c3042f0b742af803f029600ac1608f191f0e18ec2a585430612010c78c9235001a04ac0c7830d1dc2179498382171a950c3691a800d0a8634f4126827d09d23dd474d82f1070a31a4386839b16790bf62ad84eb09a648aa16ec14b05820a447a14217800e0f6a0dbcee1021a08c47ba80911d35052e2af803f029600ac7208bef0bfa13ac2ac923505e6005c02c8057002b07f47fc958b083200543de414b829656ec10b8dcb1b6a06dc9fb87e90f920b041af8dda842f56ec0a582dd042d0bcea5c81fd09d648d42e1904b2ab201642ed85d30be6127c3de816314910b768a382dc85cb156427592350b86134c02c85db03fa479a16ecf3304f306dca544217805656ec0a585fd0abe00fc13c80471f0e3dd42a58043036e216c96187e103da3ed417282dd260e3b842ac85c3042e17dc97042e58056157c0238f8709d6128c8c287bb0f1247148258683073909e601582791e790b7678c950500390ad60158dd505472ec459d4279997e2cec7a1414b84f20ad401d814b05460aae181828e8297052c6e581b70a960b746d382ab21bd0b7601d82c10606128c15e866b06ce4e74919836129460ce2155c89f0fc60aaa160c55f008d052e2af814b0416030c15e936b0fc23ed4181837f06d10ae60f69578829700ec15c855f008e01a45cd8f191eea0e0c3b98faf02950ae615e86cf0606099215ac2b500560ac472042b584f200ac15a82b90562375215cc2c129510ad6015855f0562011c7c342b189d649ea152c54926f90a16ab98284854700ac9058e40850b0bfc92242798f222e6a112cb2d15c2024c53b42178bee53aa0ccc02b1ec905ae0158e4a82cf431c795415f80563e120a9c2fb04bd049e44f88410509042e0158e2281b70a0c13c407180e2011406d84f90a7600cc26186610982059c3db91f50f4a1dfc3d940db80e2011406d820d0619036e0b38071008a00bc06d80df0a061edc112877f20a6049c3d584910f7503c62a592c280e301c42a1883b09f6059c897802d0a0624c40ab87b702be1c3c39a822480e301c40788feb0a7e1e3c28680ab008e3dac192819881e338c4078853b006633cc085819b0682019c27c91c90f4a1dfc796864f09823a1c3dc858509360a8a078c61f02ce38c47b48cf3021602ac10b80471ed653ec26e8ecc80e301c40c792eb0c3e05aa038c0f100e22fdc106407181e213ec72780471ca215445fd8bf702ce431c724804f056200bca7d80db01be381c2f28503126216142d682250ee61dfc30990530e3622e434b8127056a1a14444807102a5089628187bd054a445411242b182ce2fec5fb82178a06055c16e815e81e30ac40c792eb056205ac863849b031e03c40ff904881e3011c28f82b9042e0be4179879f01e23a8a10bc2e50342085a179cf4b03423b0215ccf9503420bca158c2fd20c63fac29f878f0a1a02aca1582fb0bd6011c86382430b320b943c787d105f6011c39787e11f6a) (ReplayFast.packedGroup 6 0x16402b84d30bb6420ca9e91e68047005c08c8007004638cc70780170abe011c0cb8e348047157c090804700563d947828f6d0a92010cabd802727f655e49bb80228243157c023800b185604842a5937d0ac231fc44e88a1008631f4a094121985612a431d8f0718fe1524a0c80890c06182425c938504d221f208cc017000e00ac10581191eca38bc6758ce718563a14a0c94fb26f63b2a08cc61f041630642e180190ab2157c023854b0952010c09082930256002c61580890fc21f8ca0c8fb50e2e227c08c8d00825730642af80471c6a02046ff4121895238cc7b68ecf033e02243f087e31f6a1c5c44f8119a7d61b4c9e940e38f1e0a7a03fc5410be2072403f4017802e157c01f820c80f717ac2ac908d09c9005e1608007002e038c03d855f007e04640158083024203ec2078c5326aa3a8415c8e6281f712d407d4121800e005c071807b0abe00fc08c83090a8602742a5802b010612d4254803509d204ac0c780fb0c76314c9aa94e703e23b9c637889f1142170c275887f06da12e425d85e302b62ce45a5865104690466003801701c601ec0908301057a04640348b9b2552110c0e84119857a0c0425481190976193c871815f032f078ca73415fa46a0072090c55f007e001c00b80e300f6020c25a812100de057c44088a129ce03ea0afd1f71cca304c607815e8243157c01f8007002e038c03d8083096a01bc2748121016e312c627815f82b6539a08cc0430a9621f44408fb5114245ec9f594e728a207b436993810232217a090cc5301f7005400e407b80f602cc0158309046247441ad800d23ee48d4750407ba9be01bc059830922ca0434118835b037601ec8fb80811cad038e00380170abe00fc148802b010612d407180151e8d038e0158083096a01bc00a8f9280df010c03740178582005a01cc6a90bca068c1f4914b2439005e00380770072001c2af803f0056393425a9235002e005201cc00701c601dc015816b01f60c0c335859f00d200ec6fa91f7173621fc409803881f700ac71180432b76065a071c0070abe00fc07180c3096a13ac4a58015a46a015c2e184eb0d161564269801505e5038e2af803f05c902562c292a68073010c3eb87ef279256b49f54007812a038c6e080fb0072001c6e3802b2606370a07dc0fb01c602546e080071b8e00ac3188dc281f70254071802b1b8637040038dc71b924c7c04a80e30a9635b40e68db081c7038c04a80071ebe03ec13d855f19ca00fc63840fb812a038c13d950501c602540038f5f01f6157c01f812081f702540718f611c5a451c79440e381c64bfc04a80e3000e00ac5a28f6481c70b0407140279d9e009c78281ef297d02560af8095000e376407d8d09005603846ea419385e2344a07dc09502be03ec0158dd481f7057c04a855f007e001c6ec82a31bb635c42a486a9064a03ecaa58db482bf001c04a815f29f200ac6ef416983de344a0afc55f007e01e204ac55f008e0254003855f007e05a4845820d02bd05a604a800702d234240704169968a157c7c6804302d23c5c0c984e91d3204eca2a8f8c8327152c02181691e2e3b7c98387ef1082064c1588f40832756ec76f91891ee505a60598aa129be3dcc1678f40812b0b0407180070abe00fc0b481b703d600ac7c68f871e324534a5f81ab034a064c7ba8e9b1dc2169c04a41ebab7607aa10bc79b290907ae0b4824b03d6085c0d594a8842f451c10b41eb80563c5c0f58f84849708347b94217aa963bca0f5c1ab042e52fa0dbc55f007e001c0719389036d07464098c23072d06de0b4802b1f0a3e34275927b228e3d020b4ce451c8e00ac720804317de13ac93d8e21059e493471b40e3800e038ca7c8168832f0b3c71c416982d600ac7c9914724423d1a078c74b056d01e633494f709be14ec3fc86970e921a0c8fa406d8b5e0712003c2c1000e01b46e08079007200ac4ae8dc280f3001c0368dc11ada372403c80b5854a368a03cc02b036e370a036c06d000e09ec845800700da152c13d802b1c5e010c03c80b51d9606849bd80f103a21f8205ac5f7122e00740d68421297d01e60158e2f19da157c01f8f6700f205a476585e503424dec3f3884709ee19a411480b480f300ac7b38e2f003a01e49b54169805653ec0cb8e8480db541407180070abe01b477f80c902d207b49aa41698c7655e476481ef149501b600380e300da30642af8169037f4ce407a41699d923d84040801880db038c0038e2d00da3bfc0d694bf03de07b4abc8ec880db38b40218ce50abe00fc60c85c31d92068407881ed0c6613ac91a85db0f5605a4966406b835e068c05b402383da03c2003c007004601ac036400983421794004406d8abe00fc03681bf00562ee435b41bfa40601b492981be80db157c02381eb00da079e0158de080db079c0158bb91b3206840368ae91b6d07ae901855f03ce07ac0c180c300560dcca538db683d700ac6f094fb1b0e4e7c3f487c9177201b493f8db683cf00ac6b9406b80d6001a004c6a905ea0fa40048a5680d72d1403541e5981a0a2a0e6c6a904a101ae2af803f25a601aa03ac1ef00e901ae96e81550abe030c2fe84ef0399008e003806b004504f61fb876d0279073626f85fd244e07ac519406b81c601aa0dbc55f007e0556270855911f6170c269805902aa080caa8406b80d606da0dfc6690072))) (q (ReplayFast.packedGroup 6 0x6c6b480590abe1bc42a48d77291622747da8051008e008c545802715dd014602c86f10a92005c005801b1aee35a46b780c12915006e2828058802f006c2af80470016005c5e7804509c9006e30f80590abe011c00580171af2379c6e982fb18564f346418d8c802f005c005804500a2075c0518b830035028e00b80510f320164a01875d04bd0146005805100b2005c6b7853f2806227c420878f0a1a270c6b340a18f1e0e8482e86670cb60ba43e885ef017901460288058802f187c02c86f10a92002ca01889f113a1f8c00b80511ade35dc7d494fb1acd014619d804904bd005e9c280171aee16346b2401780a20222005c55f008e005c015800b01c2048c051801d0222028408c8ac90d6a03a47508f49110e04ec150943c823302840708017024600ac2af80471ef60bb42af80470056354402291a10c9e19ac4278f488143044407080170016048c05185490de2224432793850a36500c45188e50e5a227c00e802b0952048412692a903b6046468680a11d1d046637880c12805028e051855f008e075401581191aa205e208cc1d5255200ac19d84a90a921bc4a018891270a227c451864f11ca146c08c40a38056157c0238e4d0a921bc49c2858527ce157c023802b1c9a500c45188e50a921bc4448889f270a0cec25482150145028618d80a08247005c552811101c2005c015833b0abe011c7c985a123ee3a8408394e51e910486015833b09521524378940311224e1444f88a311ca046610080a28223038400580170056157c0238aa51c9903ee55280168143162405040e18a96005c2d084b90b0a0d141a887ed1f31028e42081dd0e5a1aa4051857710c5028e420831b06ea0282005c017008a028c00585a1086e12ea005c00b0abe011c177802b04be022c7c98d4f2b1e30aca0c40a3802e0bbc87e40a18142513c43186e10dbe1d64320923881431d043a186e280b3005401cd5bb0041008e0118c2b1afa45749be40278146359a011cd69081e359200ac0150042009c0118541039217c4184907b030e4af48f48471014204f2011c015004e17c40158017000e157c01f80391ae62ee49308599004500e601380150abe00fc29f8ab50d62156404294850b06090c3a38410804f0b0400b80270056016400e8d991bc200e46e64059804e0054070855f008e001c00b8021004e0162052c53f01c5016602c8da51b2a35bc6e9940b03de54743f0405980ee359c6b48d79007306541f481ef0221005601080170abe00fc00a802b1bbe0bf46e88de70056377c01c82b11b7500e601581c11bbd005600380170042009c01c80150abe00fc0528309011a00ac02c840f1b0d016601c80070042157c01f808500b1029604280fa802b0b040158039010a008400b8007096a157c01f80a50abe00fc00380170042021400a802b00b235ca00ac085096a2a3400a81e680b312d400a4039804e005c01c8d9d1ba20fa46d680590abe07bc08880471bcd04463548325132a040e3f78819108201be8a5817a8073157c0238007002e009c254803900de367c0158d99064a18ec9fd889d016b3ed4a8493ea80df001c00b802700dd029600a8dcc80df12a4629803880d7373c3f79304807336bc6d280b70a96179419286a9236a00e202cc0591ba236b40ca8d9c80b301ac1228da4804f01640108d0900b2008400b80070abe00fc03d802680b30164010855f007e02cc8e883090abe011c08184a326ca55741b58c0d050e07f41e14059800e005c010806f00b102060158c191bc101be0158077183235ca02cc007002e016401040278056009a02cc05900ee359a02cc02b004e313403b8d771ade14f46b2402780ee35ca010c0170042009c5d2855f007e00ac6388dc2804f005c6e38021000e157c0138da3081e314c6c084e91b25009e00b802b1b8615642af80471b92152401085430106001c60c8d93004e02946c04027802e00ac6268dc2804714fc3c78c6907420ba435d80bc8043005c2af80471b92009c6e3853f004600ac6e18da3004235b45d2803f0bd6156407c83b70d622a3400c87990245009e00b802b1b86009ca828dc8804f005c6b680b50047005c0118d6d0806001a011c0170abe371c6b6802b1b8630646c981a10c3e13ac62681e9018a28ca00bc55f0056008c00b802700ae03247f984f51fea00640708243003a3a14795839b2612069c1c28ecb039228b202bc5eb03aa4ba2013c027004617ac29f8017000e157c01f80570ab2016401083b701f21ac42f5942b211a411a02bc02b00ad01662018e0e804f008c0158017000e009c02bc4031c5d008e00b855f008e01647b680570046001c064806f022101662af804700ae008c00b800700b202040648ff502324cac0378eee823301bc73a40819e0e103c74540598abe011c02b8023002e001c564801909d2041c02c8ed100de3ae202ccc5301023c1a02bc057002e00ac0138f6480af00ac0118083002e001c2af80470a86152c02b8f670ab2306476880591d1602968fb858d0a7a06740b2888300321a8c4238311079d016600b855f008e00ac6268f6680af005c00380230a9600ac105802719d6339c02180571d0a47dc2c6887d110e4e147da87df22f64fac95c8329064e1b4c09f8137074e20940b281f880af157c2a58107159253ec7958019014a3b2a013c5c30ab2157c01f923509d6) (q (ReplayFast.packedGroup 6 0x2c00e802b0a96009c0108fbb1e8d009e2a58fbb03310056028804b0a960acc00390c7003600740158027002a0884028831f0016082c2af80470c763b940f7815709160ccc1048b1a802b001c8638051063e0074025801b001600ac2a58057002a159202bc007218e00ac31d8f7903f643b2013c01b001600ac013816a80a30074005801b009600ac2a58007218e38bc0cc822b005a522c13e80148097001c02890c70096001c016801b003a00ac2a58f4710b2522c75f88a304fa21449b48f3480a30144003404b801600ac0b38006804306f491f82f90fd21f844288fb50095005644f88410041002e00e802b0a96157c0238007002a015c7dd800b218e3e4a005c00b00f2015e00a8007263600e62af804700ad00562a58059039a001c863801d001601fc003931b0056152c0b5803929160b24281889f11462274420887f11ca3ed42fb80150d520c944ca86df03da19ecacc869b04ee37d202cc07f003a00ac2a5800700b23eec8638f4680ff002c03c8059000e152c03f82e9064a0b2430090ae80b3001c98d8051a18e042a005c0070056157c023800b00b2152c02881cd0056002c00390c71e7902060e5876280a3001c98d805080ff011405240798a7e001c1648045170a038c35d80a080970c7c577821306a500760258007218e0072028d0c700a101668638f8680af431c16b405180160a22025c0070abe01c405c80070abe4494038403990b200ac702400f9c3e003c71c402380460d7a013c55f000e01c40c18e2f024e28c2011d51505b1005600a8e388043093410091a2802f001c3788256802b0d7c7114013833624643c382c6801713ec003c02b002a004c0058dd52116157c0238015002637840059203000e1ae46b94015802a157c023800b0056004c07d94f91f0d0056005802b0026157c02380fb002a422c7c34015802a488400a855f008e002c003802b0026005c726855f008e00ac7a4923f0fd220cc17c82a11aa20114120825b244e08a443b81e0802f002c0038013153e487c7da889d0de215240158e4b1c46522c150801d2922187c11740158026002c003802b0abe39040238f870de2152451d91b68027004c00b801515fa002c003855f008e376c378831f0676015c19980c91501005e0098015002e157c005800706763fd406492a9037600dc07a8047168a002c0038ddb1bb2372c6cb854b07a9005e0098015168a157c023800b000e376c4ea8db4802b004c00a94290016001c2af80471ae22a7c6ed4015808a004c2af804700f2002c0038d711bb636d418f923f016a1f82009c01509be14ec022895d0cd253dc00680130b52166c0788bfd04b1005600a8017006e020c00580070676157c2a18ff525520c3c07a80c90376002c003833b0abe011c14183330ab203e41fd80fb1eea3b8417683e91655005e00580070abe011c00b833b018a1bc406d401786760a0c08a8e46802b002c00380150016005c2af80471e86001c37886a9101219ec27591c4802f002c003801705420cec2af80470506150c2a5804327d60bac12082bf0fde20bc420825d04b6476c16f864f0d46100436383111ee9005e0058117000d00562af8047002a0b4c7104015822e03ac723400b8abe011c005801703ce006c015800b002e005401085430046366413e81c70616004404b8db68047002c01580171bbe00540108ac91b0e08cc0ec4021802a005c015800b1bbe157c02392031ae600843788fbb03b1008601c8015802e00ac0058ddf0abe011c90180151b9a0cec378831f0046008400e80c929163fd445183c51b6d00860118015001600ac00b831f00421bc419d8dcd1bbe157c02381bb004e361c0da8270804f53ec0104023802a005c015800b1b9a054c6b94021802a1bc400b802b001637345db8bb30abe011c90184a90096366200bc023004e12f401180170042002c2af8047159236346f38051081e36ba028c61f0045009e010800b0abe011c00b80231b3e009c27a805102360322028c0210abe011c0058023179e09ba013c0210016157c023801700462b246c68de7046601446d74023804600842af804700162f3c00b804518e1008e00a833b0042157c023800b1bce0ccc18c8023019236bc31d8a7c804700842af8047001602042af80470042002c6f38dd31b3e008c29e8d8c8047157c00a833b002e150c2758c4d0b864c940648ffd0bb500860118027097a005c01180270042157c0118017004e13d419d80570191008608d8020804f008c00b855f002a0cec02c80c900fe005c02c855f002a0cec0648ff500161bc42a484a9004e36cc6ca8da505d605a2013c0a3004e364441f835e81470c6c9518b951722012a02cc01700ae008e02c833b002e157c0df802280a34ce4108402380b2008c2af833b01921bc4023833304c5009e6ca9369016d008e02c86f10a92002c2b18c4d0046102c6e840238de215242b1889f10fe002c8fb840b1b05005e00b801b808a083200bc55f008e002c00d8d79002e36bc02c833b0196379c9b581ad0c761f9c41588470046430c10f821d1ba611fc3c884c70b862adc558811f0b7622bc45b88c3102a051c332840d0e4e178c3bc40238abe005c023800b003635e46d78de726d61f847d98fb503da152c2b495791b3d006e02c801b0046228c47286f10a92085c06b4023a806016200dc00b002e) (ReplayFast.packedGroup 6 0x4c06b862d0956013c133818c809b013403dc2790032021ca0f81bd04ae0442026c04d0fde1f8c9cf833b007e006403d81d902160694a10808e80f701343f7884104f200642d1924f00f606f493f805080f7224c026c04304f2006491b925f0379011e0f8821c8033011c00c923722361fbc3f193f90c3e02aa023d11b04f20064021809d03d206d402387e10fca3ed47d988890fb2220405d851f01e2034402681f503ee01f408c84a923ee045403d80d70a9e3efca088fd3287e0a0409f885d253901f600c911b04f202ec07880470fc23ed43f2804329f201c408a84ab00fa3efa05dd11b04f2011c3f288030fd221c40cf81b503d2027400c820b01ce021c05d92bf04524884a7c8585005607e408a824101aa06cc91d818306424b4c055811d117e0e1409b813f0ee6401205dd11b04f2046405d85850b1a329408a40bba23609e408c8879008d01f606887c31f660b6a038c0d7036a0552024c2790231011e88d8047273e04547f593f90155006603880bb00e2187c03e801904ca06c405f804904f2080a024c2792482372200cc07d0c3e01c405f909109e208bc00c8db1028a36ca00cc08706260124367833301ce087c00c81b1070a0c94a398ad7165204146e3422f80e2187c13d822f04fa34dc6e6422f80e201f405f822f1b8509f60d88c9a84f701f40389091045e36da132c2791ba508be69b807080fb01f4038954304f208bc6ed407180e201f40b3922100e201f40b394f900a6011c08b9473012d01c68a08070811351cc029407d80ee01f488d826480fb2a7c03e401581121f94401858d0cca005407f407d80fa09ec8a080bb04c909ee03e827900ee3722101cd371bc101f613c833b223601c408b403d85ea0bc401c4035807a00d4010405b80e2016c03e41b9812e291c060414d817601c20a5c33b0892073c24b814d029608dc10182ac82df06e40ae80b902de08f213cc557008d09de10294da84df3ed43ef826e84e347dc7d5887c84c314f41308497015509be7bf8fbf25722d0c9e4419181a206449ff40af812e02bc0b5426da9ca00aa134d3db07460eda132c07100f1098e0e7814a84bf0244055425d85da0afa039c53b00e5096e2fb93a881ef0fa407b425983da07bcacc81a084af2a7c0d140b19b8e02c40bc42518fde3f6a0c2d0f3030a2bba125d2c701f5079654680aa80d30da41b7846903c9019615e866b00d22e6cab990e324ee01944098c22848b4acc8bd423580e2059a119c1dd00b108ae19d931b045508be54f8dc0825315441188129020e0ba41928fd9041108ae0b3925300f101b629c806c821f4be4087422580e20fc2072c0e501550476003811d0155087e5bb90f2843b4924029421788fa0bdc1a7421580860a8494541958aa21aa41928241152e02a2007c3ff041607bc0ca800f075e08920c2c1ef01c1040e055820b034206140f783e9020602a2109c84106bd083e1928fd906bd08268d18056800f001c107409f800e027a06cc00701b1080600390e483fb001c14641fb800e279a0c2c007030907e6003852c83e3001c90441eb800e49ba0f4c0071ab5079e0038bbc83c7001c5e041e1800e319a0ecc0071aa902ae00380aa83af001c5fb41d1800e2fd20e6c0071ca107060038bf8837f001c6a141bd800e3c8a0dbc007186506d60038d588357001c66341a7800e35d20d1c0071c2d06860038e06833f001c6ae4199800e327a0cbc0070c7d061e0038f5c8307001c7b54179800e3da20b5c0071c9d05a60038d5282cf001c6eb4165800e3e0a0afc0071f11056e0038f1482b3001c74b4157800e34b20a9c0071d49051e0038ea2827b001c6c4412b800e37da093c007186d048e0038e6e8243001c618411b800e3a1a08cc0071f15045e0038de4822b001c7ca4111800e3c0a085c0071e4103ee0038edc81eb001c72f40f1800e3baa075c0071d8103a60038ee881c7001c6cd40e1800e3b8a06dc0071d99035e0038f908197001c74e40c1800e377205ec0071e8902d60038e488147001c7c740a1800e3d8a04bc0071bc501fe0038daa80f3001c6e24059800e3cfa02bc0071e59014e0038db880a3001c77b404b800e3d2a022c0071cf500e60038e248057001c7a64027800e332a010c0071c8500760038e308037001c5fd400b85760562003c0070716002a00bc2c304c90056327953880170074005958f0029003e4d28b128017003c005801d0056157c0238007002a18ec8638e4d1e923d9c199831905d629f4598809306222b8c0d78f7a801f007400a958f001d0056005802b008a157c0238007218e08347c9400f800e4c6c01c800b80161bc4007802b0a96001c00a90c7039a3caa00ac00b0de2003c00d801d005601142af8047000e431c7b28e2f19da18ec2a18333064a29f400a8e851592037c00c8c69035e102200ac55f008e003c199801d0056006c00586f11eca18ec1928a7d002e06a41198ae31d96071c04982011661003e007854b039a003c0158007218e56ec5468f34801f001c98d802b0abe011c863810b0a060b24add8b85177e003c3278053004640446fa400b80360054005801d0056152c2af8047000e008404390c7053218ec7c9402180360054005801d0056152c2af8047000e431c7268f491f263d9c016885929163b9c451827d10a23dec18c90ec802b001c86380150036)))) (q (q (ReplayFast.packedGroup 6 0xe4913812b25a6097a00fc00306060d7c01c400b8012016c001908b034d002600580090006150c010400b8a6a002688d8003004201240048187046a01cc3f78841001608ca00cc1bb20f6034a005c18702e24aa405581bb013e07ec9ac400980120564001802101661c1402c800b01f6043411580ab00860c54048400b83764eb4069400984f2000c0058009003200849ab81868033000c13c800b00125234aa18e2c80170464a468e4680130cec0a6815d01be0ceca7d80030012008411a803501f601cc3f78841138608440554009800653ec2aa948d17da2fbc6b88e03243e1fbc42089c303ba38dc71081cf071e007c01280f90ce9000e88d800b0012000c00c8e3b012d00660018e3b004e002400c8a9f02f1009e0018009244e009c03b815e804f000c19d803f0016037c00c853f0b4e3dc49c38ed5038a063c1958013187e451c0234003800600240a381b70419002600c80030012023c0058003001204f400c914700ee011491081588013002c013803101c6078c00c85510d522a7c0048b5500f202ac03f81cf092e057411b814b03da117402940318016009c0f381e301be00642a880870bee53ec061807f035a0c9435483812032014c17482f5007602ac0a781c3251e43d4acc8675145604c408740298ab204d2013c019004e2c5401840278052009ca7d81e102ba00642a88325228e10e407582f5029602aa018c029004e00642a880b7064a451c21c805105ea0a140554029809a0062013c027003200a402680da8053009c00c94fb162a0442013ca9f0033446c001827902a6006408a85a70bd600c401388f50379009e13c8019022a000c0a985a701ae4b1c01480f08033006402482790016045c04e81e9004e4dac0d687e10fca3ed444487d90062035c2a78f7f27fa50447e981f328f650fc20e839f028209fc85e403184f2000c0a980df033e06d4017c5c30ab213ac34591c50d06174c2ed85ad02c61c6c3d5862a804f09e40058117013a07a40018153037a53ec0788031189a035a00cc00b04f2000c0a98117013a07a401381bd00e22a14a7d854f022a00649bd87e300cd009e0018279004e00640a985ab258e00ba013c2790006054c2d58027005f53dc06b402784f2002c08b800302a601b408a81ad0a9e04940f685f72b3203740c68473048e48ba005c07d000609e4005815300aa107c03e800304f2002c0a980270f0a0462013c27900fa002c06b800302a605840178055010e009c01581f9048245040de92c7011603c43f485b101ba20cc08a81ad2b36089a013c07d04f2002c02a8027228206f2013c27900fa002c06b804f0a9e000c0a9816100aa082c96380f10b624a3c0a492c303da42ac239876b048e148461f400b80fa002c05c80270702012c9b587e11f6a431c96880bc804f002c03e80bb006602e42a880550d520e04013804b00b2014453a816f01d502ee3c28032817301548a080b9001601f400180bb028e03a40b0928f03c902ee86380bb0172154403e8003019603840b083250d524a3c0f89018817702ec0d688da8177013c05c800b0aa201f40018123016e0584192928f015607ac17a9247014d02e602a82bb00fa0c9435480b92b4202ec05f85e516aa08b452287c4817f015403e855100160c9405c80bb05765684051810b009e4b1205dc1610576098c07240b98d520154005807d0006051c5aa91410245002e02a8033083e015403e80330016418c05c807702b502e602a807720c600cc2d8807d04960592005c0b90016044a019d0c700fa000c02a80cb009e00cc5dd804480fb171c02ac07d00aa02ec9398279000602fc74540bb80aa01f400180bb153e02fe1c08e74817702ec02a8279000634dc75040bb8176015603e814d04f2021c88d80c700aa348c02080bf017a035c0508767247d02fe88d807d04f249cc0c1838100ad02ee13c8003017501f613c800300fa022405dc153011f2a7c08d40898cd60b0c891407d89fe021c11240678086000c3eb87ef282d0136826937a80634dec3f287d90fc23ed4001854f28224b1c0a88fd2803303c45668e628027090c94c4003a236004c54f8002802b0614116401384f2019c08b800324e6431c06b400384f2000c0c1801300ee0462001c0190006044400c8015045a006403390c700fd005600c804d0032019c03f8503098e079417f866b00620b2413c827505520924a8f400383ca005403e906f0fc23ed43f487c90fd612a42a88067064a02a405381ed03de000c04086a905ce226c1f185df0312072c8638c2b012d020686380e2802b01f483787e11f6a0e040f2801525a2028200ac30720de1f847da87e90f9206942a88067064a1aa496880a9014e030405e81ed03de000c00082bb01c20b9c00a83e30102028a03ec013064a01f40ba816480fb019c00990c702cd01ee3a18745099e06fa033c06700f501ce024921f030d019e03b80130032056c02483250aa2224c8b8404d87020142009d22100ce013c02680130bfa418c0dc4013802601340398089012d01ce033804f002601cca398075a18e028a039d0c70179019e0098551009a0064033805100a6418c025936b22e61f82033c013006715441928fd924fd004e0268279003206f40da819f022e0694033834109f200cc831819b0c9e00ac26081150b0a01d407980f1015601cc48c931507e6) (q (ReplayFast.packedGroup 6 0x12ec031864f052e09cc1c89299187d007e0ad80b70952373a00cc3250aa2010c05387ef10fe002c0038019024647dc0ad4019864a154402180a70fde21fc005801902b2007c25c402186be02aa00fc00b003215440ac84a90d52010c03580f5064a029c3f788630fe21f6443f884104f2001c00280110612150c2c2858b0c0a17fca7a801f028212ec03182970c9e0cec01f8be7252e1b14170866f04aa011200fd411048a0ae40654019864a154402180a70fe21f6495a4011a6360c242fe83c107620eec1df87090e26055c0f18199067212a4021806b03c20234093816d0b6604ec2c68ac48017422c0024009837a035c07b80f0800b000c002800b09f60082002c0030016008454c800304f2073400381a70012068c00880b5008604ec0058021035200640f68f7f0fde1fc43f988010fb220ac07e810100be086c00280ed04a60d1c01c9445003900660018279039a001c0d380090346004405a855100862b1c0d0813b0352006407e933d0ffd00662fb80cd000a06341f183250d522a5c96840118006002c01084df238a170c2ac800904f207342a880070346069c0218ac7034217dc00d81d70d06050c317400b8012163400587ef10fe12e2005c0090b1a09e400181cd0aa2001c0d1800b016a431c0d3930b22f60ae40d0400b800609e496881cc801309e400181cd0aa2001c09580090016009405a804f0022069c0b093cf0b6a00643f7888b004e2d442674019800600e413c81cd042602aa008c003000e04ac004800b007209e40e68025016a02ac06f801b03ae15bc00e80190a2600446344019800609e40e68007025600240058039244e008401280b50ade007402780ab0952037c2a881d10382068c0178133028204e400f8063053600c443e84b9097616142c3824f0bae00643e085b508f20602018c0031f6a4ea414a85f70341007e001801b03ae1f5c3ea88412752007c28b8c68805f000ca0886710faa096c0d0402581be000c00d81d7005d002e05580030346002c05a90c7034e030c01283030ab200ec13c8003039a154400d81d7064a1aa408180850bee0374abc8277040e0ab40344025808609e400181cd0aa2007423e866b09d61a8414b825c801702ac0018279039a15440e881a3009e002c00e80c7004e0c7c23e87ef0fe221043ec888d0cd608940d3833327fa504417682bf0a622a0c53f811f07ca088a005c03b04f20aaa004c0030256037c00d8279039a075c00381a3001206842fb814f0b7e00c412c83e30b5a065438d80250cc600e2004c0030256001c9138021095209e40e685510346002c13c8003039a0a544e980088063000c2fb90f50b7e096401c83e30329009e13c8003039a007490f90f300110096001801b03ae17dc0a785bf04b21c6c1f18195007209243884019808615443eb87ef11160184a3d8fbf03e64ff40a08327131d00260d390c70169001e13c8003223600240e6800700320684a7d8c19025602d40278025003a05dc7ed40258012446c001800700320684a7d812b183202d40e881c1041645040d391f710fa09bc44340198006446c0048007004a069c86380b5009e0062012d11b0012001c021801984f2000c0e6855109520c943548dcf2381002e22087ee8013446c00384a90012002c2a88019029a01e402181290236163401280db0bca03440ce86a9243a226c055882110921f2c0b8889705aa0822012c14d00f230640dd80d301424aa406692190482015a00cc0b316d60064067800b000e446c07a810d0156537c07582f12346210c44091f68033446c00c810d0155006600c85e50166002c003911b0952128c5b494df04d6011200cc4a3000e16340ce80d10bca02cc00585510952006411d813301fa1ffc402880310be220c45e86a32326184c327837c8033001c88d858d003202ac0ce80d10bca002c2a884a9041607b494a812d23ba206c40e8fb31006144445c80ff0d4a184c3958385032e231443986568033067406880b303a6125c11c823d03da04cc40b400b800e002488d8279030602cc1188153019e09840784009a236001c25482790012156460c800b008600640129235001a03c419d80830a86084419980ab04d20c6404882ed07d200ac1878b2a804b446c13c8019001231340a940198016487c3f887d90fde21fc0038043001212e404a80608017446c19d814d0012002c626813c801709e488d833b029a045c2a8800918320204931800680130cec0a6911b000e09e400481170182013c1288117063e210416580e30376006495482e922c6014a004c009008600942a8921f0fe2223403d87ef10fe210418f84a90ade1b3425d84b9052e193c2c58587004e002ca7d81bb01a604843be9277289e0f8c17482e28017487c3f7800b01960b2c07a4027808a06aca7d944f1b9e03aa012c15304da002e19d81068013002406b854f04e100260bb921e800f00242798009001609e4001800721160732003d08b00b6000c0eb801b02aa02d400380c524224b4c055801195e2007a003c53b09ee19a426180110006488401c92bf0b52075c0aa80b5244e04ac00d822900b609e42fe80250bee07fca92818d0156001c1cd83e3070a009c90882e9003e1b0c422877302f9009e0018039003a0c7c1508a53066e29ca012c4ab0006488401c92270256154402181a1004a04bc00e4025a442) (ReplayFast.packedGroup 5 0x63c085801709d203a40f78014802f01747fa80c904f24aa4187808300c900561f483250d5201ba007c1ef04f20ccc1f4817b103a1fcc00a818308fa0c6400740158aa24b02008c30f006e19ac88f400b801a2dd40008003001609e472980111c6619ac0448d770086487c3f887d92446560a008c66b0749002e3c7800a801b446c006400f85da003a006c00105a20834025400b89fa19ac10c88f88003446c00040098f921fd490f400784261fba002c08101c10006005800500220034000830f005a09e400b4001801a431c00486a9064a154400280070002061c0888057014212a496880190fde036c42082210041000600690c700120c942a88005000e007c3f780a721e602a400a800102ca08b405e81ed0bee08840ee937f0156210c06581af10060b3200fc6a9064a1544420887f03ba016402880bd0952013c00c886301d6177c11080ab05da14c423e83e3057e4b6c14b829d008900360068009064a154413c8333000a001c06480791fea24f402981dd139221042ef801e801b00241928551000a001c02e80430192029c7fa87ef1082003402c81dd030d00362a883250086029c3fa88e50fde21043fb87f104f20ccc003805d019224f40028ff50d52150c44d80991b9e178400680251672468a012c05d01d6014405e84e922b60112006c6a9064a154413c8333098e170c91a84eb14f600348e285b7013619ec45a82e90dca249416282e2801309e41998005000e06f408c81830632002486380c9022e3fd491a802b001a0a8460f8a5101561644157400984f2060c18c84a9000e06f400280d70a9e013c7df87ef0fe2210443f87d9004a045c014802b04820bac08487c305be143c06683e3005e03c40048ac701562b240a9402f805a067c0da85430bee4b6c0c6818b02a6081c102818f07de024c299402984f20c3c0148153069a464a014c08d159200240554025830601747ea80c91fea00aa008c00b04f2004408c8279000a4c6c08b8043033e001c0de833b007e0c242a185fd2656054c06f808d159203c405581fd03de0fa40bf83bd103614243ec8881004a018c03084bb00560a5c099864f24ee2e8c94b402584820bc41f4946702fd0046002931b0612002c0038551064a1aa4008816700fe12a400c80e30bee023409e93b5003f1aa419285510fde238405392d10152010406081ed0ab2170c26d9545005100660f78dcf054d004635483250aa20014184800b000e010c05387ef103200640468ac9003e004407d81fb02fd004600385510d520c9402180a70fde0014184808d003e210456480ab06be037c3f887d910fe09e4008833b007e150c254806b01d6))) (q (ReplayFast.packedGroup 4 0xc0b5801b03ae4932002c27900160004002811502d20764004931b0612025c021800d0fde21040078ac9028e422c0af84a904821aa4192933705ce033406883e301d2071c0b9818a801f0014000800d0fde210413c802102290036000800500124c6c04b8279246e0452004c001000a05e4004809700320014000817904f20f3408a400984f200040028115063e002408582a1042a487c09d87f5028e214456482170155002613c8001000a04540068179029a07740048096801b0004002931b06120434118861d22ca025c055814702be06ec02184a9012203a2002c0050a8603ba002c01103be02ac0e481db031e003413c800f01e203d406d86a9000e042402e8004801f09e40f7800f032603440a9401183be02ac0e481db03aa2e1c0918199016e31c411684ab01590036184833b007e0292003c0070aa20c941af9171108a038c100881d0321002e006800b0022000c000816b03ae0832008c54300020cc400a80ab02e22b24185810b028e03a400b8097218e028c0088fa6802b09e40008331022a3fd40018015015e025c05880d900223f443e487f500333fb403a4011847e004200ac2790002045419285511fea4aa402180a70fde210400a80b3037605e44e180e8802b09e40008115064a154402180a70fde210440c805d2552) (q (ReplayFast.packedGroup 2 0x4934a98864f0156008c0954007800600340d081ef000e02d40278279039a154412682410d520c948f0803d001202aa006c001000605ac25e8003000e02d40278279039a154410780aa800f0004001816b0036075c00385830a7e004c55a4007801202ac0018279039a00040b590c71c76001c09540098002) (ReplayFast.packedGroup 1 0x111b0016000c13c8005039a000400e83cd004d000600180070346006c13c81cd03ae00040b5878f2342)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39973 : (runProg 6 (evenMask 217) (s39973,get4 s39973 0) p39973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h2 h7 h8 h21 h36 h38 h47 h52 h54 h71 h85 h108 h111 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s39973 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u111 Z757 111),(R (R Z4576 u36 36) u120 120),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1501,Z6094,Z1501,Z1501⟩,⟨Z2332,Z6921,Z2332,Z2332⟩⟩,⟨⟨Z193,Z3635,Z193,Z193⟩,⟨(R u27 Z947 27),(R (R Z4822 u8 8) u120 120),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R Z1628 u64 64),Z6304,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2621 116),Z7227,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R Z485 u2 2),Z3858,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1133,(R Z5162 u124 124),Z1133,Z1133⟩,⟨(R u116 Z1863 116),Z6487,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 Z2924 57),Z7425,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4126,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5955,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2096 121),Z6752,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u128 Z3187 128),Z7721,(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3449,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z803 u8 8),(R Z4733 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1524,Z6190,Z1524,Z1524⟩,⟨Z2380,Z6949,Z2380,Z2380⟩⟩,⟨⟨(R u7 Z317 7),Z3691,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1001,(R Z4853 u8 8),Z1001,Z1001⟩,⟨(R u128 Z1651 128),Z6326,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R (R (R u116 Z2699 116) u120 120) u124 124),Z7263,(R (R (R u116 Z2699 116) u120 120) u124 124),(R (R (R u116 Z2699 116) u120 120) u124 124)⟩⟩,⟨⟨(R u27 Z528 27),Z3883,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z5342 u36 36),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u101 Z1896 101),Z6512,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2948 57),Z7462,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z680,(R Z4180 u124 124),Z680,Z680⟩,⟨(R u27 Z1369 27),Z5981,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2152,Z6779,Z2152,Z2152⟩,(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨⟨Z88,Z3519,Z88,Z88⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4768 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1544,Z6226,Z1544,Z1544⟩,⟨(R u57 Z2490 57),Z6992,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z400 u71 71),Z3749,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u116 Z1030 116),Z4953,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1760,Z6365,Z1760,Z1760⟩,⟨(R u118 Z2798 118),Z7312,(R u118 Z2798 118),(R u118 Z2798 118)⟩⟩,⟨⟨Z582,(R Z4000 u8 8),Z582,Z582⟩,⟨Z1206,Z5443,Z1206,Z1206⟩,⟨(R u101 Z1940 101),Z6570,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7525,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z702,Z4284,Z702,Z702⟩,⟨(R u91 Z1392 91),Z6000,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2200 108),Z6819,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3319⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3577,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z911,(R Z4800 u8 8),Z911,Z911⟩,⟨(R u27 Z1570 27),Z6258,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u118 Z2573 118),Z7182,(R u118 Z2573 118),(R u118 Z2573 118)⟩⟩,⟨⟨(R u65 Z443 65),Z3820,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5104,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u116 Z1847 116),Z6452,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2830,Z7360,Z2830,Z2830⟩⟩,⟨⟨(R u108 Z606 108),(R Z4042 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1238,(R Z5615 u36 36),Z1238,Z1238⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6666,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z3136 121),Z7650,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z718,(R Z4432 u36 36),Z718,Z718⟩,⟨(R u91 Z1428 91),Z6053,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2281 37),Z6854,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3420,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z771 u71 71),(R Z4596 u112 112),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1505,Z6173,Z1505,Z1505⟩,⟨Z2342,Z6926,Z2342,Z2342⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3642,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u91 Z971 91),(R (R Z4828 u8 8) u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,Z6308,Z1634,Z1634⟩,⟨(R u116 Z2627 116),Z7232,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,⟨(R u118 Z1137 118),(R Z5180 u124 124),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u37 Z1880 37),Z6495,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2930 121),Z7434,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z668,Z4139,Z668,Z668⟩,⟨Z1330,Z5963,Z1330,Z1330⟩,⟨Z2126,Z6756,Z2126,Z2126⟩,⟨(R u128 (R u118 Z3195 118) 128),Z7742,(R u128 (R u118 Z3195 118) 128),(R u128 (R u118 Z3195 118) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3470,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R Z4753 u8 8),Z811,Z811⟩,⟨Z1528,Z6196,Z1528,Z1528⟩,⟨(R u111 Z2426 111),Z6957,(R u111 Z2426 111),(R u111 Z2426 111)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3712,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R Z1012 u52 52),(R (R (R Z4864 u8 8) u36 36) u120 120),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6344,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7293,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3976 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u7 Z1168 7),Z5418,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u101 Z1901 101),Z6536,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2952 57),Z7502,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z684,Z4198,Z684,Z684⟩,⟨(R u91 Z1378 91),Z5986,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2157 108),Z6784,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3525,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u65 Z866 65),(R (R Z4774 u8 8) u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1548,Z6236,Z1548,Z1548⟩,⟨(R u121 Z2516 121),Z7001,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z404 u71 71),Z3763,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u116 Z1034 116),Z5000,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1786 u36 36),Z6370,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R u118 Z2803 118) u120 120),Z7333,(R (R u118 Z2803 118) u120 120),(R (R u118 Z2803 118) u120 120)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4008 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1214,Z5462,Z1214,Z1214⟩,⟨(R u37 Z1961 37),Z6578,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7537,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z706,Z4316,Z706,Z706⟩,⟨(R u27 Z1397 27),Z6021,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2211,Z6827,Z2211,Z2211⟩,Z3326⟩⟩,⟨⟨⟨Z174,Z3596,Z174,Z174⟩,⟨Z922,(R Z4804 u8 8),Z922,Z922⟩,⟨(R u91 Z1584 91),Z6270,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u118 (R u116 Z2579 116) 118),Z7191,(R u118 (R u116 Z2579 116) 118),(R u118 (R u116 Z2579 116) 118)⟩⟩,⟨⟨Z460,Z3826,Z460,Z460⟩,⟨Z1095,Z5115,Z1095,Z1095⟩,⟨Z1851,Z6458,Z1851,Z1851⟩,⟨(R Z2853 u120 120),Z7371,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u108 Z610 108),Z4052,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1250 u120 120),Z5879,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2059 u112 112),Z6716,(R Z2059 u112 112),(R Z2059 u112 112)⟩,⟨(R u121 Z3143 121),Z7661,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z722,Z4452,Z722,Z722⟩,⟨(R u21 Z1455 21),Z6058,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2296 37),Z6901,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z784,(R Z4668 u112 112),Z784,Z784⟩,⟨Z1510,Z6178,Z1510,Z1510⟩,⟨(R Z2353 u38 38),Z6935,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨Z284,Z3661,Z284,Z284⟩,⟨(R u91 Z980 91),(R Z4838 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1642 128),Z6312,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2676 116),Z7240,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z507,Z3868,Z507,Z507⟩,⟨(R u118 Z1141 118),Z5199,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6500,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2935 121),Z7442,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z672,(R Z4150 u36 36),Z672,Z672⟩,⟨Z1353,Z5969,Z1353,Z1353⟩,⟨(R Z2138 u44 44),Z6765,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u128 (R u118 Z3199 118) 128),Z7774,(R u128 (R u118 Z3199 118) 128),(R u128 (R u118 Z3199 118) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z820,(R Z4757 u8 8),Z820,Z820⟩,⟨Z1534,Z6201,Z1534,Z1534⟩,⟨(R (R u111 Z2430 111) u112 112),Z6974,(R (R u111 Z2430 111) u112 112),(R (R u111 Z2430 111) u112 112)⟩⟩,⟨⟨Z392,Z3719,Z392,Z392⟩,⟨(R u116 Z1019 116),(R (R Z4876 u8 8) u112 112),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6357,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u118 (R u101 Z2732 101) 118),Z7298,(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩⟩,⟨⟨Z560,(R Z3983 u8 8),Z560,Z560⟩,⟨(R Z1196 u85 85),(R Z5424 u112 112),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1932 101),Z6546,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2972,Z7510,Z2972,Z2972⟩⟩,⟨⟨Z688,(R Z4240 u120 120),Z688,Z688⟩,⟨(R u91 Z1382 91),Z5992,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2163,Z6794,Z2163,Z2163⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z892,(R Z4785 u8 8),Z892,Z892⟩,⟨Z1552,Z6245,Z1552,Z1552⟩,⟨Z2551,Z7014,Z2551,Z2551⟩⟩,⟨⟨(R u1 Z411 1),Z3780,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1044 21),Z5076,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1801,Z6379,Z1801,Z1801⟩,⟨Z2807,Z7341,Z2807,Z2807⟩⟩,⟨⟨(R u108 Z595 108),(R Z4020 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1224 u8 8),Z5521,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6596,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),Z7633,(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z710,Z4348,Z710,Z710⟩,⟨(R u27 Z1402 27),Z6034,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2264 108),Z6833,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3339⟩⟩,⟨⟨⟨Z184,Z3603,Z184,Z184⟩,⟨Z930,(R Z4812 u8 8),Z930,Z930⟩,⟨(R u91 Z1591 91),Z6288,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2583 116),Z7196,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z469,Z3833,Z469,Z469⟩,⟨(R u21 Z1100 21),Z5127,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u108 Z1855 108),Z6462,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2869,Z7400,Z2869,Z2869⟩⟩,⟨⟨Z619,Z4076,Z619,Z619⟩,⟨Z1254,Z5899,Z1254,Z1254⟩,⟨(R (R Z2063 u112 112) u120 120),Z6721,(R (R Z2063 u112 112) u120 120),(R (R Z2063 u112 112) u120 120)⟩,⟨Z3155,Z7689,Z3155,Z3155⟩⟩,⟨⟨(R u7 Z729 7),Z4480,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1476,Z6066,Z1476,Z1476⟩,⟨(R u101 Z2311 101),Z6906,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z796,Z4708,Z796,Z796⟩,⟨Z1518,Z6186,Z1518,Z1518⟩,⟨(R Z2376 u112 112),Z6940,(R Z2376 u112 112),(R Z2376 u112 112)⟩⟩,⟨⟨Z295,Z3668,Z295,Z295⟩,⟨Z990,(R Z4844 u8 8),Z990,Z990⟩,⟨(R u128 Z1647 128),Z6316,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R (R (R u116 Z2695 116) u120 120) u124 124),Z7251,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R (R u116 Z2695 116) u120 120) u124 124)⟩⟩,⟨⟨Z511,Z3876,Z511,Z511⟩,⟨(R u21 (R u7 Z1151 7) 21),Z5223,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u101 Z1892 101),Z6504,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2944 121),Z7451,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z676,(R Z4164 u112 112),Z676,Z676⟩,⟨Z1357,Z5973,Z1357,Z1357⟩,⟨(R u108 Z2144 108),Z6770,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u118 Z3204 118)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3510,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z827 u112 112),(R (R Z4761 u8 8) u112 112),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1538,Z6209,Z1538,Z1538⟩,⟨(R u111 Z2434 111),Z6983,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨Z396,Z3742,Z396,Z396⟩,⟨Z1026,(R (R Z4890 u8 8) u120 120),Z1026,Z1026⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6361,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R u118 Z2784 118),Z7308,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z570,(R Z3992 u8 8),Z570,Z570⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z5433 u36 36),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z1936 101),Z6562,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2980 121),Z7516,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z698,Z4264,Z698,Z698⟩,⟨(R u91 Z1387 91),Z5996,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2193 u44 44) u47 47),Z6798,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3570,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z901,(R (R Z4789 u8 8) u36 36),Z901,Z901⟩,⟨(R u27 Z1559 27),Z6250,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2567 u52 52) u54 54),Z7176,(R (R Z2567 u52 52) u54 54),(R (R Z2567 u52 52) u54 54)⟩⟩,⟨⟨Z429,Z3787,Z429,Z429⟩,⟨(R u21 Z1051 21),Z5089,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1815,Z6395,Z1815,Z1815⟩,⟨Z2815,Z7347,Z2815,Z2815⟩⟩,⟨⟨Z602,(R Z4032 u8 8),Z602,Z602⟩,⟨Z1229,(R Z5591 u112 112),Z1229,Z1229⟩,⟨(R u111 (R u101 Z1995 101) 111),Z6622,(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,⟨(R u57 Z3117 57),Z7641,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z714,Z4404,Z714,Z714⟩,⟨(R u91 Z1422 91),Z6044,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6842,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3353⟩⟩,⟨⟨⟨Z189,Z3619,Z189,Z189⟩,⟨Z934,(R (R Z4816 u8 8) u36 36),Z934,Z934⟩,⟨(R u91 Z1598 91),Z6296,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2587,Z7205,Z2587,Z2587⟩⟩,⟨⟨Z478,Z3840,Z478,Z478⟩,⟨Z1107,Z5137,Z1107,Z1107⟩,⟨(R u108 Z1859 108),Z6471,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2917 57),Z7405,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z637,(R Z4108 u120 120),Z637,Z637⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5923,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2074 57),Z6729,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R (R Z3180 u54 54) u64 64),Z7699,(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨(R Z747 u47 47),(R Z4556 u36 36),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1496,Z6071,Z1496,Z1496⟩,⟨(R u101 Z2320 101),Z6911,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3415,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u111 Z760 111),(R (R Z4580 u36 36) u124 124),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1502,Z6095,Z1502,Z1502⟩,⟨Z2333,Z6922,Z2333,Z2333⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3637,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z953 27),(R (R Z4823 u8 8) u124 124),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R Z1630 u64 64),Z6305,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2623 116),Z7228,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z488,Z3859,Z488,Z488⟩,⟨(R u118 Z1134 118),Z5164,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6488,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z2926 57),Z7426,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z647,Z4128,Z647,Z647⟩,⟨Z1307,Z5956,Z1307,Z1307⟩,⟨Z2112,Z6753,Z2112,Z2112⟩,⟨(R u128 Z3188 128),Z7733,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z805,(R Z4738 u8 8),Z805,Z805⟩,⟨Z1525,Z6191,Z1525,Z1525⟩,⟨(R Z2381 u112 112),Z6950,(R Z2381 u112 112),(R Z2381 u112 112)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3694,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1003,(R (R Z4856 u8 8) u124 124),Z1003,Z1003⟩,⟨(R u128 Z1652 128),Z6341,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2700,Z7266,Z2700,Z2700⟩⟩,⟨⟨(R u27 Z531 27),Z3884,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z5343,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u101 Z1897 101),Z6525,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z2949 57),Z7466,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z681,Z4184,Z681,Z681⟩,⟨(R u27 Z1371 27),Z5982,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2154 108),Z6781,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3521,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4769 u8 8),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1545,Z6233,Z1545,Z1545⟩,⟨(R u57 Z2493 57),Z6993,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z401 u71 71),Z3756,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R u116 Z1031 116),(R Z4956 u36 36),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1761,Z6366,Z1761,Z1761⟩,⟨(R (R u118 Z2800 118) u120 120),Z7314,(R (R u118 Z2800 118) u120 120),(R (R u118 Z2800 118) u120 120)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4002 u8 8),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1208,(R Z5447 u112 112),Z1208,Z1208⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6571,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7529,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z703,Z4292,Z703,Z703⟩,⟨(R u91 Z1393 91),Z6005,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u111 (R u108 Z2201 108) 111),Z6820,(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,Z3321⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3578,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z914,(R Z4801 u8 8),Z914,Z914⟩,⟨(R u27 Z1571 27),Z6261,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u118 Z2574 118),Z7186,(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3823,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5108 u112 112),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1848,Z6454,Z1848,Z1848⟩,⟨Z2831,Z7362,Z2831,Z2831⟩⟩,⟨⟨(R u108 Z607 108),(R Z4044 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1241,(R Z5656 u112 112),Z1241,Z1241⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6668,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z3137 121),Z7652,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z719,Z4436,Z719,Z719⟩,⟨Z1447,Z6054,Z1447,Z1447⟩,⟨(R u37 Z2284 37),Z6857,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3432,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z777,(R Z4608 u120 120),Z777,Z777⟩,⟨Z1506,Z6174,Z1506,Z1506⟩,⟨Z2345,Z6930,Z2345,Z2345⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3644,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u91 Z973 91),(R Z4829 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1636 128),Z6309,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2630 116),Z7236,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z501,Z3863,Z501,Z501⟩,⟨Z1138,(R (R Z5187 u120 120) u124 124),Z1138,Z1138⟩,⟨(R u37 Z1882 37),Z6496,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2932 121),Z7435,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,Z4140,Z669,Z669⟩,⟨Z1345,Z5965,Z1345,Z1345⟩,⟨Z2134,Z6758,Z2134,Z2134⟩,⟨(R u128 Z3196 128),Z7746,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z814,(R Z4754 u8 8),Z814,Z814⟩,⟨Z1529,Z6197,Z1529,Z1529⟩,⟨(R u111 Z2427 111),Z6971,(R u111 Z2427 111),(R u111 Z2427 111)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3713,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R Z1014 u52 52),(R (R Z4866 u8 8) u36 36),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6353,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7295,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3978 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1181,Z5419,Z1181,Z1181⟩,⟨(R u101 Z1902 101),Z6538,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2953 57),Z7503,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z685,Z4206,Z685,Z685⟩,⟨(R u91 Z1379 91),Z5987,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2158 108),Z6785,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u128 (R u111 Z3247 111) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3545,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z878 u85 85),(R (R Z4777 u8 8) u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1549,Z6237,Z1549,Z1549⟩,⟨(R u121 Z2529 121),Z7003,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z405,Z3775,Z405,Z405⟩,⟨(R u116 Z1035 116),Z5059,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1787 u36 36),Z6372,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 Z2804 118),Z7334,(R u118 Z2804 118),(R u118 Z2804 118)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4010 u8 8) u36 36),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1216,(R Z5465 u36 36),Z1216,Z1216⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6593,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7540,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z707,Z4320,Z707,Z707⟩,⟨(R u27 Z1398 27),Z6022,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2251 108),Z6829,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3327⟩⟩,⟨⟨⟨Z176,Z3598,Z176,Z176⟩,⟨Z924,(R (R Z4809 u8 8) u120 120),Z924,Z924⟩,⟨(R u91 Z1585 91),Z6285,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u118 (R u116 Z2580 116) 118),Z7192,(R u118 (R u116 Z2580 116) 118),(R u118 (R u116 Z2580 116) 118)⟩⟩,⟨⟨Z462,Z3828,Z462,Z462⟩,⟨(R u21 Z1096 21),(R Z5117 u36 36),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6459,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2855 u120 120),Z7375,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u108 Z611 108),Z4060,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1251 u120 120),Z5887,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2060 u120 120),Z6717,(R Z2060 u120 120),(R Z2060 u120 120)⟩,⟨(R u121 Z3144 121),Z7665,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z723,(R Z4456 u120 120),Z723,Z723⟩,⟨Z1457,Z6059,Z1457,Z1457⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6902,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,(R Z4696 u120 120),Z787,Z787⟩,⟨Z1511,Z6179,Z1511,Z1511⟩,⟨(R Z2354 u38 38),Z6936,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨Z287,Z3663,Z287,Z287⟩,⟨(R u91 Z982 91),(R Z4840 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1643,Z6313,Z1643,Z1643⟩,⟨(R u116 Z2683 116),Z7242,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z508,Z3873,Z508,Z508⟩,⟨(R Z1142 u85 85),Z5208,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1889 101),Z6501,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2937 121),Z7444,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z673,(R Z4152 u36 36),Z673,Z673⟩,⟨Z1354,Z5970,Z1354,Z1354⟩,⟨(R Z2140 u44 44),Z6767,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u128 Z3200 128),Z7785,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z824,(R (R Z4758 u8 8) u36 36),Z824,Z824⟩,⟨Z1535,Z6202,Z1535,Z1535⟩,⟨(R (R u111 Z2431 111) u112 112),Z6976,(R (R u111 Z2431 111) u112 112),(R (R u111 Z2431 111) u112 112)⟩⟩,⟨⟨Z393,Z3721,Z393,Z393⟩,⟨Z1021,(R (R (R Z4885 u8 8) u112 112) u120 120),Z1021,Z1021⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6358,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u118 (R u101 Z2734 101) 118),Z7299,(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨Z565,(R Z3984 u8 8),Z565,Z565⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z5427 u120 120),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u101 Z1933 101),Z6547,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z2977 121),Z7512,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z689,Z4248,Z689,Z689⟩,⟨(R u91 Z1383 91),Z5993,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2168,Z6795,Z2168,Z2168⟩,(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z894,(R Z4786 u8 8),Z894,Z894⟩,⟨Z1553,Z6246,Z1553,Z1553⟩,⟨Z2561,Z7025,Z2561,Z2561⟩⟩,⟨⟨(R u1 Z415 1),Z3783,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u21 Z1046 21),Z5079,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1812,Z6380,Z1812,Z1812⟩,⟨Z2810,Z7343,Z2810,Z2810⟩⟩,⟨⟨Z596,(R (R Z4022 u8 8) u112 112),Z596,Z596⟩,⟨(R Z1225 u8 8),(R Z5532 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z1985 101),Z6606,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z3106 57),Z7634,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z711,Z4380,Z711,Z711⟩,⟨(R u27 Z1403 27),Z6038,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z6837,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3341⟩⟩,⟨⟨⟨Z185,Z3613,Z185,Z185⟩,⟨Z931,(R Z4813 u8 8),Z931,Z931⟩,⟨(R u91 Z1592 91),Z6293,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u118 Z2584 118),Z7200,(R u118 Z2584 118),(R u118 Z2584 118)⟩⟩,⟨⟨Z471,Z3835,Z471,Z471⟩,⟨(R u21 Z1101 21),(R Z5131 u112 112),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u116 Z1856 116),Z6464,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2881 u52 52) u54 54) u64 64),Z7401,(R (R (R Z2881 u52 52) u54 54) u64 64),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z621,(R Z4084 u36 36),Z621,Z621⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5907,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2064,Z6722,Z2064,Z2064⟩,⟨Z3158,Z7691,Z3158,Z3158⟩⟩,⟨⟨(R u7 Z732 7),Z4496,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1483,Z6068,Z1483,Z1483⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6907,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z798 u8 8),(R (R Z4712 u120 120) u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1519,Z6187,Z1519,Z1519⟩,⟨(R Z2377 u112 112),Z6944,(R Z2377 u112 112),(R Z2377 u112 112)⟩⟩,⟨⟨Z296,Z3670,Z296,Z296⟩,⟨Z992,(R (R Z4846 u8 8) u124 124),Z992,Z992⟩,⟨(R u128 Z1648 128),Z6317,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R (R u116 Z2696 116) u120 120),Z7255,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R u27 Z515 27),Z3879,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u21 Z1152 21),(R Z5231 u120 120),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1893 101),Z6509,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2945 121),Z7453,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z677,Z4168,Z677,Z677⟩,⟨Z1358,Z5974,Z1358,Z1358⟩,⟨(R u108 Z2145 108),Z6771,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z828 u112 112),(R (R Z4765 u8 8) u124 124),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1539,Z6210,Z1539,Z1539⟩,⟨Z2450,Z6984,Z2450,Z2450⟩⟩,⟨⟨Z397,Z3743,Z397,Z397⟩,⟨Z1027,(R Z4893 u8 8),Z1027,Z1027⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6362,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R u118 Z2786 118),Z7309,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z576,(R Z3994 u8 8),Z576,Z576⟩,⟨Z1201,Z5434,Z1201,Z1201⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6563,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨(R u121 Z2981 121),Z7520,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z699,Z4268,Z699,Z699⟩,⟨(R u91 Z1389 91),Z5997,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2195 u44 44) u47 47),Z6800,(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3572,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R Z904 u2 2),(R (R Z4792 u8 8) u112 112),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u27 Z1564 27),Z6252,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u118 (R u116 Z2568 116) 118),Z7177,(R u118 (R u116 Z2568 116) 118),(R u118 (R u116 Z2568 116) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3789,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1053 21),Z5090,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1817,Z6449,Z1817,Z1817⟩,⟨Z2819,Z7353,Z2819,Z2819⟩⟩,⟨⟨Z603,(R (R Z4036 u8 8) u120 120),Z603,Z603⟩,⟨Z1230,(R Z5601 u112 112),Z1230,Z1230⟩,⟨(R u101 Z1996 101),Z6623,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z3118 57),Z7643,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z715,(R Z4408 u120 120),Z715,Z715⟩,⟨(R u91 Z1423 91),Z6045,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6846,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3355⟩⟩,⟨⟨⟨Z190,Z3620,Z190,Z190⟩,⟨Z935,(R Z4818 u8 8),Z935,Z935⟩,⟨Z1606,Z6301,Z1606,Z1606⟩,⟨Z2594,Z7207,Z2594,Z2594⟩⟩,⟨⟨(R Z480 u2 2),Z3841,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1109,(R Z5141 u112 112),Z1109,Z1109⟩,⟨(R u116 Z1860 116),Z6472,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z2918 57),Z7409,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4112 u124 124),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5946,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2076 57),Z6748,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z3181 u64 64),Z7703,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z751,(R (R Z4564 u36 36) u112 112),Z751,Z751⟩,⟨(R Z1498 u85 85),Z6072,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2322 101),Z6915,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u111 Z763 111),(R Z4584 u36 36),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1503,Z6096,Z1503,Z1503⟩,⟨Z2336,Z6923,Z2336,Z2336⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3639,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z954 27),(R Z4826 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1631 u64 64),Z6306,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2624 116),Z7229,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z497,Z3860,Z497,Z497⟩,⟨Z1135,(R Z5169 u124 124),Z1135,Z1135⟩,⟨(R u37 Z1878 37),Z6493,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2928 57),Z7428,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z665,Z4134,Z665,Z665⟩,⟨Z1324,Z5961,Z1324,Z1324⟩,⟨Z2117,Z6754,Z2117,Z2117⟩,⟨(R u118 Z3192 118),Z7735,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z806,(R Z4751 u8 8),Z806,Z806⟩,⟨Z1526,Z6192,Z1526,Z1526⟩,⟨(R u111 Z2420 111),Z6951,(R u111 Z2420 111),(R u111 Z2420 111)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3696,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1006,(R Z4857 u8 8),Z1006,Z1006⟩,⟨Z1653,Z6342,Z1653,Z1653⟩,⟨(R u37 Z2712 37),Z7270,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3885,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z5348 u120 120),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u101 Z1898 101),Z6526,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2950 57),Z7477,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z682,Z4194,Z682,Z682⟩,⟨(R u27 Z1376 27),Z5984,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2155 108),Z6782,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u128 (R u111 Z3240 111) 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3522,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4770 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1546,Z6234,Z1546,Z1546⟩,⟨(R u57 Z2499 57),Z6995,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z402 u71 71),Z3760,(R Z402 u71 71),(R Z402 u71 71)⟩,⟨Z1032,Z4970,Z1032,Z1032⟩,⟨Z1763,Z6367,Z1763,Z1763⟩,⟨(R (R u118 Z2801 118) u120 120),Z7318,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4004 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1210,Z5452,Z1210,Z1210⟩,⟨Z1958,Z6572,Z1958,Z1958⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7531,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z704,(R Z4304 u124 124),Z704,Z704⟩,⟨(R u27 Z1395 27),Z6006,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z6821,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3323⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3579,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z918,(R Z4802 u8 8),Z918,Z918⟩,⟨(R u27 Z1572 27),Z6262,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2577,Z7188,Z2577,Z2577⟩⟩,⟨⟨Z455,Z3824,Z455,Z455⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5111 u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u108 Z1849 108),Z6456,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2832,Z7364,Z2832,Z2832⟩⟩,⟨⟨Z608,(R Z4046 u8 8),Z608,Z608⟩,⟨Z1244,Z5661,Z1244,Z1244⟩,⟨(R (R Z2035 u8 8) u38 38),Z6714,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z3138 121),Z7654,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z720,(R Z4444 u112 112),Z720,Z720⟩,⟨(R u21 Z1449 21),Z6055,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z2285 37),Z6861,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,(R Z4612 u124 124),Z778,Z778⟩,⟨Z1507,Z6175,Z1507,Z1507⟩,⟨Z2348,Z6932,Z2348,Z2348⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3645,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z977 91),(R (R Z4831 u8 8) u112 112),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1640,Z6310,Z1640,Z1640⟩,⟨Z2632,Z7238,Z2632,Z2632⟩⟩,⟨⟨Z504,Z3864,Z504,Z504⟩,⟨(R u118 Z1139 118),(R Z5190 u124 124),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u37 Z1883 37),Z6497,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2933 121),Z7436,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,Z4144,Z670,Z670⟩,⟨Z1347,Z5966,Z1347,Z1347⟩,⟨Z2135,Z6762,Z2135,Z2135⟩,⟨(R u128 Z3197 128),Z7757,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3475,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z815,(R Z4755 u8 8),Z815,Z815⟩,⟨Z1530,Z6198,Z1530,Z1530⟩,⟨(R u111 Z2428 111),Z6972,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨Z390,Z3716,Z390,Z390⟩,⟨Z1016,(R (R Z4869 u8 8) u112 112),Z1016,Z1016⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6354,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7296,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3980 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1183,Z5420,Z1183,Z1183⟩,⟨(R u101 Z1903 101),Z6540,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2954 57),Z7504,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z686,Z4207,Z686,Z686⟩,⟨(R u91 Z1380 91),Z5988,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2159 108),Z6787,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u111 Z3251 111)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3546,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z883,(R (R Z4781 u8 8) u124 124),Z883,Z883⟩,⟨Z1550,Z6238,Z1550,Z1550⟩,⟨Z2537,Z7007,Z2537,Z2537⟩⟩,⟨⟨Z406,Z3776,Z406,Z406⟩,⟨Z1036,Z5061,Z1036,Z1036⟩,⟨(R Z1788 u36 36),Z6377,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R u118 Z2805 118) u120 120),Z7335,(R (R u118 Z2805 118) u120 120),(R (R u118 Z2805 118) u120 120)⟩⟩,⟨⟨Z592,(R (R Z4012 u8 8) u36 36),Z592,Z592⟩,⟨Z1219,Z5510,Z1219,Z1219⟩,⟨(R u37 Z1970 37),Z6594,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7544,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z708,(R Z4332 u36 36),Z708,Z708⟩,⟨(R u27 Z1399 27),Z6023,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2253 108),Z6830,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3331⟩⟩,⟨⟨⟨Z178,Z3599,Z178,Z178⟩,⟨Z927,(R (R Z4810 u8 8) u124 124),Z927,Z927⟩,⟨(R u91 Z1586 91),Z6286,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2581 116),Z7193,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z463,Z3829,Z463,Z463⟩,⟨(R u21 Z1097 21),Z5118,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u108 Z1853 108),Z6460,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2856 u120 120),Z7386,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z612,Z4064,Z612,Z612⟩,⟨(R Z1252 u120 120),Z5891,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R (R Z2061 u112 112) u120 120),Z6719,(R (R Z2061 u112 112) u120 120),(R (R Z2061 u112 112) u120 120)⟩,⟨(R u121 Z3149 121),Z7676,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z724,(R Z4460 u124 124),Z724,Z724⟩,⟨(R u21 Z1461 21),Z6062,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2307 101),Z6903,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z790,(R Z4700 u124 124),Z790,Z790⟩,⟨Z1512,Z6180,Z1512,Z1512⟩,⟨(R Z2355 u38 38),Z6937,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨Z293,Z3665,Z293,Z293⟩,⟨Z985,(R (R Z4842 u8 8) u112 112),Z985,Z985⟩,⟨(R u128 Z1645 128),Z6314,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2689 116),Z7246,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z509,Z3874,Z509,Z509⟩,⟨Z1148,Z5210,Z1148,Z1148⟩,⟨(R u101 Z1890 101),Z6502,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2942 121),Z7445,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z674,Z4154,Z674,Z674⟩,⟨Z1355,Z5971,Z1355,Z1355⟩,⟨(R Z2141 u44 44),Z6768,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u118 Z3201 118),Z7806,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3508,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z825 u112 112),(R Z4759 u8 8),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1536,Z6203,Z1536,Z1536⟩,⟨(R (R u111 Z2432 111) u112 112),Z6980,(R (R u111 Z2432 111) u112 112),(R (R u111 Z2432 111) u112 112)⟩⟩,⟨⟨Z394,Z3722,Z394,Z394⟩,⟨(R u116 Z1022 116),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1712,Z6359,Z1712,Z1712⟩,⟨(R u101 Z2738 101),Z7301,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z566,(R Z3988 u8 8),Z566,Z566⟩,⟨(R (R Z1198 u71 71) u85 85),Z5431,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u118 (R u101 Z1934 101) 118),Z6548,(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,⟨(R u121 Z2978 121),Z7513,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z690,Z4256,Z690,Z690⟩,⟨(R u91 Z1384 91),Z5994,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2170,Z6796,Z2170,Z2170⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z896,(R Z4787 u8 8),Z896,Z896⟩,⟨(R u27 Z1554 27),Z6247,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2562 u52 52) u54 54),Z7173,(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨(R u1 Z417 1),Z3784,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u21 Z1047 21),(R Z5085 u124 124),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1813,Z6393,Z1813,Z1813⟩,⟨Z2811,Z7344,Z2811,Z2811⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z4024 u8 8) u112 112),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R Z1227 u8 8),Z5536,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u111 (R u101 Z1986 101) 111),Z6608,(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,⟨(R u57 Z3110 57),Z7635,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z712,(R Z4382 u36 36),Z712,Z712⟩,⟨(R u27 Z1404 27),Z6040,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6839,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3351⟩⟩,⟨⟨⟨Z186,Z3614,Z186,Z186⟩,⟨Z932,(R Z4814 u8 8),Z932,Z932⟩,⟨(R u91 Z1596 91),Z6294,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u118 Z2585 118),Z7203,(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨Z472,Z3837,Z472,Z472⟩,⟨(R u21 Z1103 21),Z5132,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1857,Z6469,Z1857,Z1857⟩,⟨(R (R Z2884 u52 52) u64 64),Z7402,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z624,Z4088,Z624,Z624⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5915,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2067 57),Z6723,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3168,Z7695,Z3168,Z3168⟩⟩,⟨⟨(R u7 Z735 7),Z4508,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R Z1494 u85 85),Z6069,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6908,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z799 u8 8),(R Z4720 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1521,Z6188,Z1521,Z1521⟩,⟨(R Z2378 u112 112),Z6947,(R Z2378 u112 112),(R Z2378 u112 112)⟩⟩,⟨⟨Z297,Z3689,Z297,Z297⟩,⟨Z995,(R Z4847 u8 8),Z995,Z995⟩,⟨Z1649,Z6318,Z1649,Z1649⟩,⟨(R (R u116 Z2697 116) u124 124),Z7257,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R u27 Z518 27),Z3880,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u7 Z1154 7),Z5235,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u101 Z1894 101),Z6510,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2946,Z7455,Z2946,Z2946⟩⟩,⟨⟨Z678,Z4172,Z678,Z678⟩,⟨(R u27 Z1363 27),Z5975,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2147 108),Z6773,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3514,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z829 u112 112),(R Z4766 u8 8),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1540,Z6211,Z1540,Z1540⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z6986,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z398,Z3745,Z398,Z398⟩,⟨(R u116 Z1028 116),(R (R Z4901 u8 8) u124 124),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1752,Z6363,Z1752,Z1752⟩,⟨(R u118 Z2796 118),Z7310,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨Z577,(R Z3995 u8 8),Z577,Z577⟩,⟨Z1202,(R Z5436 u112 112),Z1202,Z1202⟩,⟨(R u101 Z1938 101),Z6564,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2982 121),Z7522,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z700,(R Z4276 u36 36),Z700,Z700⟩,⟨(R u91 Z1390 91),Z5998,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 (R u108 Z2197 108) 111),Z6804,(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩⟩,⟨⟨⟨Z141,Z3574,Z141,Z141⟩,⟨(R Z906 u2 2),(R (R Z4795 u8 8) u120 120),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u27 Z1565 27),Z6254,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2570 116),Z7178,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3791,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1060 21),Z5091,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨Z1845,Z6450,Z1845,Z1845⟩,⟨Z2824,Z7354,Z2824,Z2824⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4038 u8 8) u124 124),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1232,Z5606,Z1232,Z1232⟩,⟨(R u111 (R u101 Z1998 101) 111),Z6624,(R u111 (R u101 Z1998 101) 111),(R u111 (R u101 Z1998 101) 111)⟩,⟨(R u57 Z3123 57),Z7644,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z716,Z4420,Z716,Z716⟩,⟨(R u91 Z1425 91),Z6046,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6848,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3357⟩⟩,⟨⟨⟨Z191,Z3632,Z191,Z191⟩,⟨(R u27 Z941 27),(R (R Z4819 u8 8) u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1620,Z6302,Z1620,Z1620⟩,⟨Z2606,Z7209,Z2606,Z2606⟩⟩,⟨⟨(R Z481 u2 2),Z3848,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1112,Z5146,Z1112,Z1112⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6485,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u57 Z2921 57),Z7423,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4116,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5953,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2080 57),Z6749,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R (R Z3184 u54 54) u64 64),Z7706,(R (R Z3184 u54 54) u64 64),(R (R Z3184 u54 54) u64 64)⟩⟩,⟨⟨Z753,(R Z4568 u36 36),Z753,Z753⟩,⟨(R Z1499 u85 85),Z6078,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2329,Z6917,Z2329,Z2329⟩,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3418,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u111 Z766 111),(R Z4588 u36 36),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1504,Z6170,Z1504,Z1504⟩,⟨Z2341,Z6924,Z2341,Z2341⟩⟩,⟨⟨Z247,Z3641,Z247,Z247⟩,⟨(R u91 Z967 91),(R Z4827 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1632 u64 64),Z6307,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2626 116),Z7230,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z498,Z3861,Z498,Z498⟩,⟨(R u118 Z1136 118),(R (R Z5175 u112 112) u124 124),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u37 Z1879 37),Z6494,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2929 57),Z7432,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z666,Z4136,Z666,Z666⟩,⟨Z1329,Z5962,Z1329,Z1329⟩,⟨Z2122,Z6755,Z2122,Z2122⟩,⟨(R u118 Z3193 118),Z7739,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3469,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z809,(R Z4752 u8 8),Z809,Z809⟩,⟨Z1527,Z6194,Z1527,Z1527⟩,⟨(R u111 Z2424 111),Z6953,(R u111 Z2424 111),(R u111 Z2424 111)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3708,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R Z1011 u52 52),(R (R (R Z4861 u8 8) u36 36) u112 112),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1659,Z6343,Z1659,Z1659⟩,⟨(R u37 Z2714 37),Z7281,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3974 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u7 Z1167 7),Z5354,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u101 Z1899 101),Z6534,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2951 57),Z7501,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z683,Z4196,Z683,Z683⟩,⟨(R u27 Z1377 27),Z5985,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2156 108),Z6783,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u128 (R u111 Z3245 111) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u65 Z859 65),(R Z4772 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1547,Z6235,Z1547,Z1547⟩,⟨(R u57 Z2503 57),Z6999,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R Z403 u71 71),Z3762,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u116 Z1033 116),Z4989,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1765,Z6369,Z1765,Z1765⟩,⟨(R (R u118 Z2802 118) u120 120),Z7332,(R (R u118 Z2802 118) u120 120),(R (R u118 Z2802 118) u120 120)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4006 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1212,(R Z5457 u112 112),Z1212,Z1212⟩,⟨(R u37 Z1959 37),Z6577,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7533,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z705,Z4314,Z705,Z705⟩,⟨(R u27 Z1396 27),Z6008,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2205 108),Z6823,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3325⟩⟩,⟨⟨⟨Z172,Z3589,Z172,Z172⟩,⟨Z920,(R (R Z4803 u8 8) u36 36),Z920,Z920⟩,⟨(R u91 Z1580 91),Z6264,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u118 (R u116 Z2578 116) 118),Z7190,(R u118 (R u116 Z2578 116) 118),(R u118 (R u116 Z2578 116) 118)⟩⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5112 u124 124),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u116 Z1850 116),Z6457,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2850,Z7368,Z2850,Z2850⟩⟩,⟨⟨(R u108 Z609 108),(R Z4048 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1249 u120 120),(R Z5677 u124 124),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2058 u112 112) u120 120),Z6715,(R (R Z2058 u112 112) u120 120),(R (R Z2058 u112 112) u120 120)⟩,⟨(R u121 Z3142 121),Z7658,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z721,Z4448,Z721,Z721⟩,⟨Z1450,Z6057,Z1450,Z1450⟩,⟨(R u37 Z2294 37),Z6872,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z781,Z4616,Z781,Z781⟩,⟨Z1509,Z6177,Z1509,Z1509⟩,⟨(R Z2351 u38 38),Z6934,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3651,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u91 Z979 91),(R (R Z4835 u8 8) u124 124),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1641 128),Z6311,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2646,Z7239,Z2646,Z2646⟩⟩,⟨⟨Z506,Z3866,Z506,Z506⟩,⟨(R u118 Z1140 118),(R Z5191 u124 124),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 Z1885 37),Z6498,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),Z7438,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z671,Z4148,Z671,Z671⟩,⟨Z1350,Z5968,Z1350,Z1350⟩,⟨Z2137,Z6764,Z2137,Z2137⟩,⟨(R u128 (R u118 Z3198 118) 128),Z7770,(R u128 (R u118 Z3198 118) 128),(R u128 (R u118 Z3198 118) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z817,(R Z4756 u8 8),Z817,Z817⟩,⟨Z1533,Z6200,Z1533,Z1533⟩,⟨(R (R u111 Z2429 111) u112 112),Z6973,(R (R u111 Z2429 111) u112 112),(R (R u111 Z2429 111) u112 112)⟩⟩,⟨⟨Z391,Z3718,Z391,Z391⟩,⟨Z1018,(R Z4874 u8 8),Z1018,Z1018⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6355,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u118 (R u101 Z2729 101) 118),Z7297,(R u118 (R u101 Z2729 101) 118),(R u118 (R u101 Z2729 101) 118)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3982 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z5421 u36 36),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u101 Z1904 101),Z6545,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2955 57),Z7506,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z687,(R Z4216 u36 36),Z687,Z687⟩,⟨(R u91 Z1381 91),Z5990,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2161,Z6791,Z2161,Z2161⟩,(R u111 Z3257 111)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3547,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z887,(R Z4784 u8 8),Z887,Z887⟩,⟨Z1551,Z6239,Z1551,Z1551⟩,⟨Z2541,Z7010,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z408 1),Z3778,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1043 21),(R Z5070 u124 124),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z1791,Z6378,Z1791,Z1791⟩,⟨Z2806,Z7337,Z2806,Z2806⟩⟩,⟨⟨Z593,(R Z4016 u8 8),Z593,Z593⟩,⟨(R Z1222 u8 8),(R Z5517 u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z6595,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7555,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z709,Z4336,Z709,Z709⟩,⟨(R u27 Z1401 27),Z6024,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2258 108),Z6831,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3337⟩⟩,⟨⟨⟨Z180,Z3602,Z180,Z180⟩,⟨Z929,(R Z4811 u8 8),Z929,Z929⟩,⟨(R u91 Z1590 91),Z6287,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2582 116),Z7194,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z466,Z3830,Z466,Z466⟩,⟨(R u21 Z1098 21),(R Z5120 u112 112),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u116 Z1854 116),Z6461,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2857 u120 120),Z7399,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,⟨(R Z1253 u120 120),Z5895,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R (R Z2062 u112 112) u120 120),Z6720,(R (R Z2062 u112 112) u120 120),(R (R Z2062 u112 112) u120 120)⟩,⟨(R u121 Z3150 121),Z7688,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u7 Z726 7),(R Z4476 u36 36),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1470,Z6064,Z1470,Z1470⟩,⟨(R u101 Z2310 101),Z6905,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z793,Z4704,Z793,Z793⟩,⟨Z1513,Z6185,Z1513,Z1513⟩,⟨Z2374,Z6938,Z2374,Z2374⟩⟩,⟨⟨Z294,Z3666,Z294,Z294⟩,⟨Z989,(R Z4843 u8 8),Z989,Z989⟩,⟨Z1646,Z6315,Z1646,Z1646⟩,⟨(R (R (R u116 Z2694 116) u120 120) u124 124),Z7249,(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R (R u116 Z2694 116) u120 120) u124 124)⟩⟩,⟨⟨Z510,Z3875,Z510,Z510⟩,⟨(R u21 Z1149 21),(R Z5212 u36 36),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1891 101),Z6503,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2943 121),Z7447,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z675,Z4156,Z675,Z675⟩,⟨Z1356,Z5972,Z1356,Z1356⟩,⟨(R Z2143 u44 44),Z6769,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u118 Z3202 118)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3509,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z826 u112 112),(R Z4760 u8 8),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1537,Z6204,Z1537,Z1537⟩,⟨(R (R u111 Z2433 111) u112 112),Z6982,(R (R u111 Z2433 111) u112 112),(R (R u111 Z2433 111) u112 112)⟩⟩,⟨⟨Z395,Z3724,Z395,Z395⟩,⟨(R u116 Z1025 116),(R (R Z4887 u8 8) u112 112),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6360,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 Z2740 101),Z7305,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z567,(R Z3990 u8 8),Z567,Z567⟩,⟨(R Z1199 u71 71),Z5432,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u101 Z1935 101),Z6561,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z2979 121),Z7514,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z691,Z4260,Z691,Z691⟩,⟨(R u91 Z1385 91),Z5995,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2191 u44 44) u47 47),Z6797,(R (R Z2191 u44 44) u47 47),(R (R Z2191 u44 44) u47 47)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3568,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z898,(R Z4788 u8 8),Z898,Z898⟩,⟨(R u27 Z1558 27),Z6249,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2563 u52 52) u54 54),Z7174,(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨(R u1 Z424 1),Z3786,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u21 Z1049 21),Z5088,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z1814,Z6394,Z1814,Z1814⟩,⟨Z2813,Z7345,Z2813,Z2813⟩⟩,⟨⟨(R u108 Z600 108),(R Z4028 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1228,Z5587,Z1228,Z1228⟩,⟨(R u101 Z1987 101),Z6621,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u57 Z3112 57),Z7637,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z713,(R Z4384 u36 36),Z713,Z713⟩,⟨(R u91 Z1421 91),Z6042,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6840,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3352⟩⟩,⟨⟨⟨Z188,Z3616,Z188,Z188⟩,⟨Z933,(R Z4815 u8 8),Z933,Z933⟩,⟨(R u91 Z1597 91),Z6295,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u118 Z2586 118),Z7204,(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨Z475,Z3839,Z475,Z475⟩,⟨Z1106,(R Z5135 u124 124),Z1106,Z1106⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6470,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u57 Z2915 57),Z7403,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z630,Z4100,Z630,Z630⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5919,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2070 57),Z6725,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z3179 u54 54) u64 64),Z7697,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z738 7),(R Z4516 u36 36),(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R Z1495 u85 85),Z6070,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6909,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3447,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z801 u8 8),(R Z4724 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1522,Z6189,Z1522,Z1522⟩,⟨(R Z2379 u112 112),Z6948,(R Z2379 u112 112),(R Z2379 u112 112)⟩⟩,⟨⟨Z298,Z3690,Z298,Z298⟩,⟨Z1000,(R (R Z4852 u8 8) u112 112),Z1000,Z1000⟩,⟨(R u128 Z1650 128),Z6320,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R (R u116 Z2698 116) u120 120) u124 124),Z7259,(R (R (R u116 Z2698 116) u120 120) u124 124),(R (R (R u116 Z2698 116) u120 120) u124 124)⟩⟩,⟨⟨(R u27 Z522 27),Z3881,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u7 Z1158 7),(R Z5282 u124 124),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z1895 101),Z6511,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2947 57),Z7459,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z679,(R Z4178 u124 124),Z679,Z679⟩,⟨(R u27 Z1365 27),Z5976,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2150,Z6777,Z2150,Z2150⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z830,(R Z4767 u8 8),Z830,Z830⟩,⟨Z1542,Z6225,Z1542,Z1542⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),Z6990,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z399,Z3746,Z399,Z399⟩,⟨Z1029,Z4908,Z1029,Z1029⟩,⟨Z1759,Z6364,Z1759,Z1759⟩,⟨(R u118 Z2797 118),Z7311,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z579,(R Z3996 u8 8),Z579,Z579⟩,⟨Z1205,Z5441,Z1205,Z1205⟩,⟨(R u118 (R u101 Z1939 101) 118),Z6569,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7523,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z701,Z4280,Z701,Z701⟩,⟨(R u91 Z1391 91),Z5999,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2198 108),Z6818,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3317⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3575,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R Z908 u2 2),(R Z4799 u8 8),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u27 Z1566 27),Z6257,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2571 116),Z7180,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3792,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5099 u124 124),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z1846 108),Z6451,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2829,Z7356,Z2829,Z2829⟩⟩,⟨⟨Z605,(R (R Z4040 u8 8) u124 124),Z605,Z605⟩,⟨Z1235,(R (R Z5613 u36 36) u120 120),Z1235,Z1235⟩,⟨Z2011,Z6665,Z2011,Z2011⟩,⟨(R u121 Z3132 121),Z7646,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z717,(R Z4431 u36 36),Z717,Z717⟩,⟨(R u91 Z1426 91),Z6047,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2276,Z6850,Z2276,Z2276⟩,Z3359⟩⟩,⟨⟨⟨Z192,Z3633,Z192,Z192⟩,⟨(R u27 Z945 27),(R Z4820 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1623,Z6303,Z1623,Z1623⟩,⟨(R Z2616 u52 52),Z7213,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z484 u2 2),Z3854,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1132,Z5159,Z1132,Z1132⟩,⟨(R u108 Z1862 108),Z6486,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2923 57),Z7424,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4124,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5954,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2093 121),Z6750,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u128 (R u118 Z3186 118) 128),Z7710,(R u128 (R u118 Z3186 118) 128),(R u128 (R u118 Z3186 118) 128)⟩⟩,⟨⟨(R u111 Z754 111),(R Z4572 u36 36),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨Z1500,Z6093,Z1500,Z1500⟩,⟨Z2330,Z6920,Z2330,Z2330⟩,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39973 ok39973)
