import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s34105 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 774702708455473176) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 9150593972437638709312) (lf 5436416069) (lf 5436416069)) (node (lf 16040943843) (lf 8707745986390446866446) (lf 16040943843) (lf 16040943843))) (node (node (lf 7379454317793767399556) (lf 1116999920173121560) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390276241) (lf 1026930675867746376) (lf 97318390276241) (lf 97318390276241)) (node (lf 16443482325) (lf 806241100657721370) (lf 16443482325) (lf 16443482325)) (node (lf 2007219) (lf 8781532974780047196196) (lf 2007219) (lf 2007219))) (node (node (lf 49480036737042) (lf 878300894926897196) (lf 49480036737042) (lf 49480036737042)) (node (lf 9150449853405299277976) (lf 1135001674567352364) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 52782799994964) (lf 120958292295750) (lf 52782799994964) (lf 52782799994964)) (node (lf 70926889361469) (lf 103359462293564) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 450388552992489509) (lf 1144019867797536832) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 12819325103) (lf 7379562412976084877352) (lf 12819325103) (lf 12819325103)) (node (lf 7852630117) (lf 8707655911099364409352) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 8781650099156684619868) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1204363) (lf 13087506576) (lf 1204363) (lf 1204363)) (node (lf 7315234853) (lf 125354795728996) (lf 7315234853) (lf 7315234853)) (node (lf 1794255) (lf 9372063005305799114848) (lf 1794255) (lf 1794255)) (node (lf 139104127393965) (lf 8781641049076476379150) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7600842271574514024582) (lf 107214867234874) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482805) (lf 711654513232298008) (lf 1482805) (lf 1482805)) (node (lf 14430150857) (lf 135800692539428) (lf 14430150857) (lf 14430150857)) (node (lf 8389566549) (lf 9445723847825856102436) (lf 8389566549) (lf 8389566549))) (node (node (lf 120958896808090) (lf 1116999921649516590) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723839311931) (lf 900822190525055034) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811278492) (lf 129749620490291) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224719069) (lf 9445804925813288452156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125906229436549) (lf 1144024269602144328) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421873) (lf 7084360466799689891884) (lf 106115691421873) (lf 106115691421873)) (node (lf 1062975421309026468) (lf 74772159971336) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 141303956119745))) (node (node (node (lf 4764852231) (lf 109960827592776) (lf 4764852231) (lf 4764852231)) (node (lf 7449468943) (lf 864783497096069160) (lf 7449468943) (lf 7449468943)) (node (lf 5436465167) (lf 135798813491208) (lf 5436465167) (lf 5436465167)) (node (lf 1144045712696983726) (lf 882790194729222170) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161240211) (lf 139651064234110) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 9150395792063801491480) (lf 1564857) (lf 1564857)) (node (lf 15101141145) (lf 1153018270221000752) (lf 15101141145) (lf 15101141145)) (node (lf 974935) (lf 8117450194722365145136) (lf 974935) (lf 974935))) (node (node (lf 122608365592719) (lf 1116991672963498036) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021045) (lf 1135017067730141256) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 1062971569863491678) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023726687) (lf 8707863109667572662340) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503515783) (lf 1035945575126450262) (lf 15503515783) (lf 15503515783)) (node (lf 811075) (lf 8265105209906579554348) (lf 811075) (lf 811075)) (node (lf 1108016365720846502) (lf 8781713103371979554824) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424565))) (node (node (node (lf 92919001325703) (lf 107212853936152) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189365801) (lf 837768496401563700) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698586323) (lf 135799216062478) (lf 14698586323) (lf 14698586323)) (node (lf 893009) (lf 792723699068698660) (lf 893009) (lf 893009))) (node (node (lf 14429642899) (lf 878297596123529256) (lf 14429642899) (lf 14429642899)) (node (lf 8120639541) (lf 1008898685977493544) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 107760126132292) (lf 6376087579) (lf 6376087579)) (node (lf 8255266875) (lf 8191345257408394657840) (lf 8255266875) (lf 8255266875))) (node (node (lf 2617548835) (lf 900825487919087680) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401697948) (lf 9371720695450234617886) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8657838161) (lf 693629114774667272) (lf 8657838161) (lf 8657838161)) (node (lf 9445881518900173848766) (lf 1071978764487606342) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 101716168319113) (lf 1117018065000661092) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412634141899923931268) (lf 8265042163909842763828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778593321) (lf 792711605111881742) (lf 6778593321) (lf 6778593321)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (node (lf 7315267629) (lf 1116976280136253464) (lf 7315267629) (lf 7315267629)) (node (lf 13490495625) (lf 9372062987713613070400) (lf 13490495625) (lf 13490495625)) (node (lf 8389501035) (lf 990869989521670158) (lf 8389501035) (lf 8389501035))) (node (node (lf 25840603750407) (lf 1144021517937393688) (lf 25840603750407) (lf 25840603750407)) (node (lf 864788446912544936) (lf 1144024266179592264) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1761367) (lf 135800021450778) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 999889283538534436) (lf 2056419) (lf 2056419))) (node (node (lf 102815008792731) (lf 1026915282369413164) (lf 102815008792731) (lf 102815008792731)) (node (lf 8254873627) (lf 1116988375569465390) (lf 8254873627) (lf 8254873627)) (node (lf 139103322218715) (lf 129754385449030) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 990895278289190972) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 99517413499043) (lf 963880284506996808) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 8412616109902717845544) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 846751502105542664) (lf 6778560549) (lf 6778560549)) (node (lf 8658034753) (lf 8781713150650979549278) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597587) (lf 92368640958504) (lf 1597587) (lf 1597587)) (node (lf 130304812916909) (lf 139648446890110) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925315) (lf 98418102820912) (lf 1925315) (lf 1925315)) (node (lf 1135037413930401964) (lf 8781713106670514438158) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96766755192968) (lf 109964250284104) (lf 96766755192968) (lf 96766755192968)) (node (lf 7852171301) (lf 864776900563173400) (lf 7852171301) (lf 7852171301)) (node (lf 16711950551) (lf 98418102419504) (lf 16711950551) (lf 16711950551)) (node (lf 16980582645) (lf 9445795905419894161444) (lf 16980582645) (lf 16980582645))) (node (node (lf 6375596059) (lf 864790093830291508) (lf 6375596059) (lf 6375596059)) (node (lf 35738221977645) (lf 1135009371148746810) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701911) (lf 130853897093200) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224522429) (lf 1062957271447289924) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412526037914533249156) (lf 1008922877850550356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728441) (lf 7084387488397454164012) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 1071931485487415304) (lf 1892455) (lf 1892455)) (lf 1157564759124213952))) (node (node (node (lf 10134560903) (lf 123154967126112) (lf 10134560903) (lf 10134560903)) (node (lf 105015240155279) (lf 1035920282936459304) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862223) (lf 1112518859460280328) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 990876586591436826) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3489857554) (lf 837756401438113822) (lf 3489857554) (lf 3489857554)) (node (lf 1564851) (lf 864778000343236638) (lf 1564851) (lf 1564851)) (node (lf 1008923978503880856) (lf 103366106071100) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023639) (lf 9445615768031868780592) (lf 2023639) (lf 2023639))) (node (node (lf 999903581552459918) (lf 1144021519816441908) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557138605) (lf 1008923974744932438) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918370892693662) (lf 1112519965682810988) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711701987074490430) (lf 9445795923012080205892) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 26940786647049) (lf 1026943869671735392) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 8486529189186280128556) (lf 1613893) (lf 1613893)) (node (lf 6913040425) (lf 693632412638461966) (lf 6913040425) (lf 6913040425)) (lf 3408183))) (node (node (node (lf 110510650499205) (lf 864774700667502616) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288719401) (lf 1135006071808557108) (lf 3288719401) (lf 3288719401)) (node (lf 14698569875) (lf 135799216144398) (lf 14698569875) (lf 14698569875)) (node (lf 7315529777) (lf 8707655926492527198244) (lf 7315529777) (lf 7315529777))) (node (node (lf 7895918115861830975622) (lf 900812293779554344) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 1134999475544096808) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 999906881429028932) (lf 14832853203) (lf 14832853203)) (node (lf 16980598971) (lf 8707863098672456384560) (lf 16980598971) (lf 16980598971))) (node (node (lf 811043) (lf 963875882702389312) (lf 811043) (lf 811043)) (node (lf 4362592315) (lf 7379472340983537303592) (lf 4362592315) (lf 4362592315)) (node (lf 17248821469) (lf 738665110377365512) (lf 17248821469) (lf 17248821469)) (node (lf 8658083965) (lf 1153052355081388102) (lf 8658083965) (lf 8658083965))) (node (node (lf 792726454291169416) (lf 1144039662764933220) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 3763523143490488295490) (lf 9298167918430513791028) (lf 3763523143490488295490) (lf 3763523143490488295490)) (node (lf 8120770601) (lf 9445525677347623534606) (lf 8120770601) (lf 8120770601)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 499757) (lf 95667981778990) (lf 499757) (lf 499757)) (node (lf 876635) (lf 8486511190180933402696) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 1152999578522927118) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 42884040736783) (lf 94568470110252) (lf 42884040736783) (lf 42884040736783)) (node (lf 864788446778294416) (lf 1117015862554853472) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12618104422856248672278) (lf 1071955127940530202) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1859763) (lf 990882084149657636) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 1116999921515298860) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 864790094971142196) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890928797) (lf 140749501890630) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792886373586534460) (lf 1153024867290447932) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 95119098552453) (lf 1026930679290298440) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592317) (lf 9150539916047970631720) (lf 4362592317) (lf 4362592317)) (node (lf 130307497681061) (lf 9445579717244617195528) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002337))) (node (node (node (lf 13221568645) (lf 95667176431662) (lf 13221568645) (lf 13221568645)) (node (lf 129754989985965) (lf 900806796556959774) (lf 129754989985965) (lf 129754989985965)) (node (lf 8634058124478226382986) (lf 1112479277041090568) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8523735147) (lf 738675006653104154) (lf 8523735147) (lf 8523735147))) (node (node (lf 1204243) (lf 123158389817440) (lf 1204243) (lf 1204243)) (node (lf 846777897163571364) (lf 1116978479696379928) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711868569) (lf 96765009854512) (lf 16711868569) (lf 16711868569)) (node (lf 16980549861) (lf 846773492338098224) (lf 16980549861) (lf 16980549861))) (node (node (lf 6375596047) (lf 954870335466537012) (lf 6375596047) (lf 6375596047)) (node (lf 288263915149099052) (lf 1026926278626541632) (lf 288263915149099052) (lf 288263915149099052)) (node (lf 3542202753600629358622) (lf 140746079264848) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 139104127525053) (lf 999906875724660804) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3154452519) (lf 1117009265149542484) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 7379562415175108132908) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927719) (lf 1062924286098538504) (lf 7449927719) (lf 7449927719)) (lf 3514795))) (node (node (node (lf 1122313) (lf 126453502009446) (lf 1122313) (lf 1122313)) (node (lf 131404458745999) (lf 810742500590780460) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972559) (lf 1153057303420731400) (lf 14966972559) (lf 14966972559)) (node (lf 7449976881) (lf 990876586591518746) (lf 7449976881) (lf 7449976881))) (node (node (lf 5838675991) (lf 954849991749959710) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 774711505353801768) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 1112511166368432188) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16712114361) (lf 1062946276331012144) (lf 16712114361) (lf 16712114361))) (node (node (lf 6509813785) (lf 1008913531397734458) (lf 6509813785) (lf 6509813785)) (node (lf 139101174472877) (lf 1135030261869674592) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010329693) (lf 7231763262812585050120) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887647) (lf 129749620490310) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3288670217) (lf 1117015865977405536) (lf 3288670217) (lf 3288670217)) (node (lf 54981219098690) (lf 9372062976718496792620) (lf 54981219098690) (lf 54981219098690)) (node (lf 8121016393) (lf 738668408912248846) (lf 8121016393) (lf 8121016393)) (lf 3391803))) (node (node (node (lf 110511187435657) (lf 954846693215076376) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362477609) (lf 1035930178541109306) (lf 4362477609) (lf 4362477609)) (node (lf 5704933445) (lf 1062927584633184270) (lf 5704933445) (lf 5704933445)) (node (lf 8657707057) (lf 8191201135623248773156) (lf 8657707057) (lf 8657707057))) (node (node (lf 204809) (lf 1026927928699289640) (lf 204809) (lf 204809)) (node (lf 12416622745) (lf 864785696924631084) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 1071964475467087940) (lf 16846151899) (lf 16846151899)) (node (lf 16846250171) (lf 9445795912016963928112) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 1008913531800387648) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 7379481348182792060968) (lf 4228341807) (lf 4228341807)) (node (lf 15772459235) (lf 8781388844198808289288) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808609) (lf 1153042459476590672) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 3959808045) (lf 1144040762276560998) (lf 3959808045) (lf 3959808045)) (node (lf 3763523143490421145606) (lf 8265042167208377647162) (lf 3763523143490421145606) (lf 3763523143490421145606)) (node (lf 893035) (lf 8117414147233648443406) (lf 893035) (lf 893035)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 125353654517827) (lf 1138823) (lf 1138823)) (node (lf 59926672416805) (lf 109961632940104) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794253) (lf 9150620998433449492552) (lf 1794253) (lf 1794253)) (node (lf 139104127639725) (lf 1071934784022380558) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6420178585566483398790) (lf 107214061928494) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482931) (lf 1117019161089736806) (lf 1482931) (lf 1482931)) (node (lf 14967038103) (lf 882803944261713956) (lf 14967038103) (lf 14967038103)) (node (lf 8389599349) (lf 1153011673150914596) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730843) (lf 954870335063883822) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126004372998078618) (lf 1116991674104348724) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053652125) (lf 122052099571763) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067180253) (lf 8707863105269526151228) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125905424130181) (lf 1117002671837872200) (lf 125905424130181) (lf 125905424130181)) (node (lf 8657575997) (lf 9298194933431208296488) (lf 8657575997) (lf 8657575997)) (node (lf 130307497435301) (lf 8191237149027105013768) (lf 130307497435301) (lf 130307497435301)) (lf 141304358772929))) (node (node (node (lf 1543577607) (lf 102264246198330) (lf 1543577607) (lf 1543577607)) (node (lf 3288719375) (lf 774711504548495400) (lf 3288719375) (lf 3288719375)) (node (lf 1695823) (lf 882803942382665736) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 9445525683944693301274) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812127763) (lf 136352529350776) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675319574692) (lf 9371720692151699734552) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16711852233) (lf 999897535378866224) (lf 16711852233) (lf 16711852233)) (node (lf 16443547829) (lf 8781496952580097933360) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218076311) (lf 1026919680415924276) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187765) (lf 1008916278163537992) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862815) (lf 1112518865097424988) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513899808129212) (lf 8191345268403510935620) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11745419427) (lf 1144030866671910996) (lf 11745419427) (lf 11745419427)) (node (lf 1153027620096901296) (lf 9371810775139363586092) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 135255904018658) (lf 8707854069482969071624) (lf 135255904018658) (lf 135255904018658)) (lf 3359023))) (node (node (node (lf 39585103151113) (lf 138548129915004) (lf 39585103151113) (lf 39585103151113)) (node (lf 1071961176731410574) (lf 1008900884195442732) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52781994590280) (lf 846775145766289422) (lf 52781994590280) (lf 52781994590280)) (node (lf 8657952849) (lf 1153006175592775706) (lf 8657952849) (lf 8657952849))) (node (node (lf 10671562903) (lf 1116999920575774750) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 864783497901375528) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 107764152582212) (lf 8255152219) (lf 8255152219)) (node (lf 8523849851) (lf 999895880608383024) (lf 8523849851) (lf 8523849851))) (node (node (lf 6442696728) (lf 1116994971498381370) (lf 6442696728) (lf 6442696728)) (node (lf 139100905971869) (lf 1135043456009207928) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838175) (lf 8707502788712033533960) (lf 8657838175) (lf 8657838175)) (node (lf 140203773386943) (lf 1062970465587003462) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 92919941079177) (lf 1144037463741677664) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377215173) (lf 8264979113515059462196) (lf 125908377215173) (lf 125908377215173)) (node (lf 827465) (lf 9445471634152094990350) (lf 827465) (lf 827465)) (lf 3408193))) (node (node (node (lf 7379382255801213173892) (lf 1026904287253135384) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751783081) (lf 1116998270368809024) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804051) (lf 1071955127135223822) (lf 14832804051) (lf 14832804051)) (node (lf 2023669) (lf 882795692287361060) (lf 2023669) (lf 2023669))) (node (node (lf 101165338640520) (lf 1134999474403246120) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711688377) (lf 1008900885000749100) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 5369282611) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889607261) (lf 8191237177614407335996) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 55528894341157) (lf 1116998270033264704) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575611) (lf 8486313014205142695976) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 792708305905909768) (lf 1876069) (lf 1876069)) (node (lf 70927023611969) (lf 1071986461069115472) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 58277203640354) (lf 1144050657881211000) (lf 58277203640354) (lf 58277203640354)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007723) (lf 882783596988366862) (lf 1007723) (lf 1007723)) (lf 3539315))))) (node (node (node (node (node (lf 286727) (lf 3473785) (lf 286727) (lf 286727)) (node (lf 3288703013) (lf 810731505474502680) (lf 3288703013) (lf 3288703013)) (node (lf 44535120437257) (lf 9298167925027583557696) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 8781532962685419290638) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171595) (lf 1134990678310223896) (lf 1171595) (lf 1171595)) (node (lf 106114751766673) (lf 1035937875122503752) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443416773) (lf 882803943590625306) (lf 16443416773) (lf 16443416773)) (node (lf 2056439) (lf 9445615761434799013924) (lf 2056439) (lf 2056439))) (node (node (lf 49481915809819) (lf 878304193461829676) (lf 49481915809819) (lf 49481915809819)) (node (lf 1531963) (lf 1144008873822109740) (lf 1531963) (lf 1531963)) (node (lf 68176164135002) (lf 135804450734150) (lf 68176164135002) (lf 68176164135002)) (node (lf 68727329366109) (lf 990895278289109052) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 95119098552483) (lf 1144021520621748288) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325087) (lf 7822284270745919422504) (lf 12819325087) (lf 12819325087)) (node (lf 7315693637) (lf 8781442887394336833544) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 9445732885811436437596) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335435) (lf 86871083409438) (lf 1335435) (lf 1335435)) (node (lf 7315365933) (lf 126454307356774) (lf 7315365933) (lf 7315365933)) (node (lf 1925327) (lf 9372081019704308629600) (lf 1925327) (lf 1925327)) (node (lf 1135037413930598604) (lf 9445723835731228196878) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 97316511015049) (lf 105563586388032) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094107701) (lf 756690509506084888) (lf 4094107701) (lf 4094107701)) (node (lf 16711868629) (lf 846775148047990832) (lf 16711868629) (lf 16711868629)) (node (lf 8389566517) (lf 8707863092075386617892) (lf 8389566517) (lf 8389566517))) (node (node (lf 14765490333) (lf 1135014320159031342) (lf 14765490333) (lf 14765490333)) (node (lf 33539064504365) (lf 954865386053599290) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298154428528259072156) (lf 129754385449040) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224719037) (lf 107757508804676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6641602578041397330052) (lf 963886877818667092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744829) (lf 7379508371979579588652) (lf 141300197744829) (lf 141300197744829)) (node (lf 1099004218327990436) (lf 990866690986786824) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1157564759124410592))) (node (node (node (lf 4764917767) (lf 109964250185800) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122137102) (lf 900812294115098664) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6375989319) (lf 990890333439754248) (lf 6375989319) (lf 6375989319)) (node (lf 1076488969238724782) (lf 8781532969282489057306) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 945853788618670227) (lf 774706006654812190) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515687) (lf 7084387477402337886232) (lf 1515687) (lf 1515687)) (node (lf 16711950489) (lf 1153057306105086000) (lf 16711950489) (lf 16711950489)) (node (lf 2040055) (lf 8191237171017337569328) (lf 2040055) (lf 2040055))) (node (node (lf 855771350710796430) (lf 1116999922052169780) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103916399599773) (lf 1117009266290393172) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265145767599913156766) (lf 1112519964743286878) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 115457138711704186634747998) (lf 8781650085962545086532) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8486285992611741450374) (lf 1117010364661170262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 9371909854331165917228) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 9445795890026731372552) (lf 843877) (lf 843877)) (lf 3506485))) (node (node (node (lf 110511187370119) (lf 711652313336627224) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622125) (lf 864790094165835828) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 78070694699022) (lf 14295916691) (lf 14295916691)) (node (lf 892977) (lf 792723699739787300) (lf 892977) (lf 892977))) (node (node (lf 10671546503) (lf 878300894658461736) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 1026913084487008296) (lf 4362543145) (lf 4362543145)) (node (lf 6107586587) (lf 135802840023108) (lf 6107586587) (lf 6107586587)) (node (lf 17114833147) (lf 8707854091473201627184) (lf 17114833147) (lf 17114833147))) (node (node (lf 303139) (lf 900827140743299136) (lf 303139) (lf 303139)) (node (lf 9298023808194401632412) (lf 7379535385880762466334) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101321437) (lf 9445426594857286320136) (lf 15101321437) (lf 15101321437)) (node (lf 9408965512754617893054) (lf 1153043558988234822) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 101716705222793) (lf 1135032459752079460) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670170696942895236) (lf 8486403092794760036404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 991305) (lf 8117360104038119899150) (lf 991305) (lf 991305)) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 4094009381) (lf 86871888756766) (lf 4094009381) (lf 4094009381)) (node (lf 13490487432) (lf 9372081002112122585152) (lf 13490487432) (lf 13490487432)) (node (lf 8389501029) (lf 999877188910628878) (lf 8389501029) (lf 8389501029))) (node (node (lf 43433863667727) (lf 86871888125982) (lf 43433863667727) (lf 43433863667727)) (node (lf 797232803100295312) (lf 1008923973939626070) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641470535) (lf 990890334647713818) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056403) (lf 1062939679261245476) (lf 2056403) (lf 2056403))) (node (node (lf 120407194837147) (lf 1026927928967725100) (lf 120407194837147) (lf 120407194837147)) (node (lf 94905178124558541550665754) (lf 1135002774078980142) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 135805524607046) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658288700) (lf 999902477678149692) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125905692565667) (lf 1008916277022687304) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325151) (lf 8486403086197690269736) (lf 17114325151) (lf 17114325151)) (node (lf 59930162274341) (lf 8117414143935113560072) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926620958785) (lf 9445795937305731367006) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1597603) (lf 107213659177000) (lf 1597603) (lf 1597603)) (node (lf 130304812884133) (lf 774706006990356510) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925339) (lf 806222407751811080) (lf 1925339) (lf 1925339)) (node (lf 9298226494919463764140) (lf 9445795893325266255886) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11812348046) (lf 116561320050772) (lf 11812348046) (lf 11812348046)) (node (lf 93091568025198314593337380) (lf 954848893110747160) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101255833) (lf 135801497763888) (lf 15101255833) (lf 15101255833)) (node (lf 16712114405) (lf 9445804912619148918820) (lf 16712114405) (lf 16712114405))) (node (node (lf 2080563215) (lf 878307492533633076) (lf 2080563215) (lf 2080563215)) (node (lf 68723839311925) (lf 900825489059938368) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690001951) (lf 135805658841168) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664527069) (lf 1071964470836248644) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526040113556504708) (lf 1026937272601968724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 7379535393577343860780) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449927779) (lf 1152996279988043784) (lf 7449927779) (lf 7449927779)) (lf 1157564758855778496))) (node (node (node (lf 11208302727) (lf 123158389719136) (lf 11208302727) (lf 11208302727)) (node (lf 131404458762415) (lf 1116985076229275688) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 1071955126732570632) (lf 6375989263) (lf 6375989263)) (node (lf 909421) (lf 1062934181703106586) (lf 909421) (lf 909421))) (node (node (lf 5637341202) (lf 878304192522305566) (lf 5637341202) (lf 5637341202)) (node (lf 1466535) (lf 963857192145567774) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227672) (lf 103366106153020) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2039929) (lf 96762392526896) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552427150) (lf 878307492936286266) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557138589) (lf 1144031963566293078) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 1153051255569743923) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358985967) (lf 9445804930211334963268) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3288670245) (lf 1026943873429831776) (lf 3288670245) (lf 3288670245)) (node (lf 55531042054213) (lf 9150611975841031946284) (lf 55531042054213) (lf 55531042054213)) (node (lf 991335) (lf 693632413309550606) (lf 991335) (lf 991335)) (lf 3424567))) (node (node (node (lf 92919001325701) (lf 878307490654584856) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362477615) (lf 864793392700719162) (lf 4362477615) (lf 4362477615)) (node (lf 8043744303020015894674) (lf 990890333842407438) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1056849) (lf 8781442902787499622436) (lf 1056849) (lf 1056849))) (node (node (lf 1253401) (lf 900827139132686376) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 1144006674798854184) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 1112511166905303108) (lf 16846135515) (lf 16846135515)) (node (lf 17114816747) (lf 8781650074967428808752) (lf 17114816747) (lf 17114816747))) (node (node (lf 11208532131) (lf 963877535526600768) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 8412490009113151242280) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 738665111048454152) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023841377) (lf 999920069864292432) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 828755251310133384) (lf 1117019160754192486) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 3173191301036161646598) (lf 7379562422871689527354) (lf 3173191301036161646598) (lf 3173191301036161646598)) (node (lf 1925227) (lf 7231970431693979353102) (lf 1925227) (lf 1925227)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 7315365933) (lf 98966516662324) (lf 7315365933) (lf 7315365933)) (node (lf 58280156708930) (lf 9150593976835685220424) (lf 58280156708930) (lf 58280156708930)) (node (lf 558506284292014124) (lf 990869989521752078) (lf 558506284292014124) (lf 558506284292014124))) (node (node (lf 87420906365063) (lf 94568469520428) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 1135030261064368224) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 1112519960179884058) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1728691) (lf 999889283538616356) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539944263818) (lf 1135014320024813612) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 900818891990171700) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218701) (lf 140754065293382) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224768237) (lf 8191345264005464424508) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125905692598437) (lf 1035937874786959432) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592305) (lf 8486529186987256873000) (lf 4362592305) (lf 4362592305)) (node (lf 125909316706469) (lf 882780298453483528) (lf 125909316706469) (lf 125909316706469)) (lf 141304359002305))) (node (node (node (lf 13221798021) (lf 107214061830190) (lf 13221798021) (lf 13221798021)) (node (lf 129754989961380) (lf 963857191340261406) (lf 129754989961380) (lf 129754989961380)) (node (lf 14832738501) (lf 806241099449761800) (lf 14832738501) (lf 14832738501)) (node (lf 8523735143) (lf 792718201510559770) (lf 8523735143) (lf 8523735143))) (node (node (lf 188435) (lf 125354795688036) (lf 188435) (lf 188435)) (node (lf 9002857885867424759972) (lf 1144000077460652056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101239497) (lf 135801497845808) (lf 15101239497) (lf 15101239497)) (node (lf 16980549845) (lf 8117414165925346115632) (lf 16980549845) (lf 16980549845))) (node (node (lf 6375858207) (lf 963869285632622644) (lf 6375858207) (lf 6375858207)) (node (lf 558481542260146220) (lf 1116998271174115392) (lf 558481542260146220) (lf 558481542260146220)) (node (lf 4649011904371877330974) (lf 140754065293392) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 9445872513900345131228) (lf 1062957271447371844) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6912548903) (lf 1117009268907638868) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620231151800) (lf 8265006130714777223212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 1071931485487497224) (lf 6912794663) (lf 6912794663)) (lf 3547567))) (node (node (node (lf 21991843241990) (lf 126456924602470) (lf 21991843241990) (lf 21991843241990)) (node (lf 855780697969049742) (lf 837764098355052588) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040714383) (lf 806229005224329230) (lf 16040714383) (lf 16040714383)) (node (lf 1056879) (lf 999883785980477466) (lf 1056879) (lf 1056879))) (node (node (lf 5838725143) (lf 1008893187278503966) (lf 5838725143) (lf 5838725143)) (node (lf 2023615) (lf 783718704608559144) (lf 2023615) (lf 2023615)) (node (lf 1794139) (lf 1153024870713393212) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 1071953475719970864) (lf 17249018041) (lf 17249018041))) (node (node (lf 6510092319) (lf 1026922978950807610) (lf 6510092319) (lf 6510092319)) (node (lf 139101174472861) (lf 1144037461124431968) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338141) (lf 639585918575034376) (lf 6510338141) (lf 6510338141)) (node (lf 141304358887615) (lf 130849266335814) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3825541129) (lf 1135030264486920288) (lf 3825541129) (lf 3825541129)) (node (lf 117111747322053) (lf 9372080991117006307372) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121016361) (lf 738668409583337486) (lf 8121016361) (lf 8121016361)) (lf 3440955))) (node (node (node (lf 110512261177481) (lf 963853892469833752) (lf 110512261177481) (lf 110512261177481)) (node (lf 288257317273960488) (lf 1135009370343440442) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 6241820741) (lf 1062947927880466446) (lf 6241820741) (lf 6241820741)) (node (lf 13577380159482921353264) (lf 8781496945983028166692) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 466969) (lf 1035935127954047016) (lf 466969) (lf 466969)) (node (lf 16711622837) (lf 900814493943660588) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 1112519962998456388) (lf 14967070875) (lf 14967070875)) (node (lf 16846119099) (lf 882808885755805756) (lf 16846119099) (lf 16846119099))) (node (node (lf 29140078370853) (lf 1026926277485690944) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 9150368779262130241576) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 9445471630853560107016) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808577) (lf 1062971565098647632) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 7181033507) (lf 1135043454868357240) (lf 7181033507) (lf 7181033507)) (node (lf 1646665) (lf 8486403096093294919738) (lf 1646665) (lf 1646665)) (node (lf 8255299691) (lf 8191201123528620867598) (lf 8255299691) (lf 8255299691)) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 83572548526104) (lf 1204359) (lf 1204359)) (node (lf 4094042157) (lf 116558702706772) (lf 4094042157) (lf 4094042157)) (node (lf 1925325) (lf 9298276015816687157320) (lf 1925325) (lf 1925325)) (node (lf 139104127590605) (lf 1152999578523009038) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7600770206283894702214) (lf 98966516621364) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1532083) (lf 1135043455203901560) (lf 1532083) (lf 1532083)) (node (lf 122609976631447) (lf 98417297113124) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131093) (lf 8191345250811324891172) (lf 8121131093) (lf 8121131093))) (node (node (lf 12617752730) (lf 1026916381881040942) (lf 12617752730) (lf 12617752730)) (node (lf 1548349) (lf 1135006072613863476) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344076) (lf 122057803939920) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139105067180221) (lf 8781650081564498575420) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413499013) (lf 1135017066589290568) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543153) (lf 9298275998224501112872) (lf 4362543153) (lf 4362543153)) (node (lf 134705543946405) (lf 8707745983091911983112) (lf 134705543946405) (lf 134705543946405)) (lf 141304224751841))) (node (node (node (lf 2617319431) (lf 107214867136570) (lf 2617319431) (lf 2617319431)) (node (lf 7449485359) (lf 783718703803252776) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 98415418064904) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452495) (lf 846761397710192666) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5570256915) (lf 138548935221372) (lf 5570256915) (lf 5570256915)) (node (lf 466967) (lf 6641611576436974796824) (lf 466967) (lf 466967)) (node (lf 14295834777) (lf 1062947930162167856) (lf 14295834777) (lf 14295834777)) (node (lf 16443416757) (lf 9445579739234849751088) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014032031887) (lf 1026927929504596020) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187741) (lf 1026930676673052744) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612319) (lf 1112519964609069148) (lf 140202699612319) (lf 140202699612319)) (node (lf 9335178535360133824700) (lf 8707854102468317904964) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15503515811) (lf 1008923973604081750) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 8265042159511796252716) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 8781641045777941495816) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440943))) (node (node (node (lf 84122371432583) (lf 138551552508028) (lf 84122371432583) (lf 84122371432583)) (node (lf 8781505959783715618958) (lf 1116987275252531244) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 882803942785318926) (lf 1728595) (lf 1728595)) (node (lf 8657952817) (lf 9445723842328297963546) (lf 8657952817) (lf 8657952817))) (node (node (lf 10268893319) (lf 1134993976845107230) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 900812294920405032) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 135802839941188) (lf 6241869851) (lf 6241869851)) (node (lf 8389615723) (lf 1062946276331094064) (lf 8389615723) (lf 8389615723))) (node (node (lf 6442975262) (lf 1116999922454822970) (lf 6442975262) (lf 6442975262)) (node (lf 139100905906333) (lf 7379472335485979164702) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010313297) (lf 9445372551661757775880) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099734106334) (lf 1071977664975962182) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 97318121824393) (lf 1035953267949748324) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 9297996781644673400884) (lf 125908377247941) (lf 125908377247941)) (node (lf 827433) (lf 6936768483318561112078) (lf 827433) (lf 827433)) (lf 3440961))) (node (node (node (lf 7379454313395251101828) (lf 1026927927625547800) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318524493969) (lf 1135012668878323776) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916741) (lf 1153019920428040206) (lf 14295916741) (lf 14295916741)) (node (lf 2056437) (lf 8117450188125295378468) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 1135014319756378152) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 1026915283510263852) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 12013142086) (lf 1810525) (lf 1810525)) (node (lf 68727732019293) (lf 8707746011679214305340) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 234211372563734562) (lf 1116999922857476160) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 12953575599) (lf 7084387486198430908456) (lf 12953575599) (lf 12953575599)) (node (lf 6778806341) (lf 792708306576998408) (lf 6778806341) (lf 6778806341)) (node (lf 8658067577) (lf 1153051255569743952) (lf 8658067577) (lf 8658067577))) (node (node (lf 58278008963116) (lf 1144052856904466556) (lf 58278008963116) (lf 58278008963116)) (node (lf 5436416071) (lf 8265096213702441074752) (lf 5436416071) (lf 5436416071)) (node (lf 16040960235) (lf 882783597659455502) (lf 16040960235) (lf 16040960235)) (lf 3375481))))) (node (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 4094042157) (lf 900803498022076440) (lf 4094042157) (lf 4094042157)) (node (lf 4899512329) (lf 9371954901322555981888) (lf 4899512329) (lf 4899512329)) (node (lf 1126030764565946594) (lf 9445615749340171108366) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1269899) (lf 1135014318682636312) (lf 1269899) (lf 1269899)) (node (lf 106114751733905) (lf 1117002668415320136) (lf 106114751733905) (lf 106114751733905)) (node (lf 134705007206597) (lf 98416626024474) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023651) (lf 90165322760228) (lf 2023651) (lf 2023651))) (node (node (lf 49481915785234) (lf 878307491996762156) (lf 49481915785234) (lf 49481915785234)) (node (lf 4094124059) (lf 900815593455288366) (lf 4094124059) (lf 4094124059)) (node (lf 68175962783828) (lf 122057803939910) (lf 68175962783828) (lf 68175962783828)) (node (lf 68726792364093) (lf 1062952873400778812) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99517145063587) (lf 954873081494143048) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114325179) (lf 7822320299542938452008) (lf 17114325179) (lf 17114325179)) (node (lf 7315693605) (lf 9445525674049088651272) (lf 7315693605) (lf 7315693605)) (node (lf 70926889394241) (lf 8781713149551467921500) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597579) (lf 107212988088350) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 136349912006776) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695883) (lf 9150621013826612281444) (lf 1695883) (lf 1695883)) (node (lf 1135037413930598572) (lf 8707863079980758712334) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 96766755192968) (lf 107215269888064) (lf 96766755192968) (lf 96766755192968)) (node (lf 3825639461) (lf 810733705034629144) (lf 3825639461) (lf 3825639461)) (node (lf 14430150809) (lf 1112492473865175088) (lf 14430150809) (lf 14430150809)) (node (lf 7852564565) (lf 9445732855025110859812) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302559) (lf 1144021519413788718) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 1008908581582143546) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976408625308) (lf 129750358917200) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224653533) (lf 990899676335620164) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8412526040113757855906) (lf 963886881576763476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744817) (lf 8264952087519248678956) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074083391570215076) (lf 999873890375745544) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1157564759124410560))) (node (node (node (lf 4765048839) (lf 116561319952468) (lf 4765048839) (lf 4765048839)) (node (lf 97318524477583) (lf 1008898685172187176) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731143) (lf 999897532694511624) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696787118) (lf 9445615755937240875034) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 3556974611) (lf 878296495940796446) (lf 3556974611) (lf 3556974611)) (node (lf 1515671) (lf 8412580072309605793816) (lf 1515671) (lf 1515671)) (node (lf 16711753881) (lf 882808893070671932) (lf 16711753881) (lf 16711753881)) (node (lf 2089207) (lf 8707746005082144538672) (lf 2089207) (lf 2089207))) (node (node (lf 999886538786652302) (lf 1135006071473012788) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100906021037) (lf 1135023664799907924) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194654) (lf 1153057309192093790) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747966) (lf 9445732872617296904260) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1384489) (lf 1135024763170685014) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 9150593961442522431532) (lf 1728707) (lf 1728707)) (node (lf 8121016421) (lf 9445804897225986129928) (lf 8121016421) (lf 8121016421)) (lf 3522869))) (node (node (node (lf 110512261111943) (lf 878294296514854936) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288719405) (lf 900818891184865332) (lf 3288719405) (lf 3288719405)) (node (lf 14698602707) (lf 98415820800014) (lf 14698602707) (lf 14698602707)) (node (lf 8657936465) (lf 8117360116132747804708) (lf 8657936465) (lf 8657936465))) (node (node (lf 14429708439) (lf 864783496760524840) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 1035920283741765672) (lf 4362543129) (lf 4362543129)) (node (lf 8255135771) (lf 990899676335603763) (lf 8255135771) (lf 8255135771)) (node (lf 16980599019) (lf 8781641067768174051376) (lf 16980599019) (lf 16980599019))) (node (node (lf 6644080675) (lf 954868683447631936) (lf 6644080675) (lf 6644080675)) (node (lf 9298010295745849426076) (lf 8412616104405159706654) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345490653) (lf 6493992579054663139336) (lf 141302345490653) (lf 141302345490653)) (node (lf 2105473) (lf 1071986461069115462) (lf 2105473) (lf 2105473))) (node (node (lf 6789194545579406164104) (lf 1135032463510175844) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172895966150788) (lf 8412724202890844700724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 991273) (lf 8191147080333092323342) (lf 991273) (lf 991273)) (lf 3424597)))) (node (node (node (node (lf 36286165565446) (lf 3441021) (lf 36286165565446) (lf 36286165565446)) (node (lf 368677) (lf 92369446895656) (lf 368677) (lf 368677)) (node (lf 745551) (lf 9150539933640156676168) (lf 745551) (lf 745551)) (node (lf 7315693613) (lf 1062927584633339918) (lf 7315693613) (lf 7315693613))) (node (node (lf 42882966872070) (lf 92369446854696) (lf 42882966872070) (lf 42882966872070)) (node (lf 864788446912544912) (lf 1144031962760986710) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 999897533902471194) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056371) (lf 1071946878650204196) (lf 2056371) (lf 2056371))) (node (node (lf 120407194820755) (lf 1035935128222482476) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559963) (lf 1144009973333737518) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766813) (lf 130853897093190) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 1062952873400860732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125906229436579) (lf 1008916280780783688) (lf 125906229436579) (lf 125906229436579)) (node (lf 9371810785588751483038) (lf 9150485872852442087464) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 64328208785445) (lf 8191201120230085984264) (lf 64328208785445) (lf 64328208785445)) (node (lf 8657838145) (lf 9445804944504986124382) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 94567664803884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103365905588388) (lf 810734804009386014) (lf 103365905588388) (lf 103365905588388)) (node (lf 1794187) (lf 1112467182413004808) (lf 1794187) (lf 1794187)) (node (lf 1135037413527748780) (lf 9445804900524521013262) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 96766755192968) (lf 117660831678550) (lf 96766755192968) (lf 96766755192968)) (node (lf 103916265447589) (lf 1008892088639291416) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868617) (lf 96762392371248) (lf 16711868617) (lf 16711868617)) (node (lf 16712114389) (lf 7231970450385677025328) (lf 16712114389) (lf 16712114389))) (node (node (lf 6375596055) (lf 900818890849321012) (lf 6375596055) (lf 6375596055)) (node (lf 68723839311917) (lf 954868684588482624) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701855) (lf 140746078945331) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664527037) (lf 1153029265336877124) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412526040113757855876) (lf 1026937276360065108) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197695665) (lf 8264979109117012951084) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024071) (lf 990866690986868744) (lf 6913024071) (lf 6913024071)) (lf 1157563659344150720))) (node (node (node (lf 10134610055) (lf 125353990381668) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221903) (lf 1134999474738790440) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 1112519958971924488) (lf 7449731087) (lf 7449731087)) (node (lf 8657952877) (lf 1071941381092065306) (lf 8657952877) (lf 8657952877))) (node (node (lf 5637570578) (lf 864777999202385950) (lf 5637570578) (lf 5637570578)) (node (lf 1466519) (lf 1008893188419354654) (lf 1466519) (lf 1466519)) (node (lf 1117010369560772760) (lf 135802303152188) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 13872528070710259515448) (lf 990888681219342384) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8191210140077751713934) (lf 900827140340645946) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472885) (lf 1026943870812586080) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 1153051255569834092) (lf 1843297) (lf 1843297)) (node (lf 141304358985951) (lf 120952453726278) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 3825541157) (lf 1035951072684589152) (lf 3825541157) (lf 3825541157)) (node (lf 46184320770114) (lf 9150620983040286703660) (lf 46184320770114) (lf 46184320770114)) (node (lf 843849) (lf 6936714440123032567822) (lf 843849) (lf 843849)) (lf 3522871))) (node (node (node (lf 110511187370117) (lf 900803497686532120) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288703017) (lf 900822189719748666) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 1112510063769780238) (lf 1744981) (lf 1744981)) (node (lf 1056817) (lf 846766894597242916) (lf 1056817) (lf 1056817))) (node (node (lf 204823) (lf 1008898684836642856) (lf 204823) (lf 204823)) (node (lf 12953526453) (lf 810742501396086828) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 1062957276212330564) (lf 14832853147) (lf 14832853147)) (node (lf 17114816731) (lf 9445732861622180626480) (lf 17114816731) (lf 17114816731))) (node (node (lf 15235063971) (lf 1008911878976176192) (lf 15235063971) (lf 15235063971)) (node (lf 4362592287) (lf 8486276985408123666472) (lf 4362592287) (lf 4362592287)) (node (lf 3911169165770642440226) (lf 8117306057544056471560) (lf 3911169165770642440226) (lf 3911169165770642440226)) (node (lf 70927023841345) (lf 1062970465587003472) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 828759099802173576) (lf 1117019164512288870) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 3763487111394867298310) (lf 8265006138411358617658) (lf 3763487111394867298310) (lf 3763487111394867298310)) (node (lf 7449976939) (lf 846754799969337358) (lf 7449976939) (lf 7449976939)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 892973) (lf 102265051545658) (lf 892973) (lf 892973)) (node (lf 1695949) (lf 8486529204579442917448) (lf 1695949) (lf 1695949)) (node (lf 139104127639781) (lf 999877188910710798) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 96217938927759) (lf 107213927710764) (lf 96217938927759) (lf 96217938927759)) (node (lf 434227) (lf 1144037460319125600) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 1153019921233346586) (lf 14967038163) (lf 14967038163)) (node (lf 9224480056518695862450) (lf 1062939679261327396) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618171440365453450) (lf 1144021519279570988) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1008905283047260212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 120958292295760) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768221) (lf 8707854098070271393852) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 99517145063557) (lf 1035937878545055816) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575929) (lf 9150611973642008690728) (lf 4362575929) (lf 4362575929)) (node (lf 134706081079493) (lf 882780299124572168) (lf 134706081079493) (lf 134706081079493)) (lf 141304358969569))) (node (node (node (lf 1105927) (lf 98965711314996) (lf 1105927) (lf 1105927)) (node (lf 1062952877965025444) (lf 1008893187614048286) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15906480325) (lf 1112485874110955528) (lf 15906480325) (lf 15906480325)) (node (lf 7449927727) (lf 792718202181648410) (lf 7449927727) (lf 7449927727))) (node (node (lf 221203) (lf 125357413072996) (lf 221203) (lf 221203)) (node (lf 1098981675520925874) (lf 6641584554839210524696) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711950549) (lf 990890336124108848) (lf 16711950549) (lf 16711950549)) (node (lf 16980549813) (lf 8191201142220318539824) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915343) (lf 1008905281906409524) (lf 52228882915343) (lf 52228882915343)) (node (lf 558479892791328812) (lf 1135012669683630144) (lf 558479892791328812) (lf 558479892791328812)) (node (lf 140202833862871) (lf 999920075568562268) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345131196) (lf 1071964470836330564) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11745435815) (lf 1135023663659057236) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620231151792) (lf 9150449846254446313516) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029808365639) (lf 1152996279988125704) (lf 61029808365639) (lf 61029808365639)) (lf 3383707))) (node (node (node (lf 39584029286406) (lf 136349106659448) (lf 39584029286406) (lf 39584029286406)) (node (lf 1071961176731410598) (lf 864785696119324716) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6510223439) (lf 806234502782550030) (lf 6510223439) (lf 6510223439)) (node (lf 909393) (lf 1062934181703188506) (lf 909393) (lf 909393))) (node (node (lf 3172975101862547177478) (lf 1026907585788018718) (lf 3172975101862547177478) (lf 3172975101862547177478)) (node (lf 1368215) (lf 810740302372831272) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 1153057306910392380) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284664) (lf 1153018270220599344) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6510092313) (lf 1026927929907249210) (lf 6510092313) (lf 6510092313)) (node (lf 103915996946589) (lf 1117018062383415396) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329681) (lf 639585919246123016) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358756543) (lf 140746078945350) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 89462576903014139050622984) (lf 1144037459983581280) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 125907840344261) (lf 9150485876150976970798) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912811049) (lf 8117306060842591354894) (lf 6912811049) (lf 6912811049)) (lf 3522875))) (node (node (node (lf 110512261243017) (lf 1008889888743620632) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524526761) (lf 900825488254632000) (lf 97318524526761) (lf 97318524526761)) (node (lf 7852499029) (lf 1062927585371848718) (lf 7852499029) (lf 7852499029)) (node (lf 1007733) (lf 9445579732637779984420) (lf 1007733) (lf 1007733))) (node (node (lf 10268893321) (lf 1116985075893731368) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 954857689472204844) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 1153029268759904324) (lf 14698569883) (lf 14698569883)) (node (lf 9372081034554964132026) (lf 882808886426894396) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 55528357437477) (lf 1026927930309902400) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 7379508369780556333096) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 6936768480020026228744) (lf 15504007331) (lf 15504007331)) (node (lf 8658083937) (lf 1071978764487606352) (lf 8658083937) (lf 8658083937))) (node (node (lf 7181131823) (lf 1135043458626453624) (lf 7181131823) (lf 7181131823)) (node (lf 44535120453701) (lf 9150485882748046737466) (lf 44535120453701) (lf 44535120453701)) (node (lf 909419) (lf 8707709957593427836942) (lf 909419) (lf 909419)) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 107212585435160) (lf 1335431) (lf 1335431)) (node (lf 7315267629) (lf 117658214334550) (lf 7315267629) (lf 7315267629)) (node (lf 1679499) (lf 8486511196778003169364) (lf 1679499) (lf 1679499)) (node (lf 139104127590573) (lf 8191345238716696985614) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7600842263877932630150) (lf 107214464581684) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466531) (lf 1144050654458658936) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 135800692457508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 8707854084876131860516) (lf 8121131061) (lf 8121131061))) (node (node (lf 14765236378) (lf 1026927929101942830) (lf 14765236378) (lf 14765236378)) (node (lf 35738222026805) (lf 1144013271868620852) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265136760400524181660) (lf 122053777408080) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139105067049149) (lf 9445732868219250393148) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125906229502117) (lf 1135017070347386952) (lf 125906229502117) (lf 125906229502117)) (node (lf 8657575985) (lf 7379481350381815316524) (lf 8657575985) (lf 8657575985)) (node (lf 1099008066820260036) (lf 8781532959386884407304) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141304224751809))) (node (node (node (lf 4764803079) (lf 105562781081664) (lf 4764803079) (lf 4764803079)) (node (lf 3154436111) (lf 810740301567524904) (lf 3154436111) (lf 3154436111)) (node (lf 6376005711) (lf 135798813409288) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452463) (lf 9445579727140221845530) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403111059) (lf 138551552606332) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 7084360455804573614104) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852185) (lf 1071955129416925232) (lf 16711852185) (lf 16711852185)) (node (lf 991351) (lf 882802288686039088) (lf 991351) (lf 991351))) (node (node (lf 122606218076303) (lf 1035926879670681652) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472891) (lf 1035937875927810120) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699579551) (lf 1153042462899437660) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872510601273245884) (lf 8781641078763290329156) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11745419399) (lf 1008923977362178134) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 8486403088396713525292) (lf 565315) (lf 565315)) (node (lf 135255434215590) (lf 9445723832432693313544) (lf 135255434215590) (lf 135255434215590)) (lf 3375413))) (node (node (node (lf 92918464454791) (lf 139647641542782) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664227982) (lf 1144008873016803372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 1112496869630050318) (lf 5839167571) (lf 5839167571)) (node (lf 7449747505) (lf 9445795899922336022554) (lf 7449747505) (lf 7449747505))) (node (node (lf 14429659287) (lf 1144001176099864606) (lf 14429659287) (lf 14429659287)) (node (lf 4362543157) (lf 954855490448949288) (lf 4362543157) (lf 4362543157)) (node (lf 6376087635) (lf 107757508788275) (lf 6376087635) (lf 6376087635)) (node (lf 8389615675) (lf 1071953475720052784) (lf 8389615675) (lf 8389615675))) (node (node (lf 6442975256) (lf 1135014320964337722) (lf 6442975256) (lf 6442975256)) (node (lf 7084401006900703232156) (lf 7895981169550786134046) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 6510321745) (lf 6493947543058389352456) (lf 6510321745) (lf 6510321745)) (node (lf 9445881521099734106302) (lf 1153042459476590662) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101716705222821) (lf 1035953271707844708) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172896167502018) (lf 8265006135112823734324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121000009) (lf 7231916388498450808846) (lf 8121000009) (lf 8121000009)) (lf 3473729))) (node (node (node (lf 7379454317793297612932) (lf 1035935126880305176) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751783057) (lf 1144019868133081152) (lf 106114751783057) (lf 106114751783057)) (node (lf 121510330785989) (lf 1153057303823384590) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007267) (lf 8191237164420267802660) (lf 2007267) (lf 2007267))) (node (node (lf 50031738740763) (lf 1144006673658003496) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622825) (lf 1035922482765021228) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 7986610246) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889492573) (lf 8781532987974186729532) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 450384154677518370) (lf 1135012668542779456) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 12953575583) (lf 7379535391378320605224) (lf 12953575583) (lf 12953575583)) (node (lf 59930162520133) (lf 8117360100739585015816) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889590881) (lf 1153052355081388112) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 58278008946722) (lf 85772108693528) (lf 58278008946722) (lf 58278008946722)) (node (lf 44535120453641) (lf 9150539929242110165056) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726115) (lf 8117450176030667472910) (lf 15906726115) (lf 15906726115)) (lf 3408249))))) (node (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (node (lf 401453) (lf 1026904287588679704) (lf 401453) (lf 401453)) (node (lf 5436416009) (lf 9298276011418640646208) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 78070694854670) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 1143997877564981272) (lf 1171471) (lf 1171471)) (node (lf 7084346957107568115856) (lf 1135017066924834888) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1098999269653364932) (lf 98416626106394) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023603) (lf 990882084149575716) (lf 2023603) (lf 2023603))) (node (node (lf 87421711769747) (lf 900827139401121836) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341787) (lf 1035923582276649006) (lf 4228341787) (lf 4228341787)) (node (lf 68176164134996) (lf 135804584968262) (lf 68176164134996) (lf 68176164134996)) (node (lf 114852675792889672658419804) (lf 1153024867290366012) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 125905424130211) (lf 954873085252239432) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819226783) (lf 8265042157312772997160) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 846751501434454024) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 9445795936206219739228) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335443) (lf 92368641548328) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 138548935262332) (lf 130304007577765) (lf 130304007577765)) (node (lf 1794243) (lf 9372081032898448162936) (lf 1794243) (lf 1794243)) (node (lf 1067481769849749676) (lf 8781650056275731136526) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731948680) (lf 109961632899144) (lf 9731948680) (lf 9731948680)) (node (lf 4094074917) (lf 837755302798901272) (lf 4094074917) (lf 4094074917)) (node (lf 15101255881) (lf 882803945067020336) (lf 15101255881) (lf 15101255881)) (node (lf 7852433461) (lf 8781713118765142343716) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080595983) (lf 878304193998700596) (lf 2080595983) (lf 2080595983)) (node (lf 68723570860077) (lf 1116994972639232058) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 135805524607056) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 999906875724578884) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412490009117514285188) (lf 1008922874092453972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171377) (lf 9297969755648862617644) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008066820014244) (lf 1062924286098456584) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 9482770506747171569856))) (node (node (node (lf 9597689991) (lf 117660831580246) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221927) (lf 1026913083681701928) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302181903) (lf 1062947927477813256) (lf 5302181903) (lf 5302181903)) (node (lf 1144045712428351662) (lf 84667764621338) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5704687641) (lf 783713205909569566) (lf 5704687641) (lf 5704687641)) (node (lf 2023609) (lf 774706007795662878) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227720) (lf 1112496872717058108) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2023655) (lf 8781532981377116962864) (lf 2023655) (lf 2023655))) (node (node (lf 999903581552459926) (lf 1135014320561684532) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021021) (lf 1144030864054665300) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161129118) (lf 1071986465699643500) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634616894) (lf 8781713136357328388164) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2751782949) (lf 1135024766928781398) (lf 2751782949) (lf 2751782949)) (node (lf 1859779) (lf 9371954890327439704108) (lf 1859779) (lf 1859779)) (node (lf 6913040457) (lf 6493947546356924235790) (lf 6913040457) (lf 6913040457)) (lf 3359031))) (node (node (node (lf 92918464454789) (lf 810731505138958360) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416622121) (lf 1008905282241953844) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 78073312182286) (lf 14430134419) (lf 14430134419)) (node (lf 8657936433) (lf 8191147092427720228900) (lf 8657936433) (lf 8657936433))) (node (node (lf 14429642887) (lf 878307491728326696) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 1116985077034582056) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 990899682174271556) (lf 14967087323) (lf 14967087323)) (node (lf 16980599003) (lf 9445723854422925869104) (lf 16980599003) (lf 16980599003))) (node (node (lf 319523) (lf 954870336271843392) (lf 319523) (lf 319523)) (node (lf 9298023808193998979228) (lf 9371954882630858309662) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821471) (lf 7231862342004387381256) (lf 17248821471) (lf 17248821471)) (node (lf 70927023841401) (lf 1153051255569743942) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 828759099802173604) (lf 1144039659006836836) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 56630687899719) (lf 9150593965840568942644) (lf 56630687899719) (lf 56630687899719)) (node (lf 598057) (lf 8707655914397899292686) (lf 598057) (lf 598057)) (lf 3490133)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 7315234853) (lf 94568470151212) (lf 7315234853) (lf 7315234853)) (node (lf 876623) (lf 8412724213885960978504) (lf 876623) (lf 876623)) (node (lf 8389500973) (lf 1071934784022298638) (lf 8389500973) (lf 8389500973))) (node (node (lf 42884040613894) (lf 107213659275304) (lf 42884040613894) (lf 42884040613894)) (node (lf 864788446912512144) (lf 1035951069262037088) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12618104422856248672326) (lf 1062947928685772826) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1859795) (lf 1153011673150832676) (lf 1859795) (lf 1859795))) (node (node (lf 6862900449933387776138) (lf 1116987274916986924) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001394393243) (lf 837768497206870068) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218709) (lf 135805658841158) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852565098911132447113276) (lf 1071960072789819452) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517413531813) (lf 1026930675532202056) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 9298059825442386935848) (lf 1581121) (lf 1581121)) (node (lf 130307497681093) (lf 8707709954294892953608) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304359002361) (lf 9445804952201567518828) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074084997) (lf 107213927612460) (lf 11074084997) (lf 11074084997)) (node (lf 129754184655012) (lf 837756401773658142) (lf 129754184655012) (lf 129754184655012)) (node (lf 1925259) (lf 806229004821676040) (lf 1925259) (lf 1925259)) (node (lf 1957999) (lf 738675005982015514) (lf 1957999) (lf 1957999))) (node (node (lf 11812348040) (lf 123155772432480) (lf 11812348040) (lf 11812348040)) (node (lf 134702859460773) (lf 1026906487148806168) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430052505) (lf 98418102501424) (lf 14430052505) (lf 14430052505)) (node (lf 16712114357) (lf 846773491667009584) (lf 16712114357) (lf 16712114357))) (node (node (lf 4228112399) (lf 900827139937992756) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810925) (lf 1008911880117026880) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418591) (lf 140749501890640) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664395965) (lf 990899676335702084) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1368103) (lf 1035944475614822484) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 9297996777246626889772) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927751) (lf 999873890375827464) (lf 7449927751) (lf 7449927751)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 125357412974692) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 783720902826508332) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845519) (lf 1153019920025387016) (lf 16040845519) (lf 16040845519)) (node (lf 7449976913) (lf 1153006175592693786) (lf 7449976913) (lf 7449976913))) (node (node (lf 5637570584) (lf 900827138461597726) (lf 5637570584) (lf 5637570584)) (node (lf 1564839) (lf 1144001177240715294) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 999902483382517820) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249018101) (lf 999895880608301104) (lf 17249018101) (lf 17249018101))) (node (node (lf 4362330137) (lf 954870335869190202) (lf 4362330137) (lf 4362330137)) (node (lf 106115557073053) (lf 1117015863360159840) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332690051153) (lf 6493893499862860808200) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985919) (lf 122052099571782) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 2751766537) (lf 1117015862219309152) (lf 2751766537) (lf 2751766537)) (node (lf 54980413792322) (lf 9298276000423524368428) (lf 54980413792322) (lf 54980413792322)) (node (lf 843817) (lf 7231862345302922264590) (lf 843817) (lf 843817)) (lf 3359035))) (node (node (node (lf 92919001391241) (lf 900827138058944536) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362477613) (lf 1008908580776837178) (lf 4362477613) (lf 4362477613)) (node (lf 6241820755) (lf 999897533097164814) (lf 6241820755) (lf 6241820755)) (node (lf 663601) (lf 846766895268331556) (lf 663601) (lf 663601))) (node (node (lf 1677910025) (lf 1026913083346157608) (lf 1677910025) (lf 1677910025)) (node (lf 12416622761) (lf 837764099160358956) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 1071964470836232243) (lf 14967070931) (lf 14967070931)) (node (lf 17114816699) (lf 8781713125362212110384) (lf 17114816699) (lf 17114816699))) (node (node (lf 1017911383462019235) (lf 1008911876090257472) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523358271) (lf 9150359772062875484200) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 8707601867903835865096) (lf 15504023779) (lf 15504023779)) (node (lf 8658083961) (lf 1071977664975962192) (lf 8658083961) (lf 8658083961))) (node (node (lf 828759099802157192) (lf 1135033563021803622) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 3763523140191886262278) (lf 9298023806540972556346) (lf 3763523140191886262278) (lf 3763523140191886262278)) (node (lf 7315742819) (lf 846754800640425998) (lf 7315742819) (lf 7315742819)) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 3288703013) (lf 105563586428992) (lf 3288703013) (lf 3288703013)) (node (lf 1679555) (lf 9150611991234194735176) (lf 1679555) (lf 1679555)) (node (lf 130307900350637) (lf 1062927584633421838) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 113810124972175) (lf 95667981738030) (lf 113810124972175) (lf 113810124972175)) (node (lf 483379) (lf 1117018061578109028) (lf 483379) (lf 483379)) (node (lf 14430134423) (lf 1112485875990003748) (lf 14430134423) (lf 14430134423)) (node (lf 2007157) (lf 1071946878650286116) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539877081226) (lf 900827139535339566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 1026919681556774964) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 135804450734160) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224768189) (lf 9445723861019995635772) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125906229469349) (lf 1117002668079775816) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575921) (lf 9150620980841263448104) (lf 4362575921) (lf 4362575921)) (node (lf 134706081079461) (lf 8117450172732132589576) (lf 134706081079461) (lf 134706081079461)) (lf 141304358969537))) (node (node (node (lf 1006706695) (lf 107214464483380) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 1144001176435408926) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 846775145363636232) (lf 15906611405) (lf 15906611405)) (node (lf 8523735087) (lf 8191147086930162090010) (lf 8523735087) (lf 8523735087))) (node (node (lf 679955) (lf 136349911965816) (lf 679955) (lf 679955)) (node (lf 1098979476296319140) (lf 8486258962213521129496) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101239449) (lf 1112510066051481648) (lf 15101239449) (lf 15101239449)) (node (lf 16443547861) (lf 8707709976285125509168) (lf 16443547861) (lf 16443547861))) (node (node (lf 87421577519247) (lf 1008913530995081268) (lf 87421577519247) (lf 87421577519247)) (node (lf 558481542260097068) (lf 954873082634993736) (lf 558481542260097068) (lf 558481542260097068)) (node (lf 123710025097375) (lf 1062970470351863900) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445872513900345000124) (lf 1153029265336959044) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15503532199) (lf 1135023667417153620) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620231119024) (lf 9298023798844391161900) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143526567) (lf 8191345235418162102280) (lf 131407143526567) (lf 131407143526567)) (lf 3457321))) (node (node (node (lf 39585103028230) (lf 136352529252472) (lf 39585103028230) (lf 39585103028230)) (node (lf 1071953480082833550) (lf 900814493138354220) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510223433) (lf 806241099852414990) (lf 6510223433) (lf 6510223433)) (node (lf 909361) (lf 1071941381092147226) (lf 909361) (lf 909361))) (node (node (lf 10268893331) (lf 1116979578335592478) (lf 10268893331) (lf 10268893331)) (node (lf 2023591) (lf 837761900137103400) (lf 2023591) (lf 2023591)) (node (lf 6241869907) (lf 107756837699635) (lf 6241869907) (lf 6241869907)) (node (lf 2056315) (lf 990888681219424304) (lf 2056315) (lf 2056315))) (node (node (lf 4295213080) (lf 1035935129162006586) (lf 4295213080) (lf 4295213080)) (node (lf 139100905971885) (lf 1117019161895043174) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338129) (lf 8117206978352254140424) (lf 6510338129) (lf 6510338129)) (node (lf 140204578824415) (lf 999920069864292422) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 97318121824421) (lf 1144037459110920259) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713432342661) (lf 7084387492795500675124) (lf 112713432342661) (lf 112713432342661)) (node (lf 991333) (lf 8707601871202370748430) (lf 991333) (lf 991333)) (lf 3375425))) (node (node (node (lf 6198790635083801870468) (lf 1008913529116033048) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318524526737) (lf 1008911879311720512) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308438262509879364) (lf 1112518859862933518) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 111830139851395718072385586) (lf 882795691616272420) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393353) (lf 1116999921246863400) (lf 12416393353) (lf 12416393353)) (node (lf 12953526425) (lf 963864888726962220) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 1153057307447263300) (lf 16846119067) (lf 16846119067)) (node (lf 2072701) (lf 8117450201319434911804) (lf 2072701) (lf 2072701))) (node (node (lf 55528894308389) (lf 1035935129564659776) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 8264952085320225423400) (lf 8523341871) (lf 8523341871)) (node (lf 8634112179769926238370) (lf 7231916385199915925512) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8658083905) (lf 1153043558988234832) (lf 8658083905) (lf 8658083905))) (node (node (lf 31888924573730) (lf 1144050654123114616) (lf 31888924573730) (lf 31888924573730)) (node (lf 4899528773) (lf 9298167921729048674362) (lf 4899528773) (lf 4899528773)) (node (lf 876643) (lf 9445579720543152078862) (lf 876643) (lf 876643)) (lf 3424627)))) (node (node (node (node (lf 1597575) (lf 10470162571) (lf 1597575) (lf 1597575)) (node (lf 4094009381) (lf 123155772473440) (lf 4094009381) (lf 4094009381)) (node (lf 1695939) (lf 9298276029010826690656) (lf 1695939) (lf 1695939)) (node (lf 130307497500845) (lf 8707854072781503954958) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7600842271574581174410) (lf 102265051504698) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1466515) (lf 1144052853481914492) (lf 1466515) (lf 1466515)) (node (lf 15101255893) (lf 98417297195044) (lf 15101255893) (lf 15101255893)) (node (lf 8389566565) (lf 8781641061171104284708) (lf 8389566565) (lf 8389566565))) (node (node (lf 120958896808090) (lf 1035935128356700206) (lf 120958896808090) (lf 120958896808090)) (node (lf 35738222026797) (lf 864793393506025530) (lf 35738222026797) (lf 35738222026797)) (node (lf 9298167940976811344028) (lf 135804584968272) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719085) (lf 9445795918614033694780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125905692565637) (lf 1144024265844047944) (lf 125905692565637) (lf 125905692565637)) (node (lf 96718788228421268288241712) (lf 6862999537914772619308) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1099008066820260004) (lf 9445615746041636225032) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224555201))) (node (node (node (lf 1543626759) (lf 107215269789760) (lf 1543626759) (lf 1543626759)) (node (lf 7449600047) (lf 837761899331797032) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 98415418146824) (lf 7449747535) (lf 7449747535)) (node (lf 1144045712696983758) (lf 882790194058133530) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14161207443) (lf 139648446849150) (lf 14161207443) (lf 14161207443)) (node (lf 1515699) (lf 8412526029114077249560) (lf 1515699) (lf 1515699)) (node (lf 16711950537) (lf 1153019922709741616) (lf 16711950537) (lf 16711950537)) (node (lf 1040503) (lf 882802289357127728) (lf 1040503) (lf 1040503))) (node (node (lf 122606218043535) (lf 1035935128759353396) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665309) (lf 1117002669220626504) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699514015) (lf 1153057309057876060) (lf 140202699514015) (lf 140202699514015)) (node (lf 2089087) (lf 9445723865418042146884) (lf 2089087) (lf 2089087))) (node (node (lf 15503581351) (lf 1026938372113596502) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 9150485875051465343020) (lf 581699) (lf 581699)) (node (lf 135255904018598) (lf 8707863076682223829000) (lf 135255904018598) (lf 135255904018598)) (lf 3391797))) (node (node (node (lf 110510650499207) (lf 139651064135806) (lf 110510650499207) (lf 110510650499207)) (node (lf 1450033) (lf 864786795630952494) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 98415820718094) (lf 14430150867) (lf 14430150867)) (node (lf 1056877) (lf 7231916400593078714404) (lf 1056877) (lf 1056877))) (node (node (lf 10671546515) (lf 878296496611885096) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 963862689703706664) (lf 3825639465) (lf 3825639465)) (node (lf 8255168603) (lf 107764152664132) (lf 8255168603) (lf 8255168603)) (node (lf 8523833403) (lf 1153018270220681264) (lf 8523833403) (lf 8523833403))) (node (node (lf 1335331) (lf 1144021520219095098) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 8264916051025648255006) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838173) (lf 693629114103578632) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099733975230) (lf 1062971565098647622) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318121808009) (lf 1117018061242564708) (lf 97318121808009) (lf 97318121808009)) (node (lf 7822338331541218279556) (lf 9298023803242437673012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8120999977) (lf 792711604440793102) (lf 8120999977) (lf 8120999977)) (lf 3522881))) (node (node (node (lf 7379454317793767399558) (lf 1116976279800709144) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106114751766697) (lf 1008916277358231624) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804037) (lf 806234503587856410) (lf 14832804037) (lf 14832804037)) (node (lf 2007251) (lf 8707745998485074772004) (lf 2007251) (lf 2007251))) (node (node (lf 31887850692626) (lf 878297596391964716) (lf 31887850692626) (lf 31887850692626)) (node (lf 16711622809) (lf 1116987276057837612) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 16576544838) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492541) (lf 9445615774628938547260) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 450388552992464930) (lf 1135014321366990912) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 17114341567) (lf 9150422822457658785832) (lf 17114341567) (lf 17114341567)) (node (lf 55531981545509) (lf 8191147077034557440008) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926889590849) (lf 8707863122861712195676) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 58278008963106) (lf 756688309945958424) (lf 58278008963106) (lf 58278008963106)) (node (lf 4899528713) (lf 8412724209487914467392) (lf 4899528713) (lf 4899528713)) (node (lf 16846266603) (lf 8191237152325639897102) (lf 16846266603) (lf 16846266603)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p34105 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10740128011094a12bc1ef47c5870a235a3d9c7b30f891ede36286e30eb50b7e16f87b70ede179447e48678a2a219a494c299069a0bb435a82b490cf021480448038d8e27123dbc7b705be1b1443386e31006158c28a8fdf11cb1e24451480385be219c042878910062394494811f111924a61a9888c921f021408e88a291f3047440f48f590261fea476c085010614e40a248d7810a221e14d86ef0631219e16f88030ef623e2401c5e505bd1ffe3ed87f190021ffa3dbc2df0f0e1eda3f3c63d04b91f0e35887368f7b1dbc4ea47b78bca23b23dac15111990ae614c82b88f63021414d892c8f5f1edc3f888028e1f0a6417682b48c231e1c3c4896c85bf0214011801111ea219c4438941052a0b7c49e84fb13361ec43da89cf0f7a145c23f811b13e60c6c351878512f20d3c19d890f034625640b986dd05561f043d7880d0e1e181c30883b913bd1ef64e7887f085a1074042851b02360d4c4c547b590fe250428880c713611ec64cd8085023624f44d38867110e25044f986a311ea0b7c14a842d083a0c6c4dd890f02e60aac3de87c30f6a1ec43f487e711ae24a428d48d789f602140418563096e130425581451362265c4e188d70d821174069849307ee11da4ddc99b069e219c4d389f30f0625e24d3c867127a266c04280830a2a273c4d3835312f23f540a988d7136b03641c58142934f266c4cfc085023524a625d89289337219c45b414986fa050a0a2c14505a2052249ec867010a24d608e88b6910f219c04288b7023a219c45b8935132e221c042811b127a0d641a584c10ac627cc4bc887f0eda27dc4b2808501060e2c0a4498b82aa25e24b4c6b50e6d25960a788d6928b1ecc3ef493d885a1074042811d02360d6428d49358bce23d2499c56f0b3924b61bc8310910f221c47a8867096624a62f38996910f219c4e786bb05321e047fa89f305da0d3415a488385da1aec439c2990569219e43388f510e621b449a86c311061b5417c878d1251220e3548781128921ce43684bf125a175449e88710bc224e2438c6c30d56271416186d490db1b0c35782f30da9219e36188f510e21b5435586ad10ce130c25f886c90cf1b0c43886d50d561ab435488f5110e219c3c089b490cf23d443386c310e21b5435586a90d5a008c15080110352221c439867b11061e044f1488389121b0c2f08883098a266c3b5899f06fe402a441c0c70f02220a443c9a7139217844c584c5126521ce44389a713921784439898a910f221c3c289e302aa3fbc26285e11335221e20e842d0a36009400883e512ca25b44b9897d02ee13fc73d83cb12c221ce26280c71fdd1fce3da87f30ced21c64338489085a25a425c84bf05fe0be416282c10d861094042808310e621c47f788750ef2221c3718ff90ebd21c60638870934705544e4496985fe0be447a8969096a268c2f389ba938b15bc2de49bb92c205544c549a3a00621a24b4c01900220bfc03e82f912d2268a3dfc80b0f7d268e0418ffc930b0b1416080850106050a4b4c0c710e22592468c6ef0ebd21c616282c1010a020c0a7814311a1219e361887110ce1b52499c0c710e921ce4b280c710d121c647a86ab0d5e21c44998939095a178449648718d561ab447a8871095a12c4436c86d135617844c2486d818e21e42f0886c90e31aa44e288710f0226ea438c6ad1346130c063887290cf0be417f8867094612d44b4887302aa26ea433c86705fe0be48078871134625942548155134d219e17982ff05f2219c49489330952055449a500f818e0bfc17c886910e612a4801c78d10e923d647a80190022403c47684c3097e209c03e9002a01f1b0c3c6878111ca23e417c900d8d521b523f7c7f10fdd402e800875ea0130d4c08f50078d1a0b6a802c6e30d29400e04180a6a00310b421280850106009401180190022150c7e881429fff1ae415b4ffd814e206a7fdc3f518753fe60a185429fef1b8c39982290e6d3fd64bc878d139d3fce07482da9fe30a6c36286ef0d290ace14c82b2856f0a6415b4fef90ea220c3c288689fdb08547344feb810602aa7f4c8130fd10966371875c84af095c16782588e7b13b408842b185320ac239cc73d0cf61ce27f3c29b0dd20c5a7f2c6890b3d3f8e14d83108b4f1acc39d45a18d8e06ec2ba85ba8773168433e85a6876b0ee416083b49fc31adc2ce4fdf8f320dfc3af4fdd85f607b27edc3ad074a0b6a7ecc2cf07613f5e12182bd0f7620043e54fd593ee273c3bc89789fa70a7c06f8fa283df06dc2df41e983d20b0c0f74fd181b2035c2a1842d00593f3e041809c9f9b06fc2b785ba9f970ffc7dd4fc9877a160c1e74fc785da0eca0b7c5fb1f8e00ac00a816f0b7a166431f83e50c461bb435984610d293f1e0dd81b90c853f160e780569f8717ec2184fc189de1a527dfc4f308613ef60e483f91f7700f402b4fb98bea08ec0fc4fb7839616240be4fb580f601e417d81e6892312447d9c6770fd63ec640587f48f8f0af43de88130f8d3ebe0ef807a9f5b01040474fa787161b8c7d34fab89fe1a843854fa988ba12427d3c6c50a721e443af4fa5889e191a7d1c6c7036e0b6a7d0c3850dde0c527cfc45301413e760c3819900591706362863d037e17027cdc5c30bb62e5a7ccc1b70b753e5e24e80dd09a13e5616e831d073d3e4e0c1819100593e4616e82e51581) (ReplayFast.packedGroup 6 0x405e1828332a02b041400381fca02703641c38142a0230c1472c500f803a069a806c8a50861402e3a887a90f460be41d7814104a2151c2158644a01308c45d950038f521e8c17c83aea00302d408247ed90021fb27fec1b504a90c4e14d83129ff30bfc16d4ff78ea224d27fac5690a413fbe2188feb8c06180434a4fdf9ea21c147a648dd810623727eac39702b53f461e1803108120f827c1c23114a939ee71c8f5308923d3a71cc43f087a3d826e3c08508613306014843093ef1d642a349f38ea219124f5c6e90625275621889c5878e1a524cdc2f7075d26162a8850292fb0bd41d8490f881e243a4bcc40d130125b623f851c926b159c2a3490f860a07ea47ac4e70a8d237604f80a111b7011c05748d789ce1d442b2854691a708141048f0491a31b24362854a919b1b243628540918f0b2c34885ba91770404000805690eb15847c14869846e07ea433c03100f91c5e38b87230d29218e14f829d00592176367869490b3116420685008a9300cc1f145458a9210842a24851884610ac2a148398d8a0e14468475f8d8a1d7a41ac3450dd21cd2418c03108120f8a411c2fd03d9206e36c86bf0ed218dc3a242b585320bc415a4311810a0a6c188474382c605f2399c5f108250c461c183108c730dfc1d844af8c72231a184c253037e18fa00cc3091fd62164257801906a61d0c1da44af895e3fac00c881b0e661d0e3a180190f26052449a481b861222ea3a1cfeb061221642578feb00321e7c399c743104518e646181f1119112be47c899b1fd6006418484af029221641a98793076912be7f580190612219c42c40198e6600642128979085e191431c808501061ccc0a2842d0032109441a854101ca050c16786c90b7e12ba31ccfeb107912be7f5808501061ccc0a2842d0032109441a854112f220e442e883110a2206c31c84af11ae3b4c42083f71d8d20e60aa88488c231d943084835810602ac04280830e66051418488590ace18444b0473380320c243998961107220d44b08309085a1094431899b0a96020c05584ab121d218e30888da90731ccc4b08019085a10942a3899b11a623343bc88dc8e67006421684250e66151c49a4733810a020c0558935103e159408e40198612020c00c80ab10b21e4439989608033020c0558018906b18444be47b5810a020c1be80e502850c2e185896d11ea21d2185c30b10c621a2185c1550f69006600c883c829310b404284250106151c2a0849902910c261858085010602ac424830911f2271440d8151106a26141be83af02860d3c19d82d5105a20e412981f11061271649a88f906120c2c37b842d083a02144e284a50a3604724e2c42d084a40041bf8540926b02140418145138923e604180ab103d0c2618580830156212437b842d010a109441e8785003224d40aa83090f4e051440d84b10a810c2e185899b0ac623e2476c4ab0a950c2e4768834852f0a5c18548ed810a020c0a28567010623b43a180ab10791d0e04280830e852046409881091db23b447cc085010602ac47c48ed8ac623b44e2c99b106b020c41a499b810a020c4cd8e37024e37924cdc085010604a40988dc691db021404188ed028a159405589610eda21724c5c4e1026a04024c0c0b5020125867f58309810a207c08e896110460c2404280830ac605124bcc085010625e24b0c08512c120d605588228613020c0428feb061220f43a1c37d076e0b140a143099fd6020c6f4881f010a05142938cc11c7210b4212801910ba15041b780e502860e0c1c3883910620c24182824103e21d0c75d882d10220d5440988350fae3e524bcc38704a60b540a14965877e111c02083ec92c338e404181271bd124f6223804101191f7e3ef87e1101d006604280250046004400c8425010624d40a2853d0716050c7e8884902aa206a49ac82302a62122487c823029e206a3e0c8010f811f3e40987ce90c7054c43148f5829e055446948bf870e094a44bc897113e07c4448487f836e16f23dec37b13a9184616f873305ea184443387bd06fe0edc142881e8f7b0b7c3998611134e219c45b876f117d1cce3de861105be269c4bc876f13021ccc35885d712e51cce37186c50e660b0443f875e8e67269c4bc87330bc62582399c73310ff158c487473389660094010842d094e11ac37186c5085e10743af88f505920b3c34a856f0e66145445147bd8c220b7c3c487bd0d8a1b8c4cd893d098221fc49a875f0716259249ac0850ac624d2399c6e30e6e2714399493d8d8a266c49e81b713152716313822b1fee079a4c5c93d132e1b144e285d913bd24f64cb85cd13d523d637186c5085e10944c547bd8eee1e2416f89a713ed184616f87bd134e18423dec2df05ea1ef4358892d127a0d4c47a49d5836a09e412948f5915e1e1c45b47bd927a0b7c1a88011069a008c0d582f50f7a079c14288f5139f1b0c80648f591ea21523dec42f084a0b3c16b81b5036e190c12c87bd201a27dc3ba89ce938711e434a49bb836a094a4d8c487098d24f616f893d134f1b0c4cdc2fd2019262e3af87b712b30e2432146118c223fd249ec2df12b2273c3ba893d13ed256616f87bd0f121e1c4b682f506fe0eca4a0c2cf058207b23dec7870f7924f67fa82f506fe0ec414288548dab1b0c17e86d4925b1b0c36a48f58f0e21223f4c8f50fd123f635a82b691af)) (q (ReplayFast.packedGroup 6 0x73c7e54dc78082111c21b8fad011a42b4120812702623c3c71d8f0b0bf6113c6e350d1806e0152867c041088e3eb40468241024a04c47878f0b0fc2197c78850cd81e20152062c163040605ec062800ca197085c0e58742a19317fc863c5fd0d29431621b8626a18718a421890c18dee42fe2698504931702d44c550bd8346069c2cb8872a1770fb411b85a90c85415610685f502c6415285cc0c7163142de2fa8412a16b15e41e750b3878610d421850b19006190a857c435204d42b627384ed1e1638ec09ac44b026942ae01381a6a07b113481e50278b32409a854c00302f9428e21b85970b22428a853c4f50d29429621b862320531cac38c8e7b20521a52851ce7b0a42147438c89c2a1430e043fc509f8bf6089c313509d88e60f3209ac1350119426e0198599205942661e183e107be10c42c7859508c213c434a509785fa079a84ac00307d93ede0b18fb6a12710dc848c7250c45423e001808ea11b058c7dc508b8b120f3a844c4730e8d421e37b8622a10b00cc2cc83e4a1070e143778762a1031e3c39b503f889a40fa823c445208d41fe20a84230c4d41f637b8504a0f717ec31350798bfe17f483bc47b09061a5283ac4d50a0141ce2c4907187ee0f3a837c58920db10141e7506b886a165431586b307c941a63598736a0cf11b406550658ea21502071c0df01c600b2831c6f70c25418635b8486a0bf058c0fc4fbf889e3efa82ec46d08120f7a82dc46d07bd41660408076a0af17642ed8056a0ab09040fc50538822140a828c5930b361a52827c47307a14136355856f0b3d412e26d81010012104a824c4db2001411e2d783eca08b00bc0ef8076a08713844c05041806e023281fc037207b0904047503b806e023a81cc7df0e1540de11c8090a047151c810c6ef070a0c4a449c001011903f678682310be2224c5778ac701fa104a7d4c231141d3e5e0ed81e305b53e561208f0e9c73023c00181f893ef08e47d649eb8472023a0b7c42102dd235e341902090271b247cb480b88a6408a404c44f13ed1d1e1de83cc87a30ef41e843cf877a0f3a247c6c1091d1b363608fa88d7b1af436644938d82124a35fc6bf0e8d1d2635f87488e8b1afc3a243f1877e0fc21f4c3bf07d10fbe1df83ee87db0efc1f642ab852a0aaa1f5c3bf07d520061b48f948ff30a6c4f5445588aa10ec71c47e1889e235a3eac7e10fa91f2e40087ca857b200415e47e590021f923fac80b0fe91fde40588088fa3202c3e847b990261ee233bc7f90ced1f2e3fb8676857b1f2c15e47c98f920af281ac085010605127d6c4471f5920c601883e090370f0c418437786ee206a43fc6c710fd096636282588a930f0c2a4473d810a1cf27e6c6c71f9907be36381ee82270214089410f810a043a08ac0850229045e04281169f3f10147e44099810602627ccc0831f3d028604180a08eb71b143ad4f9185ce3e4218cc29b06310c5e14d83168ec71b143b1475d8d8a1d72088c085022111ae1e2846a87bf0f0c1ef47618d8a1d82061c29f018516f636385bc8b731b1c2dc48c78d8e3e622ddc6c70b7516fe36385be8aef0f1c2bb43dd87860f721f2c3c307c90f8e1e183e287c30f0c1f0409f8106027a04dc08301351276364849c890b0f0c242409d88a60272343c687118d0b7e3b282de890b00cc21984850b360f9273dc4eb1cf525b6219896ca0631054210851ca05f091416d502d88660f0c23f83e4a03f114c80bc24d0c85402e0188433078611fc20483de8103012402582da80ff01fc00780809fdf0f0c219847f00660f7a102c7050a0506b610281ad0cc63c327efc5670f553ec615e86771f621f220d6c43b0cd23c120d2c1ad002a069204ec083009e093c04e4f83826e0b6a73dc4e90d290c5601480c11fdd081610283151cf60c543318f509cf7110c469c6631ee5115673d8443088a3dd218ac43b087a19a47af420588aa097c1da8315040a0e5c12f8f8288ab081480b831504be08c422a813d023e283a22ac43908aa405c12f856711a524d652d85e514711f3615e87e10f99243e3318f7a862b0c5412f890f072e08141da823102462bc2487c56708aa1d4418a825f0872402c4878141012a191432386010c061b1c39d86a9203e1eaa487c439062a115412f88d3a0161d442a38545085613c436486450c7e1cec127867d0b7911568178315087240b43a888d308aa3f7c4878935027a40d2487c439085613cc322890f1c8d1156816831504be19a422a8f590ace10e4206900b20131bdc28143158ac6097c80b83b520620c5421d82050cc63dec1cb90090eea1e043c38231176e2ee45da87570d521cd2804c39704be4022819c53d0991405e81883150876081412f84390aca235c805813d0dee198c1cb90171ca90c56818825f043640cc1188565087240cc46b813d04be402c37b8715062a40d433484551c960c145d650359c8e0e5c80b5033a0663d443388f66a067199c3348f54a06340b4817c43b088a198c7bc502da05a3d4421f8f64a05b19443348f52a01b0e74806502b832607a2814c3c50861409e1e1803307c13e8614d8fa0921f08dc48750258dda1d7a811c75304a2191218ac29b07060c5247fc8df120a099c47f50218d12180c2de86488ee329f453b877114f1407e1d782c30b79407614d8314a0370b0c12a501983a23f2a3fac7f50ced) (ReplayFast.packedGroup 6 0x45460b1800ca29f10ac311514d8aba11628a5c7510a8943e610687429b1744fc20583f301fa43e46c38d8f087619ac22c8d910a9a155c2ae8d8d1b16139c23f91498e4a146a87cd1431e0a3abc078805500b200040e281cf019239b4150859921f1451e2cc822707ca41e4313514587da173c2e1817ca28710ec7e5514188a2150a7e5c03d1f9544fe33080fca27b1594290513b889604c40485139803601f289bc4f3029544d62698114a26717ec32251198d72446288ac23722294076374901ca2634034896c13f013544a62b78694a24f13c42778deea2431f34402458b8b160f42889c7f32225446e2a9815aa233067415951178bb20f4284cc5f103f1416e37e855f0a0d3ebe1208fac9e130b5412a4f01807a0fe486643858dde0e143ae43e794fe2a2c1f38a8e9deb13dc27a8dee9cdf180483b4def8b1e165434a4d89842e3eda666c5630a35332e269841289fb416c88e40fd9e0239bc8398ccd199613f46f78d8901fa3c2477a803122363c2c0418faf20bb00c41e1843510620f7c2c79079223241da785c0470146026c03d813702763e5a784c4fd1bde114478590991e1213542a9905d1dea42762398500a0bb13f46f784511e163c242a984d5082a3624018905d0a01426688b8ef522423c0271dc0f701ea0b6a07ece3b023602d489480fd1dea42748858f0b09fa37bc0418ccb199a426478689d589ce10dc2b1851d0a42120423c87192192275284cc0b51cde162c110910707a23c2c23684e70ac6147c37b85f10c2503f68948f01224e02d46c484fd1bde020c6658ccd0062445c78480fd086a0f7c8838f0b20f2426207ed1291cde3c3411080fca25313f46f7845122163c2a893cd892242102477a5121a0e639ba88fc6b10b3d43f62248412a05f092404c500d813644847e74eb188d61a52737cf011cde447c77a902f201a0efc75890fd1e113ac61fb8eb0a18b0f2c4ba4eb189da3ac47374f0f804e02c40d482a101913ac61e7857909fa37bc6c481ad1d62020c6658ccd1f923c34862912d1e1e0f1c21490a49e1f10dc21885fb1e1d4036737902f223e3bd47808e3b016a403484ecf0909b611cc4c0850102a2032a806ce3b016a441c785811b077e44a427e8def1b1206b47588083199633342738563213a10dc28e8521090211e439290c91e220ed4806509da1c23c32817ce6f223e3bd478083bf07e642748175125849e094416d502f9e1239bc88f8ef51e02449489384ed07e60f3c2bc8d8909fa37bc0418ccb199a43148178eb1225a44c4787d12f1e1d44c621b857919963334873c5fb21ce10c2897d04700063ee2896c2071d6140be02380a32256026c7e780f501ee04ec81750c589fa37bc2298f0f208e000c8628201044e3ee475850c588464312893cf091cde449421b911f1dea0fcc78083bf224e0f32895c04701464112894c4fd1bde10e422884531e163c3c27090b6a24f38ec236811b016a441c78584e70ac61472892d11f1dea0fcc7e48f0ca24704fc0a082daa2430e1c817511fa236447a7d7cfaf1e19447e8578f0d09fa37bc6c481ad1f5f198c75841ad805e011c0518fae81fb136c27e8def1b12011c82489810606049404d80a31d6206b407e511d8aa641d288dc4091b11446627b8430a22f402c6c4449b893611aa88ac1250141444e4038708a223089c057510f831a00b2886c129130136266c491051e01442e09490428fab0a5c3ea8676a213073c02c510782521384080510587fe371a881c5690a3544062fa81f8a1ff114c04d50fb809a013c16d50d3886a434a7c1c13b1f0543e611381a4a1eb43242184dc7807a433227ecf011b8e3c2402090ed1e16437c71d84f3088e023409283bf09fa43d487c8123022202c400690fb1dea43f61fb909ca1f742bc0b18e6ea1f30fcc20490891de943d687c8f0089fb13f478050e38ace1d727cac4db024e040257dc01d03512bce7f58fbe89fb3c3487c8dc71e12437c71d804121da3c2c2798447011a049487180870246044400d80b109fa3bd4239904f0196162c07590f11cdd13f6786864b1b8e437c71d804121da3c2c2798447011a04940918111018202c4014801b00263c3487c90e3010e332c6668f0f042a13f4236848301963fac0758fbf00f243c403e83db015639bc140858515f513f678682151b8e048c5798f0900820efc86f8e3b21da3c2c2798447011a049408880b1001a004c87c90e307c615e422383bf0be227dc0b184130c263ac42f38e6f09fa077c56e4af3a1be38ec02090ed1e1613cc223808d024a044405e80270036004c08990f91f5a08dc871808707d60fb450c84890b5202ac7ca8ccb199a08542278af30a960a041c281c321e943e66c4804107fe433287bc5f1042a07f2871d0e307e6010422384091b123f2e1f685cf1f9543d67cb82db01ee01f2879c1250119371e6e38f00a1e300bc03c807d03be02aa877c5e702f943b622590e892f3049c4bc808ca1d702d406550e98262023286bc1cf00a5433e1c183129b8f433c6e38ef5086e435c7d650e7878e4292872c49508d5435e1fb90d7079d371e6e390cea1c73bd4870c3f71f91437e0208447024e0232867d0cf1e1943760588116a1b7090404850d78af2162486b8e6ea1b317ec7dfc0851f7d435e11c82411d62427c78750d581e227f2869c599213d371e1e18dc6a15b))) (q (q (ReplayFast.packedGroup 6 0x2ac6335806c954f1aa439786b10d661cac0368aa307e6472c5538405080236c4268806f17112aae2b085591ee52a9e1f984d101d63bec79983990ac205724bec28512f9204e40984c6954b0a041184aa380da1ad439586b30d621c8439786a90a2a144c58b8aa323ae2a9455383b5165a2aac1ce8eb695570e645964aa78a9a028c55380a3165a0e6407e8df508822c62553c54d071e282414281a5154e03f46fa8b7708820fcc22c4aa78a9a2a9c1538dd702b6158c0988ea2954b3bec1cc8b2d076a282414281a51cfe0a9c10f8aec95471acc35a8b1700da1cac35887210e5e1aa428a851315462e9c1ee83e507e6003c05380af154a2aac55890b916852a967868db11d2a03c41538aa4955f03c40ae4aab8a9a11643c4876f08722aac5578fa7014209341248258955f2acc0638b4695572c4458e827d1f4e0282551c54d17062aac5578ab115463bec1e5856301fa2f9478c4aa3955e0e6455483b5050a177c5514b838a9a03c46cd85631b6236fc21e8b198802116258bc5130a2a01b439586b30d621c8439786a9162e2c645c18efb1b360e642608f3316ee101c5954b838e5e1cac0368b170a9a158c5c1839901fa363c78c840317cb10f422c4b8381d605725bbc3b5050a2e22591c2f707652c6626083dc962f03ac2a68b1702ba05641ce8eb7014637d409885631e312c5e1cc815c95f728842ef8a0c9577330408a42a388061162036c72b0e4201b435886b315760a8a560c00f15f52aee0758abb1ef6370c56083f308060f747a44ac180aa00f47b34abb9b8610cc7bd8f4908060f3c2ed805880db0a8c8e6872b0e421acc35886a9156a2aec0368abf1e920fcc1e785d70bb6292a55fc43307c92aee35486b1239a2e2255ac071171127fe0928f988547473435a86b10d520a8c4ff8aa7962e2c642ef8ad493ff1cbc39587210d661ad415191cd0d621aa433d89ff1b8603c45518aaf0bbe2ac2504c283076927fe78f82a71d5200bc0d4802713fe13b4503c115219e04424ffcf1f1cba0c5c1828b23018e2a9a151c72b0e42473439786b50d621aa437b851505463aa478f82a713fe087c19b8f1e93ff3c7c15389ff02aa2ddc5f385df17c927fe55a8ac10bbe2afa151c5190a1a1454395872113fe47346a58d4d0e5e3c7c35a86b30d621aa437b8697090a06947a4820105460cdc7c8839707223bc413b8a07156a2b040648abb03621af40599120940f05545bb85e517cd280e01381a8854706941008f1f0236021415183330606280c0d48231004e0a0c08b812502ae031c3a38bfd0bd22e0a501c013005e045c6e1812501e2055a151c2a3034a08046a58d4d063a0e5c1c88a03035200bc6e184d107e643340018037007200ec0fe81f70bea3f5a501c15f005607f420785eb0bea10c47c7844f1ef63e2c7b38557230927fe8e6872f0e561c8478f86b50d661ac437b91cf23a614544ff8dc314060cdc1538ea9005e2bec03b4a03872e3bc450182a71d5200bc57d90449407280c0aa8a6693ff1ac48e686a901e228244ff85df140d473e100821f034a3aa28e6c72f0e421ac4359872b1e3e47546e191cf239a3d228eec31f14c5473e0e291cea3ab1cac35986b10e4247547a491db8866475e01883e4a3ab1c84395872f1e3e07148eb91d51d5147662239198a3af087c1538589030147560ef8ef10cde3dea8e9c9fd1426031c50d4b2d95522c440638b2ca3a3110422c51cd81e247328e7c433174e0f7475483f3054e015c10f800302f547360e2840500b1472e21983dca393171454151c78d361af28d7c38b0ec12ebe5d78dcf0b06375a5d7c5890b0a38025d4d051174f00cc1f24b8d95de2bb418e8af0971746bc5c685cb17152e861139176973f2e7c5db8ba7063a2eba5cfcb9f17520c945d04b9f86420cac5cf51c581b6035c01651c38882023a81dc441207547062f28a46a367468c8d98d94a37f1ca428f51bd88020f3a8ddc0e1005946e6331866f1e6546de3fb8814a36b14a436651b3880a0ffc79151a388020fec2038d92981f303c2ed8b869713468c5c4480f8856106431147b38f66203a8d8c7cf100d46be2f285cf183146b62e685e30bce2e5a8d5c42b084246a636386c50c7d469e01b8056a34b160c2c28c98a347178c2f385d917294686040807c97132e242ed85e5182d2e265c685d7171118263048412a33f04942a1410189b604028cec74708b211b42a6851e8a4b01041f6451f8a3e1064292519b80f201ec0da8e3aa33301041f5519789b626028cac3f52299464e2f881fca32300f41f5518f80f201ec06c8f96a31b114c7e7462d90da068a312c625083618b28c5c4f3022506e6016886303720b6a372c6e50dce10c28c4c0950295461e007801d035546161fa8458a3070f0c2198430a3031b7c14b517f86960eca8bec35905691ffe34d87730ffe1af28bdc6b5056945e68bc8b8d171617145c45179a2f2177c2e98c14a2f330642e48c16a2ef17ec31451758dc61d7a4c2c4d5130945ce2739171889e10c28b7c22122db16140be4fa58ea23e928b5c38b0ec545a62b49148a2cf158422c485190a215041c5875ca2cb139c8a051638856189a8b0c42b0a39457e0268fda8fff1ffc1cf515d8aca41928adc479090243228acc48920c9455e181915589da0452832c44f20c9454e26d8500a18f18b431386e5218d) (ReplayFast.packedGroup 6 0x1f5c40887db0fe2021405289e31fce254c1b480890eca485439085691392099c4f3878f13be0b9c35e869d0bca24e447782ef10e5099e044876523fa149c296903511a9052605289e30112020c3cf87931392279c133895306ea0c2415d87b50292205446a87d10a5a46040938df28613022404183ab0a49099e042833d1fcd098e1b4826713920c2c05289e3061222cc48d835b04c62422185c0a513c602243b2880112720d644594257810a02944f18fe712a602243b28369073e099c17382e513be095c43c42bb814a278c04487650f3e1e4c3da89c913ce23541ba91f6814b02243b280a5057625cc3cb89df0d320c44185880d0fe21af417582e90b96178c43c88ef13b6263c0db80751fba0eac90743118636483a185c0a501120aec4b9879713be1a643e289530dba1d94042870b0e1213ec30788b312120d3c08f42bb85762724185815510f10c2e15d89c9014a02140418153136a2352184c15502a621e480988d4857702943e2895306d20c8404487650f2a0c2c13389df0fb61a643f886bc84af2724262898f08ae03f2052c30912e6029448d825706360c843a4425786121bdc04487a9014a246c4f3830912e60dbc36c80890eca020c2b3830b206a235413387d710221d14904862f0a5e095c4df825f093e12a44d587ff13bd099e044830b0eca020c18840a593ce0c244b9836f01121d94041826705760294185837706230e7c12f852486170b9c17289df098621e215dc32d06222422052c08906121bdc3d389c912e6279c36c8765014a0aec1728879097a12c44d589bf1f5646d47f48806814b2724133830912e60c2c12f884d01060554052806f10f10c4618d832b23da24e2185c08906121bdc3d389c913ce25cc1b78765061626ac247839f02a60c42247c9e7061225cc1b786d901121d943eb87d910221fdc9048fab0a5a0c4618d832111aa0c444a9430b885a109425184bd0a820c2a133c8ef11660c244b9826705c6279c1b780890eca267c18d839f06ef1f5c408837686130c24247891a86130dec184827d10990c26217842501060c2412b448f8dee10bc20e8623091e1dac00c8265121208c41a788b28ed7022413f83ab12121ec490c448f811223bc134801907561ec44a981f1091d0226044861113c61ee44f387670ed6277c4e4886d098612d449c8879018e26aa3dcc08905be1ee417a837f076e022416f87b9050a21323dcc0890c22278c3c189728e93479c4a94089811219ce041852581562132044cea912120224113884d0502486c90240899d522424044852512e6480449c831b1d5224248f6921a8a4b3aa4247c48f121102267548909011225cc247c28310990226044836906de484a044cea91212022449c88b306aa39d40b1817e8113097c7548909010a0b741cf87d70f9e022471e88b306860d6c4a9920b13c5022612f82dd073e1f643fb87dd0fde1f5c3dc88110f9e1f6c3f68ea91212020c426828104ee23bc48d81b10bca277c0448df7048608a43258e2a8113090440c898b0e92279c3e28953011207d433984410b9e179c2098525131e138c256848f137d486e47785e510da277a754c201085e10743138201004600441068ea90356069c10a82070422258478f884d116609ec19f891b243307c44a94ea9842a3aa2900c31d2401485e1ad8515242b021408f88b2a427254c3e289e6a4231a7415552018656254c90089e2a41f021408d88b2a0270214041901295671a74559520d83be069a8f3c08523cd482e36e8296a4131db436c86bea40f0e0432240898be2085430986dd0d460a5c38584db232e02d4044520580460044902822503554816011801103562a940d4520388824102900c085068a3f9a0f9c8110e8904160fd81f70822001c082408b8fee1ff2044c089011600340f984128f6b02140418145085a10943da879f0f2615028ffc2d504b947f636f86bea3f70bbc35c8197056d47e61ff8ea2a3ef1b7c29686bea3eb176c1e7430ba06a0c2a8f9c2f310e547c617986af056547be2238e5c866b0c1419a48e591ca22da8f6c42f083a0bbc0c7823305661ae435a8622a3d71c9411851e98e4e18a28f3c3811fc5479639886289093212c424802c8c730be43cb8638a3370e1c8cd51e38d561b528f0c2fb05b5477e01782ad03c2068a8ebc72f0d29475634a8feb078e45ca0f2c2fb03c9473e17882b08663053c19850cf89b6433a8e6c4290059467e01f812b0119466635782b4a31b09348c65169806e43328b2c2ff139d403e007900ea2c711145f351498ade16e2890c36b1fad433e1828104a177049c0ad50b983b205ac0d14f8f8b2e164434a4f8b8832458a786c03107c52aee04284f7061e2aea751c44717f9397602090bb011d35360d381a502da0abc34a4d4b84260c140828007232533062a984d504092ff60209199011a12248cf4be7807a0fb25d3c58f0b2a39ec28d4b838e62046a5bbc0c108d52d1e39386249687139c596c43722d12c7621b914881a7034c3664ab385c21af2558c06f05f62a8c553c2d503d92a8e03782fb01f10fae09e811680db2a9c551806d0e561acc3548ab10cd62acc58e8db1014601c470b83eb098d2ace5598b1d9b62028c70b80411ea12ace6d880a30996385c1f5c48907d63d42558c72b154e2ac45594b17827a4592559d0cd007a3d421f5c44707d5)) (q (ReplayFast.packedGroup 6 0x46fc7bd47eb824a149c6938d232112056c7b6854d1556132c7bd86d30d9e46fc7c1887324e51b367788f511de23dcc1de83f70e8e0f3c2c3857b0cda170c7bd86cd081a42243f587e11ed91fae092813d13023952366cf731a4a34841f483ed0912117402186cd0fd61fd458b85f908252c5e26c84e51eda39542b18b169de3100477846098c12140a94cc6b10b494a5e1568300a4cf0bb416d4ef18cde3f24768926708760f3c22c8f1f116615342b08ee31dd23bc427390650912170c1f4529588924842949c92903514a463c98258a51f0dec1d8528d86f60952945c37f0ec1475638a872123a94a2628d928789461e8a942c30523f94a0e0b68576a503125483249ff806a27fa89ec4e7227949fe1818332a4fb45346dc527b8eae1bd293cc45d1f6149de2b487aca4eb38ec03b526581aa4992939c16b03513c261688f08a4e302f4016526f85320a740d4526d898212ec28d526b887610f47674fdf8ea23f7a934c66f1da1499e32a8eeea4cb01dc71d926385320a7434086910b3a06a2099c3930266056a06ac1e103b20b6a059c0b3008603b424680d4a4c304a47ea525f901a1c2a92ec38104a91e9e29e87a6a4b7009c0d1525788020fdc67f4219843217c492b518188a204f48c08116a4b310146d852578e8609a482f525587ee33ea929c0070199494612881411f31493e1ce855902b546fe08c8569237d493605e81168a6304a42708530a49711cc88e524989da044a921c5692485491e08c8112a48b0fdc2028da0a487148428f84811cf549062af923f8732056a91ec083008e00bc431523b8492027c1be828ca21f068488750ab802642aa91cc299053a06aa790c0471e4144b6026912ca46f4224748523589b6140a919c5891c6148c62c48e96a45f04f47cc922d8036045a915cdab0aaa3692914c40b1085489e20c842b0c514896027900ca447092404f4e73841a08447395221887610f46d2521f84521cc4312521d8a7214f4265510182c6440290dc4370c4610ac28d514f886e3e34392914f165938f620a8e3ca433114412685fb13e5485e6b09215a21636ba909c43d24231384209520f880a36ba906cdaf1b6643f626a85f521f9482e07890cd24130004064520583ba450a900d12b01ee44c28ffc4db09aa394a898c451008e028c89851fd89c204a408151f78a06141c20683cb08b147b614c829b06c9479e14f829b022921d62ab8874a3cb15e485251b58a3e13b408d51ad8af2188a8cac12523131cfc29951818036026a8bfc1e100ed429e27b90a6a2fb1ad4439517b802e00ac0d1516f88a202828a1c2ad0349444e35c82b2a1cb19ec34485a2a17311e4291508d8d92039416d436786be04241b350858e4e45d20f5c28b051a0bd40f5503596460a42813c6b10b45404e2bc8fe98dee1892790c0a31f9d0cd610883349e3f10ec8ca4f1d840e42325c5d1ad17153c5e1ff91429e230bb48bf456d870e46221e0c3c10ad90b8617092109e0f00bc85c4eff86ea47f275dc4ef21c93aa622881410712028273ac6b522f938f621186289bef1cc421b82290c5136462fa81fc99ab10dc8f24cd390e60692666c65501f9279e17683b693c71cc43b549df89aa14c24edc125022d272635c859c938b10041bb495992b218fa4dfc02f241926d62b788c6935703c406449a389d637ba4c7c43b07fa2f9a4b9c4370e621dac0a3895389ce33323b5c4ed0232148a34ecf110d3a0fec783469d8d3a3c5c8a6843b1e0d1a7634e8f1f12a63f2477f469d8cde3aec34e876b1b220c246fb844108b222cc78e876b1b221534783900b077e3bfc22784e7086e335466983cd079e11b42bc851d133e439a4a9c76b2016364249cc4210135246e2848430921310f42a7845891df176c8d3476b8ed63bfc07e8403079e1dac77f80fd080623562ed8672916710f42474879806e43b2426c4d50a0520663f988070e15205621887ff878a27123f7c6db22251f9e33480fc8fbb03c4875476b81fa1dac3308f1e8617073c18547d1877e135422184128f73190c133838b0c061ed629c875e8f6315e41ee476b8ed63c1c01e843500a2015c85681d11cea362c813476b87fe3c1a3a4c66f01f91b7e20384588d3b1954790467381e20162323c435210919062038525806e3f12247c55708b10dde220914c86af135487e431187fe411a185c16322dd0c2602380a323190aee22785b884cf191c211864084c712642a1425787b6167421b8486829b1b7438541498d3e1b743058708814b1aec15a4089810a02243b280a513c6052418d8fe712a60534484831f064625cc49c879d04ae220c8bd89df102e26ac43c87f105d6471a0a6c149063602944f180890eca05344b9879d13be095c40b87f10bca23bc8f68ab31271095e04280a513c6052418d8fe70576254a0a6c0a513c6052418d80851fce254c18e893922f621e44d180a513c6485c4594149814a278c0448765010605244b98257029a279c3e2878f12a6277c13182e70fb61fc435e869d0bca172c49c88ef13b60d5c0db890903e2246c1c487e6829b02944f18257029a254c1a388b2829b05244b9836f0112095c3b280850106098c36f87d70f9e20448c091fd0e8a149c3178267123604a446a838723fe0532133c6df01121d940a4897306de095c13187d7102218dc3a242578ce605244b9825f04ae) (q (ReplayFast.packedGroup 6 0x2d407f4eab8cd63aaa6fac309175e37d40f780a3150646162e183ce98eb1b1c63a5159840240c61e7857920fd401e1de83cf246217d48458ca1193e3a4c7c1929524653e2610692369f0f1cc49324e298e8e11b41e790892462422c7488b2d0ca63a62712c72525351f2669c87c9230a155c32a8f889beb028c5d783cf1baf176c5214d39a1163a523fac0a3008e3f3c22887f5013238ec69bc37d051d1fd66a088b31a451f267a888b31ebd0a963fa82a50f912ebe69b823707ee10041f981ad061217cc7428baf220134de1fb840107e606b41de804701460c247e7809908a217cc7428f4f0b12192c7a88baf0bea058c82792951e9a391c09d813702fe0f44153846d12e603f263bc20d220131d63438e3a8e3b1c748eb4c71842a4b8a43ac55d10e92ff62af8f6a8d071a0c8034aed95da3f8c5c64aed95da045457887f906562c025d7c40107ee083474248efa11236b2081c0ff0206001c2c3c41103f911c64778fc908e231d48448f6c88e311c44778baf1f920f3c2bc92a10b0e00bc0ef926f18e23de47a884470082437c8768e551ee613b42b18bfc98e30f3c22091d10cd622cc2e1854d12ca31c46858f671ebe139c22787510fc241940928495012208dc963864498eb0f3c1bb85c312ca3d62638d2a11ec92ebe4778fc9079e176c2e191a712ca369a5ccc5db15b52aae1cc833291df3f2470b88ef1c3e3c7c70648ef9f920f3c70b88b31c4a139c70686551c5210ec33585c308b238ac1f4854d22b1224e89b81148b0f422c98083ce88e308044778471079e224c1de83cd08da0f3c2c485791f9242242c38e9d1a7234dc0ef89bf215605b47b691d10caa22cc335854d1f0a3dfc7c387511d760eac38b87a88b0f0ef41e6846d079e15e47e48b99175e40c42c38f7302322aaa2c3c1df005e4b447e48d272062161c5558f72975f0f3c2bc8fc91732077c0d282a1240a11048e885db0bae2ebc1a58289046e0244047815124112ebe8ce8ae70e52273a5ccc5892601161e0ef802f09da4b044df9205215605ac08a830f07063534846857b88f211aa238c8ef04023f241e483bd21120f3c1e68579175e15ec2c3846d08e226fc0ef802702da05ac0d282111bea0abc70b8df51c3e31c463b8c7518e622cc7128ebb0b7a1a5436b871d0cd6176c2e18819173123be7e48dd711de4bd46d88fc925e622cc8e886551b7e15342b08dc12546370a983c66b0d39375e6eb82011f92482c6ac530583ba075c16d4dd79f92375c8b4908b1add375e8458dd6a60728342e48a229127170c4b282111f923c12080c12711260402979cfc9079e176c8d392f2a603170c4b28e8a91df23bc1e752ff8676045a739c201086e41ec3128e730e4a196497d52fd887646120dcc1b9037a0b6a97dc2110d394be685a8624a5ef084407e503189ce158c7a890df1d46395408c9030a5eb42246dc52f38422363a978c305202b10342079014a5df0c0c6c852ed8ab61c048fb52eb98be318434a52e984522d1a950c5f525414b9e38085069fd33fa48fb52e58abe48d2971c20d1d294b862a68458a5bf1cc421b862aa05f38ec7c1902ea58f10bc20d92c6a5bb4b44145829106f63f6c59149db93b6055a96dc37f0c894b661848f611a1e44c272ec447089e3972966c24725994b5e08c8115068a1daa951c75107564a8a96ac3a101014b4e1d58290a5a30a6414e81a2a59f114409e809aa59b092c16d52cb9f5a18d44b24287874e0a1a933c29924cd452e8a58058a5931ca408d52c7a3aa4a6a962c56720c94b0e22090d1208205448e8520b81e20f3c2bc80592296482a960c225023242ac39e40ef81de015295fc3052326001c07f52bd87560a2295dc49920c94ae61d5828ca56f036407c47798e7e1dc43b98779152149562009254a56b10141fb8daaa567134c08b5205844a4812649cc9119260b6a958c8fd06b94abe2258412a55b089414452ab88da0f32954c6c504cd2ff62278bfca54f45d432252a58d861b143d552a38e521ea2950c44d1c73090471c529fa14e045a847d08f21314a76125875304cd270e24089c2a49f04a4927529b8a3649ce2368746a4cb13b408c852082d305a41e052598aa62132082c305020948be0da8822a30f13cc917514b838a3bc615081a483eb3bc40fa8ecb21c23b6a7d8c3691f6107d677881f50cc636c492c81d10ce544be1bc833d0ff12e761509186962f110c9084aaba216395246ec3c702da00b20fac66303e91b362b3914a8be70fdc7a944df8be6137c20941f59de207d47a88f7907ee081c89741f59de23d440fa86cc8fd713b408b41f58fd6110c2298ef1008e0ef41fb908b1d2a00bc103874708da0f3c2c3857b162e237409281f500fa03ac844910b02ae3db45558e5483eb349c6918047010607640f08f831caa07d48838917173a02c47c947eb88a63bc402383f3040e0f3c2c3857b162e23747e780710fd52c5e2218d251a4208dc2ed85c304e60fa41f6839b072612342458003008a1f240fc81f70dc21fd23f5c3f31de2422c74a83cf005e110c6938d23008e0f243f58251049e025493281371caa170c883800107d91fae1f98ef121163a541e7802f0886114c0238fcf00e619b42e18f7b07d20fb42448001220e395477883cf0af21d1c23687eb21120e5c7b691bf01f907d690881f523f92aae1cb839d01fa) (ReplayFast.packedGroup 6 0x1c1428340a386120a1c0ed81ad01460f9c2048cf287cf076c0d6840907ce028c184828719e2076c0d683f3116648047a143e789fa028c14383091e69028e0ed81ad08120f9c05147d38fa60a5a47ed0c925bd028e32a81db035a102405182871e45028e05184fd83b610240d640a38146076c1438cdf24023cc2051c1db035a10240ed912b050e011c05180f701ea337c806828703b617d41df83571e5e23f43258f3283b7076c27e8309050e33cc6958d0f08760fec8a6900b1a7513f632a81db194213f463b8d1e89fb076c67f84fd03b60efc87e900b1a2d13f60ed83e7850e195467141db850e011c184808307ce076c64c8cf083c719847b241db83c613f41f38047014637d40ed8d3725b1076e018804701460c2488588b31c9a0fcc0ed4df5850e0c2479541e389fa0f9c1848f5283b701ec03c81e303b640ba27ece4307ce0c2427e8e9708760fec8a687c9a0163a7a27ece4307ce13f4051804706121f246fa843b07f645348058f809beb44c469bc2c3058234da3e4c04701460c247ba8451259e3c8404d8df51cad13f61f38e430f920c24018910b1cae10248058f0b1ede105427e4e4386120a1c1f38e811e6a0a1c02380a306121f247a18451259e3c8404d8e431beb08dc0928981041a104482f47c987f622ca1f3c287008e020c3e48c9919b2020c02383e719330f0c018886287cf0a1c64c828719be0f9c6748c7788a23c8411b8c7687cf0b2c34883090b760a1c05183e719ce0efc87e43e7859a1a4c293849d088a155c22c83f30cb20f9c2b48cf49a97136c6a5463189c204a422491070012484c31885328c0b15c4302867b0b3d351e32a8f3294470d7c1ae873102391f263e48a230caa3a12511c6550f920a1c73c85af14460a1c6a38e788f93083432a87c883f317d40fc47c981461f2401880471a8e3f3c04c8451024a37d47a78409231e04ec8218e469beb1f242d78d471447028c0238fcf082a026401883090812402c1f0918f229204ec08e8a229a8f028c0238245049234de01884091a8d1f2614387c90caa39e23e4c655050e192c79980a31bea194c79b87c9050e03f41538d3702c638a62ed817a9beb08dc8804d498bb2179c3a141f983f2000c8234d479c7601e20bbc90102ee242a69cc1631b2134de73c8c7581fa31c60b18c1d854e05fa107c20f0e852f2e20083f71d092f2610992be8be710042f94baf88020fdc7a84a8f88a244b2522c3c7082e10a431490270c4d24e601792d091fb06b489584bb044e077c21b80a3084249b45968731206a011c05182491a6e026240acbc916d6174c5e547f5888a412a22ac7190e56186440a42b18d92132a143c45522560ac41438249048a2ebc7e483090fea19546918d271c751fd66a38d491c7511561588baf1f920c2447e8d3885630a1c12482451bea028c18487f504020ac4895802f03be4b4449c845518e213042628c75097638ec5228d171a5633fc69984730b5e157c60e4a45948a15742b08d3e948b291454885d3151d24e615880a3050e44ac1248df51272115615881df0fea080401792d1050e44ac1248245175e38ec07b8679200d0ac63fa8baf1c523e2471482b1050e09141848df50b7e1fd41008249175e011c051845508a244b404d813d023a0f3c51185790b9228340f182790d06189418c92b088ab0f2422a83ab1d49115622a887508b138a671482b09ce71cc421b914e9c531fd41008baf0e624be2158c287048a0c246fa85bf0fea2ebc1de80a31c52048c1e783cd260611b40f180750562474a714d2f7079e15e473947f59bea011c0518e29225600bc0ef822725a21fd4228809b027a480426088cd09ce3e323face2903be089c01792d1050e44ac12482451bea2ebc05184c11c7603dc33c9007127231c484a87f4a00f21cc85a81a49c532ebc02380a3200e114404d813d22b208a47148f8ca2b30a1c12283090b7e401c02380a308a2026c09e8baf02360f3c50782752605453e3b584b31f0d425643a8a58a00f0a1c11b8baf0612115484a84590aba155c8039232a12b0f3c84592310bea07e474285af2129401e3a3845908da155c2b083cf0af219548a74f8d823a283a752c72725d243943b189738f5212fc3d249398e6210dc02380f5097649b44b989389c5310dc27387310ac64a6a712c4e7086e15947124c7184524b4a55bc5690e4a1ea2143cbaf06120a1c7148ab703be31c47e488fda11623f2714c287008e028c7e78baf22b12ade143820101460a2a3fad0891a2d0a1e05180471f9e107c5d78fc90612020c143912b005e077c0758ab7079e15e4787802d02d61fd469386551a912ade051828703be089c14548fd8caa3a9a3e4c22925710a1e05180471f9e11442118415087202646fa8baf1f920c2414381e303b601d480387c908b2155c2b083cf0af241fc311822911fa2adc32a8f8c956f1d1c236920923a50a1e02380a31f9e1144211841508722ebc18491d11c5203dc1438ea5058616fc1e787470af203f41478623071e0be437b8337018e3e6c2e185df156d3a9622c85570ac20a3c1d683cf0b123a92714c0a30516028c1848baf008e3f3c21c845123a2108404c82292546011c7e784211c514a8e3a3845908da15742ab828f06fa0ecc5969233a1163a6a143c229050d4826211841502461c948ebd0b50c4547467e487c8a33b))))) (q (q (q (ReplayFast.packedGroup 6 0x462432240b9877e17ac58b400989c204a42ab843d0c62441c00480bb017248448fe85310a661b840ad88b306d21ddc3a283fd102e1fb424946df81461b7c61747db8aae18c462545198146312c0fc8c3a86e70a4c28c83730fb624223f2c24d08a617ec32147cf81461f3a3edc0a3080e1f3e1fd8c3a8a33028c14d829f09da186408b8119024a155c0ac815b01e20e3c61b8399189e15a428c87250cc2311a1b9c2931166028c2038c4285270a4c65c87cf186622cc1b98cb918ae04c45ec47cf852632e445983fd19511f0621d83fd22991996078840721a10a4e65483fb08760a4c8a68cb48b6b13cc8c0457d808e3262286c12509cb13cc08b42938ac60a4a271cb35064a2c7a1b9c019008e32642008ca680d3017c034886285270b2415f82cd053214342be83af076e0dcc2ae8557196a32e427382931426046464080b5019203344d5815108da30cc5168b2d2016050c0fa8ca685270b2415f857d075e14341b983b70aba32d4394855719721d9418d8c290d220b2c149829b0cca285453981190d4632048ce9001024a138c27287e1103232f465485bb0b6a29c2332c50d0afa0dcc2ae8cb50aae32e427382c9057e0edc1d787290eca0c6c33287fb100e2acc3858a9b0cc2115c65d8a8709722cb2332c2c9057e15f41d7850d06e60edc2ae8cb50e52155c65c84e70eca0c6c4088eff0cca20343858bad153d1c2e351814c8ccb1d943e087f1156619941a78a290f2e2892332c7290e160c6c8f681191902199452e879714b51c2e54f87971535199605a86a3042a083465d82ab165a03cc833437385920afc1db8765075e0c6c1c7829b053229bc533866515261b743518a1f069e1c2c3038709101a201c3f887cf10221f6c08e80fb052e0dcc0ad47db943e0a64533829b14de1d9408c8c81016a441c77f8a950f2e2acc548470b9976085452c466586a6287a2bec50d164a328c385857d196a157450f866515260d6c52c866b197e1c9c10a8cba8ccb0a64533829b14de0da450f8681057e19943ed88008ccb1b743eb87cf052e03ec08e457d8a1a2c943858ca305360a6427d857d14de299c33286dd0d461f9481c88008fcb1a0415f87db8eca1dfc4968a908ccb2a4c3948731197e199465d457d89f6328c614829305360a642b0855702a6055465f8cb90e52139c1b0835f023208046408981016a104427184e5233a032c064880108da1a9c3ed87d9165a1f943e587f7197611dc2be8fab0c251c2e651829b053229ac5318a770ac215742ab8cbf196a32e43948a7b0dba1a8c385880710223bfc53e8bad8ea2195465e4b258a1a0a6c14c831b164a2eb45358a6314ee0c8c19285610aba295453d8cbf23d632d25d6c31b0a1a0a6c5d6855d0aae054c65a8cb909ce046c8c08c5717b324f46544bad85360a64537831d14cd2e965378a67063a29da592c29b05322854509831d142d2c5605a8f948a1b143465a8019015602bc0238c99194e3c7c654461989da479a286c6191972143458a84371f0e442c64046198a1a139c0578b15201610dc3988ca71952146c1de83f52555143628685571972157465a8561197e186458ac0ab015e07d48058ca68c33139c14d829f086e1c9429080ab07d6046a286cca305920afc1d7829b0532143458a8bdd17da25c4191861917652c5614d8299162a2f644a883290c322eb258ac299063a0c7c5d289370c3308d4055923d015d146614d82990a3218645fb831d17d1186614d829906420cac5ec451985360a645ee8bed064a300a286cca305920afc1d780190d1a1a0414d8299162a32fc1cc8bdd17da25c41918325165e2ecc60187370a32145c30e8619015e14348ed8bfb17fe10c465383cb0872116258ac29b05322c545ee8bed064a2cbc7c68c02962b0a6c14c8b1517b20cac5928f8d17ed2c5614c831d06422c545f48f8d8e4a048a7c4c437218e1cac3124f818af2418c28d4f65a52a00248834f218d721a52752cf710aa63dda477c125063a055a0f7c1ef229216840d3457b875a1eb227ec0c10af507e632a81f9014644147528d95248a3f246d888ef216a089c57e80a309f93a960518ea50c9636c224fc547093e152a785c13d01413a9601980a3187e3104726c435228d390e019902c90a3108c2b1849510a137d6279813d22810a1e0608eba83f3028c0fc82870caa3c046b5428783f20f241434d3b8a9a1c9490d4d398ad21c9421b921b22b6188a69bc4371f0d332e2bc921a83f307e432a80a318ef44146b549a388fe15a43928b2d243613a44d14afd8e4a1892188c03d06212aae05a915087cf028413d809a83f342b432a81f88613254c75d871c83f30c243258aab07ce0834051864b1b6208a46d68445077e18bc63b8afd07e6411c01a920d0bea07e42288413046e028426d813d1ac131de21a80a3187e31041e1808308da41e488e8daf08a2430a57ec0a31b5a16bc3258db1086a0efc31783dd07be45240098afd023a4834279813d1a720c0c08b43e7814636b422283bf0c5e03f410f920d0bea332c1f34aab814636c421a847f15561cc43b58d6112a6028c90a4aab88fe028c07e821f155636bc27383e69557028c6d88527242e13b459684fd8ca636d21f3c4511a7244041818305046e358409e922d01410c2605182871ace3c5c73c42878caa41cc05190ad1b29076e37f8aaa835b) (ReplayFast.packedGroup 6 0x15e42ae8fe897db36340e786738ce636325f4d18d013a457a1fec3fd00a92f76347859e97b325641294bad873a1a72034c831006215e41ef861308da01a25c6c3f321112d9e10a8e3896c70e243ae4b5b8026006c03d4b25803a005403d4b1f91960952554c78915512c5e3b787770ed2301a563c38704b52aa63c18c26953f09e417a928e95271dbc3bb8bb494e31c947fa4a6f88da1b82533c03110620f7c35b85710b3d298e10e8239211d2976091918a94b7021482e4a59a59e04f42da804f24ba027a2b2c56509ce41943a8849523aa4a22524c13d0a8d290600783de94771c9c8bb4a2f808e45ba2bac1bb0aea16f2516d0530c2528ae5c68a2b161e0c7c5884a2b86520c8c58f4a23944628ac6008777184128ae3ba878d1811288e3c487870ede301206dc0d901b6026a4f9c779152924e610a92a091b70f0c219917291973f3c1c3809a919310dc3929176918b10ec8a648c3889e3fda431c46701c2030a40cca4104d628ea40bc06719bd20461bf83790de9201e11385a28ff7113c4f947ed840e4a823edc5fb086e45ca298c0a303e90a7616582bf0a620a7411381ec8f9f172c2f28a48853b0a7414c859903511d162038fc48dc3153c83a457d810615f236fc7630f451a4e2298f9911b6027a30cc7270c45182620192c28a330e5c41f44e58c3a1692270c39712090a4e1cb88a482532aa40a88b2e8173298c535832514f5019e337806680d310442824067852602e4033806881ff1004238406980d21984639406980d2049c49e86611a1101a603483bf008204a407f83bb87fa4b0a07fcc2f01fe311a094c069008211040468069095e01041df81250262146409480ff20160eea257c3f508e10eee645825d87f60dda07fc44105360a7c04690ed024a03fc08b83bb09c101a6034866104b90eee269855d0c1109766238037240643b4092812881ff0a6c14f87ea80d3110414d829f01fe0234876812500d104a614d829f191e13946a0410b89a61cca07fc035190a34240428c9919b249547e44069990a1394682406781720a4c03382c9059a03ec0a1810b01fe01a4615812907fa317a094c06918561a4434686810d26371c9754069854631541068069025231bc1dd84af0ac231ec712825c895f116421f901518f20c142fd8df718b101a61518c55041a0eec257830518b208a446188c5145601a45ad44af853623245178b63119601a21ddcc5f07ea09768058c5a81ff0b2416680fb02861104093825d077608a449e808d000203fc1828cc88777049c22080fb05360a64048808d046e000425780ff03e223145158ac700d22d6c08d8a23071e115c0ad425d824e480c16482cd01f6050c14d8299014e28bc1828c370452288c1c783ab189e158485d410b8216110486f81011a01042e635855d18d603ec05a811d219e48d462c86f7045247b2033c29301720eec033825d023a322c62987cf021615741bb83f30c32141c37b86df19063c7c64246df87e610d4857917718fe18c61008d488c3311b42398c83086a00c41ef425d824a0a6c14f825d022e048c27982290c3231ac3188c6e8c33134c0988d350aba18642814631a4b2186637b922680cf019c12e8c53127a321212ec2c9059a0a6c14f810f226e479a085c2cb05920afc1668c530dc2324a033c2cb05920a7414d829f023a048c04282290216045c213841909a613cc318825d0c3211040468035005a08a4913835305120a3403380a68c6308a416491770dee1c9c84288750ad6056c2818b670eee34f2085c229010a0b24166814b021618c42fd844f21660b24166814b0dbe31ac62d8f1f18bd1b7e2278441012224f411b86450ea2340466c8d110aba413c8fb878302b518c630c8441012224f41208d0c8c330a6c14c8c6b18f2157432c815b18f60e3c393835e87770a4c05c82c9059a0a6c14f86310c3213b408c8117024a052c1dd86df127a195463c46df8d221a34340869325d6332468683cd84224a821ddc29f053613b408b8125010a10dc2fd844f1f7e460c1dd87450fb610dc1e686df079e16242bc909f18a91b7e2fd91ee879b1a4434686810d264bac22083cd08b211b436f47dba4aa1d1662d893d19b118c616482cd0286314c31886e1192217ec6fb811b0e8a1f3e16682bf014e03e486a8c2e8e8b402c2008c828dc340fc82a8c2f18fe0a8e11382a28c63110416582c9057e0b3422c88b30ac2323464a87e119264b2c6424531853a0a642cc81aa8a330a6c14f8125024e04c464184e519d1138614d829f1916139469a43eb8802422a151c1df127102e614980b905460fac20387cf07d70f0c041829d053e0fac27080f1219a00d401680590066073c64d44e19b8e0fae0518c450a3230ec21d84590a9a15842ae8c4f18861f84219847f09ce25b409e92c912a50a8e05c82930146138429882a31b8e31147e48631188d0a8e14d829f1a0a422468084e707d60a8a298c4e11872371c66c44e189c230e41fe8cd889c3100c7fd42a3814619842988437077a139c318840309c232141e783cd0af211b436f82a3087e343490f907b1992080497846df886e15342b0851b0e4a3442318c0a30a3230ec90c843b07ea459c62745319a12311c270c3f51b8d0dce1d580bb8ea2159c3d440b985260dcc2ab843d01461b7c00487db09c204a42ab843d014609342298c3b0172)) (q (ReplayFast.packedGroup 6 0xbc460b80a516a2046c00a892905e2079c7ee806b00c201d40cb8185114e22a42ee88b9116e00b2454c8b5011200b2453c8a7115200b2494c0a502360bc44948c91222524a65c489290f5e005426087a3076932460cb880316ad323e50d869b14490266023809898b709845064c198d361a845ac4ae395c6175c5734c158bb62d52174c2e9238d2cee51285d714412a3657185e71675174e2e98c5a856b2a8c5c440a599260df400a8c8f014a0ad420d842b022639d41da9103024528de43f8a34856b1ebc00a8a371cea0ad41da86af0f46005451b83b50ad2048a51bcc91191e324c1be811308420bc443986b90d5e19f449487af002a19141da87a3098216ec51acc19182928ce20a84190a8d14ae51a852b146e14a4519452b8a5614b45464c9385e200541d74c91802a0bc41bd83ae97e3094c87f8254972b084408241bd86f606f49334b5185e22e5254ac77b16a12a2e0b581a68a5f0c145f840d38a5e034a51aca95151614bc51a4c7f8d86309636287a296a72d443c0876916a52d465ac878716a12cde59b8b4109fe2ce200ac2f1002a305e3578872956b0f0c2ce401585e2305c00a887301f21ae455a488d916e17944464b5796ae17942e58ae496af2b9c2e78b5691270df444945d38ba617442f48ae48ba72b6c2e98b3c8f9f11ac37a86948f5f1b141bf9266802b1f3c8e78c17051600540ce91c11849075617481d50f5e1af23e7cc25182e1f3c62fc37b0d8e06fc9334a998b9e2a62449c8930285316e59f8ae70baa2d5a612c015056a1ae454b4015802a305e60b91ce9833170c2ec85d71831305e0ef899f85e203e200acc17002a0bc40cdc07101f1005600a81898af2175c62d401585e2005460b80f900c6473c0cd8189133e03ac0168579187500568e78c25002a31fa612d1cf0af2069c0b58c2516460b4c96e47eb82461fac08d4c2585323f6c33c82b4982f15e45c44b97972645e25cac8730cfe030a4cfc99f116e177c4464b939726171c2f085dd172d2e4e5c985d10baa2e525c9cb930bd2309260acc150b9a178c6124c15982e172c60a48939126043a62dc8f70bb627825a5cc5b1f36317c6124b498c521672567c2230e0a28b2565cacb159e2d242978b52959f14b42958b4a95972b345658529159d323e178837910e619ec1894c85944e287c27f8a1a9907320c763864f1d7d320e33486511e6931fe178887301f21ae44df4ac7836a025456349619d5e323c75680fd07ea2582614c3f517d925867578c8318523acc00c8c85194a328c3308bfb18fe376c4598047087e2584967811a991f30a4759900b1aea3abc78b80fc991b180c2184c85990a3acc614c0fd0aba3abc21d8c28991707d40564c85815e402c07e8eaf08763ab41fa80af1916321422c4c8b916610fa63fceaf116610fc32a8eb90bf631fa642cc8b1bb63abc2ae8bed190a3aca645cc8b1d66402c2b08ead0d3a38940fa4c8b8aba116421d8eae990b402c7564c839e0235d203cc453008e027403c807b1196036c8f04c81927a4764295845898ff10ec1fd8673260d31ee375875a98f30ef487e425b836a096a639c08308a63f0a3aac7250a3d0e1e3aa83870a8d31be20d916098d719ec7f24c5f8b9e2e5262dc5e50b96175c5c94c598786449c87a4c578bf6113c8594c558c8a18fc0df85bc88ab08346a443fd9dbe11541fe8d8488ab11547648c5520163b9a1fec0f11daa00f41fe4c559dbe315421d8ed498ab157422c83fb1da9314e7f588da988b3a8c21591ee92c311444ea445588aa3b9c629908888ab11547768c5311663b7a22accbf12c2330c2738c530ac63b543a383cf08da15e45f68de908a207d421b921b188a1c6422a8f8910a2189a629c4011dbd1f7e24089528e2301fc03d804b1c751c361288f9882931e0c190839f0fbe052214bc6dd0e1246c414b46758e1a19d43884c4b8c7a3f32177c29905de0b6a611c37d02952f6e3c787b697af1ddc6114bc3865e0c9c5eb4bc18842108c37a4b5f841a3fb25aecb5d17822d7c2978bc696bb2f0c5ae852916c12f0e295852d1785291618f832d06522f6a14ec03305391c2e192870a8adb0f0c522412d88024912059c12d016513f627484fc82d317dc0b440d981b215b2623c0671a4505be21a816e988b10dc8734c43a4de353261dc0131e1d2fee5fd80fc986f1bac2184c33880a4222617c3f708e107260e4817d0006014a610c74b0c7d2fee7828c2108762fec77d900b1e2a30ae2ae8c2987f61162613c4f3027a230a610cf171b1d2fee5fd8d8f1e023c125fdc531080211c45fd4bff824a04425fdc66f1d6d19ce0208751089e18fc2d483ec887f2fec77c913f1e3210d45ff8f130ce637cc21f8031199a3c6c07e8cd1199e102485783e107be39c42c790770cd61a7438991770402301e6a483768ce710fc051867297ff10fc5fd900b1df12fee07e8401199a3c6c330866b1e321a742fd8bfb1e2642d48494bfb81fa10fc3378eb5014627146f94beda30a25923a4c40101f919ce3a48eb4887f363407e840701fa363489f8f1917da39c43398bff1e2610dc5fd8ef90e8e0f3c2368579087e3c6c84f8c06887f10fc32c84591a761a725ffc67317da39c46c68bfb1df22ffc603c1d11d692ffe07e83cf17da39c489f8f19044e2fda5fdd13f1e32363407e81d10caa3ad48698f1a97ef) (q (ReplayFast.packedGroup 6 0xa5614a836d0f8e0aaa289c51312351fa61c486e322ea096439b87db0e691a6e3c7917481a71a6c06987e90d7924a617c892c85571a8c19582aa91f30d644b448b78d5e47ca073c0e7237522be1a3901c900f31ec3db86288dd7201c31146918af20f42222c5f5088a104a14bc69100ce0a5c62386eb080a41bc64f82272415225e2eb8a848dd70b340d94691859a019c7cf8c3e859b174440b8297059a019c62382a3193e495484542cd912e0a5c03380a318ca0a6c14f8fc907e60b3427986eb022d0b3614b80a300ce31942e882c9059a050c6438127115e1a4244bc897056d22be2e882970546077c01792628d231a443408c9f0b46058c106858902fa179c5b2489780ce346c14b80a300ce3194446c04121d9174614b850d0ba11ebe236881a8a1b028c14d829f00ce31943d78d1b19f6437c49e850d190d1ebe4c590ed190e00d40428c988efb13542a785028dd7049449e8cfa8dbf172c4c945d3897212cc3d645d180ce30fc033910519f5147e58b8aa9181513de0338d28885f095404f42e98aa6277a15bc06719f50ad60338c64852f019c65742578ba227820eac5310afa337a0d9c067187d0636534831d14e5022e29e838b01ca1d7c345849c80c7165462c4015933e10bc15b82b5002a0d2c19c834d035e0eac57b8063031a23e4045418d832e1d9435c831b0052109c2b781d5115622e445e88a1111e306417484ff1251022e00a81af085e0adc1a68c25002a0c6c1a6833906960ad415b842f035e2bdc031818d034200b40cb8765036612ec0388c85143628345138c8f144a28540a6808b05d106ce00a81af07460bc41a6833906960d2415a82b7085e0eac57b8063034206340cb86b9053201ec64880c104ae1a240d980ab012a44948c586de84af3244060807b075602ac34a84f70226025404b80fb06361e8c3758abb04ae1d9428f85e50bc62e145b48b8f16e22df434d82968a3f174c2f38b6f17362dfc5c8851f16e50a5e1b8860f052d174e6068bbf17aa306c5fa851f8c1e1a841b8829684c3098457385e7167d09862f285e315b5018e178801515ee0ad40cb81af07460adc1a5829900c6098404041b38d720a648948aee835f0bc400a8af7056a068428f842f06920d2c19c834d053206bc25284bb03661df403d8b5b1126012c08787af0a8a2b2c2e983a1116e1c422e9c3b706f6174c71b8ecf21be37922e9ca1118b6283a0d9c2f1002a2bdc0d784bb094a0ad40d0818d0a3e10bc15b86b906960d3402d81b3085a15bc887834b111915be1e283c3082e148424341d5916222bc88741b386720d2456e81a1031a1ae41a5834d0532118c06181b3076e028c0ea811302960984577856f0d2a174c3ab81ee8d7f1afc54a8b4e8d7f1e1c3c08b588ba72f042a042618d8e174a0eac46309da13cc27b810d090e40948288acb16a635120d9c2d306fa4924089848709ee41420d7c2f1002a2bdc0b8851f085e0adc15a834906960ce41308add00e2131c36481af06fa0e8444b805b0156324c517841f093a119c88741af95ba01441a583b724ce097c0d781b3169e2b842f48b3883670d241a5833915ea0d2c1a6834906722bac0d9878703aa2b5c5684261802a147c15b834b0d7e005457b81710a3e014421782b706920d2c1a682608efb028c04c83b683670d2c1a68b0b15a606cc3be4ad783e22ca457c8ad684c328445068a27191e289450f8a0f04c22be60d8877d8efa075257bc2b505e23ffa57acc9b15fd2bbe14c92670102070a56fc6f50ffd10be15a91fb056e00541a586bf002a0d2c2178ad315be13045824adf802a0d2c15b85e9161106ce1a6834b161606bc0d987af160e2c343638767197a499a217c42f056e00541a5833915bd2bae60c869916892b7e56f81f1164d2b7e2f281f115ad10be15b801506920d2c2174add86f609f41db46bf98be2d5a28fd1fb056910be57f85e515a10dd61068e96856f0bc400a82b51ffe47ec26284bd098612c460b87cf06960d3428f834906720c6c217886d0eca0adc1ba8b370bce2b7215bcaf515f22c0457b8aef16061b647d58529056d0dd665a8ae115d62b5c5748adf06ea1b7430786750a521afa65ac26d1d8242bc2f38ee30c1e2d023e7c37f0f2e0eda217c015056a0bc47ff84c5097a12c407c8cb500b6305c1a681a1031a1ae43618349067203ac150829919761644913886d0f2e10bc66487ce885f10bc664c0b1019132d60d091fb0d860a6465a871099871bb47e04c95805e325265fc12d236532f61d083fc997321b45c449298116053215bc3750d7d0ad649482b7056a32e265dc0af0a6202aa65cc01506960adc4948a1914421774512409986fa0dec04c42b785e20adc07c4c17875621b215bc6af0d8624a400a834905e20adc0178c1700de2a2c9338cb5874621b260bc2f10d5e0adc361801506920a6460b886d07460352494c4c505e2066c00a834b05e203e403a89289953014407c4ca583ea3b1256ecae915c213fc56e442f885e4732216c42d084e00b2651c0470141326e59381f116112d7e1038b5e992b076454546bfa36e1afa649c0ab00b60282648c8630186118c2634c17805e403c03d48b78d861b242958d45116e289257dc2d7244924a657d8a24916f287c3be8a26814b105c214862a80d710d41f2406188c6121a00ac2f1002a018416783ae80c3) (ReplayFast.packedGroup 6 0x2414191892a97cb0c7c18e8900967b179442b490f8cde243a594c00702f52c068f792cb1e952b6e214841704522c02569c3f71ea9299e1e18cbf2451281e358859c90e710a420b835b23ad1f06228808309e23232031c43500c5138e271831d06562ca2346c41b14cd1a1e01481110686045a316c29f140d14de8f1862c853f0a7c0608f8e88730b0c4398f0680231664017840b0021068633583fc80231a1c0cc81a10f82004415f82cb139e0aee4018b8a8023004438d8199034210e431d80131f1e0aec5c584b51d7500460cc8687034210e43e0863b005e005c00880130b22166430d86b10e6e1a3437286e9057614dc94f8cbf02422cf42e78ada8f831c9c3cd846488732b4c21c81a10a9a1a1c01785990dee15e43e08405209e36b2569c4390342153434385990dee42d43e0cf2f109a3cc230acb5b100618fa21cc1a10d0e15ac358861d033206842bc8599005e10e430a84070f821e7c3cd8b8b15a60a240574ad3837e200a3e0ca430cd619bc2f28a850f361fc414883fc8c2b1bdc8de8c1a88731a1c01785990af210e48de8d96887306842a686870b32101c30a8be51e7106860d0802f0b32019c3e091a308722b4c37b857917f20f3c60d4bf98342019c3e0843915a600bc2cc8615080e2424605463b8d8e2fe230ac407216910e631d8615057610e23e0c1a115a616642bc8c19080e19541e787c11e55306e3be8d9898330684569802f0b3215e432a904f1b392f6e32a8f5a95a70684343802f0b3215e48d183cf1b2e3c5c79241a183421a1c01785990af23cbc8368dac88c332fc1e74439889e18fa0d0c687002e00442cc86150c361ac40d0848708c210c421c8ad317aa3cc4228844f1e4637ec9658f3497ab15e48274ad383421354236907c887316640178cbe834315e48278687005e06642cc86b1087232fc0d0443988721fc4232c12304c110e63938353125209820d0c599005e36546718cdf002e004430a861b034203f4393871b1f1e10e42649165098d06862cc802f1b2a338c66f86870342005c00880130c2a186c30e8ad308ca3e3c389855f1e6d119618d843908d613d40908bda8873122423284311e4610e48c842bb8d8e005c00885910c2a186c15d84310dca2efe2778f8e944b13c47c746878b3200bc65f8687177e06645128b8b0d8e1c6401785910b3215e45ea89c309a2131c06e85bd058603e2608cf8f17a3270c75d4bc597a22f1c3b78bc4944b28943438725005e06642c88599139e0b0c2de8c10982f179c2e68b6c84733b1c11c8e02982332fc0538a830b9e290a5dfc7190e4a004c284850f177e1b0c4e784a9057e11ac7c74bbf83321a1c28a826096a7290c2f28a84944b1a1c01780170022166430a861b0af22d4c2188513177e142c2c886b1144a39ec607c6c3098d2d4e3438719005e06642c885990af2114c65f914917aa2d4c4e18bf98d862e2a5eac06717a92d4e22991490b321a1c0178cbf08a2108438c87250332004c5c586c3139e3e3c161846b09522d4c01790b518162fe4606cd9f1e5a3c5c79b4c0b9e62366478b8f2697f3194c2aa8f3497c31a7410d83fc97b73f9c5154bd18eea1e1c5e84a4f895a11aa51cca3904d2293a31dc63b0d0f00bc2cc840a8c7700bc2cc8579177e186c34386e30d8a06642c886150d6218ec7c746878dc600bc2c885990c2a186c35885790d0e1d643a88be1177f019c66f812d079d1a1e30a861b03321644358868717161e3c4e782c104b11a1e362801700221a1c15d8cc3086118ee371863b17b61edc3b18bbf171518ee00b801117f21c9c392878f171618ec21884f5024209825fcc6e317c20b3c16085bd139e2e2a5fac2cf0b7a25625f0d175002e0044362875d198645c25eac3cf19bd289636486e714490f86582843507c116fe2de85bf0ae61d64227864496a7303c4018b5297a7168c113859c979f0a0c13f807e977f0b3c3a985ba977702242ec85d7132d2ede0e085bc976b092c3fd4b9b80621024388470b8f021c2a5cbc37b04fa266a5c8c38f04e22062592c6ab0b390bc60f0802f00fe2c9417881a2971f02140249270949313cc2288a48915f0df41bd809e86970d2c38747f18f3a24a2385c4ff0ce90e0e3f8870a821304241c188ae970b0bd413f83b096ff0bd413f83ae96fb0dac1cf4b7385da0d241d74b7189ce1482433c40910cd2dbe356892896cf43ec050480d8cf624a23f8c80d0fe22aca250c4a1172d2d96176834907612d6e31f81bf0c892d6621a85990c4d2d4e5c385cf18212d1621a83de967f15d42de83c700592ce62af92e6960f1c9421b82271a7218a49138597219211e4596477f960e1dfa59bc5fb086e114c8d487ff1cf631ca593c22b0c4923f611588fc961b0fdc3a34b0b88da1a420e4c21703912c2617d82fd099d2c1e5838bb70ece2ed2583c7730eda2f3a3bfcbd317721dfc5e84b05a24e315a581c2ed05ea06a2580c72d0c512bfe396822b01492be6261807c95ef1c4c38f87fe95df16bc4bb472d8e361cb43ff4aeb880e4422573d0b50c4d2b5e39891d695a72eec5f0832917f12b4626a92ae959713cc08845ed8bda11045b34a95a60a0a3a3d8c46d0f6129ce29982370e7e1912534c0c1253d28962328f8e9437232c0a349df8af2424a4cfc5fb1bed246e2b985bc8f8f466c04d428b9f9e0134145923b2609)))) (q (q (ReplayFast.packedGroup 6 0x10a47918627213e080462d8e7910fe058c5c483f3228903be0528429082e18a41c8828301dd224e2148417078e009420f90290dc61f0a19ec0a508520f0c20f8905067a1dce8d48cf2867b0f0c66d86c50d860b643638427083e00a42d789ed13e21d9c3b9874113de25dc675833d06a623440fc88928bab27bc2ea88fa922b38ec82249058786205c56d49018abe158479748118852109c17c881107651a7634389d10ef6274a343c7810f0e27d22c5c98d0f022672290c9150ede2442270c4e10eee1e244fc44e193061dbc4bd439186aa25fc3bd897a86ab1e243c189f4867f1e244e840ef90ae1dec42d40a5878603bc0528c0c81df02941aa833f01de3dec78b8dc281df029495a80ef0852105c5734355814a0d5495a8fc886ab0cfc05280ef0786367c1ff8215120e0f0c052840a867f02941e18f2d256a0cfc7e48f66867f02941e18f2d256a344c68880ef0852105c1e38025083e0d548148f5d079e2fdc7aa40a5814a0f0c796839107fa0cfc6c48e8e867f02941c8833f07863cb46898d1109c23d9c57f8579079e10047aa44e18722198c1fe4391814a0e447b386611ea90e4605283c31e5a107c20b8d11078e10a4689802506aa40a47ae80a31c2227147aa435581de105c8bb8f690caa3d5214ac44714c5040e1828102814b0a54052843b084e0f0c20f802906aa0cfc0518e05008243b486f808d1e8a39140928111022e048c2b1902111e90cfe5f0833e852b02941fd80a507860d5421d80ef085245345808f3f1c0a335405182951e910d5605280ef0852105c1fa8bed079e15e4313853108e238ac14ac66907f9029607783c31e6e34cc697829507fa081c4178cbb067e1cb4052857920e10cfe1fe80ef06aa1a7214ac0a31c36111c02090df1cb213848768f7717fe24f47d6919f254208f47be8029084e049408b841f052a0e4409142958052109c09281171a620f0c79b80ef082e04641a3833b067e3dc44899177120a24042398f7b05ba162c14a44e18146386c86f8e590082111c213841700524bec0468125022e04441a38215041a3ebc7bd8e9917423df21aac3b509c10d163ab861481df03bc213841700520d54343846d25ae03bc1a2835b0a41263e43f8852868b03bc1aa8427005204541a285218d0e148463d898f07ea11cc7b8498f98f6263c63e85310852105c8eb498f98f64ad40778355131e313c6288c7b0e8e11b455d90891b792aee20b83c7078a1c743b5498f8a423c0463d435586aa148463e8c7b01de10a420b8e591e023c7c1fa8d631cb62b5c29846878d0e31ea1aac35518f611b4343cb0d0a410d5663e8c7b01de1a1c55d8c8506aa02bc4c78c8c86ab109c20b801f083e026c4108845024a0d6c1aa851b106e15340638158990b148463e8c7b01de109c20b8c8506b6146c2a692fd191b03bc20b83c7005234cc697910b06123dda642c427082e148c39885309577148463e8c7b01de10a420b8d3d1a7e3c046de85310e5a3dc41fa91d68d0f13ec08e84731155148663d85211eba11cc2908f5d18fa03bc88e8f630d0e393c26d85010aba3d52343c13d0d0d148664280ef078e0f146888d130e3a10a42138417083e323429085631ec6442c7278abb13853236642846d01de0f1c1e28d111a261c7463e8c7b0852109c1a181191c9e442c8758f6301e236ac4e180a30dea0ff40fa875704563da478e8e8e990b03bc1e383c51a22344c38e841700521dac727910b06123d8a63ecc7b01de109c20b83c7078a31f46888d131c223d542208c851eba1c7464684590a9a4a6a646cc7d1eaa100463d4c8598fa38447aa89c518f531f663d80ef18fa08a46174c7d87fa31ec07789f718fa08ac8398dd898fb0ff44fb8c7b21c238aa343c4270d0d31ee1e180ef1e5a31ec7028c7d07fa33dc67a82010852105c642822b0e5a3a0c0e58c87a35a1d0a642c3c31e92198479b4c7d844a028c74190ad1b3d31ee1e180ef1e5a0804223804118f60ff411482251e923a0c2c2816302fa179c8a24c7b878627dc7964ad3878e0f0c63d88f30bb617944ee8ad313d931ee1e383c30b96173c2e188f715a623c2632c5cb18bf173c47b4c5b8852107c32189ed04ea31662f288f295a71aac5e94a098b8625da0d8c5e723e903be1e180ef00ce28240d88f2d1c2231641bb83cf1f9215e45694c59878630962008f2c836303bc50481b107fa0f0c6128e0507f62c061e18429083e2c02612c3f500ce10a41e38025083e3c7c2578c29079e388c63e91e4941303bc1ca898f88520f0c20f80a314123cb46cf81f9131e3d2c2d4901694134ad41e78fc90af210a420b8a090aba3c7c8fb90871ecd28260338ad31e0231445044ad388520f1c012841f1a263d9c8528f5c941310a41e38025083e370c8528dbc872b19bc1fe40ef87863cdc07781b107fa0e5423883cf044e162474c439587862b4c79b43918ac6408a0d8c69d04be0e5c1da80ab107d03be1e18f371eaa0fdc1e18f37036207d40778d2f1a6610a41e38025083e0f3c2bc90a5024506c61e18f371eaa028c6da92b51b8d03be1e18f370d3a34b47aa8d31104228244528397072a0e441fe828104ee223c44c81b117fe386c05181f91b6a4ad47eb803d01dd2ffe7aa84270052437c49e8bff1cb1306e4958325129530668628966981723c42f289e097f3129c2a54be597ca) (ReplayFast.packedGroup 6 0x1f1c7e74c7b9e560fec79a4c5184ae2bbc4ca85dd13d9313e0158017003e00a441f884902aa20725f6cb5f105d1e9e1aa83c501ca12742b387a686ab0d5408a897e93f7045464c89fa978710a420b83c707861384355819316912dbe3068c5112251836307860d13c92d4633d875c95f3299c1e38af910fe214c0ef85cb0b86215c270884e95f32b7c42b8aed94ce005c00f833c95bf1794415433d867a01ea4f8c63513e1247e319891e958f0cac190892695770c844ab4aa986d20c841cf48e7a0421e92471c8e30656239a52dc5cf13b913861e383c309c10c9e2f28326901b179445c46d189d22032151c2a30da127a61bf8ade930715344c149d3845247a2222c3bf08890cb61968bc293731ddc55447cf85f21f3a06bc0d716a1252613d8ac685470a8c14e4937852e205a3f8c6a90fe1237e1bf929091130a5c65341158dee0452428c31b15d905be8d5816e8ce7111c339484389d242e2408c3f717d9203634588508f6b087c60e46d180663932343c40914b5137e22484de8b1704541aa897f0b1609f442d458b814a04544e986870852107c321887113ca05e42ed88fa82f30f1c43f4115814a05e434e80a50ef632bc0528c9902f2162c1bf8115076e0b0c17a8327878e31942de89ec822b05e442b80a502f21ed43688c990b1632bc21484170506313c314860f064e045455d47b582f232bc3da827d10ad1ed60bc8caf014a32642c5837f076e0f1c2e089ed05ea319208ac37f0dde0c6419d8114864f40845fd832712b5162e3bd89f88a4314e42b541798a4212d465782f90d863264077817910220ecc164837f0ffe1aac25f89e882f3148425f858a82e705cc47888e302f2237a2c5c521096a32bc64c858b199226e44a484c3018e22222c5ccaf0a420be43e786c301de097c14b8adb108624dc25a87b51936162a3daccaf05f2148400f841f15ba029c050880d0f6924de00b801f15f1210e25a80ef23c60a142c5c84f10860f2c4224521995e2dbc05289370b1632bc17c8c99199a1f3c361837f076603bc12f829715b6334464682250a421aac1a58c7a99a303bc05287811397272c4d44937898a12e40528cd110da1e0449b4cd1814a1e044d480c710ed32be1aa80a5195e1e044b84caf995e0d54668892b06aa12d44b384c3018e21aa668c86d195d323e1e183c5191d33363c089d89933029464c8ccc999f0bb41bc833907652b7e214842705a60de456f4ccd8ede1da44fa4c998e7e029464c8ccd096a333c6648cd1128e33a626180c71109332614c8cc899a31da40524ccf8ed226da666c7690eea274a664c6c30852109c35787ff0dea0ce445b4c9986aa32640524c7d936e0f2c4f2435586aa31f466491e310e223ec2e789ee999331f44f280ef1992274c25f899d079612d44db4cc998fa33244ce84c502aa2212664c9e501de0fcc1e589b70d5a1b545f049e9934227a41e589b899870f0c65f4919923a0f2c48c47b587161ed24e5c3cb139532f61e183c50d76121a64cc76912fd260e64c8775130532d664c897098171aa413ac275055504562138029022a302c0884caf872202924e4c3c70786272264dc3c707862c9264cc78d0eee2762290c02b002e14840d54c938f1a0cfa1aac3550149324635c85a4991f1ab42434c8d878e0f0c35585a4956b0f1c55a4c858eee230263ec783014931ee3c088b098bf0d347e34bff842a2ffa62dc429083e31661bd92da98a3182c4854c4f8ef62442606c37b04a5302e29c883897ff083473f40ef81de02941e18bf78cbe19ac7994be191f626742f089e48313062460541778d66121a0bac0fd060a39020b9c17702e605d449d4bd3a042256a586c429082e0f1c1e186290c4608ac27042398472090411d8ddc96030b0c7ec4aff876e25ea2f4c5e10bd22782577c3c713ba21fc4784ae793da175c4ee45c798b227b2077c0a501de0f0c336866b1d7d0aae36286e30ffd09fe16e82aa84af09fc12b899084ff171c13f4ad7927626b4063887a957707c44ad492389fe22c2449c3c300e6102a375c3c319b616bc67945c587863b1c2d78ebc8a6f0f0c77985af1df9138635585a2867b131403b427f8b8a2662077c33d01de13841e385b90852105c13f86270c4614dc2e18ad30b96269c4f045378852105c19e80ef09c209fc3138623078e16e44ee8ad30bae269c4f644e1878e16e405283c3057e0b246628cd919e20ecc1cc8aee84ff10a420b80a501de09fc314856d0a6e0cf41e28f8f1126138229bc3c30ca633ca270c0a501de09fc2b684e10056005c29b4521a3c6068a270c429082e0294077827f0c521ba41e385b90a42138449186eb0b9627e2375c76f0dd6256c13c81f11241248e4f6876f13e11bae3b78c5e84ff0f1c2dc83c317a61874355839104fe2b4a368c9210ef6248a077c0ef083e10a48d48417078e0f0c436827515760b0c17e86d10b7a1ffc56b863f0dc61baa56bc417078e0f0c1e2917b0b46431a55dc429082e273c49686ab0c4509d615f8681125903be20f842923520cf420b83c301de16a432190170c7e40842e785cb0b86278447b895b04ea1ef48bb891112f6224c18f8cc481df02941e383c30cd603bc6fd80a30fca102c65f887f14c72664482c5e511d503be1e180a5067a205c3358f23083e10a48d48447008203bc48288930c29241620b83c3078e)) (q (ReplayFast.packedGroup 6 0x265212dc1090b8209942d2898d12c61e3405287ad254a105c21483c7078a097c138826b11d6245c5e183890c4607d412d874b10b9170613285a5131a258c3c680a50f5a267420b8429052e09c44758bc31322188c3058c468213170413289630b4a26343c680a50f1e042415545c18b4a263413289630f1a02943c78999052e09c43df42658b4a263413286350d020dfc3c985c1057e0eda3dfc7bf11d51a0613289a10b4a26343ba80a50f3a298c3ba80a50f3a1f5a31ac26501a609f41418917120e44bc0f8894c8b831e4c15580a50d521e1c4cc426581a6267408a86350f2e26641328285120909964ce81150c6a099448b879713320f1c2e085cb13290996400899d022a18d43cb837f04ca0ebc16182f5064e0f1c1e282c5058612743a885ba84cb267408a86350f2e266434c85a5082e1d944c6842906361a0443782eb0fce1ff431489070fee183c1328edb0aba19d2340c99d022a18d43cb86809003267408a86350f2e169440086818d02298a400c99d022a1e5c26747e78056005c00f8029069e229a340c0d3050a2ac231ac6810c6a23aa35ac8df13291a064ce81150b4a1e8c0bc8bc30d0226522d2c5a50d6a1f5e4cc87bf878e172c43f89948d6b169417e86b5133a1e6c4e746b58b4a05e44ca86f717861a062e189908b4b23ac48289990b4a267408a87950c6b237c2e789948b4b24144cc879b014a302c4d087770fe2258a287c29704be0eda1b5c02b002e007c0148b3d114d05264d9899907962782084c3c70d021ac460d89d881a7042405280d306d6052441f850f0f123e9c42b88250986053c40e451783261692272c19309c9143e08480a506d620fc3bb885e8213143c2e581088a1f034c0a4879b10ad0ace14c86b50d29042606981490f22237c42940d386d620fc15981490056005c00f8029109233d40528725056605244108517108a0f1c1e280a50e421c54287883705ba18d418e883b053604247f88695104a217c36486c3108e034c42b463582920acc38a87210e520f0c31a8cc517f61f9c14b464f8652240a287c14905661c543908729078e0f1414c8695058e45f2158c6c305610b8637186a921010ace1b58149078e0f0c1e282e104be20fc32786c30d52143c052878f10be24dc1b7869515ee1c5c36b86e9107607cc41b82f305661f5c14887bf15ce213a3ebc1df14cd1efe2ed882a8c9f00ac0148017003e21241b5883f04be052442b878b014a193c41b82990d6a0aac3d5464f86d620fc42b878b02922acc402894502a62004412883b021220820f9c31d100203f45fd87d70c9e07ca365c36f06d2257a28ccc9312e21e1c4bd42e185c2143e67a884a867f260c65a42e190420dac0a483c707860f1405282e106b64a9438b88890f7e20fa170c2e119f605241e383c5067e0a6c374850f0d290cfe28c833f19ee1b2c3dfc26f105d1b2e4b0882f063e20ea28cc36b07862224033851901f90cfe1b580a5254a052457b823085c30cfc17080a4867f1b2c3c3833e85c30524410836b189e326473a884b107e1d940a482e702a6211441b91c7104a1ff408487bf10760c74170817102460d6c3938bec99f705243548cfb10ae212c052836b0f1620fa67dc82102921c8c0914cf786d620fa19fc36b067e25c267ac36b0f1a20fa31ac02b0052005c00f88490292109c1e383c5083e0aac34a885f119a18d421f4ceb858e0b4c1d74cd18eea1dbc4e8450f8d86215a0bbc50f02ed329e1a98429082e0f1c012841f05a640a40914c998d662cf262dc6b305552cf61e183c50a2e121a4ecc3c7078a171c0c486c711be1ac480249b58ede1e1c4ec48df878e32442dc436b829226d41bf88df0dc61b141b581c5078e0f1459e86950d621aa40c44b3d81de052415f829704be09b41d88351105d26d646f80a50292217c3b787f110ad237e1b581490f3a2cf231acca719310dae0a4882b136a237c1b5885f10a6316c3ce863498b70524052876f134e215a4dac82b1922316c4da82f502921e4c1db49b588520f1c20f8279136927c631b89f0999b08444b04caf85ae0b2c57b4ca78a4e14a4646884695db182c4db4ae7833a2b9a56fc429082e188c88c86288293052457688568293052456f480d901a223a471c8e311f5171e63285c6864f0c9c63288f2993314b44124c918852005c012801f083e00a45ad8b3f0c7d2bb60a48aec983721fc4634af98b962442454c02b002e007c014860b11512b9e1e383c3192124ae1e383c505323c82435c86b1256031c4b34ac7a042263e5638c1a82930f1c0a48bc310ae172c4c748338d861b143d24149829206d442788330b86214a463cae710b7170c2e589e090670f1c2de4149883e10a40a4864506d6214c2e1884f178618d62e588568293216c08a81490f2e18d211dc23b0482378231ac8570c6a10a41e3841f136918d6653836b878e231a0a4c85b022a2be4214802b002e007c20f8029107e20cc1358c99029205e43ca864310a6212431a8edd0aae3baa0a4c83304d60dac21483c7083e215c0a489b590fe190a0a4c2e7210620ec0a4884f136a329e2e5885299332be41e1883f04d6222408a86c5078e0f143a8874d0d2a159c41f826b022a2be421384170056005c00f80290f5a21240bc86ad10a6146c422863509fe3b92553c2c5154d32361e280e509390bae17586bc8f8f) (q (ReplayFast.packedGroup 6 0x1c5c3ce82930766095c06984171976097c4588895114a228418f8d8b02aa01c443046378766099405288c10eea22c2149c3b304ca18dc14980a50fe20cfa149c6c30e4e1e7457b829700ce0a4c07e4637876609940698429084e107c0bb81e5014a1c9c272867515ee1b2446691a919d609f444c88c1116222b431b85291a8519d615f829704be0eba327c0d300e61b1c2e346359126034a1d9c2570786102c12b80d300e612fc1d989d88c1f0f0c205460d81a601cc0c445e98d861aa43ff45dd8146102a2e0cbe51296193c49345199916034a288c3c707864a6213ac067193d099612b80d3112609d41d9826503110ece00b8025003e00a41658b3f064d09d6354878f04e90e7e213841f0e9a150212bc1490212034c2148417002e007c28c811504ae0e7c4fd83550b821f3c489828500fa18a41c88c9b0c190e7e0a486a904ae146400b801f0daa01f41cf42578a320294288814902120bfc25e85dd0766130c2e0861d04ae272c3c68c188b83034c4fd835505061f3a1d9c5dd029210a420b85c10d521aac315425784ae0d4c65383b28bbb14640a485dd0bd20d5435485c08bd3052425e81150d8604241e383c504ae1a5464d86a918f9177633d85c182920bfc49685198212052492a85110d86109c20b8017003e04b428c8af70b8213842ee807d097a440c2f4822b024517a621484170c5117765e1814884ff1a8c13f87b30e111706084814924aa1b0c28c8af70852105c311451982921b0c0849255078e0f143678695025a034c1e1802b002e007c5d7859d0a3217743a5874f16de16e465d828104ee17022eec519078e052408486cf078616745d7812d01a6005c00f8c9111be2dbc2f989f119760a0c14082770f5201f425b89188a3304241e381490d9e1b0c92a83c50d2a144438b87150245145e2ec891c8a2305243618109078e0f0c1e285110d52145c92a869515ee1c542ee45178a2e029414b8257073a229228bc0a50292144435482ab0fe23214452451182921b0c288851713f60d541bf82f90f9e095c56d83b28a2f05243618109082e0f1c36792552486146431a857907ee10048278f4c8a2314440a486c30212105c1e383c30a2e495436792430bbb167431a851987860f1424345178292042406983c7078a04544fd835506fe0be43e783b30506326c1b28c7d0d5a3fc2288c1490d860a641e383c505e6145c2888717139d144628881490d5e0a643618109082e0f1c1e188bd022a490c2ce8cbd0c69145e45b81488a2305243618299116e1cb4586450f911e09c445244e585a60b2457b43f9859227a21b6c9c9078600ac00b88248293052408488df0bc617344f64257857e0b2428741e599a226d44fc41778a321eac052414d878e17a412b8c5115de21fc2ee88f6829304240a681770bc605220bbc36d02ee05341e38a3682ef0534214841702ee188c0f2869d014a1eb41bf8109002e007c0968baf00fa2dbc4cd834f11522f820f2c1770d3a02943d68417029a10a4311810901a60a0c0f2436d86da0534214841702ee188c08480d3002e007c25b839f00fa0a040f2439f998604221c8c39107f20fd46d843919b4e100c7a8436d81a605340bb8429082e188c65d41e596de2eba0bbc3c3078a0db40bb836d0f2202940f2814d0f1205221b6c1e5071e05343628109078e0f1428c80a506da0e4462d87171396115c07e831d20421a021c8d25502110db636286e305660534084893b079624c492a8c5a83cb20040f242b3878e0f1415941e5829a05244bd8c5b06fe1e4c15f850e829b04242f1814d04ca0a5c12f82c9057e04240f28aff0d620f1c1e1827104de23dc272891083cb099414d895b0d8a1b8c49589430d620f1c1e187910f2627444bd845704e209bc18e80fd11ee24443938516829b04241e383c3078a1f5c150881d104220ac0a6880113661adc7f883610a22121a0a6c109103a20840a685e312f505363eb8109103a208441587e7072207942f182dd0d4e0c6c063888106da1f643fb84731172053433a895b0686183a1b6c0d3105e0e7c490836d11b214e406c41e58212207441080d304be09ac138826f0bc6244449088f7036a064c3d3806f03c91e9e2368881029e23643d384cc905f09ac5be482b82121f5c40e8821105625fc3a4831d20422572415c82105422b1c3a4460f8c1e2442412c1a3077120863cc81150fcd207608487e7021220742f189d0903b1f5c08484571002207407e832517a5207634e80a50f5a0eac40e834f117120760698429082e18a465d470b884e1c2a400c5e302111f5e08487d70bc6250a3ebc3c707861ae43eb819d0b451f9e2f189f48faf1ae42148417078e0f0c5a4470b8d6e15ba340c94f0796255231ac8ab079622d22e0c07d0b4b070c71d436f87ee100476542658d620aaa12dc8cf191a2622084c26512c616944c680d30852107c084825b04e209ac475891702f218fc4a48153119d096e2d2898d04ca258c3c680a502121ea43d586a913420dbc95283c7078a0a5c57b87170d2a1b5c374894d03e624bc0aa919910dd042613285a5131a258c3c680a50852105c1e383c5021226743d6825b0b82181c3118bc30d5623ac7f882e3129a0c8455487d90fee1c2c33a898709f6323a2e0c2650b4a26344b1878d014a04243d683c707862c944c885c10bb623aa2e0c1790b86) (ReplayFast.packedGroup 6 0x132403e82eb0556252413d833e85d702941e18c7a855727c448f892484b70f0c65f80d300de09920a4c56f05d6034c1e383c3002e007c0a4836b09860d545e1859d0b4616ec03e91108293045405280ef05d6052457b82ab03e2096a1b5c98d05d6052408a87ff04ae261c05280ef084e105c1e1899d220613fc2724355814a03bc3ca825b84b62642175c0a501de1b3c2b7425b8b861ad212bc0a501de0d5412b86cf0d6e26642eb899084af0d5412b84b50add095e12b8355022a1ffc05283c3131a0dac62d89a105d60e0c79885290a5a096a1c1c0a50c6603ba175c35504ae04543ff836b014a03bc57b898d05d6153c1c18633873e128c2b7c9990bca1efa1c1c0a5078619847a0436b86aa263412b81150ffe0bac05283c3064e0dac1c1854f0caa3d0a1c1c25706aa04543ff836b07860bac4c680a50aa63cc21b5c0a501de0e7c3a6928685d70d5405280ef0eca0f0c36b8383096a15a425b89991e5e21bc1b5899d0d320bac3fe87f70cc21c1a1c1c0a507860e0c272cf2f014a0f0c19386551e790e0e1aa898d014a03bc1e38715064e0e0c25e84a30b7221bc4c4839f132a13944d0879702aa258a272c0a5078614a43198f4287070d544ce84270ade02940778765078e0f144cc87ad0f460d2c7f8892f070625321aac4e5014a0f0c1aa85e319b2095c00b801f1e4632fc22b86ad097a1ffc03e85dd0a831984794445788ae27421aac0d3078e0f0c2a084bd197e01bc1aa83270b722e2a1aac257014a0f0c2a08817097a0d543ff4541878632fc1fd85408bbb02940778429082e0f1c1e187130c52188c0c985a2864f029419380ee8a83139400b801f00fa095c1e180a519be177407780d308520f1c1e2854117861adc38587ad090e27a417a8285075e0d3c66a8fe08a830f0c0528cdf0bba10a420b86230a823cca2eec0a501de0f0c1e286b3090e1c543ff4541814a0f0c0698b6f0502198c75f44e5814a03bc1e183c5096a15a424383558d6e0532193c74b1921095e05283c319b605241fd8ce282e715044424149814a10a41e1841f0d8e1b148d48995134218cc6794115814a0f0c40b40a581a6029408a807304ad04563078256821309ec91740a5822a052408480a5097e0622052c173014a0d544198115078e1eb43d486cf04ca16f42dc82cb0e961ffa132c2650b86176c479414987e6095a08ac173014a0d540698429084e105c1e383c3022a13842d183b902921adc35c856d1126440c27285dd13a60c9a2eec123101913960b980a506aa1e94810814901a6224c1a1880c864f02940b981490ada0fcc116887306c10456272825702e602941aa8115084e105c88180d3078e0f0c3d684c1112616ec0ce85dd0b3a08ac19345dd81a6165c4068123044a32ea2ddc429082e18a41b64519936613fc4fa44e584ae13140b980a506aa1b4c3678ab5022a109c20b910308522c343149119064f048c2c5411582e602941aa85d304ad029612b851903e602942dd825701a617740b984e5022a14643d1837f0c6e0a0c1a78b7f075e0b0c40183268c6f10a420b83c7078618a47f045dd814a16ec0b9870b04ae07cc28cc4b901491396052817309ca27d425c825689cb05cc28c817302f213922ddc0a5096a12cc0a4458b91562184063889c8a8f0d3c09145418c1621ea149c36d03e50296149837f02e602943cc8115136e15044a38f11117915063cc811502e633a40b980d3029227d444985198bca23ea288c1b50c85143e28788bc814b0a4c052879702920fcc85a81f28a1f248c45544e58b9627ba052c37f02e6029434e87cf1252162c5a843f981a610a420b82830c510a4e0b980d313f60a4c3d0814911260ece46f85c68527095c0b982930f4627ea19fc5471e121272149c17313f61b3c1f981730c1e034c14982f907f20ebc5868cba852705cc0698429082e0a0c051862908e1099652d88f083e70f1c463887f031107c61e383c3140d07960aa887c82ef01cc14281ec82e709941d981e502e60cfc052417383ca0ecc12b83f3254a05cc3928af700ce422468a4173876609940f2817704ae183c3548173156a237c0698073002e00ac0d380d315a632ea0b9c3b304ca07940bb820904ae034c307807303e214448f8823302e607cc11985c084130a6c37485e883e739b407e8531185237320f8c1e507664a940f8825701a60f1c1e2835b0e4e1c5c16482cb052e311c12f81f50a32094c039820911fd07960f281f106a6034c12b8073050a0bd464583b509ca0eba0f2c1f106a6079412f83b519d607cc272867515ed07ce0f8835303ca097c1da879d078e0f0c503818883cb07c41a980d3052e07941da8ceb15ee32ea0f2c3b304ca07cc05287f103c907ce14b83ad074a107c13280d304fa0ecc213802b003e07cc2a38541211a237c0e141f384ae0f0c2ee879d0852034c13e912f083e099432281f104ae109c1e38029014e07cc08b8c2305aa143a0f9c79d06a6047c38a87210c9e1ffa0f8c3b304ca034c0f98177052609f4141912f112a22640f888a08a1f16ec2e3429384ae034c1498c8b00e620340f9c6370526095c069879d03e60a5c12f8c8b00e6143a0f9c6810bd21ba436b83c50d8618dc1e387170f3a1d94149826501a632ec12f828111822294450888f0d9607cc44e8ae70bb622d2340c5e90dd20f143618637078e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53600f897f022a1b0c06c80a501de109c20b83c707860f1425c84bf0d9e12b428d896712e21ea44b5845d09fe3fc436084771e4a339c672894b0fc61ffc36e87f3064e16b42dc89768213045426280d8803f036400f82e305ca18d408a80d9098a219200fc38f022a036405280ef01a60f0c00f878f01a2237c648814d021233c20a6c01f071e052405280ef022a1b0c06983c7078a2bdc38b8aa5022a0294077878f11be0e3c06882648293034408a80a501de1b0c2148417078e0f1431381490e2e029407781150852034420b86270f1e036406983c311be32440a68f470213099415580730211053608a80a501de1e3c46f80d101b2034c0158017029a069c039810903e224342e1890a829b045405280ef0f1e324410483c323e217043258efc829302941e1801719da48e48d2825b1215034608a86a904121b0c05280ef156a1c4c11c861d0566170200fc01f0532045436186af0ffe1b5c1c780d9014a03bc1e383c5097e12b43d4839f064e3fc406c8115097212fc25681490d820f1c2dc8427082e146c05283c301a23cf47958cef1e86122c2468553139a25442d985ad1f61034606c8115097212fc25681490d820f1c2dc8427082e146c26280a5078605342d785ab0b62335c7938f250aa6254443b89a906d2034493c414d884e105c28d8115014a0f0c4f789cd135e255c32584ff06423cec5868ef682930f1c2dc8427082e146c05283c3138e26944de89c109fe3c942d78f3c803f045406c801f0d562ad458684b9097e1314014401f81b2034c449801f04c900a62c58427082e146c0914025803e009401480d9022a19ec55a80a501a60f0c25c84c515ae09940398d9b1b3a364c0b98aed0b5e031c49f4029814a03bc214841f1841009608a86c301b2029407780d307861b3c55a87ff187201cc132401f822a1b0c05280ef078e005c012801f0052237c59f85b905961d2c0a4411581b202940778429082e05dc0c4819b029a1b1c0f284c10c461e948a4874b125612cc08a88811286031c4d94115829a1b1c20b842902ee066c31180a501de06243d280d922921d2c49581e509821d9425981150ffe1a5c4358f91189605e435e8805128a179447088e3105d07960cd8189014a1eb4077414d8312053406c80d3078625dc0f989cd081601c40f241f3829a27b40c4897705ce066c4f7869902ee181c05280ef0eca10a420b862310661e9435e87fd0fee07cc49586d70dde2aec38441f3829a0364260887d127e031c25989ae833705dc05280ef0786205c57b82bf0caa0a6a0c4c177014a03bc0cd8caf03e605e4401818883e7034c0f982850b8d07ce05280ef033610a43c9841f0c7e05dc39383c319d62bdc444865719e1066e0bb80d901a610a420b83f90c52188c0cd836b0b8d066e0f98417085205dc05280ef04ae18a43cc86c501b2034c1e38017004a007c01485b9167e1d2c16a82cb05861ffc1aa82eb0336162a12bc2ed0852105c314834915bd07ce1b680d901a601cc1d941f18852107c31f80a507860aac12b417782ee0a4c31a80d882ef0f0c06c840b02ee198406c814d07e602941e18f2912ca380405191b91d8905de06c80d3029a02941e1833f00e205dc0778427082e0f1c0f981f107723f84881858b024608948dc8ebe86db0f0c20580d8867f02941e18d95014a0f0c79180d907e603bc213803d17ce458c1f784431e6a12249628f3083e7183406c417795ce07ca0a6c1770786053419f885a82ef216c06c80d302ee3194140836b80e640aa1aac429082e1acc35b8622867f31941dc819315f10bae21384170a36151a15fc0a508520f0c20f8772853702941e18ce2829b053442d425b814a0f0c5ff425784263bf211cc0a501de1c9c1e18cc5198e2bda0a6c201029a05de05280ef0852105c1e383c3078a107c63286290ada1ac4393819702ee46a46488af70f263fc42e08cc482ef02940778727195e036406986eb0a6e2bdc14d82bf02ee17020a6c20101b2034c449836c82931b3c3ff40d9829205341aa80d90292029407780d30852109c1e18017003e00a436186cf0da6130c25487950f361ffc65f88df19221bd403e82eb055606d44a483811fe505361e385e30b9a179c4f6887f11ed036612b80a501de0cfc1aa814d06d61b3c3ff80d90e9e27a43d440d9878e095c19f841f06aa053405280ef06d61b3c3ff83270b72052417583c3197e005c00f80d905561d3412d84c900fa32345e185dd01420e0c11c85168707029406983c305022dbc6a3425b81a600ac00f806f0b4903661e38257067e0d540a680a501de0dac36787ff064e16e41e18149197e034c06c87a90706096c5cb438381a609f400b801f1ffa01f206cc257067e0d5405280ef06d61b3c3ff83270786052465f80d3002e007c06c8e3b00fa09ec7fe40d9882e0d5412b833f014a03bc1b586cf0ffe1d341e383c51fe21e5c0a683270b720f0c0a48cbf084e440c0698017003e00a40da807d0baa036408b8383116e096e586859d04b50e0e05283c3131e04741b0850f1ded0dae20b8149014a03bc12b8427067e0d540a691030bc602941e1845713a214647974355829202941e18cd907f6337a19fc6c9181d05360a4833f0ffe17a4358814c867f0f1405280ef078e2bdc20f814904ae034c21383c3002e007c33d86e3197e167464888df04b6) (ReplayFast.packedGroup 6 0x145c78f86eb03ca05e4330848f03120fec365866b1d420aac4598e9a8a2f1bac12f81e502f20fec28b8661091e19ac34046ef840e3332375c18902f20fec21d866f08b2157473241898cd605e40c48661091e0fec37582e50e4a35cc0518c291bb11bae0bc81890cc2123c0f2825f07f6145c340ce83055622cc73e448f9cfe0afc6b7418983e619ac0bc83fb0cde062472f44278ad21d520f9c1790cc21a020f2c1790caa0fec21d8e8103ca453474f41e582f219543308ea707f60b943928eaa82f33c5c213848f03e605e41fd866100ce195421d914d0b3a07946ab8db908b219ac2ab86b39b7a48646db41e5814610240188e1f18da2d1421a848308f620c46f78429024607946f8459d8b3a3882247c42703e605e41fd843b229a123c051908b1b2d123e21d83fb229a41cc6fe41f382f210ec1fd866f0cc219540f980670032453465b8ee31dca35f4204803107c2123c77041f382f207ca2eacee51e3e3b1a0f9c43b07f619bc22c90730aba3b020bcc42702f207cc1fd86550876175421983fb00ce10ec33586b301061bac1d9824d0bf61f9422983c3235244cc2d484eb13460fb43af803507161c32375d00b189a268c6e246b3a01630b44d18d5a8bab10cc80586611ab2370404186611892019c22c866b1b8615942ab8dbe82f307cc1fd86610caa10ec22c866b20e6109c12f80670a1e155c0bc8d511b3a367c90c8d9882f3028c0bc8c5d1c06381422787511a7217ec30a41f38cc2175480580670cde19ac61a81f31b01175632a842707f6198421d84590cde155c00c86330d661752374c44f18891b962bc881a8d9737540518d6c8d7b1af40fe46c182c6454487b86bd8606437235ac2a7019d0b9e1fa82e68d670fd421d82e50e4a459c1fe46af81624542353c78302b91a9618180b125651a8e2fd87fa829b15e40a6469f8cde35da34ec66f1b011a663ac86448d2f408408946378cde18da340c66f1cd119ce3378d648ce3058c8c9464f8cd6356a31bc6551cd518d632a8d828c6732946f3460f9fd60cfa306c66f1d8117a63378e648bc7102c5214135808204d22f0c2ab07f9177609381028bab3b1c1d98ec28b9319c46e245c78cde3b122e2c66f1dc5096e227825a8b83353c0fa8d768b7719bc6be45a3889e168a2dcc4f1067d16ce2288f0a8b6308dc34941bd803a01240de81a28b4b13cc96245a389e2180c19f459d814636ea2c5c41b0ff516062b185428adf020c1d985308a2f145c6b3450f8a1e366a2b6c5fb2121137626e87d48a8f1c9463f8d3888ef11dc1fe839912c114de2738451067d14b639587de8a3315e43d745179b9e028c72f451384a6099a287ce0101463b1227fc0470f8d13960038c1c8527093414944e189ae1f52260cd5903f23702246c0132271122e1f9914c88ef0e5c5d6445d889e46a47e0833e88af0c3c5e04431844a4af211cc2390ff50d162278344885308a438d9176884f01041fd843b02c608348a2441f889e10ec22c854d1889105e32280951465005e00b8b8e87f3005c3e043ef802e144a071c01701c506e600b81b881cf005c07343c7802e1fa21e2c01723890f0e00b8c728773005c86c43b3802e1f6a1cfc017221d0e0e00b923c86db005c372436b802e45ca1b4c01715e50d5600b8fbe8693005c7ce433f802e10c2193c0171f2500b600b802c862f102485741c1802e18ac37281c085db0b5400a8f0685d713cc97f8aca85cf1cc4172c43b0e8e11641e7846d0a9a332a171c5df17990afe05184ae857738a463842b38e4a0ff2155c5fb0ce50a6e3798316853316a480f42938d8e4aa2132c5631d45096e3a8861484af448c5b3406d92a601b439a42398856230a104c4e722b906261fe8569031107ce4d183fc83e3005c21a907b22ee020c12684530fca31cc58286e5100637bc16a82c3059e13d405241e5854e0ae458941c3814e283a0e0c1a7034a05b435d8694833706dc40141898e4a10dc94d83cf0856277a0bcd00b1bfd05de05184711efe402c7a041298252054c0a78aac82e71984774414d88da3c320a4c0ab194602ba08ac3cb1f91042600b81bb038200b2077cb8b1f9a2e2206cc017204a30dc3af40d38d56120c78640d185762e22052c14716cd00ae2e485e112c900a602581c2804b38ec433401f865609fa00bc0170d2e045405280ef01a6007c3038ab5005200943ce814911be324401589dd04ca198c14085c48057007c2c08016804b005c34b80d9022a007c3038ab509720092014c0170d2e036408a801f0c0e2ad405280ef0f2e1e3c2e98025802e00944f286a5136d009600b86a10d3e26b200fc115014a03bc00f80250f1e3242012c01f002e1a5c08a86c3014a10a420b83c3004a188c67683270ffd009608a80a501de10a420f86150f2a009200fc1150d86036405280ef0852105c1e1801f1e8e33c457b8623097e009608a8025002e1a5c06c8ab5161a042405280ef09721b4c56f8028804b045405280ef0f3a034200fc0d901a6045430780710852105c00f8025161a18a431184e1033a12e425f8028804b02941e18d46803f0f0c0528817022a1b0c0778af71a8d005e08a80a501de007c00b878f0f3a03444ba88df1411005e08a80d9014a03bc2148427082e0f0c0158017021205343d087970972146c664858b0a8e18a464d802516de06ac79490ad1cfd)) (q (ReplayFast.packedGroup 6 0x55c07183e90a9a03ac06380d50912132c45b8ad4831305dc0c4417582ee17240ba840b04be05dc057809d203236541e781b10bae290c4118a8482eb18cc22981770706081c844810f88b605dc07e84530246043c20f85531e62309c0ba90491c81107e1cb825f0b62176c2f28b31169a1e845aa410f82ee03f42fd91a90c2a1cfc81087510e963cc422184d5083e154c2998e41024a0a7c087445b99ba33843b285fb2352181c18d86eb0c2a1d443a58f311f1e496488e87d108b61a842fb87ee8c6705dc33690891e6d17b611583b4838340646aa416d886a114c04185990bf618ac1b6864708f600cc83b816d038117868658dd28b9342246fd45c59bf6422c6e945c1a11619b479b45bb88d200b22cec17920d2191a2bbca3b217914be401850e84e3209c138883c8a1f2f64321450983e64092260c66d1c3510ee0428ef5067d107e2a9926087f7179454c43f5812a17a432143bb96e60ebc17c82ef835215d45a542e7948e175c52542bf857e35ec0e58d6a85cb0c9451f42cda0fa17ec31142bf83a2073c73142ab87860fe45df41f18fca1b1c0f8416d954e25040b685770b6e0bbc0d541f3859e200c4ac41898cda3dc20bbcf1702ed05e62fd822b16b105de1fd866103e60b34155818902ee05e49658c4d054637020f9c66102f2062416690d3055605dc21d81f31b72116445985611b7e0afc6e141f382f20b340c490d302ee0aac21d81f31f5a24f422c8dbf046e04942ad82391b850b363308189059a05e40bb866f21363602166c2cd0caa05dc3378d82859b05dc15585bb1212107c3378d7e85571984155818902ee05e4166909b1ab20b9432a8dc085cb020c84d8c490866097c2e8866b1b8615944598dbe859b05dc21d927d055606240bc90d3118a19542ce42ab8cc205dc34e82ab02f2426c0c442ab82ee16ec0bb869d031205dc0bc85990c8e10d4236866f1a9e18d42fd83c32182188a12ec5ff1385062678b818902ee0aac166818904ba05dc0bc85c1044e23243358d9e859b05dc0c4869e855719846cd418998520fd412e817703120aac7e484c107ea3f240bb866b1b860fd421d83cf0b860fa44598489041236fa155c50f0599062612e818905560fd4172872502ee19543358dc485570fd4172872b0e4a1c64033843702ee05e484f8591166e193a0c4c25d02ee0aac17381891b050b9e1fa82e50e4a05dc32e85c8855709741fa82e50e4a10dc17381770cde353c4b083fd01060f0c1d984ed0a12102c6bf8d5d1fce1554297425d84ba0eec12e8177055620446cb42ab84ba05dc78f82ab1b3605dc65f81771e3e17142f68d9c8b8b05dc78f843b121218cc6cc42ab82ee097465f81771e3e0aac2e0c6551b390aae0bb8f1f08761164484855b1b320aac6cf425d9e2e05dc12e8d97197e231212ecf171e3e09740bb8d5702ee0fd47e48db925fa07e42ab85610d6636ea257c66f12c1097678b84af04b9143e33485c0895f05dc78f8f170b750b360fa8d58856706e45b3425d82ee1a7a0f2c25f059a077c017822507564ab411b8247049642640af8e3b23be46820bbc66102ed06261fa82e50cba196415941778caa1714033825d02ee097c02881e5031217820bbc177201605dc2e280a300ce0974257825f00a210ec287804121da3d0404681250fc21bd2319d2e10dd105de2e280a300ce097431983fb00ce171412e843b116611648a6854d0dd205da319c43b1856387a2eac1df255a0e3c175815d01d6123212ec179062e05e4051843b0baa09743198c2907f633cc22c8561160e3d2a319ce0307ea0b9433587251c5909762ea80a30c6630a412e8f3c8c67380c78f8e208bab05e42ea8227119210dc84f85790c661bd61fd88b3185210ec22c866b0a9a1ba47a2463381460fec1e7866b1c0917562ea8c29008217ec0c483fb21da397479c45d582f2089c05181df005e05e421d81891bfa0fd41e7903108b219ac2bc85571c46069c70e87510aea1c222e2c5c50baa19bc80581891dc517868058f848bab0c5c0bc45c7963e3f3a2e2c5d50b8e17542e283fb0cde3b1c00c83b311663b0a2eacc290b8a18cc1fa82e50e4a068633781a08b8b175437a85c50bc1183610d8a0e8bc3062430645c59e3e17141fa88b31e3e19bc33585e11dc116c67ea8397024a16c413946f58dea18ce33786328deb1bd42eac66f0ba91bd61fd8067087617ec33786f5229a3b0237ac66f1e3e378c337866b07fa202c2298f1f196e0fec21d8459079e1d1c2a685570b8611b477083e90ea212242a28b5b1c761bd238ac71522051cd63988b268e5b10dc4f1471784564b7a385c4f318ad1c262fd863e8e0f1d5c46b46f58ace0ac426586d322451bae1158b468d9742bc25986468adb10dc2b6468183362edc433447d88fa191a339c013140516e62ff85b88c6f17f494145e982122cfa28bc2a702f5123e6f783dc868b10d47e842bf8fc2049449e41f3887632020f2cdc11dde0afc7a341799e2e05e40c4c3fb118905e60c481f304be17440bc81e5186235b4330866b1ade268c6b941e58caa05e40c481e503e60fec80586cb008219843358e9d1d420aac8768e9a83e7145c247818902f219cc0bc8409006207cc21a85fb168a019c418866f08da11ec64b8def0dc20d14733451782f218da247c179031219cc0bc900b0bd107963e48d708313) (ReplayFast.packedGroup 6 0xa0c89988a30f8a0c7444f413582ee006412f841f023604d41268453014644cc7d0843b01b309342299133086e0f0c04185fb014a15b431180d90a160e2c035800f1f3110ee07e840b197e0c14590441f8ba224da09ac17701fa107c0208177077e04d45558e92883f4a1470a43518f0e2cca15cc43705721aec395852285930b2433a410f886e188c585851a80330064087804306a2107c0bb900b13ee37ea20fc10f00860d440bb8437078613b426985fb01060dac8058f31221a39021a8c3510876010c00c8177111a0fdc1e785790ada13021a8c43b021e010c00c907302ee107c21b845506a205dc055804308b6070470a445b886e17ec1b5811b103d0d461dc83508877043c021801920e605dc20f843707860e0c276843b08aa03f422d845d886e0f0c275856d0b22165c59b445b88b619b472c445ba3fa493c8084455886e17ec398822b0c5110ee0878043086e0f0c27584e9003241cc0bb841f070615bc68f8f8f0ada19b47bb441f82ee107c4fb8dd2883f05dc21b83c30ade134c2768e93221a38c21a8c9f71c290066087804302ee00640add00b1d7d00660bb83f7008641cc73185fb086e00641b58ed9079e15e42b6871722160ff423b8e350ab2056c276813107863782087c17706a235ec0878f011d7d103e2af86f90a05043e1a881770086426c0878e6286a30d44839804302ee40646ca8c3f1882268c3368db487d332fc2f14337854e0cda1a8c043086e05dc2fd9019015e103c1e4812d081621041b583e91aaa01041a8440f9ad6426c6ca43e99ad630fc62084370bf60f0c26984e909da13ac7c78d610e2e400418280fc83e30c148004189a1da3cc2062c5a308b901160628052808705dc02281891b5a010c76b81f1215a3a420f8d0d31e023cba0c4c04502ee010c76b81891ca2028c86f8e12831305dc02280431dae028c7098041031210d41dc90ed1ed50626022817700863b5c0518e130bf63cbc1fb804102ee43b472e8f6a821f05dc8568d7a808b011408780430312434c0f8840f083e113c1f4441f808217ec0bb83bf23de0ffc6b58aab1ac1103e0f8810f008601140c490d3086a0ee41f4c04102ee0d440bb90ad18ed0d468768dae805700ac74941f1821e010c02285d103e23eb411b8031086a17ec0bb90df0382322422786a323de190c72c83f310620f840cd82de83e3043c0218045031217440208447011a04948768435077200c486981771a3e3a4c0f883f310622d142bc858f20ee10a497b8c7483e310d41dc81771a3e3eb411b80310bf625948f785a90842099c0f881230d2d07c621a83b90bf608a44e9842920f641ac41c8def0b1e29a20c4c435008205dc86f90ed03110706020817721da437c729410f821e05dc0b781c0821f043c0f8804480570a9c0b18c71005605ea0f8c041088e05dc0f8812302de43b486f808d1e623904092844f23163eb411b9021226507c602084470bf605dc0b790ed21be02347988e41024a113c7d691ef046e0fcc3518f370abe175422a8e7883133b641dc8e34821f010c0c4404586a2043c86983e9008a05dc6e990ad1aa901161f48351021e434c0bb804501fa010c2e884350bf6114c0f8824d0786080489984d3014a188c37b82e10a0a11b4035800f231a048c1408ae318ee176c63840a588a609342fd91a9086a1f940418b05087607cc40182d5058602921f4c351021e434c022817701fa028c6e9821f18e20e6e2bc834482eb10d483d410f86a210d402181771bc20f0c269810f1af642b473185990c8e11b428286f7101d043e1a8804302ee05d46f0404580860d442e884350bf605dc02289d3045245dc31381f11c3631a437b89851c2a18445824045808605dc6f08cb306a217440228d7b215a398c115816c808b0d4421a804302ee37841e184d30bf6043c2af83fd0e4e0114311410f80621404236810e872705dc6fd90731ba50d861708b4a86a3010c0c4817702de37ec05181c1a20a36520c4c1771d7e05be1fb9088821f10245a2404393ee010a022c57d008e00c421a83c30106163c022816f0b75010e02183f3021e42bc0bb83ff031235541a88dac821f010c0bb83f7021e081c6a48e78821f05dc02183f71e5e37ec229820719be19b40878f3682eb00c42048345168a11ec022404382ee05d40218189038205d4021818902ee0fa41a8c4350786134c2fd8177040e097c80c8d6b057e07a421a87430af2189c311822d0dee0d6c1a887270a062b643c68db4831305dc0188409068a2d142bc847b0bc2011621a85fb08a60f0c2be91a90c2a1bb48938ef509f1010e0ba817700863a448458f2e808705dc0ba85c5040e17ec0c4804301fa0d8473c81cb072e0114139436182ee107a021c17702ea06242e282070bf61c9c22d8e7919c233740e5816302fa170c0bd82a1008a09cc1cd8042808b097c11b826b0d261fec092911b1e61010e0b1831b20be09cc0fb840f0bf20e3c1c9830307da0d840228043023a0af407d87d288b705dc0ba841fa11648da0c4c5c10cda3a620bac5fb02ee05d421a83170b32188c37b818907d340646d6418982ee191c23684352032355485f83c282eb097c2fd817702ea3cbc7098d151a2e020c229820720321d1c6d6846d005e0f3c2bc85c30312202c37580fd072e06c413982370ff61a4c3218f6b024a048c2ba844302b6))) (q (q (ReplayFast.packedGroup 6 0x2f7c1918bee8a3f2c5c28f89b90ef630222adcdf1209e37aa197c2270b2e065c3878290851b002411380a703860a34509832f0646289c3fc8a148a2f0e3c5228b9e859b295c532832f06462a1c3fc8a6c851b092c899837f0519030e061802c82f72da45c0832916e9043e379831281b34084903831280d717ec4059002808b1a8c45f86cc801300640048e85001201ac00c8da1039e03640f480451e9a043c70380a9104e0ecc7a7844b006e27ac765410f8032020c0874045803200240358da101b23b2c0f481cf02f6381c0548037105201120bdc0191b423b2c8378f23086a0f0c00c8da1042e41bc7918435039e058c87c817b0af20b3423680c707ba0fcc02c42cd89a60b3206cc00900d600646d081cf0bf641bc791843501b203f411486270af243e206cc019041a058c6d081cf0a2d02965288a53063a2952004c01901b202940048e77193a019c33589a31d1d002600c80d900d635a405286091ba2020c02183b31c5e00247444525826204d206cc06b003203642e2806b01b20064052899f1b0e058c29283f3197e11fc2c091ca8a4b267c6c38067187a1494910845907d648ac4d18d928a4b10dc2fd83551abe2e5411b866b0d4636aa080c0af07c1036620388b3014a01ac00c80d903d2149405481cf104e0402292c019010604061d9842881b341bc052843700ce00642fd899f0b6203640808355039e1d148d380031bda06246e441018a4a382a06cc083076603647934057a152015a052c06b0202029400c8d68814b040405280191d0d029600c81010b12040400c80a51ba2110401b855b21d23a222add03b046e1a8c3358e8e814b040400c855b02ea040400c8e7700ce3a2490c80a51d1d156e201855b12123a222add2191d1e156c1e792ed0b7608a47364587841a301a2c0c5790f690f2626d88ba86c30d84384410182020064035856f1b450406080806b0b0e17242c083c9039e07a405783e88b03175403581010b0e114c041855d0cde019c00c85fb19563af4767843521662c142c045d580d604042c381750b9300642e2c66f1af1170e2298645232a1a4a052c55b0149161e2e185870032172483785c48b93019c2ae80a48b8b3c9c90c866b1e59029622980830bf610d485980a50b03134c2c045c382ea161e00c85871b4a48643358daa8b0f13542a780670032161c1f58d928b0f17ec21a80a50b0340243114175880e2422080c06b003216040358175020215be0788aea820300646af8d53088204020bac3eb02ea00642c384350add161e1dc8da50c82382a0bac01902ea16066d186411c1105d600c81750adf37e43208d9282eb10d4484877d0dee18c48bb410f80860ecc723910b1e9d01ae03580191d0a043c0518ecb042e05d47db8f2282eb0064035810f01463b2c74282170bf610d40e5866d0e863d542bc861902e901ae00c810f00d619bc2b7406380c60d122b7c0a31cc10f8650d809a80d70fac087856f0032028c041866f0766019c75e8cab1d9a00c41f08b050aba0fcc035846d10b115be00c810f0ade19bc0518ecf221638ca2b7c3eb021e006433780670146114c75e8cab0d0d11de2a687a88737058c10684590bb243ba101c477142d043e00c810f04063b2c00c8e850b861602101c10f0032161c6e88ddf0396080c0b1856f073605f22c3c589041a17141f585868b8b402c3378c071d9916263378e60885319bc767410f8032097c20f810f1d0a33fc2c0899f08523d347918589209d160607e820b1d09043e12f841f0032043c6e88c61041a0fac6fc8345085215e46388dec821f097c20f8019021e267c2c08c9d1d0e10a44e28e768b7715e47f441c188e60704827458184be107c00c899f041a301c681842907d63c92214c435068a11542148dee821f097c20f80190bf616c42c08e6d0bba19ac7178e8f010a16ec743900b09da15a4392810f1ced16ee00c8c9d06ee0fcc5e58e7700620f845a28a6f1d1116062c080190b620fac60385bb201638fc2ee8ef28b0300642d8801907d6352404283771166171480585808b8b02147ab870b1e49170e0e58163040600643368f550e4e170c21a817d0b123c8a2e1c5fb190d17063378ecc8b7739242ee8f028b6308341088e6c8b1f135484e422d845a1892015c2a70055161e3378ebc8b030ecc793456f87d637e2299c80304cd148e3708ece898310f42208e0a82eb08b40ba445b83be00bc0de891488ab00c4204847b168910ee2fd8643226615d43a980e31f450aee04080bf0059082e0b1820b054e0aea1c9c2a724a61ed21b5c22b22850ae6310836d12d1062618285872001010e21b84ed078500ae59480cc803300642fd82b9031205dc00c802b21a6097c20f8043086e427c5d085790b22165c38c8b3720e237ea0c4c0190bf6062422791a90056097c20f8043086e158c84f83b90236428a0c4c04102ee006401590d3008610dc84f857920e20622015c0190bf600ac15ccdf7008507068098506805700ac02141358ab248fa015c135010a17ec21b84ed07860dac0bb80fd25ee00ac6e98393215a402c6aa402b808205dc876802a826b010c0bb81351c6200642fd81c11b96028c8568d608383111c02081c1127a3eb422784e7024a08dc32185a907e212242c04135808617ec21b813506d6139c227817701fa006497b811b103e0ae4448889b04ee) (ReplayFast.packedGroup 6 0x17e43a984c30f49066600481490456089c00a85fb033240ac4a0818f0c4610543048511095e0bf43d29021015e02e20ccc009029208ac11380150bf60664311856d082a02bc14e41998332002437a8149044e005400c85fb0af216442cc8597033e187c205826f0106114c22e83c32352185437690a709f211a43cb8b8b02120342137c40b0152290c1e7873e8333002437a8149044e17ec0cc8623086a102c057826e84ff02a4137cdd71501066600a883300121bd40a4822b044e1d940b886070b2216642cb819d0c3e066422e83c3214e0a6c057811f04fd066620580a9095e007c81080b88293005400485fb119218948bb8e3d083a1d0c8d481f30e963e3c0cc826f05761e1c0a48797075e0b0c3c541498f0e002400a862522ee10742fd8e3d235207cc3a1874b1f1e09bc15d8597244e23240a485d30f1210e43c5c8030d751e2615d88b7095a1864235476f9e0e1dba3c3c009002a18948bb841d0bf638f48d481f30e861d2c7c7826f057600bc0cc87870f2e1e641d4808105da01dc05580e9004e1d5423184ca81d346a40f982bb005e020403b839f0bd23c1c32182db012a125c07442ed85da38ea15dc02f03c2061c15d80d48f0f002400a85fb1c7a46a431291770e861d2c7c781f3244e23240a485d30f0a129c25687ac8f0b11ac14f8516897b1314369905882930024137802f033200542fd8e3d235218948bb87430e963e3c0f9922705e202ac023807d097a1eb425b84ab01ee052225ec0ab00123e3c17f84bd0962052623580f5053e44940a3814885e300bc03d82f1010118b61e78ebc84df066400a86250bf600245ac840b0dea45dc3a18e3d04de1e5c304832d815e2d4a137c5fb00122d6420586f5033200640578a7514ae09bc76588b31d9d066600480150bf638f48d4862503e6066401781df0c5a0cb41d6845b0c8615d485e432d8012005431291770e8618b481085fb0332077c2bc8b5911920064144863d0e160cb445b86bb82462d5a316c009002a17ec71e91a90332077c017862522ee1d0c3a58f8f03e6107491388c907564af41238517053e18b40ef92bd048e0eac71d929701024b341cf849706ce03a2316c62d0972293a334c3f30c5b38ec36991a08a2f0c6435d4199801200542fd8e3d235218948bb87430e9607cc20e922716b2232437a840b0a2e40840cc855b0f2e0eb4146824d0fca2d9c40182d5028e048c316428d8816029c5a94199801206640c393050336038c92687e50519145e2fd8e3d235245dc20e862500120eac28b8199030e4c140cd80e3078a1f9405386688ef3011c04d88cb010600bc16282d901b6038c0c190588aab3b2c2aa8ece8eeb19b43b9cecb1d7a49ac58c47718bf6188c28f84150c7e06345ad85bd058219f449645239d96148c7664061805a1d5403084cc802b005400c83950cda1d9a0d7c02f05aa0b0c0ec8f07035e41623b7c8030bf61054287476d981a099a3b4c61504ce114c129476783423b2a3afcf5d209e3cb23a4c7491de51d5623386f88e9f495c66d474d984a3d523a1c5fb082a185239fcd9303a23af236cc4b90c8d007e5438a65151229d436c876d003d1bd61f990af197d17262e48a868de70f3c66d45e181522a1c542877b072b0e547aa4015801200642fd90d3044e2e8471e8625086e46a42bc859703e618543af88390d161bcc01781df0ad6158437a85e108b60054321445b8012089c123827d08b500562c885750b7a068c16a8015093a418426545e18bc23d548de8f2c8deb21b449486f506be1c2e7798749079d1bce00490d3197e102c1138625174210dc37987e50ad615840cd8871170e179460946f3997e102c053870a859b0b34379470b8ad6158453f46f981ce127237ac86d12520cb2379c3cf1de51ba662c818c8d6729dc3c48a908ac31acc2b0855917f90bae09e82ea8c630314318883d07fa1e2442a46e18dc21e0c3c48a9a8dc329e43bd8a7a8d9b13bc51246c785ea0daa35dc11d06c51ace43a8ea48d3f02a43b8877913e61e2c54e4675950e29fc3c28a7486a30d4433a469d81520b9a1a8c78d06a119d65a78789165d19264a08aa703da3e8c0da864884db20641368a388cd328c453a814f14090cee08e833b253d145e9568517052119765d88ba3063a2eaa327c02f075e266c8bf4641945603f231ad021031918ce1368a428c6320f4137882c8c33004c92d460992820bd428845bb8b761e243bb8a9c85cb28f41728a4c84070ed409182028653176451040a5865202922c4c89715010a7600486250bf6181c0918a21053a16243b28171031e06444a08b7f0b6209fc41188e68bf31ea43d687531ff10a7614e8067102e30fc6198d148bef11b426545e3a042481c7f145e18bc2307c3c48c028bc31e0c3c0877b1801175e3b48781180917565a08b21064a2c4a271c4e3161e2c6c1908b1089e313c493d45c9950a1d9c54445c582761c32194c32906464772194ca61065229aa257c4af01f916ee53c876f14f916c6161816b0a2206a2173c2e70bca176c54b418d96b6094c32240b981720634190832b14c116262ed8a0c8a232a9c28881ec84ff284c50a8a27142e138c36e827e8a233e8c2884581916e0cba2adc2910512145e12680a6865f2b8c2f28c14851b05142bc811f0012434c053832f14160a3421f81310ab50cb628b8b9f065a)) (q (ReplayFast.packedGroup 6 0x10d4017844f003217ec22d86430aea068c667834b0ebe2bd43bd85e515d103a611386248177002400b80150bf602ec5d080e90272020c00485fb0b22165c06240e9801202ec5d080170bf603a409cc5ed0c5503a600486f5002e00642cc8597081624a42f040bb802e0054227800901d202ec21a840b0012005c00a844f0bf6316409c8625044e08ac1d882f9171104e62fd844f18b246a421a840b00121bd42cb861512521d5c7c78495065a113c12687e510060b5416180f916ce14e426740bb8012005c00a844f017603a62fd8609044e09e40eb90b10c4902ee21a840b00121bd400b8015089e00642fd8c5901761894113822b031a18e42f040bb886a002437a80170b2e24a41464017802a02ec00b40d78eb238ec04090f0802f00242fd80e9029200bc00a844f003246a43118625086a10dc1158139008e494406b8183031e03545478017024601cc2f184e30e9209c206bc019002a00242fd80e90c4610dc3128227027205241ca822b0832107406b81930a3e40845a5863d145e461c29c811f0d7d064e023802f089e21b425684bf098a19cc2a183f500ed035e00a804724a20024312822b0bf6188c20e844f235200bc03e8e3b02d62d6c12781a9005a40848c380d6827300240748625044e17ec311841d002a113c8d48149003204e43ac8193072a06e40ec80730a1e16f4370867d0da906e600c80090bf603a43118625044e0e5400a844f02921074017819f10da06e20c9c02f032607840c180d501020f148784193805e0a6a09cc0090c4a089c00c8771072903a60a480150012094c09c804724a2020c2cb8591005e113c2fd91a90c2a03143ab861f1f1e0aec17280e9013a49d2074c083008e494422785fb235218543ab8f8f057612542c88597018a187c36683b300e203a41cf8463243a1e14517863d0d7503a60418619060203a209cc149002a113c00485fb235218540f987571f1e064c00a80090b22165c00c85fb0272089c30f8203018904e60048015089e17ec8d486150eae3e3c129814900320b9409c8395037302ac3704139a2ee10dc20e844f0bf646a430a87571f1e125436681f3005e0a24148863d00e21aec28b8785252e0a7c25981b90272150a172c86d0972186475d4253802a094c0a4804724a2020c1d980090b2e1644017844f0bf646a430a80c50d9a1d5c30f8f8f057601f471d82c302d642f4016849508c61e12129c0090292005422785fb235218540f987571f1e094c0c9c193057610748bb4253802a113c2fd81f3235200240a4802f04a60a6e055871084a7002400a844f0bf646a430a81f3029200bc1138ba1051210dc123863d1c7643c48d0801d23be1aec45b81a284070b7c1ca4149802a00242fd814901060ecc129840b086a434c2cc862b045602bc10142718242007c5908b4106422caa129c00904e21bd400c8625044e094a138c0090b2e164400a814901061bd400c85fb018a187c0cc8253872a02bc53a8783150d06663f2819b0ab5052600a80090bf60524205843521a6191c2cc909b0d960ee431584bb045602a4090819193fa287c0aa8a168293052400486f5002a113c00c85fb033218941138191031e25042f085b11045066600a844f0bf6052400490af0dea00642bc819323c6066c8bb8643086e178413d86e10ebd052600481490dea1894113827e829300242cb8591002a113c00c85fb235218543ab8f8f033215e400490af0dea00648bb8149086e21b42ad80a90c323aec3af84b50ce90666113861f0ece02a413880c48293002437a80190bc20a2412380d0803f3c0c8448ef2802b00242fd8149044e08ac0cc802f003e188c20a801518b22dfc1dd419f958219cc0d485e902d6143a00ac0150bf6007c3118415235206640a48009033e202c129829b01aa01cc3bc429b802a007c12985d3001206642b68149033e011c017822b044e0a6c14ec123065d0a6e2fd8623082a46a420e880f095a1b3c25f806b0e96062c45b867284a700240cc8015003e15b40a4819f0bf6202c113822b0c4612bc20a91a9005e094c0c1818f01aa005c0918fe309c5094e0cf801f171200240a4822b116e06640238009005e00542fd801f0c4610548d4856d0292202c113822b095e107433981a90bd205ac3848669024640842ea419f82920024113822b002a17ec00f8623095e10540cc819f04a61d4c4b94253802a17ec00f86230292066420a8009044e08ac257819f015646a401786350172063c25e82e6833f002411380ab0bf6067c3a987a90f4a1914261838100fe063c05c419f8012089c05585fb235200bc11586350172063c388418b91ba3ac200fc009033200bc0a480150bf616442cb818b0c3e007c13782530106114c023845d078600b48d4819f0c2909be167837f06f614ca129c0090b320524113822b033206740c984af003e00542c8826f01560a6c675802f0c9e12f40258bb704a6099c81083fb05c90a6e03f8a8714ca266c192837914d909be004802f00320fcc3a780ab00f61c445db837f06f6099a00fc1490c3e00240c585970b22066401780150bf620cc00f808308a6011c22e83c30c2a00b40cfc6ed214e11a427c401f82920024113822b095e067400a81710c0e067c05580b920421ea43d284bf003d067e00a8833029200240c98199005e089c1f980ab00f601fc388804b0092) (q (ReplayFast.packedGroup 6 0x242fd82ab03b2035c115850f053f21fc33e86890e6d035e004826d0556076400c82b7002a017c021844f02da0a7c01781ab01ae01cc1ca85bb0eae23e459d40d780be035c004816d00320adc00a8043089e0a7c055858881af002413682ab03b2078400c82b7002a017c021844f02da0a7c2fd91a907e61d3405580d70b750aae0048019056e005402f8043089e05b4136802f04060e5416f819f845617ec15c819e853f17ec4e789a705820dac170818c84db05b402f8019056e0054004840b053e09b20f6c2c705ae07b214fc00900320adc00a805f00860a4437a829b815e1622148c86d139e269c354836b034a1cdc31083f884db102c37a80a902f6269c2c4416d80be0024113816d03be26fc0d28575031721b45a5416d8086113c2fd91a90012089c00c82b702da09343f2855b036e16fc0ee825682db002402f82270816006437a80ad056e00544d38139814e1622056ccb90349010e00480ad2136002405690af0c8e434c21a8019056e005402189a702da08ac83486e30dce0f0c09c839500e616ea0b6c009015a434c021805f00320adc00a818b062e114c00490d300320adc00a85fb128205b48ba82c70c91062e1a281398c8e11b44d389410a461b2c8ba869f0cde3d52056c019056e005402189a700be00242fd80ad086e427c09c808308a60fbc13683948273017c00480ad086e427c00c82b7002a010c1ca81390a9a1dd209cc395134e04e43368554815b15ac0c5804300320adc00a80ad072a269c136c2911445018602e807300c1062e0218019056e0054056856b134e062a0d5d07f0bf606ac2ba850e82031bd420580a90b1102b6021800903be102c02f8019056e00544d38a3510fe1a3c33e84870ad6204a021c0ad00be006415b8015001217ec136808308a6010c080839505222d6c31f85bd0cfa1a2439b83ef14450a468ba838b07121a4a080c22b0e2e1c6c0d283950ad623e41a8404388a6020c2fd800900320adc00a886d139e1aa40d2867315820b14160836b0c4245d41b6863f0e6e17a4021802f020109b6004805f04da02b400c82b7002a05ec05582e7005e21b44e78ac105fe01da136c0ad00be006415b8015001210d4323826d04e3020c22983c306da142c2ce426d8c8e42bc25c83450d39080e01785fb20fe189c855900f083a32542f4850e82f71bd4205827e815b017c00c82b7002a00242fd8227213e0a2483f90ab201e107412591750c7e156c01785e880bf006415b8015001217ec2c885990b2e186c02f844f018a020c05689a70336190c0da850f03be1bd420586df132d02b62fd8019056e005430d80090b22165c02f80c50046020c008861d034621b405680ab0c6102b60048019056e0054008861d0bf6186c2c8859700be031401181a310da113c30a875723523e3c01085990af202b45e88736815b267c1ac88e50ebd017e00c82b7002a186c004861d0b3215e402f8149015a269c0cb820304da02ac0bd8839014a12ba136c197134e18742cc874d0e9202ac05288390b75080e0568019056e00544d3861b0292017c10142538dde1974257414b8bf645d405d84250c2903a666d92570de502ee15d8f8e815b006415b80150c36052402f80090bf602ec07483f3015a07cc21282030c3a165c2cc8579015605ec1e3826d07fa15543b940ad80320adc00a80090b2e187402f85fb0176186c0a48203029602b20bdc0ab0b7605ea101c7310ad6062e2b08395027302ac35940e98bf6006415b801500be02ec056813901d2006415b80150e62186c0a480090c3a165c0a5d175029504e62b583950272288a0a5c4391006144a056c019056e005430d814900be02b44a0819b22ea26ec13340ad8012166420586f500320adc00a861b0292017c2fd80bb015a2d4a0a4c5fb08a60f0c2848614827345d4074c2cf01a102ee4e7887105860b048ba876880bf006415b8015001218742cc85790bf602ec05181df05120a44125824722ea200c30a8421084a03a41f9805f00e205243fc813903161c640c7814b0a2a2d5a0c7ccff1166341a0a5c59113863e3c85184cb092e119c0a587ea831715ac511817b879e3cb209cc599002218742cb8579056e1b0c43681390e32048c515870a8293006415b80150c3a002405d81df05220a2412582470bf645d430a842101d2017c2cc83f3084a00442cb8579133e1c6c2b586f30272288c3af413990da12e42568619031503a630e81df0146004415b863b1c7643c400e81a310da034205dc019056e005400486f50b32102c05d89a703361f94053806a8177006415b80150c3a156a035ca850b962a0a00bc65d02f6173c5f9832317c5005600485fb002a113c00b80bb0ea2316430a86eb01d206342b3806a817700242fd80bb02922e8409c8016817700240a48ba10176005c00a818f008e0aac92882c7076d063e0048149002e00542278ba10bf618a41158b010a5d052605d8017002a00240a480e9031e06e6023925103270ed436383b6831f002400a844f002e02ec017841d029203a42fd8c590c4a2d941158b85033d052621b841d001202ec0178017002a113c2fd85910b2e1d0c30f86c50eb21d5c7c782bb0292279c3b78619008e17a41da83b70c860bac17b831900ee0d9404a833a8293002420e80150e861d6436280bb0eae3e3c15d80170b2e24a430f8579086e) (ReplayFast.packedGroup 6 0x2caa02fc05f1e4642247a6405f8b821df48448f2680bb1bd40bd86d904fd010e2e08f4c803f164421c85bc802317ec0108019056e005430e80090b32005c3898727003e065c008808308a6202c8d487f901761bd420582528023007c0cd8009032e008400c82b7002a18742cc8579002e1c4c39380e90e16004401181d90086109405d875304ce0e0405580a4808717ec28740238b321bd4054806a80231c4c7c7819b032e061c2fd825b002218743cd878f0c2a099c21281b5104602ec1c080a500de017403983490eaa118c264401f8bf6008400c82b7002a186c30e80090b22005c389871f0e4e1c9400f80230106114c40583c3008e46a43fc90a71f1e12bc08f8469073e28aa011c02100320adc00a861d001216642bc80170e261c9c0748f8f0046010c37780ab1269010e30d80110c3a17ec3c784b9095a1b4c30a842108d6009c2bb402380320adc00a802100121c9c008861d015a006415b80150042005c393801f0c3a008c02182cf10061bbc5b485cf1779010e30e88b70ff2094a011c019056e005401080090b32005c2bc872701d2187401180ab05e1008e16788030dde305a00fc5fb0042002400c82b7002a004430e85990af2005c393840b003e114c056878f0c29007e20586f50152052c319862c802f00241138019056e0054010871f0e4e005c3c983ad003e41fc899827919a5007e010801700320adc00a87930fe2002411390d30e4e17ec008825b01ae031405683f3031e008400c82b7002a1e4c06b861b001200441d683a5044e116c13385750aed005e004822721a6006415b801500421c4c39387250bf6005c84f907f083a03648d480231016028c12687e50dea156c0db81dd16ce10ec7c1801e804700842fd8009044e005c83f91a91f16434c00c82b7002a1c9c02186a30ea22ed431f8575137e1bd4205802304f64c142c4879b2575010e0108009044e005c83f8019056e005439387250086077c4df857506c1010e0108009044e005c83f8019056e005439390d30dea102c01180430271007e0ca81211456007a021c5fb00320adc00a80210e4e002438980d9044e1c943cd878f226609ec52b8a6d14ea29fc18f843f01fa153c7814023834a22dc5c440178012089c00b80a30331005e0048019056e00540088579044e434c01087130e4e1c942fd802303be0a2412582470ff2200c074870b1f1e005c35d878f0972185421084250f11005e40180d1116e19a400b40238012006415b80150af2089c86980210e4e1bd42058023032e066c94e80a70599008e00482270ab5008600c82b7002a002401084350c8e09c4004802121360064004802100860adc00a90d30b3a05e434486e3160216f43b6402180320adc00a80430012008c398802100be0ed2010c019056e00540118731086e010c004807702da0ecc010844f00320adc00a8719001217ec2c891a9182101de00c82b7002a008c39884370086002403b816da13e0ed20a5c6f5081602a452b40c5881602b606882c302d642f2011c04300320adc00a80090046020c02f80ad018a06e40048019056e00540118083015a0314021805f08a61fc42fd814988160522056c00900320adc00a80430046017c05684530bf631640c941498c122e22056c61b0291017e22980830bf6089c1268c592352317c1458645050a45d406281a48047010c00c82b7002a002402f80ad029600bc0d5816d0356113c01785fb18b2080c5b2819f004606a20d5c44f0bf618741378615018a1d5c01187c323be0eda0a5c019015a017c22782b7002a010c3f880090bf61bd420580a9150a21040628a810bbe182452140c58bf616442cb861b018902b602f844f0086006415b8015001217ec1138c59235202b401781df08b6317c3218575034502b602f8019056e005402187f100121bd420580ad17120a142c440ad8bf616442cb861b018a265c2f285cb11d2066c4c9405f80320adc00a80090086017c056802f00ee052c0b6c1d905ea05b41158a9f170a0dfc14f826682db17ec0d5907f069a31641d8414b80ee002400c82b7002a010c02f80ad005e1fc4101822b16022d2c17785bd0d1225a203bc01900120adc00a804300be02b42bc826f01d201dc17a814b0e360ec203bc019056e0054021826f22ea017c2bc80e90c3a0024056802f05da02ac0d78077100606f413340ad8fe20adc37a840b01522a140358a810bbe0fa417a8aa712823e8c8e4406b881601ac0cd8b5280bf010c00c82b7002a00242fd822700be077c056907f034a316462f40ad8012077c01782270086006415b801504de45d462f81a30aea099c22d8cdb24ae063a02fc009044e010c00c82b7002a17ec205805f20fe02b462c8279254d017e0218019056e0054137917500be035e0cd827904cd017e00c82b7002a010c00486f50fe20a32021c04300320adc00a800900be10d406b808307f20ecc2ce40d780be002484d800900be010c2278019056e005486985fb0b3a1a243718bf50319017e021805f00320adc00a800901ae10dc1d9909f0c220e5206bc04300be006415b8015001209b401780d701060a440b681d903c2011c9288291010600bc22785fb235203548918257151e01cc51a857510fe18f4073867d0d12152c39b822b1f1505b62278b4b05de15d40d3822b0571035e136816d0086113c00c82b7002a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cca082c0b301ce047c330810f1d7e402c7658d7b007a0412087c661021d04861ff9190823f02cc073866103ea37844468eca821f25846608ed6816702cc8dc866f01ce198c0fa8e170262112c81b8e16816719bc0738663021e047c7a88e950166402c7b640b38396447423686e509aa154c28187d10db6085c88e86a11a4a34840be818102c20594237813301660a9208fcf51203236c2087c663021e3d4480c811e821f198c0738f7b1ea240646d8810f111a385a087c4091ea2110c7b6855309aa00cc6238d270a0211b43e88f0d07be17ac20a810f088a3de2087c409008e020c01985c31016043c1278e3b20a20aec03e411fa01636c2089c67f17b9043e3a58614820b03c4866805307e63fbc15f410386ba1902080c0f10391039e07381730cde039a074c21d039645b2073c8d31db1038e39d85a70b360f9205dc765001202b4004876501c61edc33580d10176194c2ac873101fa1bdc12f85d100120e640738201044e0cdc74b40e7801234ac39880fd0e56039c74b821f178a1fc45d940e7886a166423e90c68177194c00480e30cd63dbc05d84d5001240247b740e38ca600243358d2b01a2097c2e880e308fe10d45d3921a81c719ac0048f6f017613540718229018a03f2071c0d1086a1d9400488070c4a01942cc859512520dd45e240d988aa37bc1a2406580ca2f5c60140d181b2034400480e31eea196c76c40d981a2038c79880d9087e00247ba80e71e023d3a073cdaf01460f3470a40df8422040a06cc0d101c600247ba8f311a3e036490f80df1ca6039c0518e15089a049c86d40e78af2483c1e740df84be107c11480de81c70344004865902ee3d8206cc7650ac203443358f311ed6036421f84731671036611481c081a3036400480d081bf10dc398872d0232335431288430d6e432206cc0090cd6036406f80fd0ca60e642ac85251c32028c5578db281bf194c6fb85fd0bfe097c20f80091a56270c396910b1cad036606c866b0ca600242ac858f1edd036633580091e5e1d942b584d51e6a11243a085590eca17d428187830826275c945896e81af2b741bd901a81a73ecc24940d18eca02b2062c7010a0502b60d080ac817f044408983410c3102ee7b785511ee9005640c8b91002902b6329866d1db902ae0878fe3010a0cfa054c7610eb60b0433d892c814b159c940407988a6094434c407789b2103a03ac44f0e0d01ae2b4854680cb1e0c2eb406189d61c5202ec43714e100661658018808b180c2784043886e14b2011c40901a5004627780108043164431b401f859e16fa00cc2d515f5005e2608f4f0896381a00ac26914bd004605f849a8013006415b80090bf60054010801700221e4c00f80330b32008c229863f062e15d430492928047002400f8599068a004400c82b7002a0084004801f002e1e4c2cc87f10d3a0bd455389410f7a3e8c133401f803e008400c82b7002a00443c980170e4e00242fd84531016185431f8575004600bc58183ae8047008400c82b7002a00443c985fb08a618543f880170291007e004801900420adc00a8725002e00443f8879f003e17ec080802f0f261c7c01182f50dd21ef4212844f20fe099c03b818310fe1a3c37c89b100e60194295832706fa3f4a011c019002e0adc00a80110fe201aa00fc01900120adc00a80210e4e005c00887f10f26008c137861d0e3e0ebc00f82c30a25004600880a9068a00840228fdf015200842fd804308a646a4004805d03b2006415b880b1c7603540238083002a1c9c00880170dde0114017871f0e4a12bc030807301361de409b80e301be3e2c08f818510a101860418079146a15d40304043804201147ef8019056e005401080090022005c022805d0152010c392872703c202ac056858900ea12cc8be812323a5010e00c82b7002a008439280170e4e12bc0218077008a1eac81080a900424a9402e800903c2006415b80450f561d4c04080d50022076401780150e4e38ec052807322fa02ea052cbbb099e28d407085e8808b002402e80a903b200bc00b8019056e0054010871f0e4a17ec361879b0f1e0c5c022808308a6202c02391330c7e035471d85e90aea02fc07380e3090e13240398bf0808b002400c82b7002a008439380a900ba1e3c3cd81d9005e17ec00b80c5089e1a8c022818d0c7e08dc1c3857509e6218c21680350149031600c82b70042005439380170f1e1e6c39280c500ee02ac0918a291432287c29484ad1439031600c82b7002a0084392801700221c9c05580ac8177154c5d240ad82460ca2054c05d0bf600240108011002e006415b80150e261c9c39281ed015202ec323846d0d9641dc3d592830ea218f429180af015902ee02e801700320adc01080150012004405486f508160a6a056c123142e09ac50840a992822a9c3c782fd10463e8c0da826680bb004402e802100320adc00a87270e4a0a72035c0ab05cd01760088019056e00540108727001217ec3c7805d005e01ac229863f0aea22dc0d440a58dde12bc05291c3020a3722052cb951c8d01ae00c80090042004415b80150e4e0174017806b067a22dc560407788523d3a035c0170155017e54685d91731017600c82b7002a00843c7879b0bf6002400880170e4e1c9437b86f500ba114c405863f0ff215d425788b7035200cc205805f149204845908b13063a) (ReplayFast.packedGroup 6 0x87487880eb0be243dc0ab83210c25103e331820284cb113c13244078cbe06f2201c2211a9110060eb8663066d0fee8dc831e87f3160c82743f58cce02ca1f5c65f05d908268ab919282ab0214276833e825304a45508ac902aa2b320a1c9f70651039610487e101ca05b40a1436d86da038a1f4c8ef022d0f365fb82b6835b09e486f8252829b2b3c0a681ac8797197c0ec43b3824e0eca1e4c32921be09ea1e3c3cd01f90f16092830314b90f0e78e81c88777114c20b40e38066038a015c21f0055035e13e80d68177149c05d4019858600621dcc4f516ed0626108818884af114412b414b886a052a1dbc21f0d6a1ec42728132876704c41374103870a2972008c01102050ec600891fe8477004411d41d5802207521bac01106e90e7e00892f687370044692439580223de21c3c01118810dfe0088c8886fb004469343778022345a07ec01101f90dce0088d1c86cb004468c4361802233f21aec01118cd0d460088d20869b004467c434b802234ca1a0c0111a550cf60088d1e867700446344337802236c2196c0111d290ca60088f50864f00447b9432380223dea18fc0111d7d0c660088edc8627004476b4301802232c217bc01119590bc60088cb285df00447b642ed80223dc2173c0111ed50b960088f7685c300446d742df8022365216bc01119b90b360088ce08597004479942bf80223c8a15dc0111e5d0ae60088f30856f004479b42ab802237ea152c0111e690a7e0088f74853700446d9429180223dba146c0111ef90a2e0088ed8850b0044720427f8022372a13dc0111ca909e60088e5684e30044718426f8022394a136c0111ca109ae0088e5884d300446b042618022391a12ec0111c69094e0088f52849700447a742478022368210ec0111d09085e0088f4c8407004476541ed802233fa0f1c0111ea907860088dac83b300446da41d7802235ea0e5c0111cf107260088e928383004473141bd80223a620dcc0111ad506de0088e90835f004474b41ab802232820cac0111c31064e0088e14831f00446e941858022384a0c1c01118c505de0088e0682cb00446aa40ff8022385a033c0111c35017e6f080118caa03fc004805f0022028c0bb81aa80bf195403380ff0012181c02f8e030306388478f81648307195402f806701fe002470184011166389c712818280cf19bc0bb8655030a03fc033800900be3cac769840106ee089c7ad8437032a064a0c6c5791de106160c2865502ee03fc00483eb1d19061632a817701fe002402f8f2a829304648c540b9916e02e207fc66f030a00440a4853101fd05d615380cf01920f2c00387b48293017c0a4417381ce1c8c3d4416d8496007c94e40a58b66046409e80a52491017e330805f02da00240bb926880bf05b400480110146198402f81771c19017e00881750cc214340b6805f081200440ef81770012342c051866b1ece10c411b824b048e470c71d803521e1017e0ba801103be05cc2ae84fb06ee0fcc2e685e70246017c1308ae515c2164c261868082eb19840b6800902ee3a2c2c3817382ee00440b686610012402c7ac402380461b520b6c011201605dc008816d014619540d5416d831a19540c7860702da05dc2ae817502e63a320bac44102e906ae3378ed283430364343871b08ad067e1d392d482f71d9405940118cc200440bd81771b4d05ee004817b002319bc0084199825a3f220cbc0d107f906563928afd0ad218a49138c7f0a3615c412e4187849a162c2b240118022100c0bcc8d5079d04e60eb8a8a802300440c38138802300440bc41598af2390a052c30310d1004609c800902ee150409c8195049a05dc00480a5083e19847ac843308fe00447af843d0aae03c40ac8459024a0fcc5208f98802310cc12684530ac6139c4b68011023604f48c3880901550046219808309ce114c2b188cd11b618044b6847f12a6093438e830906a60d6c008801300360f94928911f260a0a220cac1770272002433286611c1904e60ca865502710656052841f031a05dc0c786551a1e268c0c9c66b1ed1063e0bb865503c506360bb8bda830719ac71640a5814a060c0c3c009030b05dc3308ed0830702940bb86551da505f621a85ff20f2123a052c0a502f305ec0bb817882f705dc32a8da882f300243308da682eb122c857417388820e6a0a5c9d325d2165486440a58caa0292055c3130de202aa052c0a5029605dc2ae81e302ee101c42c846d0c8e15bc74640a5829605cc330855d02ee00240ba8f5f1a16093420f81791c96136c8a9846d02fa2fec0628f670ff6106c215860302f602945d4417d801205dc0ba8f5f02f2392c91a86f702ee002433583731ecd05ee0bb8009049a05d47af81791c963a2c20381cf0e8a27fc1e44179827a114c12680a1006a101c86641738cc219940b6c17702cb383c0048e0c82c30e1408b415b9596462c060861921560c3c790414b8caa04e4004814982ee150209cc1771e5504ce15380c8823f10cc7c08abe81cf10ac0528fea816702cc073810f9db605dc7684105a0ae184a073c661020a02cc1fe80e7023e35ec057810f0e5204cc75f843301e2442c71a81190ed6499425b89fc826707d443c8de0821f039c059810e823f047c087815b03ea37844c58e3502321ca48df846d07a2182c513411f99763afc805810f9dae135476583bf0886)) (q (ReplayFast.packedGroup 6 0x94c1df844700823eb449e8237024a085400681af03be197c218828c8057005c20480fd19820a7c0d6807704a5004e0ad801301fa05148058433002e04ac325829b035e00dc015412ba016005c7f783f322d204aa0a2c15b002e0512009c15b002e004c0a2c939052104be23d82868027402c00b812f010e402c00b803701e2433443c897907e605a40a2801282d3192c13c415b85de402c19b9105065100ae0e7821f054e3f14015818107e61ec20a9c473209e0634066414d87860a7a0a1c39503f20ca2097c3370257192c14d410b81460a6c0fc8246820b0a7c0fc824a81cb3c7410e40d388a2296205bcf1d04e1029e04182b28017081c22484d5216e002c7dc408d8be20412006c1630e6600343529192807f197c0f14017801202341948663011a005c053803f04ba049c05b40a781ca402c00b808d0256085a046c017007e002486f827b052a097200bc03f0012029c4fb803f0082111c00b84f30012043c04681251186197c1fe40a78406198c19440458cc60bba01fc017007e029c07e80450256005c01f800921be034c13d404580120f2411180450bba0982022c0e5008a113c86f826d04d2158c27391f8814f00fc00b8009014e042c58a827a8217005c01f80a7021604ae58a82608217005c01f80d3927a049486f8fad046e08e432f826a814f034c053893d04c202de4c0840d016d034e072825f0ba2113c092812706fe09b4219856309ce11fc4a987e10a861cbc13584950c22314a053c0e5008b402c10b90df04d900fe00480d30652005c01f80fd028613ec111812b002e011436485a5069501160a180e5002e00fc07e82230e0a011427d80870246029c042800904be174422781c3144e1ce4085823308360db2069c017008a00fc07e814309f613cc004844701a60cdc820812514ba230c181832307321c04108833281a7021c00b8045014e00fc07e814309f613cc0048705127a049446187390246289a022c0e5002e00fc07e814309f6002412f85d1008a0ca40f6822301a6106c08581e30257076c1e29240808b03942048017007e03f40a1800904be174403b837d01a6106c08583230e02011203bc4fb04461c1449e812514ba0c0c1998153029900fe0a18017001200fc03b8337006e43341ff832880ef01dc0f680e504be1744097803f0cbe04aa097c5670ea20eac0b9810a82570f340ec40b7a082091a03bc4f30082111c0468125118600fc03b865f07fe076203bd0cd079500fe27980e50012097c2e8803102b60df419480d3077e111c020841b011a042c092812f02563eb41918237047a157c03b803f08da11ec1ed850105d210441969151041a058c35e403f80120ca41df835107360df440d82870af200fc196915121f208340b1817f039a02dc15487cd0cee16b40b4415b81ca097c2e8815b03da034c10a841b0216078c2af86fd20b61464516415b89e6113c223804102b643cc468415b81ca097c2e880d30836042c018844f1f5a08dc0b6846d08f60f6c82d821505d206f42c2815a85d3077c112813900ea310a0b6c0e504be17442238041011a04947d6823701a6106c085844f10360a1c2bc803f042a056e2f886130dfa47bc20181bc8287039400b825f0ba2050c0ad84f3089e0394219856308fe254c466828706d21ac48e583f31d4645a4123415b879a07820a2c4f30ac604644b6414381ca005c004825f0ba2402c177837701a6106c1f5810b82da1692069c409006202141aa83df0b4639ba022c4fb024603f439c8a27127a0e640928b3514ba2b2c1bc897d1646123201fc25f0ba2077c2c9822502b6414403a830f008a0d647834017802e00fc1e682e080270c9c219847f1fde0f7c0e4801304420edc07e8119237e1dac3979155106a070a01fc0170262112c87690410082091a00bc0e5201610240188017076600fc137919705cd00fe0438145023a0ecc44580e5007e447423683df082a050a01fd04304d9005e20780e5201600fc00483270812092c49e8fad024a08dc00b812301fa088c3828069082a106420d86970c89005e1258fad046e24f40928041077e005c8cf8009064e0394069846d20b60b940858041077e0024193833d01ca102414a82150516079436081c881a70efc004832706ca0dcc204803110360f7c2bc84150836085439985f109ae136430986430e0616a41f88169092100fe004803f111a0ca201fc88d223a154c26a813108960d841a690ed08ea11bc2818005007e1bec56882e90bde034a207c0e520160b9c8768041042d0fe600482ca82872b442f5814282db12640b64017810e111c00b40e5801203941e6c0f1006e099686685e700a506c62f882150c261e0435340e581ca0b7c07283370cc603940438247185e075a0b6c751089e19145ad92cd1fb61b4c7ef40e581ca0afc020844721da437c04682b9050a049427988c30799050e22581310aa61354539913a81cb03940d8816d028506c60438471175e05b687083f9042d0396072816d06522ebc02083c921da13b4132832682db438420741438286043a072c08708e22ebc92b83f304be107c20b84e7083a160c1e8846d0cbe078c07291bf258a05b404280fd093215941118f97083606c43fd825b148e09dc5b5441d810e30ba20bc08721c2092c2c190ed131604c41e88003006a0984236865f03c646fc07e82230f6a) (q (ReplayFast.packedGroup 6 0x15f403e802b008e3e64127870d001238ec33c86850b3d016e01580471f32093c229809b0012028c0378073212e016c05987650095016e266803107be106c1f1802b08a6134429a86148047008c16a82c50056028c02380f503ce219a011c02b0afa011c05180830c8e102407a886700b6132426680230eca159c059405b81ba038416c82d1058a00c41f183492341012e0568009009319b432f810e80570034015805f0092198c07f4049801a00240ca802b0cae017a015c00d06760d740c182b5009203fc0048195009600c421a80d9068a11548058409062e1b5c2bc818507be063c236839301fa052c033855f0bea08340b19153005605fc0fe905f0a020aa411f84e080970034155804b031e016c845404b801a012407f822703be002419d82b500962c1c03889bf034a16840c54071801a0aac2bc83cf001a016c155404b801a0aac0c28bd5001a0614155804b009203fc11381df001226fc0d285a1042203f41b582af25d224b40988b930e8d012e006804b0af20f3c02dc3f702ed012e006804901fe089c0ef8009032a0cec15a89bf034a168409581851a7221b440a81770b5e0b8c5b64049801a064c0c781df042a01242bc804b201e2b0411288b70b060aac805840908c9012e00680710326063c10a80490af217c40ef804b004e057c0fe830300b643ac067827f0542069411280fd064a0c7403d818509da276a03dc4fb0a0a048c89a4071801a0854024857908da045440d82aa80b700340c9818f005e077c30380eb031a01f2025c00d0326063c10a80490af200bc0ef89bf0352089415080fd009600b4042827f016a0c145e483310191012e0068215009215e40c9818f005e077c0588c3b019a03ac02d807d030a10240984049801a064c0c785f106760ad4309804b00ce1bfc37e864d0f061e0407e8185032a012402d815c809308940ef801d0092067c8ef92cd2559012e00685f10c26068407680fd030a012c013815f003a06240fe827f06060c848aa87eb024a055c02dc00d0326063c30380eb00e243c2025c00d0326063c2f88613034203b40c286f7005e077c30380f3009606a403d805b02ce1aac80582ab12663f241e885cd0bce031c5bc407b801a064c0c7802f03be181c19d82b5074a0eb4141808100f601c61f984710301016e07e86f70be2016c03881fd000e03241958ac302ba408423b407186420c9455e405b801a064c0c7802f03be01c40588007016a426413f8237010a0a3c02d802c80e3003407e86f70326063c2f881df01920c9419581fb046e0a3c038815d0a9a1ea48108b7b0bce2faa025c00d0326063c2f886130dee06840c280ed01e603f401781df06760ad4150819d116e02240b380c91876001c01681fd2132012c0248321046e3f6c562805b051d059e00680eb201615a415587ad1f920fcc5e740f3805e077c4df81a30d7222dc387927681db00340c287650dee064c0c785f1005e077c1ae81830636089421883ab046e42640fd800702be059c18186dd03460d8c15081190192033413f80ed01e61a8418382bd24bd068600685f10c26413c38282ab01fa00340c9818f067610240f2864b0329064e00681930556100c7e44193801a064c8058184832706840b886070d1a17c400685850442184c37d87030c96065432f806704be0d740c18163041e42648c981c70b9e08dc1b8824307821fec3dd8193223a11bc3e541a1801a181c0c6c3f308e210241554181a0160aaa095c473222e1d1a07dc12b05210296006820d0bea017c023872d08da0c6c07d80a5030211fc18f418185ee0ef41e8857f0b1a080c180828b02c608348808d91088a137c11f84dc82e7465c130416d84f207e413041698c960a7a0a9c00902a505260a48337028b002414d8145001a00240858164829307840a482e10be21f44123415b8ca20cda0a4c00d02ca052408581d70292054e32b829a813b02741268fa512361fea0a4c149001210020a4c00d00120cdc0b28149184e0f2a0a4c00d02ca002419b824d070e06cc0a483cb07561fec7ef86cf01cd05260f0826909b607c407e41458cae075a098c00d08e60aaa095c657062600340f080a30309049e325829081970b6416380f90561005e36880168123196c0de408f870a462a043c0f1019501de1bd83890f51010e24b83b880830854087401780864322009c4ed1659003600987ed0019004e00b800d13ee094a006c017002600341528319006e0a441a0841f010e01040928127026209e414f856304a617cc617907312ca47643a38437008606bc2d4848908da008427e8545200a254a020c017002624f412940378be64222009c0370026021c82a83c70082080c11d8fac808308a422683cd048217d47d7913b0122023c123821d0496049409380030002077c13081ff02a60c0c0a48216806f00341208fad057d004e49c8012805716ac1e0400d8056003401b8041062e42bc1f992cb048d010603b8041006e415410e4077a07a00de015800d002e13dc1a0829b068a0c5c2048031201603642bc81af168a0a442368b15223a0e4c13c829f01fa1a1c77a830f0342094c29f83bf00821abc08b402b806e003400b903f01e243341f990af00a6073c0d7400d801a004e00b839504823eb4194400d802624e400b800d079a0a6a006c017162a09e40068319052a094a006c02b002e) (ReplayFast.packedGroup 6 0x184392822c804b082c0188025042200ac18d8123005e001c298800900d3021407d402f8056028c18d83171f510096108802b041600c41c1801108da028c01282f106264474145820316720ff42b3816f000e0c5c2048483021e192c382831900d21d4407383ba804b0c6c0158123041600c4017807d004a00ac051831b072e2bc41da8765062e02ca03ec07d062e00ac051831b046101f6015820b004900be1cb831b0246082c018807f005e0044236802b008e028c5788883012201f40d283f307b21d1c003407f8056082c018831b004a028c18b823080630044236802b0106028c18d81ab04ea07040db839700fe048c10d911d0392114404c8031081211ec03e8af100c608d203ec451008e028c048807d172e02b44cd409188a2071417a827301220eba04cc02b01460704012c0070a620024012407f8056028c0e08397036e09d40d5831b0246285c306802b014602644cd8b7f173601fc5c680068127020c29b4091846e02b2044c0f102ea43340008132810b04ac003407b88da01ce26d89810a02054487540559866001a00bc473000f005c152807b000e081c044831e800f01cc16f8017054a0154236807b010e1f740588007050a021415d911d057213cc09e92ef022d021603982df01e201542368087019e1f7414280070162005c15284ed010a03f46c8808b86060fa2042c11925de4552039c07b01460c7c042801787f201cc00b807a80e70fe402a846d05be024c039821501161f74142408b88da046404380b1000e0822039c2bb01160a141fc800900e6072c02a846d223a454c15c8901056e02441fd408b85760fe402a846d223a0ae4045905b056d024e05a80fd07f2084c16f862f0126031e65f90cc816f0934229918d013e2fa4026813b152902d616f83f901fa084c03d845300120c7c0578231072e2954457899b01e22802039c17102c602d418f807301d20fe205ac05500f6028c16f80f108da021c00090d6815b050405040ab8c0e0fd202ac05501020c7a04ac5f51ec9015602a808900f501561528055042a0fe202ac01105be03c400882df012601540088cbe81270a941fc807b049a097c16682d7000600d4000803b00723e6409280f102ae26ac16e800d2131024603d864b054a09343fd809d1f4a18040458285012203f4112887f2579024603d845300e2352c04987e10575022e613807a811307e415f40858cae0a92040c01105be03c415f803d00a600440e882de801b0034890407b801a0aaa01bc00d02ed004e0068164802300ac00980090a62004416580178146198c18f40138056028c0098017063200dc01580a300220c7c29883bd0bea0a2c224841309a62cb40cb4017806e00ac00880a300260c7c298843705e2107c041845109ce2d0c00b833e80e32e5488a80de802700ac32b80a30026012c146406781a20a32030cf1d0121004e008802b0146019c01b8013002200ac051806100cf14c464182ca80c300dc2b48011086e2d0c596842700c2019c038807383963c74152407180de36240d7406f8bea02dc7b283c280cf00dc274842b040e00ac1c1811b04561c5c7c786c905b20b4c362833d028e2d7202dcb8312a5009e015804701460c7c18c820d0bea31e4880828b046e11440508203024a1fd40134037805600440518037063e014407d816f040500de32b8011054a014401b80fa804b014407d831b0cae0a940d7802504f2016c925829e80b713dc1a0805101f600ac051804708a204f42d98a5d1e12048c1c0902101aa422456580ab07e601c424640258056037c5ca9285024a08dc517829e8047166c1ea860e80231024015805b08a600443238023201615f401880a3008e0f7c1f1841b0b36164c8d48c5503e6009406a8f9910ce03dc033892d0116148426340678eca096c05940258afa011c128824f01aa009202dc0110c8e016c02fc02b01460c64331839480b700ac05180110c8e00a632b8066804f00ac051828b027a0972008c02b0062016c008881b081215e41ef8b45082a106c01480270c8900a601580a300be00a418c80678c96043a02fc32d0c9606ba014c2191e3a0e52013c047014602541278fb48023016c362802b0afa00c440d840907be2d1420a84ff002201bc08980270a7240ca013c03108122d14011900b0052127426440118056016c36280a3081215f401883df082a13fc04a8b45045e106440d838b0046402c02388671c7603dc7ff8011028e009c01484c702f6022a014c02b014605ec2b540278056028c5af822f0716413434d87cf00520d9c01380fd02462142008c38b0056028c09e85390a7a221c08e84c70f9e004202dc02b0062011c02d881b081215e41ef8b45082a1064050805f00ce06d443380730a8612c407740738056016c018840907be017c02384150142206c2bc8b4500ce06d44338071059e159c635875c80e3106420a88ed1465019e01580a3082a011c0508b5f045e10649468255071228cc2a584a90ace12ac43381c500e2019c5dc8ab9029e2d82038d0f90379019e5af822f1525017e01580470062028c805805b08120f7c20a80a101362d145af822f00ce0b3c059876501ae1d8402f40678056011c01880a32016016c20483df082a02845a28b5f045e4a3412a838900bf00ac05180b30eca15ac2b08bc70eee2eca02dc81b081200ac023803100b6)))) (q (q (ReplayFast.packedGroup 6 0x1c0493f4041808200da023c205018a0c8a01dc1f903c500e609382ee8047192c191401382d20c9a001c037004615a40518003000e11fc0658047002202ac01b807b0022008c2768003000e15a423f80b50e421ca4023825f083e114c6139183073e17ac7f584fd0912004c194811f061600cc10e40138dee00f4009808d064d000e0238023016a1ca437b8002801b026432590e104a5000e07e801109da3e7c202906f079e0cb42bc839b06a2004412f80f1219a01640018001007600e40e281d3135630ec150808b034a08040fb83331b22003205ac02309da02140038011080a05e2042c47f0866440a023c02309da097c20f8b2d00d611b423f8579005b0f440034023805a008c17780090191008e0118084808700dc09b924c805b008c0088f9f000d008e01b80b5184e010c011802d00220ffc185821c804700dc05a80430046309c008804705ce085c02bc3ff08863f2a023c037184e004405b8057220a011a05bc46d223a017e882824a80af00dc019824d0a920f7c2bc841b159e407c07e819b0861010e01b807b004602d4613824d0012114c052825f083e00441778327223a11b4021832d006615241ef841b203e19143a59051018204244014043a15a0ca2011c037016a309c004801107e6008c016832d004b073c012402d806e004401681cf039206dc10e87d1007a110c1f685eb053100b60088fbb043a161402b40259f760ca2011c037016a017c1268453014a097c20f8023004a00b41d681dd051100b601b8f8316cd009601b807b00660934229825f083e0b0c027813902d62d9c01683d50b36043418a4023806e01ec05a80a504be107c05b803300be0934229822505020094161804f02d62d9c0168107021a030401185810351009601b80b5014a097c20f80b705020894019805f0012033c80f841b0c06180407190771752010c1dc82db094e0092067c8030aea06a445b829c80bf00dc167880b00be4a7205ac0ad014a0a8c05a8037020a0324002c011000a094c066d0ad035d001601b801103f208742fa81cf21f20d5c0029056819300dc14881f9042d02d601b825f083e1144279812f0ace2334056814b00cd02b600880ab8132192c8828252814b00dc0f681f905260d0204cc143006d024617d82fd0995020e1ff8fbb0bb62b3a03fc0d3006d01f61a390a080f7020c01b40739f3e004202bc22100ad00de0089105006d01be09f826280d3045c00d8ea880cf04f4524902114b901560088055002200dc12981ed08a2195c10182a3043a073c1069101046e03c402980350b660284092817280c70b5402685c680c30504911405f8c0216f2015c75d028200aa023c553049501060f681f90681009e27d802702920a3418881e2806311442dc402fa2d61d8c015c389013d00a62e3804d028e10ba013c0a300550096369857a8027110c0904011805e009401580470146004400980fd0062009c228813d09e616cc0148041000e14c402f82551ffa06fc030849f00c634dc6fa906109461282031c4f30966159c246816080c313cc09e84510d16117c6fa90e30a95017e279813d08a2011c754849e8083028c228804710ce127c7548ffc805312dc2528df4804f00a40178025002211b401580a3004e14c40208006804f00c4014802f004a0044236801301fa017c013814d223a03ec276811900ba018403340278056028c18c81c1014a009c07d405f805200bc012801108da00ac0518041a01603ec020911d051501060178025002211b488e814c806300a401880250056028c020806f04ba442c1454041805e0a7c8858278806300bc01880fb004a00ac80580070a6210dc0088029010611442b1809309ce16e42fe88cd13860a5c27b8f1d04e900c60148025002211b40188041076214040178553029901060188029005e0094008846d0082001c3a385f3002211b43a383f701c90106012802b08a200bc04180110afa11ec020837f04f2018c325827a8083009403d801080630094008846d0056028c0184029805e0094020802b014600a402f4041804a00bc18b8069004a0c5c003801108da010492b87468083009400980fd0022120423c8317000e00ac1c1846d0d2223f2017c025002200ac0048531000e402c23680a3005e043c189911d20b60a2c1fe8c27006301cc12e402f804a00ac0048531000e0044805846d005e198c177807304f500be0128011005600242988007201611b4017803105de44741934031804a00ac05180aa805f009401580470b8a0024298800703aa028c22984f3027a16cc613802f11a208dc1278e3b10ce0714139839d121d00be1038040804b051419b807d028a0cdc1e5801301fa0524394843308fe46fc134910b12a60b82009c20b004a06e400981d7005e0cdc004829b02920e1c0d98653006100be012802f00fb06640034031960e0762009c025002600bc003825f02a607d2017c025070e06cc0a4820b037212140198433005e11fc1f285931cf6002419b82150be2052432f81d90ad2047a017c0250026042c0128149041606e484d802503ae056c14d4025841600ac008802500fa00bc03f8657001200c41f990af0be6001a018c011006249cc008407f8056028c8058007002211b41b7874680fb14c4018402f80220c6c017803188fe001a017c02b01460704008846d0a620f440048579035e) (ReplayFast.packedGroup 6 0x3e01b862f0046003c00680950209003e01b862f001e032432580990046010423f80172216041200bc07b006e10dc12f841f0006114402d89d4801f00dc31780230c9602640fc85f51eca0154082400d800e00447808037000e0014011800d00221144007906f004d003e113800f0c4a1bdc00b80fd243e4ba410b92e503c5005e01b8335173a01c2007c037014615e42304005801e1804301841b0032029412f841f0012004400d80071f3e10143a3846d000a00d41774005806e09340048005002e01b200dc037001e1804301842b08360064052825f083e09340019077003a158c002801a803b00dc052845104be107c126801d04ce007c00786010b7a0b0c5b38125000600940b98216803b002400e8329004b4414008401b803625b200ec7510022197c009400f806e407c00e80251006003a012c0370aea407a007c037049a029412f841f00f2007412b8009000600940ee9205007203f400780331f32001c092807301be09ea01cc003034e06a411282f302360cba012c037049a1fec004801100720ca419683ff004900e6008830b080d007601b807b08a200e43ab901f049a1fec03c80a504be107c051800305aa0b0c02781bb0b6e2d9c01d85390a7a007434a80430d5a00fc01b80a3256e1322021c037014a097c20f84510072028c12682c300f22d9c29e853900864adc267404380f600dc052825f083e407c2288039014609343fd82c300f22d9c00e803b0376013c16a8003007f102c1eb80c2803b14f429c867f125a4adc90e84cf08f6102a00cc037049a029412f841f08a200640308257013a027c0518075003a00ec30080430b7a0a3c3dc826705f20e9c591803e808700dc22882fb05fa21fc3dc8267007f14f490e84cf20ee102a01dc03700f6114419f853b0071007601b918d003a003c228824d013e006400480a30836407c01c88030a7214f401d81eb04660e9c147809116120f4c205403b83ba2c0c1474039806e09343224035806e001c05183912111009e01b81af03f20872011c037000605b200dc11b002f00dc2b184e70a3a254c228806f00060c241a9835b10c60a244d38aa30995001603d8187006d000e01b8017000a03f40018011003600240038023024a04f47cf8323026a0c9a011c0370036005c0518011049a3e6401a80c6803700dc0518011002e001407e8007197e00341e78f01011203c48668579043a0004113914b1355005e00b80230006006a00bc037004610cc276800501fa000c008800900760e64078815d02ae15342ac812508fe146c082801708a223d2011c03704be107c001800500460024020803f007203f40648027020a1c04426403f80f600dc21a8451027a13cc0978a5d067e0e140338bf902f900e601b854d0ac2292409e8102804700dc00280030046153403385608047001407e80030022008c01c82ed0106078a01cc65f0047001407e800306460bbc02384d501160c9a00dc01101e2004c88283291f3e0c2c0d8800702b20872002c005001200440019105007e0ca2009d10503c5001605580370036010400281190026000c8d7825f083e028c21b8d370e621cb4421847f096612d42408007219204b401d8155012e172200dc037000a028c00d8423015a08a439692df08fe15e42308006803700dc00281190e7a006c04d80a104fa0f9c001801309da491c41c80430072147c0118e7301dd00e603d80370072046439e801b01360104050827707ce0304276825f083e0fbc398871d00ca18142b98b4a808700dc002803902321cf400d809b014209dc11b83e7000613b4923830310da12d430c872d011a085404c4039806e13b4923830d02321cf400d809b0082097c20f80bd0142091416d827d0006004c41c8d370046288c17f8128802700dc0018451027a158c04788f4800b00dc12f841f000a004c228813d09e6010401c81dd07ce006c007804d022e0c340534039806e13cc09e8225000600e41c28043022e006c30c85b31d520ab4122868316c500e601b806909e604f42288a490a9600ec254803905d6147a01cc037044a04f401c807d0c320ce428f407d806e13cc09e80032316045c30c8f110a3d01a601b804109e604f422882250006097c20f80170a96126401c930500cb02fc1a383590c32045a01cc03704920e84186838c802f00dc279813d070a01a412c4013800a000c2b5856100ca1bdc00982ed00720b9a009c50309aa004c283846d0c8e005a032c07d000615842b580a900ca0b92054c0030ad602a41768039817600e2054c07d000615842b58005223a11b42398065000e191c011406580222abc1c7806480fb00dc001856b014602a43b0875b05a20b043458105019203e424e85f7223900160648037000a02d405b80b100fa2922058c037049213cc09e800300220e1412c85b5022e09dc13e80b106be0a844d5407d806e00ec05b8245049204f402084f308a2097c20f854b0932129c25482db074e01f413b85ba80fb00dc3bf807d00360f9c077407d822e01f408840b7806e13cc09e8451000616cc01d801b022e04441758385068e0d0c3bf8a490952152a05ac037042a0dd40fc805501310016001800505ca194c14f40ab8046197c3298394811b02342fa81fa811b0e540d783750ce100ee01b800300760a32011c00300460a32045c037027a03f452e83990422)) (q (ReplayFast.packedGroup 4 0xb411586170086003c872876300ee005200dc0190e6210dc311842b010a001c00880190e6a002400d827500d5006e00b8fbd002e3c74129400580320e8c0048731086e004400e85691a6e00b41a78b7100ba10840028029003600e2016c0190e6210dc9138625220602142bc846d0059006600c804d0ad200dc236847f000e0b24348806a80330134027801701fa0e5c008801d0032002455b8569210602e43d64019801210dc001811b227a006450b404f8e4a013600b8009006a012e32b828c809300740084033801a27f40198a16803b014400e400f80a2003a015c00d0055011e00688f48077195c00b40358eca00ea012c1d1002f009400b4033806a00ca020c041007d00de58e87252369000e001807e8053000c0148036805f00bc01b402b805600da021c093006d00c603d8031006d01060018048807f000c059403b8006012a01cc3e1006d00d645780368067000c4cd4027984e00da011c0db006d00865478036803f00dc00181f4803b000c057401b809e00da00cc0030769005e0018202801f000c0f4400d88a200da002c03700c6000e001800f001a09e4002826f04c2015c008400d80f600dc0078011002e00241a0910b053e1144006843504a616e4066825f083e089c019864703de008483b4017815a0014885805f0021) (q (ReplayFast.packedGroup 3 0x1c23684730102191c21a81d100a6016401e83f307ba15e4080821c800f00d40088013006a001c006803e800f00d401f800500220e3c2b38003023a0644003800e8017005c129800b0495001e01182fb1951001601a8049002a001c23f8433000a006401f80430ac6254c63787290236000e01380028033004c0084015800a007a007c0251419001600b8009000a012c0048005002e10dc0078011073a03c400e815d02ae15342ac8125053e011c018802a801f196c00b40058036001400480190e6210dc008801d156e00b40078617010a010c21084eb005d003e00b80110032007400d800500121cc421b8ab70ad2) (ReplayFast.packedGroup 2 0x440788005000e00740048003023a0002004c035002500060008a17000e008401989fd075232a2003c011000e010400491050015001e0028017008a0014004803b05210006008801d000a004400080172032085a000c01101e2001c043800104c9001e00880f1002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34105 : (runProg 6 (evenMask 217) (s34105,get4 s34105 0) p34105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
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
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h16 h21 h38 h52 h56 h70 h74 h80 h85 h99 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u14 := (R u16 (R u10 (R u6 Z682 6) 10) 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u134 := (R (R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u14 14) u38 38)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u177 := (R Z3773 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u139 := (R Z3422 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s34105 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,(R Z4736 u8 8),Z1095,Z1095⟩,⟨(R u52 Z1830 52),Z5735,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 Z2738 101),Z7134,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z193,Z4112,Z193,Z193⟩,⟨Z1239,(R Z4862 u8 8),Z1239,Z1239⟩,⟨(R u108 Z2155 108),Z6246,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2934 121),Z7529,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u141 141),Z4320,(R (R (R Z640 u5 5) u14 14) u141 141),(R (R (R Z640 u5 5) u14 14) u141 141)⟩,⟨Z1446,(R Z5100 u14 14),Z1446,Z1446⟩,⟨(R (R (R Z2351 u14 14) u38 38) u174 174),(R Z6578 u99 99),(R (R (R Z2351 u14 14) u38 38) u174 174),(R (R (R Z2351 u14 14) u38 38) u174 174)⟩,⟨Z3174,(R (R Z7697 u99 99) u104 104),Z3174,Z3174⟩⟩,⟨⟨(R (R Z909 u2 2) u146 146),Z4550,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u91 Z1590 91),Z5363,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2552 52),Z6826,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨(R u56 Z3278 56),Z7835,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3980 u8 8) u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u6 Z1114 6),(R (R Z4762 u8 8) u14 14),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u101 Z1895 101),Z5851,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2799,Z7161,Z2799,Z2799⟩⟩,⟨⟨Z352,(R Z4144 u14 14),Z352,Z352⟩,⟨Z1307,(R Z4904 u14 14),Z1307,Z1307⟩,⟨(R u108 Z2251 108),(R Z6372 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2952 57),Z7556,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4412,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1504,(R Z5128 u14 14),Z1504,Z1504⟩,⟨Z2379,(R Z6617 u104 104),Z2379,Z2379⟩,⟨Z3196,Z7732,Z3196,Z3196⟩⟩,⟨⟨Z929,Z4588,Z929,Z929⟩,⟨Z1634,Z5432,Z1634,Z1634⟩,⟨(R Z2590 u116 116),(R (R Z6848 u99 99) u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4010 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1164 21),(R Z4788 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1962 37),(R Z6000 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2854 u120 120),(R Z7354 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4188 u14 14),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),Z4988,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2267 108),Z6491,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7646,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z770,Z4458,Z770,Z770⟩,⟨Z1533,(R Z5155 u14 14),Z1533,Z1533⟩,⟨Z2429,Z6678,Z2429,Z2429⟩,⟨Z3219,Z7760,Z3219,Z3219⟩⟩,⟨⟨(R u91 Z982 91),Z4632,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5481,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2646 u99 99),Z6881,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3566⟩⟩,⟨⟨⟨Z175,(R Z4052 u14 14),Z175,Z175⟩,⟨Z1202,(R Z4826 u8 8),Z1202,Z1202⟩,⟨(R u121 Z2096 121),(R Z6136 u99 99),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 (R u52 Z2871 52) 56),(R Z7503 u99 99),(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4260,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1398 27),(R Z5081 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),(R Z6539 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3123 57),Z7673,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u1 Z833 1),Z4514,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1549,Z5221,Z1549,Z1549⟩,⟨(R u16 Z2455 16),(R Z6771 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3262,(R Z7789 u99 99),Z3262,Z3262⟩⟩,⟨⟨Z1029,Z4684,Z1029,Z1029⟩,⟨Z1761,Z5610,Z1761,Z1761⟩,⟨(R u52 Z2663 52),(R Z7110 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1099 21),(R Z4748 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u108 Z1859 108),Z5751,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2755 56),(R Z7139 u99 99),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z317,Z4120,Z317,Z317⟩,⟨(R Z1249 u120 120),(R Z4867 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2170,(R Z6264 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2939 121),(R Z7534 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z647,Z4346,Z647,Z647⟩,⟨(R u21 Z1467 21),(R Z5112 u14 14),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2358,(R Z6590 u99 99),Z2358,Z2358⟩,⟨Z3180,(R Z7706 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z914,Z4560,Z914,Z914⟩,⟨(R u91 Z1597 91),Z5376,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2557 52),(R Z6831 u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨(R u56 Z3282 56),Z7846,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3987 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1136,(R (R Z4767 u8 8) u14 14),Z1136,Z1136⟩,⟨(R u101 Z1899 101),Z5907,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2803 u120 120),Z7170,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),(R Z4152 u14 14),(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u10 Z1327 10),(R Z4910 u14 14),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u108 Z2255 108),(R Z6458 u99 99),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2973 121),Z7565,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4426,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1511,(R Z5136 u14 14),Z1511,Z1511⟩,⟨Z2388,(R Z6622 u104 104),Z2388,Z2388⟩,⟨Z3200,(R Z7738 u99 99),Z3200,Z3200⟩⟩,⟨⟨Z933,Z4596,Z933,Z933⟩,⟨Z1645,Z5443,Z1645,Z1645⟩,⟨Z2594,(R Z6854 u99 99),Z2594,Z2594⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4022 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1182,(R Z4794 u8 8),Z1182,Z1182⟩,⟨(R u37 Z1972 37),Z6020,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2858,(R Z7364 u99 99),Z2858,Z2858⟩⟩,⟨⟨(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138),Z4206,(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z480 u2 2) 10) u14 14) u138 138)⟩,⟨(R u91 Z1383 91),(R Z5062 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2271 108),(R Z6498 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7651,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4468,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1537,(R Z5165 u14 14),Z1537,Z1537⟩,⟨Z2433,Z6704,Z2433,Z2433⟩,⟨Z3236,Z7767,Z3236,Z3236⟩⟩,⟨⟨Z1001,Z4650,Z1001,Z1001⟩,⟨Z1712,Z5494,Z1712,Z1712⟩,⟨(R u52 Z2651 52),(R Z7059 u99 99),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3574⟩⟩,⟨⟨⟨Z180,Z4078,Z180,Z180⟩,⟨(R u56 Z1208 56),(R Z4836 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u121 Z2109 121),(R Z6140 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2875 56),Z7509,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z560,Z4274,Z560,Z560⟩,⟨(R u27 Z1403 27),(R Z5086 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2307 101),Z6550,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3138 121),Z7679,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4522,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1554 27),Z5317,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2473 108),(R Z6797 u99 99),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u56 Z3266 56),(R Z7796 u99 99),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R Z1038 u116 116),Z4692,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1786 u163 163),Z5636,(R Z1786 u163 163),(R Z1786 u163 163)⟩,⟨(R u52 Z2667 52),Z7117,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R u6 Z1103 6) 21),(R (R Z4754 u8 8) u14 14),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u37 Z1885 37),Z5769,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,(R Z7144 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z4130 u14 14),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R Z1253 u120 120),(R Z4886 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2193 u44 44),Z6286,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2943 121),(R Z7540 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z666,Z4360,Z666,Z666⟩,⟨(R Z1494 u85 85),(R Z5116 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2368,(R Z6598 u99 99),Z2368,Z2368⟩,⟨Z3184,(R Z7711 u104 104),Z3184,Z3184⟩⟩,⟨⟨Z921,Z4568,Z921,Z921⟩,⟨(R u16 Z1609 16),Z5387,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2574,Z6838,Z2574,Z2574⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3994 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z4774 u8 8),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1904 101),Z5976,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2808 56),(R Z7312 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z406,(R Z4164 u14 14),Z406,Z406⟩,⟨(R Z1354 u74 74),(R Z4918 u14 14),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2259 108),(R Z6463 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2977 121),(R Z7635 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4436,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R (R Z1521 u14 14) u158 158),(R Z5142 u14 14),(R (R Z1521 u14 14) u158 158),(R (R Z1521 u14 14) u158 158)⟩,⟨(R Z2404 u175 175),(R Z6627 u104 104),(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3204,(R Z7743 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u27 Z941 27),Z4610,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1654,Z5454,Z1654,Z1654⟩,⟨(R u52 Z2601 52),(R Z6860 u104 104),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3337⟩⟩,⟨⟨⟨Z141,(R Z4030 u8 8),Z141,Z141⟩,⟨Z1194,(R Z4800 u8 8),Z1194,Z1194⟩,⟨(R u101 Z1999 101),Z6028,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2863 56),(R Z7371 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u27 Z522 27),Z4218,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),(R Z5073 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),Z6516,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3094 108),(R Z7657 u99 99),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u16 Z784 16),Z4488,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1541,(R Z5176 u14 14),Z1541,Z1541⟩,⟨Z2438,Z6738,Z2438,Z2438⟩,⟨Z3245,(R (R Z7773 u99 99) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u52 Z1008 52),Z4664,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u162 162),Z5507,(R (R (R Z1737 u2 2) u38 38) u162 162),(R (R (R Z1737 u2 2) u38 38) u162 162)⟩,⟨(R u52 Z2655 52),(R Z7086 u99 99),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3591⟩⟩,⟨⟨⟨Z185,Z4086,Z185,Z185⟩,⟨(R u56 Z1219 56),(R Z4844 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u10 Z2126 10),Z6157,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u56 Z2879 56),Z7517,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),Z4292,(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨(R u91 Z1423 91),(R Z5091 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2316 101),Z6562,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3149 121),Z7686,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z883,Z4528,Z883,Z883⟩,⟨(R u27 Z1564 27),Z5330,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2519 121),Z6804,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3270,(R Z7807 u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u21 Z1044 21),Z4708,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1791 u163 163),Z5665,(R Z1791 u163 163),(R Z1791 u163 163)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7122,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3951,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,(R (R Z4758 u8 8) u14 14),Z1108,Z1108⟩,⟨(R u101 Z1891 101),Z5780,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2788,(R Z7150 u104 104),Z2788,Z2788⟩⟩,⟨⟨Z347,(R Z4136 u14 14),Z347,Z347⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4895 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2203 108),Z6362,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2947 57),(R Z7545 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z707,Z4388,Z707,Z707⟩,⟨(R Z1499 u85 85),(R Z5124 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2375,(R Z6609 u104 104),Z2375,Z2375⟩,⟨Z3192,Z7724,Z3192,Z3192⟩⟩,⟨⟨Z925,Z4580,Z925,Z925⟩,⟨(R u16 Z1622 16),Z5410,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2586,Z6843,Z2586,Z2586⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4002 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1151 21),(R Z4784 u8 8),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1958,Z5990,Z1958,Z1958⟩,⟨Z2824,Z7342,Z2824,Z2824⟩⟩,⟨⟨(R u1 Z417 1),(R Z4180 u14 14),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1358 u74 74),Z4965,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2263 108),Z6474,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2981 121),Z7641,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z763,Z4446,Z763,Z763⟩,⟨Z1527,(R Z5150 u14 14),Z1527,Z1527⟩,⟨Z2418,Z6664,Z2418,Z2418⟩,⟨Z3208,Z7754,Z3208,Z3208⟩⟩,⟨⟨(R u91 Z973 91),Z4620,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1658 u80 80),Z5463,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2641 u99 99) u116 116),Z6871,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3536⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u132 132),(R Z4042 u8 8),(R (R (R Z167 u2 2) u8 8) u132 132),(R (R (R Z167 u2 2) u8 8) u132 132)⟩,⟨(R Z1198 u85 85),(R Z4806 u8 8),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),Z6126,(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,⟨(R u56 Z2867 56),(R Z7376 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u91 Z544 91),Z4244,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),(R Z5077 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),(R Z6534 u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3106 57),(R Z7662 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144),Z4502,(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u144 144)⟩,⟨Z1545,(R Z5190 u14 14),Z1545,Z1545⟩,⟨(R u16 Z2445 16),Z6745,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3257,(R Z7784 u99 99),Z3257,Z3257⟩⟩,⟨⟨Z1018,Z4672,Z1018,Z1018⟩,⟨Z1752,Z5591,Z1752,Z1752⟩,⟨(R u56 (R u52 Z2659 52) 56),Z7094,(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩,Z3615⟩⟩,⟨⟨⟨Z189,Z4098,Z189,Z189⟩,⟨Z1232,(R Z4856 u8 8),Z1232,Z1232⟩,⟨(R u108 Z2144 108),Z6162,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2930 121),(R Z7523 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4306,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1427 91),(R Z5095 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2325,(R (R Z6569 u99 99) u104 104),Z2325,Z2325⟩,⟨Z3161,Z7692,Z3161,Z3161⟩⟩,⟨⟨Z901,Z4542,Z901,Z901⟩,⟨(R u91 Z1580 91),Z5347,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,(R Z6820 u99 99),Z2541,Z2541⟩,⟨Z3274,(R Z7815 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),Z4728,(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨Z1822,Z5710,Z1822,Z1822⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7128 u99 99),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3862,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1096 21),(R Z4738 u8 8),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1831,Z5736,Z1831,Z1831⟩,⟨(R u101 Z2740 101),Z7135,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4114,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1241,(R Z4863 u8 8),Z1241,Z1241⟩,⟨(R u108 Z2157 108),Z6254,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2935 121),Z7530,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u141 141),Z4324,(R (R (R Z642 u5 5) u14 14) u141 141),(R (R (R Z642 u5 5) u14 14) u141 141)⟩,⟨Z1447,(R Z5101 u14 14),Z1447,Z1447⟩,⟨(R (R (R Z2353 u14 14) u38 38) u174 174),(R Z6580 u99 99),(R (R (R Z2353 u14 14) u38 38) u174 174),(R (R (R Z2353 u14 14) u38 38) u174 174)⟩,⟨Z3175,(R Z7699 u99 99),Z3175,Z3175⟩⟩,⟨⟨Z910,Z4552,Z910,Z910⟩,⟨(R u91 Z1591 91),Z5364,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2553 52),Z6827,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨(R u56 Z3279 56),Z7836,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3982 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u6 Z1115 6),(R (R Z4763 u8 8) u14 14),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1896 101),Z5852,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2800 u120 120),Z7162,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z385,(R Z4146 u14 14),Z385,Z385⟩,⟨(R u10 Z1319 10),(R Z4905 u14 14),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u108 Z2252 108),Z6450,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2953 57),Z7558,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u80 80),Z4416,(R (R (R Z723 u70 70) u74 74) u80 80),(R (R (R Z723 u70 70) u74 74) u80 80)⟩,⟨Z1505,(R Z5129 u14 14),Z1505,Z1505⟩,⟨Z2380,(R Z6618 u104 104),Z2380,Z2380⟩,⟨Z3197,(R (R Z7733 u99 99) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z930,Z4590,Z930,Z930⟩,⟨Z1636,Z5433,Z1636,Z1636⟩,⟨(R Z2591 u116 116),(R Z6850 u99 99),(R Z2591 u116 116),(R Z2591 u116 116)⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4012 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1173,(R Z4789 u8 8),Z1173,Z1173⟩,⟨(R u37 Z1969 37),Z6006,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2855 u120 120),Z7360,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z455 u74 74),Z4194,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1380 91),Z4991,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2268 108),Z6492,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7647,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4460,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1534,(R Z5162 u14 14),Z1534,Z1534⟩,⟨Z2430,Z6684,Z2430,Z2430⟩,⟨Z3232,Z7761,Z3232,Z3232⟩⟩,⟨⟨Z985,Z4638,Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5487,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z6882,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3569⟩⟩,⟨⟨⟨Z176,Z4054,Z176,Z176⟩,⟨Z1203,(R Z4827 u8 8),Z1203,Z1203⟩,⟨(R u121 Z2100 121),(R Z6137 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 (R u52 Z2872 52) 56),(R Z7504 u104 104),(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4264,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1399 27),(R Z5082 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2294 37),(R Z6540 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3132 121),Z7675,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4516,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1550,Z5248,Z1550,Z1550⟩,⟨(R u108 Z2462 108),Z6778,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3263,(R Z7790 u99 99),Z3263,Z3263⟩⟩,⟨⟨Z1032,Z4686,Z1032,Z1032⟩,⟨Z1762,Z5612,Z1762,Z1762⟩,⟨(R u56 (R u52 Z2664 52) 56),Z7112,(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1100 21),(R (R Z4751 u8 8) u14 14),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5752,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u56 Z2764 56),(R Z7140 u99 99),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z320,(R Z4123 u14 14),Z320,Z320⟩,⟨(R Z1250 u120 120),(R Z4876 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2181,Z6270,Z2181,Z2181⟩,⟨(R u121 Z2940 121),(R Z7536 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z648,Z4348,Z648,Z648⟩,⟨Z1470,(R Z5113 u14 14),Z1470,Z1470⟩,⟨Z2361,(R Z6592 u99 99),Z2361,Z2361⟩,⟨Z3181,(R Z7707 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z916,Z4562,Z916,Z916⟩,⟨(R u91 Z1598 91),Z5377,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2560,Z6833,Z2560,Z2560⟩,⟨Z3283,Z7847,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3988 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1139,(R Z4769 u8 8),Z1139,Z1139⟩,⟨(R u101 Z1901 101),Z5958,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2804,Z7171,Z2804,Z2804⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),(R Z4156 u14 14),(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨Z1329,(R Z4912 u14 14),Z1329,Z1329⟩,⟨(R u108 Z2256 108),(R Z6460 u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2974 121),Z7566,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4428,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1513,(R Z5138 u14 14),Z1513,Z1513⟩,⟨Z2389,(R Z6624 u104 104),Z2389,Z2389⟩,⟨Z3201,(R Z7739 u99 99),Z3201,Z3201⟩⟩,⟨⟨Z934,Z4598,Z934,Z934⟩,⟨Z1647,Z5444,Z1647,Z1647⟩,⟨(R u52 Z2595 52),(R Z6855 u99 99),(R u52 Z2595 52),(R u52 Z2595 52)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4024 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1183,(R Z4796 u8 8),Z1183,Z1183⟩,⟨(R u37 Z1973 37),Z6022,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R Z7367 u99 99),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138),Z4208,(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u14 14) u138 138)⟩,⟨(R u91 Z1384 91),(R Z5065 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2272 108),(R Z6502 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3052,(R (R Z7652 u99 99) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R Z775 u80 80),Z4472,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1538,(R Z5171 u14 14),Z1538,Z1538⟩,⟨Z2434,Z6705,Z2434,Z2434⟩,⟨Z3239,Z7768,Z3239,Z3239⟩⟩,⟨⟨(R u52 Z1002 52),Z4652,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1726,Z5496,Z1726,Z1726⟩,⟨(R u56 (R u52 Z2652 52) 56),(R Z7060 u104 104),(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3575⟩⟩,⟨⟨⟨Z181,Z4080,Z181,Z181⟩,⟨(R u56 Z1210 56),(R Z4838 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2112,Z6146,Z2112,Z2112⟩,⟨(R u56 (R u52 Z2876 52) 56),Z7510,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z565,Z4276,Z565,Z565⟩,⟨(R u27 Z1404 27),(R Z5087 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2310 101),Z6552,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3142 121),Z7680,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4524,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),Z5321,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6798 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3267,(R Z7803 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R Z1039 u116 116),Z4698,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1787 u163 163),Z5653,(R Z1787 u163 163),(R Z1787 u163 163)⟩,⟨Z2700,Z7118,Z2700,Z2700⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1104 21),(R (R Z4755 u8 8) u14 14),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),Z5771,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165)⟩,⟨(R (R Z2778 u38 38) u182 182),(R Z7146 u104 104),(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩⟩,⟨⟨Z331,(R Z4131 u14 14),Z331,Z331⟩,⟨Z1254,(R Z4887 u8 8),Z1254,Z1254⟩,⟨(R Z2194 u44 44),Z6288,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2944 121),(R Z7541 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z668,Z4364,Z668,Z668⟩,⟨(R Z1495 u85 85),(R Z5117 u14 14),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2369,(R Z6600 u99 99),Z2369,Z2369⟩,⟨Z3186,Z7718,Z3186,Z3186⟩⟩,⟨⟨Z922,Z4570,Z922,Z922⟩,⟨(R u16 Z1614 16),Z5403,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2577,(R Z6839 u99 99),Z2577,Z2577⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3996 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1146 u70 70) u85 85),(R Z4776 u8 8),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1936 101),Z5982,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2811 56),(R Z7334 u99 99),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4166 u14 14),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1355,(R Z4920 u14 14),Z1355,Z1355⟩,⟨(R u108 Z2260 108),(R Z6464 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2978 121),Z7637,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z734 16),Z4438,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R (R Z1524 u14 14) u158 158),(R Z5145 u14 14),(R (R Z1524 u14 14) u158 158),(R (R Z1524 u14 14) u158 158)⟩,⟨(R Z2406 u175 175),(R Z6628 u104 104),(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3205,(R Z7745 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u27 Z945 27),Z4612,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1655 u80 80),Z5457,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u52 Z2604 52),(R Z6861 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3339⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R Z4032 u8 8),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R Z1195 u85 85),(R Z4801 u8 8),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2000 101),Z6106,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 (R u52 Z2864 52) 56),(R Z7372 u104 104),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨(R u27 Z531 27),Z4226,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1389 91),(R Z5074 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2276,Z6530,Z2276,Z2276⟩,⟨(R u108 Z3097 108),(R Z7658 u99 99),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u16 Z787 16),Z4490,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1542,(R Z5177 u14 14),Z1542,Z1542⟩,⟨(R u16 Z2439 16),(R Z6739 u99 99),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3246,(R (R Z7774 u99 99) u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u52 Z1009 52),Z4668,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1749,Z5508,Z1749,Z1749⟩,⟨(R u52 Z2656 52),(R Z7087 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3593⟩⟩,⟨⟨⟨Z186,Z4090,Z186,Z186⟩,⟨(R (R Z1222 u8 8) u152 152),(R Z4847 u8 8),(R (R Z1222 u8 8) u152 152),(R (R Z1222 u8 8) u152 152)⟩,⟨(R u10 Z2135 10),Z6158,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u56 Z2883 56),Z7520,(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z4296,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨(R u91 Z1424 91),(R Z5092 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),Z6564,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3150 121),(R Z7688 u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z894,Z4530,Z894,Z894⟩,⟨(R u27 Z1565 27),Z5337,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2525 121),Z6805,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3271,(R Z7809 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u21 Z1055 21),Z4722,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨Z1818,Z5667,Z1818,Z1818⟩,⟨(R u37 Z2714 37),Z7123,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1109 6),(R (R Z4759 u8 8) u14 14),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1892 101),Z5786,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2796,(R Z7151 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z348,(R Z4138 u14 14),Z348,Z348⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4901 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2209,(R Z6366 u99 99),Z2209,Z2209⟩,⟨(R u57 Z2949 57),Z7552,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u80 80),Z4398,(R (R (R Z718 u70 70) u74 74) u80 80),(R (R (R Z718 u70 70) u74 74) u80 80)⟩,⟨Z1500,(R Z5125 u14 14),Z1500,Z1500⟩,⟨Z2376,(R Z6610 u104 104),Z2376,Z2376⟩,⟨Z3193,Z7725,Z3193,Z3193⟩⟩,⟨⟨Z926,Z4582,Z926,Z926⟩,⟨(R u16 Z1623 16),Z5415,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2587,Z6845,Z2587,Z2587⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4004 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1152 21),(R Z4785 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1959 37),(R Z5994 u99 99),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2849,(R Z7345 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u1 Z424 1),(R Z4182 u14 14),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1365 27),Z4966,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2264 108),Z6482,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2982 121),Z7642,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z764,Z4448,Z764,Z764⟩,⟨Z1529,(R Z5151 u14 14),Z1529,Z1529⟩,⟨Z2424,Z6668,Z2424,Z2424⟩,⟨Z3209,Z7756,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z977 91),Z4622,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1659,Z5466,Z1659,Z1659⟩,⟨(R Z2642 u116 116),Z6872,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3539⟩⟩,⟨⟨⟨Z172,(R Z4044 u8 8),Z172,Z172⟩,⟨Z1199,(R Z4810 u8 8),Z1199,Z1199⟩,⟨Z2064,Z6130,Z2064,Z2064⟩,⟨(R u56 Z2868 56),Z7387,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4246,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),(R Z5078 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),(R Z6536 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3110 57),(R Z7664 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144),Z4504,(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u144 144)⟩,⟨Z1546,Z5212,Z1546,Z1546⟩,⟨Z2449,Z6747,Z2449,Z2449⟩,⟨Z3258,(R Z7785 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z1021,Z4674,Z1021,Z1021⟩,⟨Z1755,Z5596,Z1755,Z1755⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7107,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,Z3616⟩⟩,⟨⟨⟨Z190,Z4100,Z190,Z190⟩,⟨Z1233,(R Z4857 u8 8),Z1233,Z1233⟩,⟨(R u108 Z2145 108),Z6166,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2931 121),Z7525,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,Z4308,Z618,Z618⟩,⟨(R u91 Z1428 91),(R Z5096 u14 14),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,(R (R Z6570 u99 99) u104 104),Z2329,Z2329⟩,⟨Z3166,Z7694,Z3166,Z3166⟩⟩,⟨⟨(R (R Z904 u2 2) u146 146),Z4544,(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨(R u91 Z1584 91),Z5352,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2544 52),(R Z6821 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨(R u56 Z3275 56),(R Z7816 u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),Z4732,(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨(R u52 Z1824 52),Z5718,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2729 101),(R Z7129 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1097 21),(R Z4741 u8 8),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u52 Z1834 52),Z5737,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2748 u85 85),Z7136,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4116,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1244,(R Z4865 u8 8),Z1244,Z1244⟩,⟨Z2160,(R Z6258 u99 99),Z2160,Z2160⟩,⟨(R u121 Z2936 121),(R (R Z7531 u99 99) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u141 141),Z4328,(R (R (R Z643 u5 5) u14 14) u141 141),(R (R (R Z643 u5 5) u14 14) u141 141)⟩,⟨(R u21 Z1455 21),(R Z5105 u14 14),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R (R Z2354 u14 14) u38 38) u174 174),(R Z6582 u99 99),(R (R (R Z2354 u14 14) u38 38) u174 174),(R (R (R Z2354 u14 14) u38 38) u174 174)⟩,⟨Z3178,(R Z7702 u99 99),Z3178,Z3178⟩⟩,⟨⟨Z911,Z4554,Z911,Z911⟩,⟨(R u91 Z1592 91),Z5373,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2554 52),Z6828,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3280,Z7840,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3984 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1132,(R (R Z4765 u8 8) u14 14),Z1132,Z1132⟩,⟨(R u101 Z1897 101),Z5854,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2801 u120 120),Z7164,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R Z4148 u14 14),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u10 Z1321 10),(R Z4908 u14 14),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u108 Z2253 108),Z6452,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2954 57),Z7560,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z724,Z4420,Z724,Z724⟩,⟨Z1507,(R Z5131 u14 14),Z1507,Z1507⟩,⟨Z2381,(R Z6619 u104 104),Z2381,Z2381⟩,⟨Z3198,(R Z7735 u99 99),Z3198,Z3198⟩⟩,⟨⟨Z931,Z4592,Z931,Z931⟩,⟨Z1641,Z5436,Z1641,Z1641⟩,⟨Z2592,(R Z6851 u99 99),Z2592,Z2592⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4016 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1180,(R Z4792 u8 8),Z1180,Z1180⟩,⟨(R u37 Z1970 37),Z6010,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2856 u120 120),Z7361,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u10 Z462 10),Z4196,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u91 Z1381 91),Z5006,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2269 108),Z6494,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7649,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4462,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1535,(R Z5163 u14 14),Z1535,Z1535⟩,⟨Z2431,Z6688,Z2431,Z2431⟩,⟨Z3233,Z7762,Z3233,Z3233⟩⟩,⟨⟨Z989,Z4642,Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5491,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2649 52),Z6883,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3570⟩⟩,⟨⟨⟨Z177,Z4060,Z177,Z177⟩,⟨(R u56 Z1205 56),(R Z4828 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u121 Z2102 121),(R Z6138 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2873 56),Z7506,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4270,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),(R Z5083 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2296 37),Z6545,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3136 121),Z7676,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4518,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1551,Z5271,Z1551,Z1551⟩,⟨Z2464,Z6794,Z2464,Z2464⟩,⟨Z3264,(R Z7794 u99 99),Z3264,Z3264⟩⟩,⟨⟨Z1036,Z4688,Z1036,Z1036⟩,⟨Z1763,Z5632,Z1763,Z1763⟩,⟨(R u56 (R u52 Z2665 52) 56),Z7113,(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z3876,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨(R u21 (R u6 Z1101 6) 21),(R (R Z4752 u8 8) u14 14),(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u37 Z1879 37),Z5758,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 Z2766 56),(R Z7142 u99 99),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R Z4126 u14 14),(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R Z1251 u120 120),(R Z4882 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2188,Z6274,Z2188,Z2188⟩,⟨(R u121 Z2941 121),(R Z7537 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z657,Z4352,Z657,Z657⟩,⟨Z1476,(R Z5114 u14 14),Z1476,Z1476⟩,⟨Z2365,(R Z6594 u99 99),Z2365,Z2365⟩,⟨Z3182,(R Z7709 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z918,Z4564,Z918,Z918⟩,⟨Z1603,Z5379,Z1603,Z1603⟩,⟨Z2561,Z6834,Z2561,Z2561⟩,⟨(R u56 Z3284 56),Z7848,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3990 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1142 u70 70) u85 85),(R Z4771 u8 8),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u101 Z1902 101),Z5960,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2805 u120 120),Z7172,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z4160 u14 14),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1344,(R Z4914 u14 14),Z1344,Z1344⟩,⟨(R u108 Z2257 108),(R Z6461 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2975 121),Z7633,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z731 16),Z4430,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1515,(R Z5139 u14 14),Z1515,Z1515⟩,⟨Z2392,(R Z6625 u104 104),Z2392,Z2392⟩,⟨Z3202,(R Z7740 u99 99),Z3202,Z3202⟩⟩,⟨⟨Z935,Z4600,Z935,Z935⟩,⟨Z1650,Z5447,Z1650,Z1650⟩,⟨(R u52 Z2597 52),(R Z6857 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4026 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1184,(R Z4797 u8 8),Z1184,Z1184⟩,⟨(R u37 Z1974 37),Z6024,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2861 56),(R Z7368 u99 99),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138),Z4210,(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u14 14) u138 138)⟩,⟨(R u91 Z1385 91),(R Z5066 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2273 108),(R Z6504 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R Z3075 u44 44),(R Z7654 u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z776,Z4476,Z776,Z776⟩,⟨Z1539,(R Z5172 u14 14),Z1539,Z1539⟩,⟨Z2435,Z6707,Z2435,Z2435⟩,⟨Z3240,(R (R Z7770 u99 99) u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u52 Z1004 52),Z4656,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u162 162),Z5500,(R (R (R Z1734 u2 2) u38 38) u162 162),(R (R (R Z1734 u2 2) u38 38) u162 162)⟩,⟨(R u56 (R u52 Z2653 52) 56),Z7084,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩,Z3579⟩⟩,⟨⟨⟨Z182,Z4082,Z182,Z182⟩,⟨(R u56 Z1214 56),(R Z4839 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2117,Z6148,Z2117,Z2117⟩,⟨(R u56 (R u52 Z2877 52) 56),(R Z7513 u99 99),(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨(R u16 (R u10 Z566 10) 16),Z4286,(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨(R u91 Z1421 91),(R Z5089 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),Z6558,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3143 121),Z7681,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4526,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1559 27),Z5322,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2511 u177 177),Z6800,(R Z2511 u177 177),(R Z2511 u177 177)⟩,⟨Z3268,(R Z7805 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R Z1040 u116 116),Z4700,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1788 u163 163),Z5656,(R Z1788 u163 163),(R Z1788 u163 163)⟩,⟨(R u37 Z2703 37),(R Z7119 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R (R Z4756 u8 8) u14 14),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1889 101),Z5774,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2784,(R Z7147 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z334,(R Z4132 u14 14),Z334,Z334⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4888 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),Z6290,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2945 121),(R Z7543 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z669,Z4368,Z669,Z669⟩,⟨Z1496,(R Z5120 u14 14),Z1496,Z1496⟩,⟨Z2371,(R Z6606 u104 104),Z2371,Z2371⟩,⟨Z3187,Z7720,Z3187,Z3187⟩⟩,⟨⟨Z923,Z4572,Z923,Z923⟩,⟨(R u16 Z1618 16),Z5405,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2584,(R Z6840 u104 104),Z2584,Z2584⟩,Z3296⟩⟩,⟨⟨⟨Z88,(R Z3998 u8 8),Z88,Z88⟩,⟨(R Z1147 u70 70),(R Z4777 u8 8),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u101 Z1937 101),Z5984,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2813 56),(R Z7335 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4168 u14 14),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1356 u74 74),Z4939,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2261 108),Z6470,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2979 121),Z7638,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z739,Z4442,Z739,Z739⟩,⟨(R (R Z1525 u14 14) u158 158),(R Z5146 u14 14),(R (R Z1525 u14 14) u158 158),(R (R Z1525 u14 14) u158 158)⟩,⟨Z2414,Z6654,Z2414,Z2414⟩,⟨Z3206,(R Z7746 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u91 Z967 91),Z4614,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1656 u80 80),Z5461,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2606,(R Z6862 u104 104),Z2606,Z2606⟩,Z3341⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),(R Z4038 u8 8),(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,⟨(R Z1196 u85 85),(R Z4802 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u56 Z2019 56),Z6114,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 (R u52 Z2865 52) 56),(R Z7374 u104 104),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R Z534 u139 139),Z4230,(R Z534 u139 139),(R Z534 u139 139)⟩,⟨(R u91 Z1390 91),(R Z5075 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),Z6532,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3100 u116 116),(R Z7659 u99 99),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z796 16),Z4492,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1543,(R Z5180 u14 14),Z1543,Z1543⟩,⟨Z2443,(R Z6740 u104 104),Z2443,Z2443⟩,⟨Z3247,(R (R Z7775 u99 99) u104 104),Z3247,Z3247⟩⟩,⟨⟨Z1010,Z4670,Z1010,Z1010⟩,⟨Z1750,Z5548,Z1750,Z1750⟩,⟨(R u52 Z2657 52),Z7089,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3596⟩⟩,⟨⟨⟨Z187,Z4094,Z187,Z187⟩,⟨Z1228,(R Z4849 u8 8),Z1228,Z1228⟩,⟨(R u10 Z2136 10),Z6159,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 Z2915 57),Z7521,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4302,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1425 91),(R Z5093 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),Z6566,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3155,(R Z7689 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z896,Z4532,Z896,Z896⟩,⟨(R u27 Z1566 27),Z5342,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z6818,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u56 Z3272 56),(R Z7810 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u21 Z1057 21),Z4724,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z1819,Z5669,Z1819,Z1819⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7125,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3976 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1111 6),(R (R Z4760 u8 8) u14 14),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1893 101),Z5797,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2797,Z7158,Z2797,Z2797⟩⟩,⟨⟨Z349,(R Z4140 u14 14),Z349,Z349⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4902 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2222 u99 99),(R Z6368 u99 99),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 Z2950 57),Z7554,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u80 80),Z4400,(R (R (R Z719 u70 70) u74 74) u80 80),(R (R (R Z719 u70 70) u74 74) u80 80)⟩,⟨Z1501,(R Z5126 u14 14),Z1501,Z1501⟩,⟨Z2377,(R Z6611 u104 104),Z2377,Z2377⟩,⟨Z3194,Z7726,Z3194,Z3194⟩⟩,⟨⟨Z927,Z4584,Z927,Z927⟩,⟨(R u16 Z1626 16),Z5421,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2588 u116 116),Z6846,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4006 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1160 21),(R Z4786 u8 8),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1960 37),(R Z5996 u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2850,Z7352,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z443 65),(R Z4184 u14 14),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),Z4980,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2265 108),Z6486,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7643 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z765,Z4450,Z765,Z765⟩,⟨Z1530,(R Z5152 u14 14),Z1530,Z1530⟩,⟨Z2427,Z6670,Z2427,Z2427⟩,⟨Z3210,Z7757,Z3210,Z3210⟩⟩,⟨⟨(R u91 Z979 91),Z4624,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5468,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6873,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3563⟩⟩,⟨⟨⟨Z173,(R Z4046 u8 8),Z173,Z173⟩,⟨(R Z1200 u85 85),(R Z4812 u8 8),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2067 57),Z6132,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2869 56),Z7396,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4250,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1395 27),(R Z5079 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2287 37),(R Z6537 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3112 57),(R Z7665 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144),Z4508,(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u144 144)⟩,⟨Z1547,Z5214,Z1547,Z1547⟩,⟨(R u16 Z2450 16),Z6767,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3259,(R Z7786 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z1026,Z4676,Z1026,Z1026⟩,⟨Z1759,Z5601,Z1759,Z1759⟩,⟨(R u52 Z2661 52),Z7108,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3617⟩⟩,⟨⟨⟨Z191,Z4104,Z191,Z191⟩,⟨Z1235,(R Z4858 u8 8),Z1235,Z1235⟩,⟨Z2148,Z6168,Z2148,Z2148⟩,⟨(R u121 Z2932 121),Z7526,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z634,Z4310,Z634,Z634⟩,⟨(R u91 Z1429 91),(R Z5097 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2335,(R (R Z6571 u99 99) u104 104),Z2335,Z2335⟩,⟨Z3172,Z7695,Z3172,Z3172⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z4546,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u91 Z1585 91),Z5353,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2547,Z6823,Z2547,Z2547⟩,⟨Z3276,(R Z7817 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R Z4733 u8 8) u14 14),(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨Z1825,Z5722,Z1825,Z1825⟩,⟨(R u101 Z2732 101),Z7131,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R u6 Z1098 6) 21),(R Z4745 u8 8),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u52 Z1837 52),Z5750,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2753,(R (R Z7137 u99 99) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z300,Z4118,Z300,Z300⟩,⟨Z1248,(R Z4866 u8 8),Z1248,Z1248⟩,⟨(R Z2168 u74 74),(R Z6262 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2938 121),(R Z7533 u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z645,Z4332,Z645,Z645⟩,⟨(R u21 Z1461 21),(R Z5110 u14 14),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R (R Z2355 u14 14) u38 38) u174 174),(R Z6584 u99 99),(R (R (R Z2355 u14 14) u38 38) u174 174),(R (R (R Z2355 u14 14) u38 38) u174 174)⟩,⟨Z3179,(R Z7704 u99 99),Z3179,Z3179⟩⟩,⟨⟨Z913,Z4556,Z913,Z913⟩,⟨(R u91 Z1596 91),Z5375,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2555 52),(R Z6830 u99 99),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨(R u56 Z3281 56),Z7841,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3986 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R (R Z4766 u8 8) u14 14),Z1134,Z1134⟩,⟨(R u101 Z1898 101),Z5872,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2802 u120 120),Z7165,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),(R Z4150 u14 14),(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨(R u10 Z1324 10),(R Z4909 u14 14),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2254 108),Z6454,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2956 57),Z7564,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z726 16),Z4424,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1509,(R Z5135 u14 14),Z1509,Z1509⟩,⟨Z2382,(R Z6620 u104 104),Z2382,Z2382⟩,⟨Z3199,(R Z7736 u99 99),Z3199,Z3199⟩⟩,⟨⟨Z932,Z4594,Z932,Z932⟩,⟨Z1643,Z5441,Z1643,Z1643⟩,⟨(R Z2593 u116 116),(R Z6853 u99 99),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4020 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,(R Z4793 u8 8),Z1181,Z1181⟩,⟨(R u37 Z1971 37),Z6018,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2857 u120 120),(R (R Z7362 u99 99) u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u10 Z475 10),Z4198,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1382 91),(R Z5058 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2270 108),Z6496,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7650,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4464,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1536,(R Z5164 u14 14),Z1536,Z1536⟩,⟨Z2432,Z6702,Z2432,Z2432⟩,⟨Z3234,Z7766,Z3234,Z3234⟩⟩,⟨⟨(R u52 Z993 52),Z4644,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5493,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2650 52),Z7056,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3572⟩⟩,⟨⟨⟨Z179,Z4070,Z179,Z179⟩,⟨Z1206,(R Z4831 u8 8),Z1206,Z1206⟩,⟨(R u121 Z2106 121),(R Z6139 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2874 56),Z7507,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4272,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),(R Z5085 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z6546,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3137 121),Z7677,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4520,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1552,Z5297,Z1552,Z1552⟩,⟨(R u108 Z2467 108),Z6796,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3265,(R Z7795 u99 99),Z3265,Z3265⟩⟩,⟨⟨(R Z1037 u116 116),Z4690,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1773,Z5635,Z1773,Z1773⟩,⟨(R u56 (R u52 Z2666 52) 56),Z7115,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1102 21),(R (R Z4753 u8 8) u14 14),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1880 37),Z5768,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2768 56),(R Z7143 u99 99),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R Z4128 u14 14),(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R Z1252 u120 120),(R Z4884 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2191 u44 44),Z6282,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2942 121),(R Z7538 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z665,Z4358,Z665,Z665⟩,⟨Z1483,(R Z5115 u14 14),Z1483,Z1483⟩,⟨Z2367,(R Z6596 u99 99),Z2367,Z2367⟩,⟨Z3183,(R Z7710 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z920,Z4566,Z920,Z920⟩,⟨Z1606,Z5380,Z1606,Z1606⟩,⟨Z2573,Z6836,Z2573,Z2573⟩,⟨Z3291,Z7852,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3992 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1144 u70 70) u85 85),(R Z4772 u8 8),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u101 Z1903 101),Z5966,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2806,(R Z7311 u99 99),Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),(R Z4162 u14 14),(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨Z1351,(R Z4915 u14 14),Z1351,Z1351⟩,⟨(R u108 Z2258 108),(R Z6462 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2976 121),(R Z7634 u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4432,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1518,(R Z5141 u14 14),Z1518,Z1518⟩,⟨Z2401,(R Z6626 u104 104),Z2401,Z2401⟩,⟨Z3203,(R Z7742 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z936,Z4604,Z936,Z936⟩,⟨(R Z1653 u80 80),Z5452,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u52 Z2600 52),(R Z6858 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4028 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R Z4799 u8 8),Z1193,Z1193⟩,⟨(R u101 Z1998 101),Z6026,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2862 56),(R Z7369 u99 99),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138),Z4216,(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u14 14) u138 138)⟩,⟨(R u91 Z1387 91),(R Z5072 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),Z6514,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3090 108),(R Z7655 u99 99),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 Z783 16),Z4480,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1540,(R Z5175 u14 14),Z1540,Z1540⟩,⟨Z2437,Z6736,Z2437,Z2437⟩,⟨Z3241,(R (R Z7771 u99 99) u104 104),Z3241,Z3241⟩⟩,⟨⟨(R u52 Z1005 52),Z4662,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u162 162),Z5506,(R (R (R Z1735 u2 2) u38 38) u162 162),(R (R (R Z1735 u2 2) u38 38) u162 162)⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7085,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3589⟩⟩,⟨⟨⟨Z184,Z4084,Z184,Z184⟩,⟨(R u56 Z1216 56),(R Z4842 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u10 Z2124 10),Z6150,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u56 (R u52 Z2878 52) 56),(R Z7514 u104 104),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨(R u16 Z570 16),Z4290,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1422 91),(R Z5090 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),Z6561,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3144 121),Z7685,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4527,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1560 27),Z5324,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2516 121),Z6803,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u56 Z3269 56),(R Z7806 u104 104),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R Z1041 u116 116),Z4704,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1789 u163 163),Z5661,(R Z1789 u163 163),(R Z1789 u163 163)⟩,⟨(R u37 Z2706 37),(R Z7120 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1107 6),(R (R Z4757 u8 8) u14 14),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u101 Z1890 101),Z5776,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2786,(R Z7149 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z335,(R Z4134 u14 14),Z335,Z335⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4891 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2200 108),Z6356,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2946,(R Z7544 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z670,Z4384,Z670,Z670⟩,⟨(R Z1498 u85 85),(R Z5121 u14 14),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2374,(R Z6608 u104 104),Z2374,Z2374⟩,⟨Z3188,Z7722,Z3188,Z3188⟩⟩,⟨⟨Z924,Z4578,Z924,Z924⟩,⟨(R u16 Z1620 16),Z5409,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2585,Z6842,Z2585,Z2585⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4000 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R Z4783 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1939 101),Z5986,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2815 56),Z7338,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z4178 u14 14),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1357 u74 74),Z4947,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2262 108),Z6472,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2980 121),Z7640,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z761,Z4444,Z761,Z761⟩,⟨(R (R Z1526 u14 14) u158 158),(R Z5148 u14 14),(R (R Z1526 u14 14) u158 158),(R (R Z1526 u14 14) u158 158)⟩,⟨Z2417,Z6662,Z2417,Z2417⟩,⟨Z3207,(R Z7747 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u91 Z971 91),Z4616,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1657 u80 80),Z5462,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2633,Z6869,Z2633,Z2633⟩,Z3512⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),(R Z4040 u8 8),(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,⟨(R Z1197 u85 85),(R Z4803 u8 8),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u56 Z2028 56),Z6122,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 (R u52 Z2866 52) 56),(R Z7375 u104 104),(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨(R u91 Z541 91),Z4242,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),(R Z5076 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2281 37),(R Z6533 u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3105,(R Z7661 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144),Z4496,(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144),(R (R u16 (R (R Z798 u8 8) u14 14) 16) u144 144)⟩,⟨Z1544,(R Z5184 u14 14),Z1544,Z1544⟩,⟨(R u16 Z2444 16),Z6742,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3251,(R Z7782 u99 99),Z3251,Z3251⟩⟩,⟨⟨Z1016,Z4671,Z1016,Z1016⟩,⟨Z1751,Z5587,Z1751,Z1751⟩,⟨(R u56 (R u52 Z2658 52) 56),Z7092,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3614⟩⟩,⟨⟨⟨Z188,Z4096,Z188,Z188⟩,⟨Z1230,(R Z4852 u8 8),Z1230,Z1230⟩,⟨(R Z2138 u44 44),Z6160,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2929 57),(R Z7522 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4304,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1426 91),(R Z5094 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z6568,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3158,Z7691,Z3158,Z3158⟩⟩,⟨⟨Z898,Z4536,Z898,Z898⟩,⟨(R u27 Z1571 27),Z5345,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2537,Z6819,Z2537,Z2537⟩,⟨(R u56 Z3273 56),(R Z7811 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),Z4726,(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨(R u52 Z1821 52),Z5691,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7127,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3978 u8 8) u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u6 Z1112 6),(R (R Z4761 u8 8) u14 14),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u101 Z1894 101),Z5850,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2798,Z7160,Z2798,Z2798⟩⟩,⟨⟨Z350,(R Z4142 u14 14),Z350,Z350⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4903 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2250 108),(R Z6370 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2951 57),Z7555,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4404,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1502,(R Z5127 u14 14),Z1502,Z1502⟩,⟨Z2378,(R Z6612 u104 104),Z2378,Z2378⟩,⟨Z3195,Z7731,Z3195,Z3195⟩⟩,⟨⟨Z928,Z4586,Z928,Z928⟩,⟨Z1628,Z5431,Z1628,Z1628⟩,⟨(R Z2589 u116 116),Z6847,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4008 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1163 21),(R Z4787 u8 8),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1961 37),(R Z5998 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2853 u120 120),(R Z7353 u99 99),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4186 u14 14),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1378 91),Z4985,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2266 108),Z6490,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7644 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z768,Z4452,Z768,Z768⟩,⟨Z1532,(R Z5154 u14 14),Z1532,Z1532⟩,⟨Z2428,Z6672,Z2428,Z2428⟩,⟨Z3211,Z7758,Z3211,Z3211⟩⟩,⟨⟨(R u91 Z980 91),Z4626,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5470,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6875,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3564⟩⟩,⟨⟨⟨Z174,(R Z4048 u8 8),Z174,Z174⟩,⟨Z1201,(R Z4815 u8 8),Z1201,Z1201⟩,⟨(R u121 Z2093 121),(R Z6134 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 (R u52 Z2870 52) 56),Z7502,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4256,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1396 27),(R Z5080 u14 14),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2290 37),(R Z6538 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3118 57),(R Z7666 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z830,Z4512,Z830,Z830⟩,⟨Z1548,Z5215,Z1548,Z1548⟩,⟨(R u16 Z2451 16),(R Z6770 u99 99),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3260,(R Z7788 u99 99),Z3260,Z3260⟩⟩,⟨⟨Z1027,Z4682,Z1027,Z1027⟩,⟨Z1760,Z5606,Z1760,Z1760⟩,⟨(R u52 Z2662 52),(R Z7109 u99 99),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3619⟩⟩,⟨⟨⟨Z192,Z4110,Z192,Z192⟩,⟨Z1238,(R Z4861 u8 8),Z1238,Z1238⟩,⟨(R u108 Z2154 108),Z6238,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2933 121),Z7528,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u141 141),Z4316,(R (R (R Z639 u5 5) u14 14) u141 141),(R (R (R Z639 u5 5) u14 14) u141 141)⟩,⟨(R u91 Z1430 91),(R Z5099 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,(R (R Z6572 u99 99) u104 104),Z2341,Z2341⟩,⟨Z3173,Z7696,Z3173,Z3173⟩⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z4548,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u91 Z1586 91),Z5360,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2551,Z6824,Z2551,Z2551⟩,⟨Z3277,Z7834,Z3277,Z3277⟩⟩,⟨⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),(R Z4735 u8 8),(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R u52 Z1828 52),Z5732,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 Z2734 101),Z7132,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34105 ok34105)
