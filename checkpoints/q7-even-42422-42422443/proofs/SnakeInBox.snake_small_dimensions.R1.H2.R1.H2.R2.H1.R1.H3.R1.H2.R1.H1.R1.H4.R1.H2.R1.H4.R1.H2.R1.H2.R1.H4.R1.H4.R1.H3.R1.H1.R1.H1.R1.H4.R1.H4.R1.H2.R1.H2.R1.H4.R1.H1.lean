import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s29966 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 53328528793625) (lf 1026915282704957484) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504349) (lf 846775145766289422) (lf 33539064504349) (lf 33539064504349)) (lf 16443547813)) (node (node (lf 92919001325701) (lf 107214867136570) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154436103) (lf 7822176177757792567324) (lf 3154436103) (lf 3154436103)) (node (lf 35738356162593) (lf 6493893499862860808200) (lf 35738356162593) (lf 35738356162593)) (lf 2056371)) (node (node (lf 7674638247921714299016) (lf 1035935127954047016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103915728511141) (lf 774706003769131038) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695939) (lf 103363622961166) (lf 1695939) (lf 1695939)) (lf 17114833137)) (node (node (lf 18143888236557) (lf 116561319559252) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639461) (lf 94566053838892) (lf 3825639461) (lf 3825639461)) (lf 14430052505) (lf 3424553))) (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (node (lf 88521223381137) (lf 954873081829687368) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115557187765) (lf 10738393120) (lf 106115557187765) (lf 106115557187765)) (lf 15369576617)) (node (node (lf 1206980094170578948) (lf 878288798956634136) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339370061833) (lf 9297933718055750565916) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953559225) (lf 8117414143935113560072) (lf 12953559225) (lf 12953559225)) (lf 16980549861)) (node (node (lf 5704687645) (lf 1035935128222482476) (lf 5704687645) (lf 5704687645)) (node (lf 12819226767) (lf 6862963506918730334248) (lf 12819226767) (lf 12819226767)) (node (lf 5302181903) (lf 8117414153830718210074) (lf 5302181903) (lf 5302181903)) (lf 3383707)) (node (node (lf 6241361933) (lf 1135032463510175844) (lf 6241361933) (lf 6241361933)) (node (lf 1515699) (lf 9298239976024551850036) (lf 1515699) (lf 1515699)) (lf 14832853147) (lf 3359035))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 24741763391523) (lf 6346391613663047041048) (lf 24741763391523) (lf 24741763391523)) (node (lf 103915996946589) (lf 12616958003) (lf 103915996946589) (lf 103915996946589)) (lf 200119438573612)) (node (node (lf 9961593097067773902854) (lf 878304192388087836) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 101716705222793) (lf 837755300651417628) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630279) (lf 7674539165976971395084) (lf 1630279) (lf 1630279)) (lf 206716307161144)) (node (node (lf 14429708439) (lf 878307492533633076) (lf 14429708439) (lf 14429708439)) (node (lf 11216124835161333661736) (lf 837761897721184296) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 132505178546321) (lf 120957017227296) (lf 132505178546321) (lf 132505178546321)) (lf 3260687)) (node (node (lf 990895282651873420) (lf 83572548173848) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8120639541) (lf 126451891093600) (lf 8120639541) (lf 8120639541)) (lf 12839492374438441811996) (lf 3227975))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 125905692598437) (lf 9297933715856727310360) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341883) (lf 14765416540) (lf 8523341883) (lf 8523341883)) (lf 7583965233)) (node (node (lf 114908697059465) (lf 107212987695134) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538393350181) (lf 1134992876326617116) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399367) (lf 103363488743436) (lf 14027399367) (lf 14027399367)) (lf 8389566557)) (node (node (lf 12416393353) (lf 900827140743299136) (lf 12416393353) (lf 12416393353)) (node (lf 132504104607889) (lf 7896017206044386557996) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241820755) (lf 120958090969136) (lf 6241820755) (lf 6241820755)) (lf 3359007)) (node (node (lf 105014166282383) (lf 1080950781652107294) (lf 105014166282383) (lf 105014166282383)) (node (lf 11585104751533025091634) (lf 936823497270362120) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 139652339712158) (lf 3342673)))) (node (node (node (node (lf 155655) (lf 3391845) (lf 155655) (lf 155655)) (node (lf 53330676293661) (lf 810743600102408238) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738221977645) (lf 990890333842407438) (lf 35738221977645) (lf 35738221977645)) (lf 13208400238163494748198)) (node (node (lf 110512261177481) (lf 116561319952468) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766215) (lf 756690507358601244) (lf 11342766215) (lf 11342766215)) (node (lf 11806208975238779568176) (lf 8117261021547782684680) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9224480056518695862450)) (node (node (lf 1204243) (lf 1135014319756378152) (lf 1204243) (lf 1204243)) (node (lf 846773498580074636) (lf 837756398552432670) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1925315) (lf 7674737325460087685134) (lf 1925315) (lf 1925315)) (lf 17047716080)) (node (node (lf 4093878299) (lf 116561319755860) (lf 4093878299) (lf 4093878299)) (node (lf 103916265447589) (lf 1135001672419835948) (lf 103916265447589) (lf 103916265447589)) (lf 14362935448) (lf 3244337))) (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 864779649745649816) (lf 1080980468466057300) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 103916399665325) (lf 990890335050367008) (lf 103916399665325) (lf 103916399665325)) (lf 126459139653800)) (node (node (lf 86321394720901) (lf 878297595049787416) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318121824421) (lf 7822203199355556839452) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115288670369) (lf 7674737322161552801800) (lf 106115288670369) (lf 106115288670369)) (lf 16443547829)) (node (node (lf 10182981059645553131524) (lf 1135014320024813612) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 35737416622125) (lf 8412490009113151242280) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448463) (lf 7674737332057157451802) (lf 14027448463) (lf 14027448463)) (lf 3260681)) (node (node (lf 103914654638235) (lf 1135033563021803622) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023609) (lf 102262635233338) (lf 2023609) (lf 2023609)) (lf 16846119067) (lf 3277117))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 29140078370853) (lf 711652310450946072) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084401006900703232156) (lf 891816088298897468) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8523751471)) (node (node (lf 96217938927759) (lf 963877533110681628) (lf 96217938927759) (lf 96217938927759)) (node (lf 6789194545579406164104) (lf 7822320292945868685340) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98530627489893313900199942) (lf 87970325725196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389615675)) (node (node (lf 2214797335) (lf 1080971125033140276) (lf 2214797335) (lf 2214797335)) (node (lf 106114751783081) (lf 9298023796645367906344) (lf 106114751783081) (lf 106114751783081)) (node (lf 1080978823360118928) (lf 7305703376888051138596) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195157)) (node (node (lf 18144022454287) (lf 774704907478728732) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825541145) (lf 1144039658134372452) (lf 3825541145) (lf 3825541145)) (lf 1135028616763703500) (lf 3424585))) (node (node (node (lf 40134926082057) (lf 13087014923) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229502117) (lf 8855392002071987912728) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575611) (lf 936857582130823238) (lf 12953575611) (lf 12953575611)) (lf 1007733)) (node (node (lf 88520417976457) (lf 774711499381112872) (lf 88520417976457) (lf 88520417976457)) (node (lf 4094042157) (lf 1026906485001322524) (lf 4094042157) (lf 4094042157)) (node (lf 13490512009) (lf 114358605185036) (lf 13490512009) (lf 13490512009)) (lf 16980599005)) (node (node (lf 85231410240267290920763402) (lf 1035935129564659776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8855301943827497287824) (lf 7822257251347178405932) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16443482325) (lf 108864268189756) (lf 16443482325) (lf 16443482325)) (lf 3211553)) (node (node (lf 10671579287) (lf 783718703803252776) (lf 10671579287) (lf 10671579287)) (node (lf 12819341499) (lf 806232303625043980) (lf 12819341499) (lf 12819341499)) (lf 193520556802080) (lf 3424599)))) (node (node (node (node (lf 548883) (lf 3359079) (lf 548883) (lf 548883)) (node (lf 10625756967207516225564) (lf 1080962876280012852) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311901) (lf 12013748250) (lf 68723839311901) (lf 68723839311901)) (lf 16175128805)) (node (node (lf 7379454313395251101828) (lf 126456924602470) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15503515783) (lf 6641602571436743295004) (lf 15503515783) (lf 15503515783)) (node (lf 11806208974138999439392) (lf 90169080578056) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 8121131093)) (node (node (lf 5570256915) (lf 878304193461829676) (lf 5570256915) (lf 5570256915)) (node (lf 3288719375) (lf 900806793335734302) (lf 3288719375) (lf 3288719375)) (node (lf 14027432077) (lf 87971265249306) (lf 14027432077) (lf 14027432077)) (lf 17047617728)) (node (node (lf 51131384569883) (lf 131954482479200) (lf 51131384569883) (lf 51131384569883)) (node (lf 1098981675520925874) (lf 864786792409727022) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 8255152219) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 1080989264559079524) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 11006828580) (lf 139100906021037) (lf 139100906021037)) (lf 2056427)) (node (node (lf 112710479093893) (lf 107212585041944) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879653543) (lf 9297942725255005323292) (lf 11879653543) (lf 11879653543)) (node (lf 7121298999747529801888) (lf 78074720927756) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1040503)) (node (node (lf 5838725143) (lf 900827139535339566) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446959) (lf 810740298346299432) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 96767761055776) (lf 1712209) (lf 1712209)) (lf 3195149)) (node (node (lf 121508719730843) (lf 1144046259834699888) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564839) (lf 9298113886230101524552) (lf 1564839) (lf 1564839)) (lf 68725718605853) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 55528894341157) (lf 9297870665461944008728) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808193998979228) (lf 13289021510) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1648386740367179822)) (node (node (lf 927837191354318991) (lf 1080949679992627228) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12550791331) (lf 8412670146501176623132) (lf 12550791331) (lf 12550791331)) (node (lf 7896134315035445444742) (lf 6936714439023520940044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16980599019)) (node (node (lf 3825410057) (lf 878307492936286266) (lf 3825410057) (lf 3825410057)) (node (lf 132503030849681) (lf 92367030583336) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107603027) (lf 108862657576996) (lf 6107603027) (lf 6107603027)) (lf 3326229)) (node (node (lf 10551681742394114621454) (lf 85771571429404) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 12416622761) (lf 806241099449761800) (lf 12416622761) (lf 12416622761)) (lf 9298154428528259072156) (lf 3195211))) (node (node (node (lf 9740205152083657170950) (lf 85771571191836) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8412490009117514285188) (lf 9298239960631389061144) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 5239505895649074839560) (lf 12819325103) (lf 12819325103)) (lf 2023669)) (node (node (lf 114909770817677) (lf 864783491928686632) (lf 114909770817677) (lf 114909770817677)) (node (lf 3020201997) (lf 1134992876326813724) (lf 3020201997) (lf 3020201997)) (node (lf 1646729) (lf 84671925010446) (lf 1646729) (lf 1646729)) (lf 16980549821)) (node (node (lf 102814874558611) (lf 954873085252239432) (lf 102814874558611) (lf 102814874558611)) (node (lf 483379) (lf 9371783753541599313964) (lf 483379) (lf 483379)) (node (lf 1761491) (lf 114362497499206) (lf 1761491) (lf 1761491)) (lf 3391779)) (node (node (lf 10671546511) (lf 954855489643642920) (lf 10671546511) (lf 10671546511)) (node (lf 16845856923) (lf 9395658764) (lf 16845856923) (lf 16845856923)) (lf 6913024035) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 102264246042682) (lf 106113677910173) (lf 106113677910173)) (node (lf 95507501207548606221221916) (lf 990876586591281178) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16175128745)) (node (node (lf 106507) (lf 13087408248) (lf 106507) (lf 106507)) (node (lf 26940786663433) (lf 8412490002516081475612) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691323553) (lf 7674638242969750470664) (lf 106115691323553) (lf 106115691323553)) (lf 8389566517)) (node (node (lf 945853788618670227) (lf 954870334929666092) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819243183) (lf 86869472444446) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 7674638252865355120666) (lf 5436465223) (lf 5436465223)) (lf 3227907)) (node (node (lf 33537319477261) (lf 139651063988320) (lf 33537319477261) (lf 33537319477261)) (node (lf 466967) (lf 1135002771931267118) (lf 466967) (lf 466967)) (lf 12765696388745191374874) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 6198808653873847435288) (lf 1351843) (lf 1351843)) (node (lf 139101174472885) (lf 12013928496) (lf 139101174472885) (lf 139101174472885)) (lf 8389435437)) (node (node (lf 918828891648401540) (lf 774704902311346204) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879653541) (lf 8855247889082935050268) (lf 11879653541) (lf 11879653541)) (node (lf 811075) (lf 6493947545257412608012) (lf 811075) (lf 811075)) (lf 2023655)) (node (node (lf 14429659287) (lf 1080971124630487086) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446953) (lf 7084387486198430908456) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271052884099144) (lf 7305757417884556427296) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 3326221)) (node (node (lf 121508719730829) (lf 711652313672171544) (lf 121508719730829) (lf 121508719730829)) (node (lf 9076653869361316282518) (lf 1026937271326900308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 68725718556701) (lf 3522881))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 125905424130211) (lf 7822194189957278826520) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592287) (lf 13960110160) (lf 4362592287) (lf 4362592287)) (lf 1974385)) (node (node (lf 97316511015053) (lf 878294296917508126) (lf 97316511015053) (lf 97316511015053)) (node (lf 128655344124076) (lf 9371900838335818137628) (lf 128655344124076) (lf 128655344124076)) (node (lf 1646665) (lf 6936768482219049484300) (lf 1646665) (lf 1646665)) (lf 9372081034554964132026)) (node (node (lf 10268893321) (lf 1035935129162006586) (lf 10268893321) (lf 10268893321)) (node (lf 106114751766673) (lf 1144006672785539112) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 103365904662576) (lf 14295916691) (lf 14295916691)) (lf 3162395)) (node (node (lf 105014166282395) (lf 1144000076923781148) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416524441) (lf 9127780360) (lf 12416524441) (lf 12416524441)) (lf 139652608213198) (lf 3178833))) (node (node (node (lf 92919001325703) (lf 94567664214060) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154452519) (lf 6420223628153316507676) (lf 3154452519) (lf 3154452519)) (node (lf 17114325167) (lf 6936606350433440595976) (lf 17114325167) (lf 17114325167)) (lf 2007219)) (node (node (lf 114910844559497) (lf 954870334661230632) (lf 114910844559497) (lf 114910844559497)) (node (lf 11879686285) (lf 7822176178857304195102) (lf 11879686285) (lf 11879686285)) (node (lf 1695949) (lf 90169483231246) (lf 1695949) (lf 1695949)) (lf 2089087)) (node (node (lf 981886983818403986) (lf 1080973874818842696) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1532083) (lf 954857685445673004) (lf 1532083) (lf 1532083)) (lf 14430036119) (lf 3260709)) (node (node (lf 18144022470681) (lf 810742500590780460) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026797) (lf 990890333708189708) (lf 35738222026797) (lf 35738222026797)) (lf 6778806309) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 53330676293663) (lf 1080958478233501740) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860085) (lf 9529876494) (lf 68723570860085) (lf 68723570860085)) (lf 134155788370084)) (node (node (lf 110511187370117) (lf 107215269789760) (lf 110511187370117) (lf 110511187370117)) (node (lf 6912598055) (lf 756690505747988508) (lf 6912598055) (lf 6912598055)) (node (lf 35738222010417) (lf 78074452492296) (lf 35738222010417) (lf 35738222010417)) (lf 1859795)) (node (node (lf 7674638256168252850316) (lf 1080971124227833896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318390243469) (lf 774706005379743774) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794255) (lf 108861181181966) (lf 1794255) (lf 1794255)) (lf 17114833089)) (node (node (lf 33537319477275) (lf 1026937276360065108) (lf 33537319477275) (lf 33537319477275)) (node (lf 7852204085) (lf 1135001672419639340) (lf 7852204085) (lf 7852204085)) (lf 14295834777) (lf 3457321))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 106113677893785) (lf 109960827240520) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187757) (lf 16577200160) (lf 106115557187757) (lf 106115557187757)) (lf 16174882985)) (node (node (lf 1206988890263601156) (lf 878294296514854936) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 10920724719606218145828) (lf 9371720694350722990108) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115557105825) (lf 108860778528776) (lf 106115557105825) (lf 106115557105825)) (lf 16980549845)) (node (node (lf 10182836931263069306884) (lf 1080958476085649452) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 855780697969049742) (lf 7084324435803647606824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 647183) (lf 108861986488346) (lf 647183) (lf 647183)) (lf 3178761)) (node (node (lf 6241624093) (lf 1144039662764933220) (lf 6241624093) (lf 6241624093)) (node (lf 1564857) (lf 864793389479493690) (lf 1564857) (lf 1564857)) (lf 1794259) (lf 3391803))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 29139809902627) (lf 6641539518842936737816) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971885) (lf 12617932860) (lf 139100905971885) (lf 139100905971885)) (lf 1639378441600794668)) (node (node (lf 9961593105863866925062) (lf 878307490923020316) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12416589993) (lf 9297996768450533867548) (lf 12416589993) (lf 12416589993)) (node (lf 56630687899719) (lf 8117261023746805940236) (lf 56630687899719) (lf 56630687899719)) (lf 2056315)) (node (node (lf 14429642887) (lf 900827139937992756) (lf 14429642887) (lf 14429642887)) (node (lf 97318524526761) (lf 9297996775047603634216) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080978823360118984) (lf 7674737335355692335136) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3293455)) (node (node (lf 990895282853224588) (lf 1080947483117223960) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4362543145) (lf 131949449314400) (lf 4362543145) (lf 4362543145)) (lf 121510733455517) (lf 3342663))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229469349) (lf 864774697781821464) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 14764925020) (lf 4228243487) (lf 4228243487)) (lf 1974481)) (node (node (lf 97317584773263) (lf 1035935127282958366) (lf 97317584773263) (lf 97317584773263)) (node (lf 26941055082509) (lf 1144000075715575836) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 7305757406889440149516) (lf 14027399367) (lf 14027399367)) (lf 8389566525)) (node (node (lf 828750302635278472) (lf 954870336271843392) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7084346957107568115856) (lf 8855247897879028072492) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 7852499029) (lf 7674737344151785357360) (lf 7852499029) (lf 7852499029)) (lf 3440927)) (node (node (lf 10805829775) (lf 86871083253790) (lf 10805829775) (lf 10805829775)) (node (lf 94905178124558541550665754) (lf 990866692798906376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1144034166482518174) (lf 3391829)))) (node (node (node (node (lf 286727) (lf 3457381) (lf 286727) (lf 286727)) (node (lf 53330676293657) (lf 837765197866680366) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977629) (lf 806232304564568090) (lf 35738221977629) (lf 35738221977629)) (lf 15504007367)) (node (node (lf 110512261243017) (lf 117660831580246) (lf 110512261243017) (lf 110512261243017)) (node (lf 15503532199) (lf 9297915703657241051164) (lf 15503532199) (lf 15503532199)) (node (lf 11806208975238779568160) (lf 6936696422425988169736) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 2007157)) (node (node (lf 221203) (lf 1144021519011135528) (lf 221203) (lf 221203)) (node (lf 1433647) (lf 837756400163045406) (lf 1433647) (lf 1433647)) (node (lf 1925339) (lf 8117459183229922230286) (lf 1925339) (lf 1925339)) (lf 139654890127552)) (node (node (lf 6241361947) (lf 1135023667417153620) (lf 6241361947) (lf 6241361947)) (node (lf 134702859460773) (lf 1144008871808794668) (lf 134702859460773) (lf 134702859460773)) (lf 14228717720) (lf 3260721))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 864779649745649808) (lf 1135023663994601556) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 103916399665309) (lf 846775147242684452) (lf 103916399665309) (lf 103916399665309)) (lf 131956832010408)) (node (node (lf 95118293082253) (lf 878304192119652376) (lf 95118293082253) (lf 95118293082253)) (node (lf 92919941079177) (lf 8412499009715336232988) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953526449) (lf 8117504215927661133832) (lf 12953526449) (lf 12953526449)) (lf 16443416757)) (node (node (lf 10182981059645553180676) (lf 1144021519279570988) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 62125695688749) (lf 8855211866882985787432) (lf 62125695688749) (lf 62125695688749)) (node (lf 1695943) (lf 8117504225823265783834) (lf 1695943) (lf 1695943)) (lf 3293449)) (node (node (lf 121506840682651) (lf 1144040762276560998) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564851) (lf 1026922977675739194) (lf 1564851) (lf 1564851)) (lf 1810525) (lf 3309885))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 55528357437477) (lf 8412426949922274918424) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 990895284127760444) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8523669583)) (node (node (lf 783713206245908614) (lf 107212853477404) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12550791341) (lf 900805693824106524) (lf 12550791341) (lf 12550791341)) (node (lf 98531217785703672605851654) (lf 7305631306099873546252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523833435)) (node (node (lf 1677910025) (lf 107214464286772) (lf 1677910025) (lf 1677910025)) (node (lf 97318524493969) (lf 9371810772940340330536) (lf 97318524493969) (lf 97318524493969)) (node (lf 1080978823360086160) (lf 7674638258362913259556) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3227925)) (node (node (lf 34636831121435) (lf 810733704497758236) (lf 34636831121435) (lf 34636831121435)) (node (lf 8120639529) (lf 806229004821676040) (lf 8120639529) (lf 8120639529)) (lf 995415378645057692) (lf 3457353))) (node (node (node (lf 9740061028098481635332) (lf 126456924258315) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 125906229436549) (lf 1080947480969609240) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 1112503470458011718) (lf 12953575599) (lf 12953575599)) (lf 1007699)) (node (node (lf 97316510998665) (lf 878296496611885096) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288702989) (lf 9298185919634883772444) (lf 3288702989) (lf 3288702989)) (node (lf 1712329) (lf 120955675049996) (lf 1712329) (lf 1712329)) (lf 16980598973)) (node (node (lf 85232590831888008332066826) (lf 1080971125838446656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8855301943827363070096) (lf 8412553061706957799468) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134155184283858) (lf 114361826410556) (lf 134155184283858) (lf 134155184283858)) (lf 3244321)) (node (node (lf 105014032031887) (lf 810740301567524904) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107355) (lf 738667308125552652) (lf 12685107355) (lf 12685107355)) (lf 193520556703776) (lf 3473751)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516209176) (lf 1135006071808557108) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570810925) (lf 16577151002) (lf 68723570810925) (lf 68723570810925)) (lf 15504023753)) (node (node (lf 7379454317793297612932) (lf 131951059927107) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8486285992611741450374) (lf 6862963500321660567580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421873) (lf 8117306057544056471560) (lf 106115691421873) (lf 106115691421873)) (lf 8121131061)) (node (node (lf 10403111059) (lf 864785690951942188) (lf 10403111059) (lf 10403111059)) (node (lf 3154436111) (lf 900806794946347038) (lf 3154436111) (lf 3154436111)) (node (lf 14832738445) (lf 8117288053041151606810) (lf 14832738445) (lf 14832738445)) (lf 16913400000)) (node (node (lf 2214830093) (lf 8053850123) (lf 2214830093) (lf 2214830093)) (node (lf 1098979476296319140) (lf 864786794020339758) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 6241869851) (lf 3424565))) (node (node (node (lf 106501) (lf 3424627) (lf 106501) (lf 106501)) (node (lf 2617548835) (lf 131951059992688) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021021) (lf 16577232932) (lf 139100906021021) (lf 139100906021021)) (lf 8389533797)) (node (node (lf 112711552966797) (lf 1035935126880305176) (lf 112711552966797) (lf 112711552966797)) (node (lf 11342766217) (lf 9371729701549977747484) (lf 11342766217) (lf 11342766217)) (node (lf 1597507) (lf 7674485122781442850828) (lf 1597507) (lf 1597507)) (lf 974951)) (node (node (lf 10268893331) (lf 954870335063883822) (lf 10268893331) (lf 10268893331)) (node (lf 35737416605737) (lf 810740299956912168) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412361) (lf 7674638256163890004000) (lf 53331750412361) (lf 53331750412361)) (lf 3244301)) (node (node (lf 103914654638221) (lf 138551552344184) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564823) (lf 109959216627784) (lf 1564823) (lf 1564823)) (lf 68725987057749) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 88253503491431971867082756) (lf 6346436649659320827928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 13288529990) (lf 1564735) (lf 1564735)) (lf 1648379043114500142)) (node (node (lf 927837191354310790) (lf 1080971123422527516) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15772115119) (lf 8855392004271011168284) (lf 15772115119) (lf 15772115119)) (node (lf 8486430125394151096454) (lf 90169349013516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980599003)) (node (node (lf 10330428900450345598984) (lf 900827140340645946) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751766697) (lf 1134999473396383784) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107619411) (lf 114360215797796) (lf 6107619411) (lf 6107619411)) (lf 3375385)) (node (node (lf 10551816850933027127318) (lf 1080949682140479516) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12416622745) (lf 846775145363636232) (lf 12416622745) (lf 12416622745)) (lf 1135028616360984732) (lf 3244363))) (node (node (node (lf 9740205152083657170948) (lf 107212853870620) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8412526037914533249156) (lf 6641539521041959993372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325087) (lf 5682227753418909384712) (lf 12819325087) (lf 12819325087)) (lf 2056437)) (node (node (lf 114910844559501) (lf 878307491728326696) (lf 114910844559501) (lf 114910844559501)) (node (lf 4094009357) (lf 1144000075715772444) (lf 4094009357) (lf 4094009357)) (node (lf 745551) (lf 7674539167076483022862) (lf 745551) (lf 745551)) (lf 16980353213)) (node (node (lf 837756402579759250) (lf 109964249792584) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 417827) (lf 7822284272944942678060) (lf 417827) (lf 417827)) (node (lf 14430134471) (lf 120959567364166) (lf 14430134471) (lf 14430134471)) (lf 3457315)) (node (node (lf 12819095695) (lf 92368641196072) (lf 12819095695) (lf 12819095695)) (node (lf 9224227824150620029082) (lf 12013633548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15504023779) (lf 3195229)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 88521357598865) (lf 1135009370343440442) (lf 88521357598865) (lf 88521357598865)) (node (lf 95509714830349899919622172) (lf 990876588403556378) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15503794345)) (node (node (lf 122891) (lf 138551552508028) (lf 122891) (lf 122891)) (node (lf 31339370061861) (lf 8486276978811053899804) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575601) (lf 8117360100739585015816) (lf 12953575601) (lf 12953575601)) (lf 7852564565)) (node (node (lf 5704687635) (lf 94564442988588) (lf 5704687635) (lf 5704687635)) (node (lf 11879702671) (lf 1026907584512950302) (lf 11879702671) (lf 11879702671)) (node (lf 663631) (lf 8117360110635189665818) (lf 663631) (lf 663631)) (lf 3293443)) (node (node (lf 51129505521677) (lf 1035953271707844708) (lf 51129505521677) (lf 51129505521677)) (node (lf 516135) (lf 9298185929530488422446) (lf 516135) (lf 516135)) (lf 1810651) (lf 3473719))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 6346382606463792283672) (lf 1368227) (lf 1368227)) (node (lf 106115557073053) (lf 11812134960) (lf 106115557073053) (lf 106115557073053)) (lf 200119438671972)) (node (node (lf 918828892453732493) (lf 878296495806578716) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101716168319113) (lf 7822257242551085383708) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 6936669403027247153164) (lf 1630403) (lf 1630403)) (lf 2023639)) (node (node (lf 10671546515) (lf 107214061633582) (lf 10671546515) (lf 10671546515)) (node (lf 91882494649641645491191848) (lf 7822257249148155150376) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1513271053890756686) (lf 8117414157129253093408) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 3162383)) (node (node (lf 846764701413228684) (lf 774702708455473176) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515577) (lf 9298185950421209350228) (lf 1515577) (lf 1515577)) (lf 12839366271999406669852) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 99517413499043) (lf 774702705234247704) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523358271) (lf 13959618640) (lf 8523358271) (lf 8523358271)) (lf 925777)) (node (node (lf 114908697059469) (lf 878296495940796446) (lf 114908697059469) (lf 114908697059469)) (node (lf 128655344107682) (lf 1035913683048071196) (lf 128655344107682) (lf 128655344107682)) (node (lf 44535120453641) (lf 96766418878476) (lf 44535120453641) (lf 44535120453641)) (lf 2072701)) (node (node (lf 101715631349897) (lf 1080971125435793466) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030833297) (lf 9372080988917983051816) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 7305757426680649449520) (lf 14430134419) (lf 14430134419)) (lf 3195163)) (node (node (lf 10805829787) (lf 756691608480841758) (lf 10805829787) (lf 10805829787)) (node (lf 864792845361676440) (lf 16577003528) (lf 864792845361676440) (lf 864792845361676440)) (lf 119861130412190) (lf 3211601))) (node (node (node (lf 110511187370119) (lf 107213927612460) (lf 110511187370119) (lf 110511187370119)) (node (lf 6912548903) (lf 6641584557038233780252) (lf 6912548903) (lf 6912548903)) (node (lf 17114325151) (lf 76974940848136) (lf 17114325151) (lf 17114325151)) (lf 2023651)) (node (node (lf 114910844690577) (lf 963877533915988008) (lf 114910844690577) (lf 114910844690577)) (node (lf 12684992677) (lf 756691605259616286) (lf 12684992677) (lf 12684992677)) (node (lf 1679555) (lf 96766553096206) (lf 1679555) (lf 1679555)) (lf 1720444884832141374)) (node (node (lf 981886983952621714) (lf 109964249989192) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1466531) (lf 8412670155297269645356) (lf 1466531) (lf 1466531)) (lf 14430036119) (lf 3309861)) (node (node (lf 35736342749213) (lf 837764098355052588) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026781) (lf 1112510063635562508) (lf 35738222026781) (lf 35738222026781)) (lf 7852564517) (lf 3375457))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 548869) (lf 548869)) (node (lf 35736342732825) (lf 94567664648236) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860077) (lf 12013649934) (lf 68723570860077) (lf 68723570860077)) (lf 1892455)) (node (node (lf 92919001391241) (lf 109964250185800) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766243) (lf 8412471988117571960860) (lf 11342766243) (lf 11342766243)) (node (lf 35738221944865) (lf 8117206978352254140424) (lf 35738221944865) (lf 35738221944865)) (lf 1859763)) (node (node (lf 7674638256168252850312) (lf 92367030345768) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915728511117) (lf 810734800788160542) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925327) (lf 114358739402766) (lf 1925327) (lf 1925327)) (lf 17114734785)) (node (node (lf 51129505521691) (lf 1035944475614822484) (lf 51129505521691) (lf 51129505521691)) (node (lf 4094074917) (lf 1026915281094344748) (lf 4094074917) (lf 4094074917)) (lf 14363033800) (lf 3178801))) (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (node (lf 106113677893777) (lf 1135017066924834888) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557187741) (lf 936836688792412192) (lf 106115557187741) (lf 106115557187741)) (lf 131956832239816)) (node (node (lf 1206988891270258698) (lf 774702703288090648) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 10920724715757726105608) (lf 6862972507520915324956) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12953559217) (lf 114358336749576) (lf 12953559217) (lf 12953559217)) (lf 16980549813)) (node (node (lf 10182981046451145162756) (lf 1080971124496269356) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1450033) (lf 7822194198753371848744) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 114359544709146) (lf 14027448519) (lf 14027448519)) (lf 3211529)) (node (node (lf 51131384569869) (lf 1080990367493259366) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515687) (lf 864793391090106426) (lf 1515687) (lf 1515687)) (lf 2056411) (lf 3440955))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (node (lf 55528088969251) (lf 6862900447727854010392) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905971869) (lf 12617441340) (lf 139100905971869) (lf 139100905971869)) (lf 8523751527)) (node (node (lf 9961593105864873598986) (lf 900827138327379996) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879653513) (lf 9371783744745506291740) (lf 11879653513) (lf 11879653513)) (node (lf 56629748359175) (lf 6493974566855176880140) (lf 56629748359175) (lf 56629748359175)) (lf 8523849851)) (node (node (lf 7895918115861830975622) (lf 954870335466537012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 9371783751342576058408) (lf 106114751783085) (lf 106114751783085)) (node (lf 941365585509941392) (lf 6936768495413189017636) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326223)) (node (node (lf 1302559) (lf 1134990678645768216) (lf 1302559) (lf 1302559)) (node (lf 4362543129) (lf 138546787582048) (lf 4362543129) (lf 4362543129)) (lf 121510330736797) (lf 3375433))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 125905424130181) (lf 8855301930079440338968) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341871) (lf 16577691740) (lf 8523341871) (lf 8523341871)) (lf 1974449)) (node (node (lf 114909770817679) (lf 1080971123556745246) (lf 114909770817679) (lf 114909770817679)) (node (lf 3288703013) (lf 8486529180390187106332) (lf 3288703013) (lf 3288703013)) (node (lf 1646791) (lf 8117414146134136815628) (lf 1646791) (lf 1646791)) (lf 8389369917)) (node (node (lf 1269787) (lf 107215269396544) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320616) (lf 9297969755648862617644) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1531287651155091538) (lf 8117459201921619902512) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3490079)) (node (node (lf 12819112095) (lf 1134993977180651550) (lf 12819112095) (lf 12819112095)) (node (lf 11585104750433446281242) (lf 806222408020246540) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 53332555735073) (lf 3490133)))) (node (node (node (node (lf 548871) (lf 3506533) (lf 548871) (lf 548871)) (node (lf 10625612834976808796184) (lf 95667176276014) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311925) (lf 806234503587856410) (lf 68723839311925) (lf 68723839311925)) (lf 15503777959)) (node (node (lf 6198790635083801870468) (lf 13087408224) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15503515811) (lf 9371702679952213475356) (lf 15503515811) (lf 15503515811)) (node (lf 11806208975238779502624) (lf 87970057289736) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 8389599349)) (node (node (lf 679955) (lf 878297596391964716) (lf 679955) (lf 679955)) (node (lf 3288719399) (lf 864777996316704798) (lf 3288719399) (lf 3288719399)) (node (lf 1053962173398220994) (lf 8117504219226196017166) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 17047716032)) (node (node (lf 33537051025421) (lf 1080981571400237142) (lf 33537051025421) (lf 33537051025421)) (node (lf 846777897163571364) (lf 9372080991117006307372) (lf 846777897163571364) (lf 846777897163571364)) (lf 1794139) (lf 3309873))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 864779649745617040) (lf 1080981567977685078) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 139100906021045) (lf 11006271524) (lf 139100906021045) (lf 139100906021045)) (lf 131956697792680)) (node (node (lf 112710479126669) (lf 878307490654584856) (lf 112710479126669) (lf 112710479126669)) (node (lf 11342766245) (lf 8855220867485170778140) (lf 11342766245) (lf 11342766245)) (node (lf 12953526433) (lf 6051171644292049518604) (lf 12953526433) (lf 12953526433)) (lf 1135041811574325428)) (node (node (lf 2080579607) (lf 878300895061114926) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622121) (lf 6862999535715749363752) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893165199) (lf 90170691190816) (lf 13893165199) (lf 13893165199)) (lf 3326217)) (node (node (lf 103914386186381) (lf 131954482544752) (lf 103914386186381) (lf 103914386186381)) (node (lf 1466535) (lf 105561170116672) (lf 1466535) (lf 1466535)) (lf 53332555817045) (lf 3326269))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 55528894308389) (lf 8855148807692109463576) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 1112510066856788028) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8523669551)) (node (node (lf 927828394321764486) (lf 1026927927893983260) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 15772016813) (lf 9298059818845317169180) (lf 15772016813) (lf 15772016813)) (node (lf 98531217821735768159698950) (lf 7674566187574735667212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523833403)) (node (node (lf 2214797321) (lf 1135014320561684532) (lf 2214797321) (lf 2214797321)) (node (lf 132503030849705) (lf 954855486422417448) (lf 132503030849705) (lf 132503030849705)) (node (lf 1080978823225868432) (lf 103365099356196) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3277077)) (node (node (lf 18144022421519) (lf 837755302262030364) (lf 18144022421519) (lf 18144022421519)) (node (lf 8120639513) (lf 806232303356608520) (lf 8120639513) (lf 8120639513)) (lf 1135028616763703452) (lf 3490121))) (node (node (node (lf 9740205143286557491204) (lf 13087211531) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6641602578041397330052) (lf 83570937561112) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 990900775847247923) (lf 12953575583) (lf 12953575583)) (lf 811091)) (node (node (lf 114908697043081) (lf 878300894658461736) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538124849165) (lf 9371972895929856196636) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399305) (lf 7674737324360576057356) (lf 14027399305) (lf 14027399305)) (lf 139105067049149)) (node (node (lf 85232590957988797898440714) (lf 107215269593152) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466419) (lf 837764096744439852) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 120958896275516) (lf 1761367) (lf 1761367)) (lf 3277089)) (node (node (lf 10671579279) (lf 837761899331797032) (lf 10671579279) (lf 10671579279)) (node (lf 16845873339) (lf 806234502648332300) (lf 16845873339) (lf 16845873339)) (lf 6913040483) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (node (lf 88521357631641) (lf 954865385248292922) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570810909) (lf 891797393312735258) (lf 68723570810909) (lf 68723570810909)) (lf 15504023721)) (node (node (lf 7379454317793767399558) (lf 131954482741360) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1384489) (lf 7822194192156302082076) (lf 1384489) (lf 1384489)) (node (lf 106115691421857) (lf 6936768480020026228744) (lf 106115691421857) (lf 106115691421857)) (lf 8389566565)) (node (node (lf 14161207443) (lf 878307491996762156) (lf 14161207443) (lf 14161207443)) (node (lf 4228243471) (lf 954849990474891294) (lf 4228243471) (lf 4228243471)) (node (lf 120960239378572) (lf 90170288537626) (lf 120960239378572) (lf 120960239378572)) (lf 3162371)) (node (node (lf 4093911069) (lf 13087211616) (lf 4093911069) (lf 4093911069)) (node (lf 1098981675319574692) (lf 9298113871936450363438) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 6107586587) (lf 3522869))) (node (node (node (lf 2483134469) (lf 3473779) (lf 2483134469) (lf 2483134469)) (node (lf 10699552943005363372067) (lf 138548129792120) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557138605) (lf 990890335318802468) (lf 106115557138605) (lf 106115557138605)) (lf 7584129069)) (node (node (lf 774704907479523460) (lf 1080971123154092056) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716705222821) (lf 7084360458003596869660) (lf 101716705222821) (lf 101716705222821)) (node (lf 581699) (lf 8117206980551277395980) (lf 581699) (lf 581699)) (lf 974935)) (node (node (lf 10671562903) (lf 107214061436974) (lf 10671562903) (lf 10671562903)) (node (lf 62125695672361) (lf 9297969753449839362088) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192777) (lf 8117360113933724549152) (lf 62128917192777) (lf 62128917192777)) (lf 3260685)) (node (node (lf 121506840682637) (lf 139651063988344) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023615) (lf 1135017065582428232) (lf 2023615) (lf 2023615)) (lf 53332555767837) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044026257412) (lf 756688306724732952) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 16577511494) (lf 4362592315) (lf 4362592315)) (lf 1648386740366983214)) (node (node (lf 79724190736521) (lf 107212853674012) (lf 79724190736521) (lf 79724190736521)) (node (lf 102266259734690) (lf 954848890963263516) (lf 102266259734690) (lf 102266259734690)) (node (lf 8486466154191170060422) (lf 7674584201973245181964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980598971)) (node (node (lf 88520954929289) (lf 954870335869190202) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318390276241) (lf 9298185926231953539112) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107586579) (lf 120957285662756) (lf 6107586579) (lf 6107586579)) (lf 3424537)) (node (node (lf 10551816850933027094542) (lf 85771571626012) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12953526441) (lf 9127223304) (lf 12953526441) (lf 12953526441)) (lf 17114521807) (lf 3260747))) (node (node (node (lf 84122371432583) (lf 107212988088350) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526040113556504708) (lf 9371657643955939688476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 6051162634893771505672) (lf 17114325179) (lf 17114325179)) (lf 2007267)) (node (node (lf 97317584773257) (lf 900827139132686376) (lf 97317584773257) (lf 97317584773257)) (node (lf 11879686309) (lf 9372080982320913285148) (lf 11879686309) (lf 11879686309)) (node (lf 647179) (lf 87970459942926) (lf 647179) (lf 647179)) (lf 139104664395965)) (node (node (lf 981871590655615122) (lf 1026930679290298440) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 417811) (lf 864785692898099244) (lf 417811) (lf 417811)) (node (lf 1761479) (lf 120960238452816) (lf 1761479) (lf 1761479)) (lf 3195173)) (node (node (lf 7010483411371519295630) (lf 1080956279210246184) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548349) (lf 9396215820) (lf 1548349) (lf 1548349)) (lf 8634112179769926238370) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 1026926277821235264) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714816837451367415836) (lf 10737836064) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 16175112393)) (node (node (lf 221195) (lf 139651064135806) (lf 221195) (lf 221195)) (node (lf 26940786647049) (lf 8855211860285916020764) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575585) (lf 103363220307976) (lf 12953575585) (lf 12953575585)) (lf 7852564533)) (node (node (lf 3557007385) (lf 107213927219244) (lf 3557007385) (lf 3557007385)) (node (lf 105015240155279) (lf 1134993975838441502) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465167) (lf 103364428267546) (lf 5436465167) (lf 5436465167)) (lf 3514795)) (node (node (lf 51131384602653) (lf 1080989267981631588) (lf 51131384602653) (lf 51131384602653)) (node (lf 516119) (lf 1135002771931463726) (lf 516119) (lf 516119)) (lf 14832853203) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (node (lf 1859747) (lf 6641530511643681980440) (lf 1859747) (lf 1859747)) (node (lf 139101174472877) (lf 16577331248) (lf 139101174472877) (lf 139101174472877)) (lf 200118633267244)) (node (node (lf 918828892453707908) (lf 878297595318222876) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416524453) (lf 8412553052910864777244) (lf 12416524453) (lf 12416524453)) (node (lf 1728707) (lf 84671790792716) (lf 1728707) (lf 1728707)) (lf 206716307161204)) (node (node (lf 14429642899) (lf 1144021519413788718) (lf 14429642899) (lf 14429642899)) (node (lf 11216124826914795126824) (lf 837761896110571560) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 114912724066449) (lf 108862389141536) (lf 114912724066449) (lf 114912724066449)) (lf 3211535)) (node (node (lf 990879889489084556) (lf 864774701003046936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362543157) (lf 1135023662652391508) (lf 4362543157) (lf 4362543157)) (lf 12839492374438441861148) (lf 3162439))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 125906229436579) (lf 8855211858086892765208) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228341807) (lf 16577593424) (lf 4228341807) (lf 4228341807)) (lf 925745)) (node (node (lf 88520417992841) (lf 878307491057238046) (lf 88520417992841) (lf 88520417992841)) (node (lf 128655344124066) (lf 1080949679992864796) (lf 128655344124066) (lf 128655344124066)) (node (lf 180324806475784) (lf 7674638245168773726220) (lf 180324806475784) (lf 180324806475784)) (lf 8389615709)) (node (node (lf 10805780617) (lf 107214866939962) (lf 10805780617) (lf 10805780617)) (node (lf 106114751733905) (lf 6862999537914772619308) (lf 106114751733905) (lf 106114751733905)) (node (lf 8043744303020015894674) (lf 108863462883376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3277083)) (node (node (lf 88521357582479) (lf 783713206245113886) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 891811141637423112) (lf 1531963) (lf 1531963)) (lf 139652608213150) (lf 3244369))) (node (node (node (lf 84122371432581) (lf 107214061830190) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154436131) (lf 6862945485923151052828) (lf 3154436131) (lf 3154436131)) (node (lf 1581121) (lf 7305541231908302716936) (lf 1581121) (lf 1581121)) (lf 2056419)) (node (node (lf 6493974569610265067656) (lf 107213658783784) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11611185293) (lf 756691606870229022) (lf 11611185293) (lf 11611185293)) (node (lf 1794253) (lf 7674638246268285353998) (lf 1794253) (lf 1794253)) (lf 2089211)) (node (node (lf 1286173) (lf 1135017070347386952) (lf 1286173) (lf 1286173)) (node (lf 1466515) (lf 9298113870836938735660) (lf 1466515) (lf 1466515)) (lf 14430150857) (lf 3375401)) (node (node (lf 53328528793629) (lf 864785696119324716) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311931) (lf 806232303759261710) (lf 68723839311931) (lf 68723839311931)) (lf 1603345245797105700) (lf 3408225))))) (node (node (node (node (node (lf 90119) (lf 3375461) (lf 90119) (lf 90119)) (node (lf 53328528777241) (lf 1135001673762045996) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860061) (lf 16577052686) (lf 68723570860061) (lf 68723570860061)) (lf 6913024071)) (node (node (lf 110511187435657) (lf 116557896908867) (lf 110511187435657) (lf 110511187435657)) (node (lf 11745435815) (lf 8855193845887406506012) (lf 11745435815) (lf 11745435815)) (node (lf 35737953509409) (lf 84671522357256) (lf 35737953509409) (lf 35737953509409)) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 107213658980392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915460010125) (lf 810734802398773278) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794243) (lf 120955809267726) (lf 1794243) (lf 1794243)) (lf 16980517057)) (node (node (lf 1946378253) (lf 1080980471888609364) (lf 1946378253) (lf 1946378253)) (node (lf 93091568025198314593337380) (lf 9298185928430976794668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14363033752) (lf 3211569))) (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (node (lf 106113677861009) (lf 116557897007188) (lf 106113677861009) (lf 106113677861009)) (node (lf 139101174472891) (lf 936836691409895456) (lf 139101174472891) (lf 139101174472891)) (lf 131956832239784)) (node (node (lf 9887652997285959254020) (lf 878296495538143256) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 10920724719606218145800) (lf 7084333436405832597532) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953559201) (lf 120955406614536) (lf 12953559201) (lf 12953559201)) (lf 16443547861)) (node (node (lf 10182981059645553180690) (lf 107213927415852) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 26941189365801) (lf 774711501327269928) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712335) (lf 120956614574106) (lf 1712335) (lf 1712335)) (lf 3227913)) (node (node (lf 88521223397517) (lf 126456924405862) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515671) (lf 954865383637680186) (lf 1515671) (lf 1515671)) (lf 1794203) (lf 3522875))) (node (node (node (lf 1543626759) (lf 3506553) (lf 1543626759) (lf 1543626759)) (node (lf 55528894275619) (lf 7084261376612771282968) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905906333) (lf 16577429564) (lf 139100905906333) (lf 139100905906333)) (lf 7584145455)) (node (node (lf 96216999387271) (lf 954870333855924252) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416524425) (lf 8855301932278463594524) (lf 12416524425) (lf 12416524425)) (node (lf 98531217821735768226848834) (lf 6936696424625011425292) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8389615707)) (node (node (lf 1253401) (lf 1026927929504596020) (lf 1253401) (lf 1253401)) (node (lf 97318524526737) (lf 864783495485456424) (lf 97318524526737) (lf 97318524526737)) (node (lf 8855378520966094717072) (lf 96768029491236) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3178773)) (node (node (lf 18144022454295) (lf 756690508969213980) (lf 18144022454295) (lf 18144022454295)) (node (lf 8120705081) (lf 1135032458745413732) (lf 8120705081) (lf 8120705081)) (lf 139103053717661) (lf 3408201))) (node (node (node (lf 40134925950983) (lf 109964249595915) (lf 40134925950983) (lf 40134925950983)) (node (lf 99517413499013) (lf 864774699392434200) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 936857579513495603) (lf 8523341855) (lf 8523341855)) (lf 16174948529)) (node (node (lf 114910844559503) (lf 774711497837576203) (lf 114910844559503) (lf 114910844559503)) (node (lf 33538393350157) (lf 8855464061865049227292) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512009) (lf 108861046964236) (lf 13490512009) (lf 13490512009)) (lf 14020088513050675216444)) (node (node (lf 32437673631771) (lf 1026927930309902400) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855234388183685070992) (lf 7084387488397454164012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832804051) (lf 8117504237917893689392) (lf 14832804051) (lf 14832804051)) (lf 3522847)) (node (node (lf 87421577519247) (lf 774711504548495400) (lf 87421577519247) (lf 87421577519247)) (node (lf 11585104751532957909018) (lf 806229005090111500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 193520556802128) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (node (lf 10625756950164884652056) (lf 864790094165835828) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311917) (lf 846775146571595802) (lf 68723839311917) (lf 68723839311917)) (lf 1108012517094375590)) (node (node (lf 7379382255801213173892) (lf 125357412974692) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503581351) (lf 6420241642551826022428) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238511067168) (lf 7674566185375712411656) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 8121131109)) (node (node (lf 1812127763) (lf 878300894926897196) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 864777997927317534) (lf 4228259887) (lf 4228259887)) (node (lf 14832771277) (lf 6936696432321592819738) (lf 14832771277) (lf 14832771277)) (lf 139654890127552)) (node (node (lf 51129237069837) (lf 126456924258400) (lf 51129237069837) (lf 51129237069837)) (node (lf 9002857885867424759972) (lf 8412553062806469427246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6241869907) (lf 3326257))) (node (node (node (lf 73733) (lf 3482023) (lf 73733) (lf 73733)) (node (lf 864779649611399312) (lf 138548129792096) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 103916399599773) (lf 12013830180) (lf 103916399599773) (lf 103916399599773)) (lf 1925347)) (node (node (lf 112711552868493) (lf 900827138058944536) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121824393) (lf 783712105122873372) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953460897) (lf 6493893502061884063756) (lf 12953460897) (lf 12953460897)) (lf 991351)) (node (node (lf 5838675991) (lf 878307492130979886) (lf 5838675991) (lf 5838675991)) (node (lf 62125695688745) (lf 7084360464600666636328) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695887) (lf 6936768493214165762080) (lf 1695887) (lf 1695887)) (lf 3178765)) (node (node (lf 121506572230797) (lf 1135039060579942512) (lf 121506572230797) (lf 121506572230797)) (node (lf 1466519) (lf 954873078608461896) (lf 1466519) (lf 1466519)) (lf 68725987057755) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 55528088969221) (lf 711652312061558808) (lf 55528088969221) (lf 55528088969221)) (node (lf 9298023808194401632412) (lf 13288128563) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1648386740367179854)) (node (node (lf 927837190414786694) (lf 1035935127148740636) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 15772115117) (lf 954848889352650780) (lf 15772115117) (lf 15772115117)) (node (lf 8486466157489772093634) (lf 8117288045344570212364) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 17114833147)) (node (node (lf 3825475609) (lf 1144021519816441908) (lf 3825475609) (lf 3825475609)) (node (lf 106114751783057) (lf 9298113868637915480104) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 7305757420083579682852) (lf 5839167571) (lf 5839167571)) (lf 3293461)) (node (node (lf 34636831121423) (lf 954848892573876252) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953526453) (lf 806234502379896840) (lf 12953526453) (lf 12953526453)) (lf 1135028616763637916) (lf 3162443))) (node (node (node (lf 9740205152082650513412) (lf 107212585435160) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8412526040113757855906) (lf 8855464059666025971736) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 990900777659367494) (lf 17114341567) (lf 17114341567)) (lf 111830139851395718072385586)) (node (node (lf 97317584773261) (lf 878304193193394216) (lf 97317584773261) (lf 97317584773261)) (node (lf 4094009381) (lf 9298239962830412316700) (lf 4094009381) (lf 4094009381)) (node (lf 14027399305) (lf 8117504218126684389388) (lf 14027399305) (lf 14027399305)) (lf 16980549853)) (node (node (lf 102815008792731) (lf 1135014321366990912) (lf 102815008792731) (lf 102815008792731)) (node (lf 434227) (lf 9297996777246626889772) (lf 434227) (lf 434227)) (node (lf 1540295949585891350) (lf 7674737350748855124028) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3326241)) (node (node (lf 12819095707) (lf 864783497096069160) (lf 12819095707) (lf 12819095707)) (node (lf 12819325083) (lf 738667312688955404) (lf 12819325083) (lf 12819325083)) (lf 6778806307) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (node (lf 88521357631633) (lf 102264245846074) (lf 88521357631633) (lf 88521357631633)) (node (lf 68723570745373) (lf 891797396601225242) (lf 68723570745373) (lf 68723570745373)) (lf 16175128777)) (node (node (lf 7379454317793767399556) (lf 9664659523) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26940786663461) (lf 774704904257503260) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575613) (lf 96766150443016) (lf 12953575613) (lf 12953575613)) (lf 8389566549)) (node (node (lf 14161240211) (lf 900827139401121836) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 1026907583170740254) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 96767358402586) (lf 1695823) (lf 1695823)) (lf 3195139)) (node (node (lf 6241394717) (lf 138551552344160) (lf 6241394717) (lf 6241394717)) (node (lf 516153) (lf 95665565466670) (lf 516153) (lf 516153)) (lf 8255135771) (lf 3359031))) (node (node (node (lf 303109) (lf 3506547) (lf 303109) (lf 303109)) (node (lf 11208532131) (lf 5829873772398985314328) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138589) (lf 11811577904) (lf 106115557138589) (lf 106115557138589)) (lf 8389533741)) (node (node (lf 918820095555379332) (lf 878294296783290396) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318121808009) (lf 810733701276532764) (lf 97318121808009) (lf 97318121808009)) (node (lf 680003) (lf 5903651734897633214476) (lf 680003) (lf 680003)) (lf 2089207)) (node (node (lf 10268893319) (lf 1035935128356700206) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446957) (lf 9371756729744811786280) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513262256791076936) (lf 103364830920736) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3293453)) (node (node (lf 121508719763613) (lf 702645114417414168) (lf 121508719763613) (lf 121508719763613)) (node (lf 1368215) (lf 1026937269984690260) (lf 1368215) (lf 1368215)) (lf 68725987057693) (lf 3506497))) (node (node (node (lf 13355786375) (lf 3506557) (lf 13355786375) (lf 13355786375)) (node (lf 99517145063587) (lf 7084324427007554584600) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592303) (lf 13959299123) (lf 4362592303) (lf 4362592303)) (lf 1648386739695894574)) (node (node (lf 88520417992845) (lf 1135014318951071772) (lf 88520417992845) (lf 88520417992845)) (node (lf 128654538801314) (lf 9298113862040845713436) (lf 128654538801314) (lf 128654538801314)) (node (lf 8486466157489704943750) (lf 8117306059743079727116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114816699)) (node (node (lf 10805780631) (lf 1026927929907249210) (lf 10805780631) (lf 10805780631)) (node (lf 132503030833321) (lf 1134999473396580392) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 7674737337554715590692) (lf 14430150867) (lf 14430150867)) (lf 3490073)) (node (node (lf 88521357615247) (lf 1134992877669023772) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526425) (lf 12013600776) (lf 12953526425) (lf 12953526425)) (lf 17114521759) (lf 3342667))) (node (node (node (lf 92918464454791) (lf 107213659177000) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412526040113757855876) (lf 6346436651858344083484) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819226783) (lf 6493884492663606050824) (lf 12819226783) (lf 12819226783)) (lf 2007251)) (node (node (lf 114909770817673) (lf 954855485616971816) (lf 114909770817673) (lf 114909770817673)) (node (lf 12685025453) (lf 6641584558137745408030) (lf 12685025453) (lf 12685025453)) (node (lf 1486237360290545674) (lf 6936714440123032567822) (lf 1486237360290545674) (lf 1486237360290545674)) (lf 1139548161054572732)) (node (node (lf 981886983952629915) (lf 1035937878545055816) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482931) (lf 9298023798844391161900) (lf 1482931) (lf 1482931)) (node (lf 1761431) (lf 8117504250012521594950) (lf 1761431) (lf 1761431)) (lf 3227941)) (node (node (lf 1318945) (lf 1134999474738790440) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 16577036300) (lf 35738222026805) (lf 35738222026805)) (lf 1876069) (lf 3342685)))) (node (node (node (node (lf 1335431) (lf 3260781) (lf 1335431) (lf 1335431)) (node (lf 106113677910161) (lf 1135012668878323776) (lf 106113677910161) (lf 106113677910161)) (node (lf 95509714830349899516968988) (lf 12013797408) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16175112361)) (node (node (lf 1155085) (lf 878287699444989976) (lf 1155085) (lf 1155085)) (node (lf 31338833158153) (lf 774704905868115996) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171361) (lf 7305757404690416893960) (lf 106115557171361) (lf 106115557171361)) (lf 7852433461)) (node (node (lf 5704687641) (lf 1026927928967725100) (lf 5704687641) (lf 5704687641)) (node (lf 11745419407) (lf 6641602578033813061672) (lf 11745419407) (lf 11745419407)) (node (lf 647239) (lf 7305757414586021543962) (lf 647239) (lf 647239)) (lf 3547567)) (node (node (lf 4093878285) (lf 125357412778084) (lf 4093878285) (lf 4093878285)) (node (lf 93696104730989123072213014) (lf 98964100350004) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16846135515) (lf 3522871))) (node (node (node (lf 90169349832837) (lf 3408249) (lf 90169349832837) (lf 90169349832837)) (node (lf 1351717) (lf 6198817661073102192664) (lf 1351717) (lf 1351717)) (node (lf 139101174472861) (lf 1112503468981616688) (lf 139101174472861) (lf 139101174472861)) (lf 200119438671916)) (node (node (lf 1171471) (lf 878300893853155356) (lf 1171471) (lf 1171471)) (node (lf 11342749833) (lf 8855274910680699322396) (lf 11342749833) (lf 11342749833)) (node (lf 1859779) (lf 7305604284502109274124) (lf 1859779) (lf 1859779)) (lf 1693419988264583224)) (node (node (lf 10671546503) (lf 878304193998700596) (lf 10671546503) (lf 10671546503)) (node (lf 11216124835161333678124) (lf 8412553059507934543912) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132505178579089) (lf 114359947362336) (lf 132505178579089) (lf 132505178579089)) (lf 3244303)) (node (node (lf 990895282853224602) (lf 954846693550620696) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 3825639465) (lf 1135032458745249888) (lf 3825639465) (lf 3825639465)) (lf 12839492372788973043740) (lf 3211591))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 99517413531813) (lf 774702706844860440) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341791) (lf 14764703795) (lf 4228341791) (lf 4228341791)) (lf 7583965233)) (node (node (lf 97316511015049) (lf 900827138461597726) (lf 97316511015049) (lf 97316511015049)) (node (lf 1417261) (lf 85769960816668) (lf 1417261) (lf 1417261)) (node (lf 180325276262408) (lf 8117360102938608271372) (lf 180325276262408) (lf 180325276262408)) (lf 8389615677)) (node (node (lf 12416458905) (lf 1135014320964337722) (lf 12416458905) (lf 12416458905)) (node (lf 132503030800529) (lf 7084360466799689891884) (lf 132503030800529) (lf 132503030800529)) (node (lf 1744981) (lf 114361021104176) (lf 1744981) (lf 1744981)) (lf 3326235)) (node (node (lf 10805829783) (lf 86871083057182) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399003) (lf 936823494652878856) (lf 34638710399003) (lf 34638710399003)) (lf 139652608147614) (lf 3293521))) (node (node (node (lf 92918464454789) (lf 107214464483380) (lf 92918464454789) (lf 92918464454789)) (node (lf 6912532515) (lf 7084306414808068325404) (lf 6912532515) (lf 6912532515)) (node (lf 35738356260913) (lf 8117197971152999383048) (lf 35738356260913) (lf 35738356260913)) (lf 2056403)) (node (node (lf 7674566190327676371080) (lf 1026927928699289640) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12684992653) (lf 6641602572536254922782) (lf 12684992653) (lf 12684992653)) (node (lf 1925325) (lf 8117360104038119899150) (lf 1925325) (lf 1925325)) (lf 2089151)) (node (node (lf 2214830107) (lf 1144024269602144328) (lf 2214830107) (lf 2214830107)) (node (lf 1482805) (lf 1080958476085887020) (lf 1482805) (lf 1482805)) (lf 14430150809) (lf 3408169)) (node (node (lf 35736342749209) (lf 94567664451628) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504365) (lf 806234502782550030) (lf 33539064504365) (lf 33539064504365)) (lf 15369789605) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p29966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2273cc05101aa033a73bc59b0b9d39d6028803901aa02423b7c7af0edd39ce1ee82dc9ce30f3c2584e6f8a3635c2736c1db1ca539ae08581228837106c2918d029ccf169c0bb4e63847a0b7272ac6750cfa1bda725c4ef0a9538be01e8e6e9aef12fc3444d6f870a107a694c2fd1b91338e11c82d4997f08e413644f3834e13cc05b4ca99b26206263ecb4307ee2cd23d4c3d7096113d6715822c883735a43d48c7d01ae146c28b841b02fa13d428880b7002a1d660f180cc89eb13d40eb81891a5113d60be80d71cca03346bb801d002a064405b8d2909e713f40ba441b8f52078c28d8c7d0f52035c20d8511197d106e28b8e5d05d2035c27a84f3083632a431f847d10322074425883b0eb21d2c115822d034e051c694810b005e05b41fb812298fb31f467182eb006638ca63ec7a90a3631f40be82e90a2e078c7258e57109a1e1c6b780e501a208ac185847d067d35be6768e55195131f63d4851b05d231f4072851703c6392c068884d06161e1c19f847d0456386407281e3019a007406884fd0a1e177c0e0817b0596280c3808a069a3f005c0bc441b85d2106a665c50b05b931f627a8e2f19d91ea628d851718fa1ea40be8ccb1a7235bc06d8511016e00540bf80cd03da347a665c7a9032a332a3d4c7a918fa146c6b7851101b632fe28b8e188f5331f428d85170f5207140f68e63197e34a2731c2e91cd539362af85be9b7f00f411c8e628f5331f41748ccb090a1ea26abc0db1b7d1ea628d841b88361ea2414c5a702f51ea628b8e5d1952036c31f80d11cda206a20dc5170c7e206c40f884d10521e1c3d4833f0682106c185829d07ba034406980db003e355c17e82d4999731f428d85171a8632fe06d85111c3131f663e8cbf1a72064c6714cbf833e06546654c7d89ea31f467182eb1c5d31f627a84f305d231f40e281ed1c9a32fc733863e9c9b0ba427a8e2e8a9b0144070854c98fb0ba463e4e2d90521ea263ec51709ea392c42687871c5a121419f830b01a601447268e2f18f9393672a8ce69c5b13d47268e2d19951ce63d787389c1713d42798e0a9cdf0bf405e476d90521db2736c84d06161e1c19f4e6b8c7e13d42798e669cd321343f94e679032212c3ac8e0a9ccb035c72880150199398e17e826c9cc3034c02881069cbf166c2ef4e5d80a203540664e5b833a16f272cc1310fcd395e02880dd019939560168e329ca7169c0ba4e518a26035c727c1b5016d393669c82e90c7d392e40d863e9c9300b40514e4789fa13e4722c6bb0d6e1762721c1f308f2034a720c02d00dd38fe1f581769c13060470f810b1c111d76414875c9c7b08e416e4e3b8aea176271cc6eb0de21a2271bc2fb1c6b08e41384e339c4a028a718c6e505e60694717c63f1c5b36440524e2b893a12b41dc4e2989f6389e1be837b005138966c8863e9c47051c1058093052a0d023c6c7f90f1938860f185da9c3f02640198193014107760ee81e10771208601980a71b2218f22f0c7f9104117762f085030bb93876282850b0bb5386e1bb83d30721386633185488faf1f5c27b4df58e721ebc3f0472790761c9a42dcdf510b5385e39e8e15909a206a1f1c37102ce0f8a709c37107c538461d383a303e9383e3d88e0d90ba216a705c10b02d538260b58e079b261cba3dcc7b90f7621623c9c8430f251e8642e87a0871f1a841ea83770872098c1c74e0589d6150a701c15d011d38062ba85da9bff05741144dfd8ace1a226f1c6af0782378a3f3c6af0d22153c35f8df50fcd37ee1518d9f873e367c3be47958346330a38fc71f0f291f8e42987e29bf3062c6884df786ee10e41e786a5072137d642e883c9be70f2c6f5c6af1bd537c66f482a68f0720bc3c14def8f6a210642188409bdb054c38ec71d108d0e561bb83949bd70a9c35f8de98f0620bc4224de786ee0f3c1c84de587961abc1b786930492378e35f83870f2220fa6f0c47b03e9377e0c58cb69bbb1cc43b4c84d0ed120c638f87b88eab1d540a94815905e2052390c721106219ba6edc7b30f23214c3c847978e421e5c1cf478190861e02408c85d10211d563aa88430f69376635483929baf13c43abc15d01251c7638e87569bab0de435b86d70d11374e1bb838e87270ddc1c94dd18d920f861b883e09b9f13c40484dcd84960a8a6e5c85d0fcd372611c82d69b8f08dc149474d90521d326e2c5a102e90e361bb838c880329fc59784011671370e1e383c1165d370635186f69b7f00f46c74dbd8956126c1dc4dbb8aea1342269c4bb09a536e618180b89b6f142c2ec4db5806a0b8c6d9c0a31b630cf46d7c731109a1e1a6d6c3d91b111fd641487f48ef71fe43bd4dab8622030a6d4c6e50c81028e04c80a29b4f011403740c38136030a6d2c31b019d368e00f8019058a02423dec84b0f79368632e863c9b3f21743cb4d9d829a083a6cdc04b0185366615f80909b2f1cbc39dc84b0e7536560aa83b89b27212c3ac4d9190421fe439b4d8f8a2202e23bbc73310761dda2a6c529019d152e2a584f90a9936361cc839d0915362e2d986970dcd200640188008a9f153c2b74d898d720a2c1dc426588ea1b5c1f9425984b209940144d8788b2080c2474d858d6e360e147860e9b0302ac11081c29aff0d5405583089afb0ef41b7825108120e1a6bdc2c305620ee26bcc3bd07ee122235ec6af0d79) (ReplayFast.packedGroup 6 0x3c6c0b54f69803e09ca7b3c79f0fdd3d960e280c09ec701841dc4e0b8392382c0604f61821604927afc5710ab93d767a9873c9eb7012c29081c903023d660608d9701413d5e30286289db708e476d4f55808601b27a9c7311c3d3d4639987271d4d3d3e16b82db050e11c41914f4d8e9a1cd226ac60d09a917d617180a2847b08f42fa4eb99d7204a2792c03b1e493d2e18b82d69dd705747754f4988fa0d027a3c4bb00ba200a2d4c5a907e205e27a2cd7b0c553d0601182709d6b0b8c14e8f411d693d0e0c38f109e8331347244f3f83c6217279ecd971b353cee35583909e6312ec02e8f30902b12ec7984773902a1dca79cc0cd00b20ee241cc52310713cde29785de9e6b0f441c84f338b2605b2798c4e5100536560ad8d949e5f15e40a24f2d88e23a62795c7bf0e620282794c7bd0e453c9e01e830301693c9615f808c9e4713f42ef471b8bc21c6a790c4f70eba3c7e085818b02d504ee1dc813b027e00a278ec73b01813c6e3ae874101813c66353856a9e2f1a0c3014f1580ae00a2789c575099d39ce1188e729e23042c0b54f0f82ba0252786c03d05fa02d2785c56d0b113c260ae84f10b153c1e26684d91e0b15b42c24f038db61c4a3d9c48b0f461eca780c6050ada133277fc30b01a53bf600c82d69df718143124ef98c0a1332779cd930b263bcc0b54ef78342029277acd930b2605b4779c0110f313bc62c98eef821605b2775c03b1dd53bb630286f90c9d3bae15b808c9dd319bc3d383e09dcf00b40504ee580860302771c2eb1c913b861758dc29d73091c38a4eb78086030a72bc50505ad38263dc86e69bf71cc46e14de382ba16226e1c033014536ee0518001018535e615f80929a1f002406042c186221952157c2af05820ee2429c0e303c6214a42ec52d00ba0332429c31b10a314bc068484d80861cbc39d80c29097078c2978e5690870c44062483b8622366a3e7c2350f9d20e60218daa906f00b46fd4835813a3822410c099104120ce28c8eb8905f146475b48258d26378a405c2f51dc1200e2958dba8c131acc30443e786e20f9a2b7c6b50add153e35a854e8d831abc36046bf8d5e1afa37dc6b10df5133625a84cc87cb0dc41f24169813a05a20b6c09d02d9131e25a84c6899712d4265416b813a05aa062c09b01890e1e1b783868183026c06044c9896a13223e8c4551af1028604c80a0814b026405240a78132029a3ddc52f1a1d1e9e3dd87a68ecf1eec3b347af90861f423b8c8430ee11eb63d787ac8ebf1ebc3af47518f5e1d423a2c7af0e891e6e426879a802721340094775909a1dd22ccc8030b311fb640187ec8fcb200c3f247cd90061f3211ac82f04692026417880a8f9720bc3e5471790a61c5a3fcc85310a11fc642988088f47214c3d1476190ba1d823d5c7f90f551c6641d87188f8320ec3e0479990961e6238ac84b0e291f5642588248cdf20e433747d3906e19ba3e8c8330cdd1f3e41a866e8b331fc42cc44f78faa13da3cec7d309ed1e6e3e884f68f331f3c27b439f8f3a0e7a3b9c79b073d1dc63cc839e846b1dcc11a47178ee208d2009c71700251c6e38d80128e331c6400947158e2a004a6cdc5210136366a6c1c3cb1b85135e25d84d6899f12ec267455d897a157208cc37d02310e461bb83909afb1ae46c1460f8d72183a34ec69d1af9135625d84d489a312ec26845f5897e17d273ec5291cf93b86071831b03ae03442828dc89dbf038c02e852d1b493b7617a8dc89db70bd41384ed98cca1c4276bc26d0d52379a2cec59f0b393b5614a85f704e13b4e2cd8ed18a563802767c4f90a06172a415c7f910553b3617a831b04720b546e485050c620fcc0684e218a5e166c7104ecb8486048a761c0ef0a263b0a764c0f5012f13c404b4ec78daa0b6a760c0531d813b160778513036a3b0e17c80ba9d73026475c4ebf81d23afa760c0550771393e07785131c9d37ee720806d079237ea75fc513036a3af601c80b69d7300b475c472d8f5e1cb275cceb91d6d3aee0d58dc49d731f6c39880a09d6f136c29c409782ba0b1404ac095002a025a75ac0451c813ace275858884ef0af41dc426f84ee00641374eb18d421bda0f3c1e7077116762ce86889d5f13c40474ead858e0ee23cfc39f0f761e7a3adc84d0eb5398e3178e628fe70ee402d831f01a51da63b487f29b5b162c3168dad0c493a8e316862b0be6183a69dc2250e25343e2d381ed1d45331e6878cc7197606146724d0f9a1e06040cd8d209a1f34ec0c78d0e989b1c94398c84d0e61312e6258c4d07713aae0a38ea98abe162a753c14d00d93a9616e826586f20992751c1751d4300740664e9f8dca18fa166c2cd0a193a7619083b887e70de423983f2996f32dc0cc8183033a330a65bce9d034a064465b4e9d999e06346894e9b91d62454196890c9d330de41f94e978eda083274ac485067d3a4e31886888837147c20d4e9185fa3a3e11c82da8f1f1ebc3c74e8d8aae1a22745c01f04e11d9640187649d133a04344441b883635a240dc81b109a1f6a3a4c1250e4a01ce426874880e301cc00080709cdf13ac2a5441b883639bc3728d7287670ecc2584e6f9cde143c28b8e058cc638123e4c8430f911d2e41d874a9d0f00cc6734e8590821ffa3f4c8430fd13a0e11c82729d0312fc317850c9cff18c473d4e7d80a203840664e7b8c5e)) (q (ReplayFast.packedGroup 6 0x65c6ce50fb87b20b2287cc6e90d11200e25d8802a1a7011426d90d2a1ef0edc16450f58a2241ea869d0d3105d39962978e64a1e71c1c11750f18a5a017480680d303c6041a732c1e31cc943be1e9838ca1db3d4c3ed50eb8a563c4a86fd0df018543a602b809087df0fbc16a50e785f2272272bc2f91cad439602381cd01813f867f0806ca1c7010c01685390fb61f643ee87310e761c9c77380c100da05f40e281470451438623e82109d17005474550df8e8643764158654a1b7147c85350d980763b6a86bc05709a5284e1c28a12a1ab1474021853921a73f440374d8f8072363a868c17b00460b526d8cdb10149433e398901ea19b06cc18280b4a1970f441c650c985fe431e0d980b4a18b0bec6e450c3855608dc13650c18a5e033285fd025203d42f63728e24a17709ec85cc5ed0c1142de0e78ee4a16b146c32d853aa05714848154fb58a3614e277ec8610df5395e06c831b1dfa02e400a80191cae033a77ec31b09f213fc77e8fb4a16712141a050b18b2606140b550af903618f27d4ce791f5240ca815c7bd0e76012c81580c10ada3db2856c50f0a8542ae11c83eb05b542a629284e10a89429e02284caa14b176c851c21b0b11428617580a2a13f143c702509d819a08b402c805b1c55426e27590998cc6152a33ac6750ad5425e06b8f3e8a9f04c42a744d580c213527b1c05f1ec5425601980a11bea41327f7c1af1fdd424e04283d902c542460f6817aa11f15d427285849bbb377470f508d8a2638ba845c59b0a5617627f3cfe700d9422628f84c8a10f0a8c6f486bea10b3a0c1845083869e0b5a51ec385147942061a582d4a0ff1fc441f507d83120e144e54f69802a3da283dc5270a8941e628d90778cbe14e283ac1c902d141ce290902aa0e3147429b506f85fa02e2833c52901992dde34886be96cf144c0dc80bc96bf0de41bb9066889f06dc2274b5d96ba2ddc5b283f716dd2d765ae8b6708062d7a5aec3fd081a2d72836cd6905d2357209bc137026600a2835c51d018541a60db86f30b99419e0db84a70de61132832c7310fb614e238ec71d02a5418e09e8028a0c308e401d8272a0bf1aac6ea870ca0bb1aac1c94d4585e60bc46a2505b8ff2217a82cc5690b39415e70687faa0ab147429c505385d60b941748cd09f471a4c7d150518f42213a827c4f10b11413628c8538a097010c03750498a1613f405e801905b5411e0218ffca08b1894164826105b5410e7608092828b005c00a8144a08312ec7c3880300ba03f281fc51b0f3140f6330853a9e3b010c78e872ea0770bac32e863ea073063c2c9816aa06f00e4074808e8ba7012c26545cd8b9a13f42e9503583020bac052413f827e04d40475033811e02441438f84a06314a42a2502f83720c1405d502d802e02da712ce25014d40ae02584c8a053169c0ed85daa04f1b942df4f1f8b263c7a812cdf50a7520de01680431d6e0304720806d08c604b41938279106d408e39b874301460004060502189fe13f41f5817900460b6a80fc0330342028280ec04509913e3e0a6817f021604943a3873b1b263e3a80dc015003a16840d7850d02f20b3c05e501987d605e280bc68f0d791b4e0348df28da31b44369850ca02b144c0da85caa0271b34709501188d23a62807c6970b721b9a806c05d0a5a033a38ec71d0d7d402e22d848aa01311642455007888a386a1f9c16f07e5401622c9003878e1afc800cdef09153ffe330882e9ffb147429c8fd701853fee07780ba9d9b00d417880a29017202c76647c18f8220ba2cfc2f50472142c2d0859f1b920b6c18c8e989ff30c0c05e4ff78b96174c2c686db1feb1e6440c863e9b7300f46dc4ff381c6078c1164ff18b363f327f7c5a10b953fb628585ca9d4f00bc7534feb805a3fa60cd80a09fcf3f4429b4fe58b4205e27f1c15f02ae0ee27f0cf1d0e453f7e0c785930b751d6629787589fbb12bc0ed822a9fb712bc1174fd9895e0daa7ebc7450fc13f560e480c09fa7179429b4fd18e5a1f827e7c0451ea300b47a847c18f821f727e6c52f0bb53f2e016863d1b22028a7e4cdf501453f1e2c9879a9e6f078c79b4f679ece15ba7e2c73b0f093f0e39d8fae9f8300740494fab8d523eaa7dfc00b00dd3ef60e2820c9f771b5474c4fb581b23ed27dcc29506cd3ed617c8fb49f6f07c40664fb5863602e406784ff003e0b5a7cac5a51f293ece39687d69f631e7c4244faf809614840604fad89e202527d5c2691ba53ea60f98e5c9f4f05d405582d69f4b14247484f8b80723e2a6d5c5231b553e1e02b84bb1f0d3e8e1e086be9d5f035402880391d5d3e8600a88149f3f173c2e586a30da21a227cec71f070d3e6e2ba85849f3314bc0f68e5c8ea31d443eb4f978dfa1b627cac6310a193e4e3298f9190561d0a7c7c0431c153e360e48ee49f1703ac7c4c2f901713e1e273880281bf014406f4ead85663ab27c2c16102b20ee27c1c4f100a2023c048816102b20acc74e83b903d6032a7c0cda305ad3dfe011810904e60dfc0914f7d87ba05a274ec31f1d3936960f881f30771037e06f8da49ef7166c2e44f798e4a1cc4773425d84ba00a27bbc7a70cdd3b2e76587149ea3064c7a84f758c1e189a7b9c05900b60ee27b8c3ef02f5079e0f581e68fcb1f943e94f519ea202827b7c5750a56169c2ed4f6d838a176a7b5c5930392) (ReplayFast.packedGroup 6 0x45de00a801701ae075c0d39176a487078c3ac8fb7236a016c1908fe309e9431e18390c6a48302742c98ff4a47f1aec35b85dca47b00e42788e02a4773ab46ca80948f731ee424552398dca06442de52378d520e4291ad16307221a942e642bb8de61c4a0adc03b02b60aea919c2b309e205042c44f2581ba01440ae8f249cd7060c0a683851cd548c6311861d1c6948be28f87988fa7147c3cd478b8eda1e2a2ccc5990fa548b620a88249f7f3efc129522b89fe34a2914c66105d242ca913c6db0b99486e022921aa44b1bbc2e45215813a4852911c0d30df20c2c32a52218bee38d601e82fd1c69487e2898e2f035e47a290ec7dd22dd486e41792198fba1c9c753521788762dfa6bcc03b09e235e290ac593207d484e236843b0961484627882bf1ce9483e2068824a41b044c014520b9bd20a92904c37706f609ca903c5830b9148162978fa8a40713c473a4fa989e23ea2900cde90d8147fe2788628a3fb0c7c1909180a3f704d41dc4e9585d23a528c0c4f1230147e62eb870ca3ef008c13651cd8a5a473274fc2e91d3d3a8629781ed1d4205ea788c17f1e2116ee2c985ba8ed31da42e051f585d21b947fac65d1fe91eb620f863f0f5a208a7a0c2771e8147ce1bf8128a3e3144c8f7c1af1c5d16ee0c285baa3af475c37486ef1bfa3fba6e2c1350226371288fc513223d47b67c2858aa09308e482451eb8a5e3ea28f4c59b0a2614bc01e823905fa448471780b923d23fc42ef91650ae2099408c8e910a120b540638028a3d30bf411c80c91a520b5431883f2a3cf02742c9910323cb40fc3ec42ad8a26166c0dc85ca84ef0ab413b51e3a2063bcc3ec51e18fbe440a8efc8270caa477637c85dea3b706bc2d085d0a0930fac17d82d4a04347641a04d1f85fe0fac0d690212092347c05e51d99c2a1e1a8ebc513035e41628eac46d09613ea602880d500723ea28e9c7d51031474682c85cb0dea167282cc5cf20b21732689c0510076389a135c18703260684689425d84d609727a0c0171e81473e1bb837b04e93ede02c8fb6a39b1ae435d805d09ad472e0eb8176a39312a4161836aa38f3f2429c51c58a3e40728e1c37d06f205e289ac0a7226a106215dc2bb011947068939114a37f1aa470d51bd830e0282796c2db1e5a0b5a8ddc02302e546e626c8802a36f409405051b58a5e078c06851b380b6033a8d8c01b004e09b279cc52f01a5374e3548dd283bb077479c41418d7605041dc51af8d72189a8d6c52f019d46ae0c38168a17b0bcc85e4e0b82fe382a7b5c1851ed53bd604e8ef49de702747794dbb8a3a36ea3aac1ff0ea9406e289901aa00b1a3480242c18cba0b02718c0991c6146560179194a3531a3c35f4f8f805e3e3a6a2c2eb1a89202e071880a9e5f017c797423586e608d238bc3730e2d20961b78824a2a30f048a850c38076430a279c0d709e5469e22d9146a19b03bc86645d38a42174a855c2fb215540be289902ea02711848094f5f8b463d7a778c18b1de1390e2978e42a243144c8905133886e44ca11ec62f047941761e9905ca00f1a9480351a589b241e28d1c39104dd4686278862c83b3076471f519f8cba194a8cec2bf0129466e0c79198a31f0b9c8c7519986ea0dc47995149807645228cbc1291d56048a6e4c30b1b9146561ba836f23270534091519186e60dbc01a8252a31f0dc41b78199090a10628c6c51909b6429a8c4c1db2311462e17b83e906320b528c4c5a7035205d23fbc7f7230f1ce480f50a98a1e42a28c2c5272159460e1888db4a3033e14049517fa20637d48944e0380a20374701517d81ba0144792517b804e0b5a8bcc03905f203ac05a517782ea140c066503189d640c28bac721109e1b9a6bbc4bd1aed45ce0a68f6182fe3d82857d0af105d45c62fb8da09e2714ac2ba8f131dda17728b7c51b0cb614e27dcc30b1f7145b60a68a389fdf144c7f7516b8cce42b28b4c5270a913c6e78d8f1ea2cf0b8c05350f581da13bc87a4ca18342067c65051658aee176a663c6c90dcd32de65b8cc6a2c71aac70d51618d1e457e1e586bea2bb0f345bb515b87961b0289cc46122711d5609683c50eaa40228acc7a11ba10a9e03482a6a2af1a3435f515584f20a8a8a9c699070d45463498386a29f1a946e9514d826a07d28a5c1b72275452615b8270a28f1b1437d51458a3a3c7678e8ee6a287383437d51418d7e44fe373913d8ff220fa86fc52321bd1dde3bb8254a0071a34801513b8de6173a7bcc02d00863de403751398d9a1bea89bc7711df9012602380490ee144d67168734a2671aac6f35131911a00a2279c1d7034e13cc05b801d09f20332819c477206504fe048813f1d59363e0768d8ea25f1be42b685d89b5f0d046d780a4a25b0a3c191512b8dfe07942ef4fc5818a3f1419f512983360292893c03b07120aec1365125867a0f0c19f512385fe2d9a890c1b921fd447e0d780bca23b023c311808c8beb00d42fa511b855a18346e350198b42406288cc6f50d1138fe2d081b11c7d445e17d826ea22b0ee474e83e905a9444e14e82e30681444602e8028a21f0e2415e826ca0630394818510d85c242ca885c8390622442270cc51101e2149c70c51099f8a0cf2883c2ff017543fe01e90fea20b0bfc05e51038bca14ea880c03d060e02e287fc30701793ca67948ea6a1fb011426d8ea69b3b))) (q (q (ReplayFast.packedGroup 6 0x4d066c892929b5b1bfc6d651e3830a478a003c007001a40fa99fcd7b25094cf600b817aa67717dc31d53358d521a22776d3350cb6146c3bb8f3119ce387c0c993230e6e1cc46b985e110561f6c29c84d90cca0aec6b482f3104218fc2fb86db1dd94ce60cb8ceaa66f09341249292a66b1ddc7988d70a66713649855331a52a17843ef882ea65f48543ec532d85e249b2995c8090bf94ca632d90ae9df33be4315532785724b72992c7db22dd4c3e41f86bca5c335ec97047779cae4c3c3bb8ce8a46b0f4c91a532183da177a785c1ed01a51dde98780df194a1ddc98793252642136402282b90a3e037c70f872f0f7a317426086650c563a8c30283b7074a13340b18f0aa64b3f3c990d30f1a7d3f362d381ed1f994c7e08b8f5ea61f4c7c98780df18f54c3e99084db261d4c86664931f8eee4c7c9899320a647179485f53218a3e037c70f87310fb6064c15c916f09b2196c33291030c5a329c15d85f7193a0bcc410531f81be32343bb802d09b6196c93682f3106634dc0c3831b2092344298ec66505754c6e32c82baa63300b49364ea789b60114753531786360bdc1f582d4a493199492486408fcb1f942b2531585de478637292950bc24782988c6db094a4c3633287128eef037c3bb8c911aa634b49898cd28eef4ad406f930d0eee34fc664865b09b64c423bbc0df256a1ddc986531389b63f3a3bbc777261d4c461788fc8a61f01147e78ce91d4f196c7538fd11f691dde26d8776a61b147c6528c8d18f6196c70f82f103263f2439b8e251042136441586db0bee1994776c7091dda1892765c5a703da05d23bbc0df194a05340228d53006e12d4674809905e2064c7a892c509b21cbc399922f0e4e1d2c2c6806b052a3b2c084800f021634943bb909187d642423bbc2f1006e35ac3bb930b8cca4922984c3cb05454c1e3528394a5730bd495c52c580664b12982c90f049a247a981c037032a0e140915301849a209297fc2f305e2353212ac38504a94ad6019803719a51dde0cf83850eee029a40dc81b25253ede2978fb6a55700ec96e4d21830e3482950c31b255546ae04192a0a233042c8d546ed8dda446233dc6b90ce219ec95a52fd85ee0b5a812d02501454bee0bd81c0a5f3010c75352f78b4e05e276bc2b7007608e476b90d8856b46fc13642a9856a0aa41dc52f5838a14921f7c31907dd343e0e48d0f21614bce12689f8a5e3045c0bc4b63870a2d8a977c5711c394bb633380f91c9539ee1f5817a89c7199c27146f58b4206dc1f5844f02f21bb437a8023022e39ec16d52a98a4e4aa22e8c50b0ba10d5e1ab834d05ad4bae051872f0f7a1cec966929e9c031cec3de92cc8a4b149470052e984760b72973c1c921614b9627484d0a5c717dc8d04fe183fa081c7f052d38e764b4a7dcd0550cb2412c7dc8eb6a5c336f41b543698cb20da296cc30125b14b7e2528712a5bb0ddc1bd826ca5b714bc0f680cca5b3129425440df8a5e037a96bc31909260d8a96ac6b90c550aee25282baa5a70c2c06252d19b364b3e18592c0a03306c480c52cd9b36191c2e944e38a4a138a965c0e7213515562aa9174a59316342e752c79af618b2925c377249542b633384eb0a8d41c6275927689c7138c8564c4d81461cc43ed872f0e7614746268ee5040241c2962c193014d4b0633292c0a587199431652c1894a0d920fcc51d0fb61f643ee87310e761c9c7738ee503f23d5295fc52100963d7406152bd826a058a843c37906f60b72695c1a5031a34aa254c2b90cca0daa18ec0e3236a0c740f1923f0eb2016c29784a89fe70f2c84344a99fc607742548ff2a577496441587df22dd437618590dca573038c40584a306360d8a95bc1db1da14ad630186289dd703d477552b38fea16fa767cfe3045d16762ff823c8abb1bb437a859d0d12159c2b98ecf0aba007426852b1a42a2062216c42d05b508f6305823ca1b30adc86c52af833e35aa7f0c0431fc147968f2916ea55b1cec39388369faf147482a8fd701894aae17b8362a553166c81552a78bee38da952c5f71db531367248c4d1ea93c3e07a82b71e1d4a8e35b8710a543389c6ca529f8a3a471a94ec1db03520fac7335299a53208ba94dcf6310054a6609a822aa52f076c78952958cb618fa949c65b0c794a469428712a51f067c053528d9fc61622945c6890ace15cc2c2528983b64912781c0a30e6e178433284af0cb63c0c31f50e989d243a285ec1a521794a1e2ab856aa50b4a0c350862ca50718b431585f30c054a06185927f85ea0d9293ec66501f639ba93dc50109f615226fec5691bf949e635886b30c9d49de331862ca4eb125c939c6ff0e2149c602880e11b313a4e16e8e631d2549be15f8e36a4db196c28d91c69c87390c72f526b8596032a088c11122e946ce88a8e9d236549a62788d98a3db0c848f652678df21c32932c23905f606dc16b84ff0b9d1f3e1b987ce84ff09fc11a5263887a08a2930c56d1c41497e2bb904e828b15dc0a2525d8d42180a92dc6fb20ae17a292cc51b0ca5495e2cb859522e949567ab864e8b3304340858598a4a7086c2c54fc99f924132928c3fd067d493e0db85cca49b18c416b41d783ae4912925c3cf077149262fb862c9b3300ec6cc50c7807a431a87cd0f90ad545de01d8e0289e745dc27952478a5e078c0695245a1560fac0d4850b02ed) (ReplayFast.packedGroup 6 0x2f366028bcd0cb630bc82a87d90e76147417a8bcf25560c2c75b8bd697a70c2c5e7c37b06f20bd416a4bcd8cb60bc401a929f180914b602e852d09a52f2e28e8eb694a74bcc5004a0d8fbe3ed2505c29d1b6928261bd837d097644424fec15d0b1527760d5934a88930de41bb84a3060211221ffc37906ee0c141ff48298ada051c2c443ff89461122040ca0d07fe0dec1bb82eb13ba20a4617803b01021cdc2f082bf26b609ca040c081105227741ff8c2f1a26141c60f8a0d05d6029481a817d23863042414c3ff141a0bac4148dfb0fb520a61ff907910520ffc1928531020e28341758661010213644fe84bb00ba403429684d31c4e0c2c302802b01461cdc415925893fb0ffc3308a0893bb0ffc3308a0d010220a419285310bea1cc43ed89dd13fa041c8068a09a6ba413462849fd941a02044ee80510a5e033c3428679047e180c01a83ad265a136484385091e62389c307807f0c5127761ff8a0d0bea1cdc4158035047e19843428679061636d414a8603265a496426c8f5681033014040831107fd02061ff832517960b7c414853102060eb41d5837906ee198450689dd13fa0cfc19e83231412282c1fb80810bea364499b4a418fb61f64398873b1b7527764ee90b521da28324eec3ff064a2f2c16f8661141a290441485310206179460489dd067e3d4c3c349dd864a0eb41d583af090a080c600935503ea0c8c4ee4a418a3a29046dd80c50e6e1cc43c687db067e080c29d4a418e7a1d0c39d87310f1a1f64052833f041214ea506c82917e527f63c2873b0f0e1cc44148be91b762ff2040c825141901e60408079005127ae6c2862a905327ac52083ff064a307c62886610a3227f46028bcb1052012c17f80c1188629363a1878d06223a524fecc1f00720c941d583a100a203547148e2701720bfc4fe4a39809628763308a4c93fb12c46218485110527ae4f582ff14a527ae52983ff13fa28e450e832507560e8425883ad05920b7c62189eb14e70a746174a4d86223ff24f5c37906ee27ac4f683f714e5287619283ab074212c41d682c90d0a19e41bb8bcd179e2f4c2428a4d0c06287251cc3ff13fa294c0558a3895ff102c5964a39875e0e840b183ad064a0b2460f8c2f17ae0a745ee814d18c228e49ac817f1821294e1d083ad07fe0c944fe82c9075e307c6178bd705ca0a740b1814d14a527f601e8fa51c4e27f417e8afe93fb0ffc19283ab07423ee42588c1f1886121417489fc9f4b0de47d24fb9807a08fc1bd837706fa0fd4183827504da18847dc802909764d744a1882512f53ee601e830706f22bfc615c0b9185313fc7484aff87fe0c94298837b06f22bfa607c4db2435303633090d297bb065c8b64bcb875a0eac1bd837906460b5257fc2d5018e0412539c37906ee2c8c20080ab13dd29364f7824d141d0ffe61c8c29183e0ffc6024a45860600f499343ff8a3a0ffc52281c9030229cc57f8a4d1c3d2bfe16f92ab185e0b7c1bd8379006a028439792d305a929ce1d583af148a05940fa83ff0302072428e80a50e5e1cec6c980c11f5e00240b5858d1da23142526ca4503920ffc0c0872f0a3a1cec06080411f5e451440a8bdc948b0ffc52284b5009629cc5268aff005a136c6264aff95fe2f2a526ca73148a012c1ff851d149a1cbc39d88290181293652680a502fa4d8a57fc51d01360de41be936302fa0294397873b01820714607817a94e729141ff851d05be14dc16f82f305e22f5c9558c0d18564d8c0d88c350cb64c8a29bc09f0a3a14c4032802d09b603fc0fc8fb90a6e3f847734a45982229141ff851d26c605f470f872f0e762bfc5ee8a731e2b010440a4c0f8b1a1e6257fc37906fa4d5c8a24a4d9d9a3034955830105be303c0cc80a4948b3e1c62843ff87fe2fcc5268a4500723c5457f804b18a12bfe28e873b0182071457f8c10a05f0c0c9554aff86f20df40bd84fd1f152916526851d148a2bfc0218bd695ff1cec539c37b06f20df406080c3038a0c2c665817a948b0ffc5f98a4514e6293439d851d06f60de45e5804301860c2c0df830505a929ce9b18c10949b29143ec84f718c1095601b8254948b2fcc1ff935918211d762898f8a89ef179485a43ff87fe072428e809b021631842c98f6b216200343ae84f6948300e478a4a378a3a026c7e349b98a3a0724772873d0086026c2c98f6b00221e6a1ffc3ab075e05940fa8bf30a2640bc0e483ff1b723e2c1d083af06ee058c4dc814d17a62f3c17c8a7287ff05fc0e483a106f60ebc1bc80eb02c60ffc181803d21024b721ffc0eb06f20ddc51b80ab149a29cc5e7814d148a29041ff8a42949b03ac1bd837917a60b540a683510cb62932539c38505de2bfa51bc37714e628dc0a68bd3070a2f3a817c37b06f20ddc81781b9060a11241a782d4a6cb1f6485a53638b4e470a414c37906fa07140e4882918214d8617a92aaa6b717dc9494fb9805a147439787330e621cec39387db1f714aae15b92aa98534d6c60f4c0b82fa06840c38c292696302a9adcc3926b614c4776535f8a621dda9aecbd709b631429adce5718713c561bd837d09763c529acc1af26953a862d38ea0a6af0714414535583624d2a9a9c699198d4d46052934f8e6e178494a49fd85fa27f29a6c10b1ed54d2e2d091c2a69306e4289913aa68f01d401453458156070a9a1c2f11d9a)) (q (ReplayFast.packedGroup 6 0x28ca516c3d314592aee55d8fa587a612bc56b4f4199c6374a690c23704e132ee27d85070b951e563ca8cbb0342348265dc79519752b5e2788162959b09e47f94abb8cca2b322e8c4ff0ba1101654a8abb080a2b5a566ce1b0d5219c41bb862d093635ea565c2f519c52b265648acd0b662b2a519c46d1465394e35b846f249537a623586b9051e492a519d2f703e928b611181628f2b067c0c4879494530e4433b8118944b2bac55e840515310a4614890ee930316e42db89809447016c8d64a218b7216dc51349e1a6121a346f486bc85230f4c2348291096208e417a8fa48bab016c83342918446089c7868f4104be175414847e78c1a27442d989ce8c1b275c51585b5145d175611192350a2a0f4c1c886a920e10a46113821d08d20f4c1c88671249619cc7a082cb04460bd413382cf04be0b7c78690110d5237dc91a916306fe41c414887090a2e169c44a850d0baa1f9a28bc65d0cb6357a148c227043a088c11c847d0e0a145c03082908a2f0a4c30682918cb20a4430b8e5285230f740a386290c0a0a4404885850ada169c2ef81750a2e27845118a211ab238c46b04a2399d231ec3e08ce69443288464e8033033e44d2510c02d1c921cdc39787330f1a1ef43a5834100ce13346b4819f1efd27865118a25144216cc6758ca7263235d23f3ca2913ea27845168a3302620f2c3f34e539b8e00747294f4188d20f4c1c886710d520ddc7a0909ea19f0ba41758ce0a13f087411183d3072219cc7299010a0732a5c55085b315293e961e9839102c61aa48a4428585120a127b6c28701924b327b5c3d92126021487b4ee98b3613946454e4d82ba3eb20fcc02d03f1356e2f28e1f0e621f6c85a4d399d5a4e22697d0cf0fb5327e288937a992b14a47024c8b8aea3b440f284d49893026c39d8799018216347b64a378a4e427a26ac4d5251920a628e81c91ed603040088a370e7914ce01c80d50171001680f87310fb600140b6c4d922dd001639987270e5e1ef4624802d02da322c002851909b6011441440058e621f6c39787370bc2356c330841b000905b601687310fb61cd43fa87330e4e063c2c984c1102a15d402085890b0a051c2af806d0b7e14cc0b64c8b8b26063c332872f013e059404e85ab0cb640fc0e088d098931cbc2f28593013a32546248c8b1f0e3b249178d3899171cd43fa872f031e164c04e8c8b26c616fc2af8585245e15d464f4c958a361cc43ed87370bc21cbc002c0052075312639887db0e6a1fd439785e5031e164c64a8d2f02ba146c2c58e4d000b001490a416d800a05b490a872e82db063c2c9809d014a02847d2863700061f5c29c875f09ba40e40b687c50f42414a002c18f000a12d425c84b701421cdc397882b1b26196c7798ef5233614e40e2845f09b23c4c36e86e118923ba28a7c25f229d0a16142802898570bf4615539f850e0c8a9cec6ab04e937862cd857510063b44845805f1bc14e6e9a080a49fdb1bfc23b85de9f7f13fc7f6477580621e1c3c487750e4e3efa9ccc03100d54ace959881e8cfb19cc33e8602a72f1894158860ea72b0ec41d182c8a7270bfc16b4f2b805a3cac2e95365a07e4d929c8c7a118994ade2d392b69037206c85a4fe7808a3f9a9c7c5270a854e367b28f12a717008c0bd5389812a02449c3c0551f094e160e28f1ea70741447094dcd84f20c9c6e6514f87a2453a0a0c28702814e061bb83d10771414e22f8dd0891b12441cb848c9a8b37bc7d14cd9a0a6351466c537f81aa3af26d3c031053a369a2a3c5110a8d4d4e2019352a37b00cc8de52d785ee4b5a9bec4eb0b15484e10c9212a037008480d42c18a460b02600c0f118010ffe0d983fe9817064c6054c4d88c23132938c4ef24e109fe2f8827ea2af0f2c8ab4eb9806e3ae27bfc0171efd3e7e2858f9ea6f7149c7024d9d8e821db46ce5379895e1c4a876c51921da20ea414d01d105201b29bbc59b202903ce079909aa4b3196c92c522f896a48ba9bac4e11e8d4dce0c7852303923bcc3978fe90002000c7b5537181d205749b7c4f12339343e3ed8d0f0fb14db6278862aa6d700c414e806ea6d31794017814d1fcd3d5629c8fd11ea94d9e71993638db64c36257930ca6af1f6c2d790b4981b0a746064fe78a32136c7f353559b42385e70b883a8a8f03b42778546a4ef17dc93b50318a1e40c2421c52310853a5e74b8740a69703dc27790989d1f0bec7475327834236c2979c017003a0242969c01f00320242966c4770645050623b8140a557339c0258cb0a53f0bc41758d46a213336c1728cd2818744240614e0780663d0c70391bca4370bcc0cf8820a2db1be484551698cb63ff2888c0e30eed441e0e18e66a1db197c39d87d92205343e3ad873b1a1d42c639e87bf0fb64b3482a5081835a1eea81ac1b9220d3fe632e8e9e9fc3076c75d4fb98cc2440c3ed8e151d3d3e960c78ee69eaf197c28d853a93ef2a2c05589f69ea700b40534f45835a43fa79cc0511e713c3e0e48fae997733940c58cba989b1b341f04c0988ea3d1229bc02d09b614dc16f8c4c980314448b4413d8ab604f408c4bfd807a3fe25f4c2f91ff52f76294854893d327d44f7833113d12f4e0408c588f831f048c64449979a02046028bdd17ae00b45e9873d0e62028c77382f302fa11246214bd397ba2f5c28e8bd31d6d2f7626c8f0f0101) (ReplayFast.packedGroup 6 0x16e436483cb2281101604189cd02ce10d421b842108720fd420282270926424c3168705229228060d081931a81124e0418405044e0f4c0b1807d02ce424c17582f1092638dc6a34173806605ca249c37709260d844eb49db88da11ac065440582ce10d421b842108720fd420289e313b510160b384370872095c2024291856e0a42202c167139a1294202466d908a20fc40487e30bfa19b42b2440585d6358210ec3d3080a0e4a041cfa50105021e1e9816281070f4c0418227010e058a041c5810106394c500821d0bb928061e98ad68107059c21c843704ae286c4e6843508420fd450c8083016a28a44fd89db9402281c50289db0d2a215442086bc9453020c0b3843507a634840458162944f2e642da8b94943728640b38439139a10dc1e98a1b144b01940b1408387a6020c0b14a1b992e358404382569433129c0b34a178a3a3d5250ac4370872095a4f1d039142a278c5c14a158b7216dc5bc49ed942a27b42db85b3150128565a78b530b6a2a2a4fdc2eb05ca335a4f6cb4d1505278e2da8b7c93b7281c4fd8a050d1a331a4ebc9d70c59276601c8b6693af362431249cd82ce10dc21c85cd20ba10dc21c8421139a173c27f8e8e939b142c74742ab855634823f3d05b0df51a6e081807501a5183609e81190ab21612202c2bf05233a2c6cc42578c1a1f9a0b9c1a1203e3d340954167852205cc0b3828704ae43ba0b3cdf702cd096e44a887d065e21da0b3c3d3157605cc1d884b1044e0a4434d816714360f4c55d8173076212c411382911432096c1e98abb02e60ec42588227052210144f6484f8d8a119c92d440587a62aec0b983b10962089c1488a1715760f4c0b983b1096207dc2dc83e720210f8e40085e882cf1a6c1e98abb02e60ec4258825b043a089c20285b90d2e101c364886310aa213c42087a107c6059c55d83d302e60ec4258821d044e278a1f1c45f07c5059e8088b77072e384c0b389da880b0f4c55d8173076212c41138a2f04b61a6c55d83d302e60ec4258822703ee0e4434585b5080a28d234dc3d3157605cc1d884b1044e458c51583d3157605cc1d884b122c6089c513825b07a62aec0b983b10962087414891630b6e1a6c58a8ba708be059c20386c91c261e9c42c83910d16218a34dc25b0b6e0f4c55d8173076212c410e829122c61a344e6869a93ab210435f49cd844e27324e7c467228d27362db868d22be20fc3fc8a1510c7101c663469b95f22cec22f8167080e1b249c18cc684b70f4c55d8173076212c4111822722c6273c1e98abb02e60ec4258822304b6089c4e886db226a07dc2d989d5080b1af41f3ce850bd1096e55d817305220f4c1d884b1044e088c8b189d70e06096c4e64371919a00a2195c8c50051096e4e7869113a905ce6fb8172838f3c8c9c740cb80a2032a0bbd391109e331a0b9d1630522394c0b9817704b628b41e9832b1f56071c55e8aed15a22ba489a8c2a838f458c0b9817704b628b40e382678d1e1a6c56a41c7a2c60a4455d8e5320ce114c236817302ee096c516832b213e0f4c7d58405144a28a44ec81c704be0c220e3d163038e458c1b888d515822bc489c88630a620c244ea823904ce4d1c08343718d7a30ac41e8bbf1585071e5798ad9158a2bd453a8a8d0d5e1af41e585b306e21b2413c883d108e1e843cb88010bd2071c1f349d98522394c0b9817704b628b411389cd939a275461589d8944b2b3c5708ae30d36192456e864d15b6186456f8a831c7a2b8a202caa9154a2acc555869b18562aba195c17704b628b40b9909f1ca62aec148832b144a458c202869b152a18e4549caa3152630ac54f4a9595862bd46158af0944b458c5128aa1152a2a8c54986c92722213c6c58a96944b338c66c432b82ee096c5168173213e394c55d8291144a35641e98f4115562bb454c832b064e2b9c542864d0c322b928a4caa1152a2a8c5498a9f14ee1a5c9c8883d22bd28960bb825b145a05cc84f829107a63d0451251358d221a5c5784a2d844606ea12dc25b0a2645241118e1b145a1aa4877803b226937361e58dcca3370c9c5665149a46a096a808c3cb16ed38f68af8c29907a2efe706914684af095c12f82d4956335ac64e84db1ad1218e43088631082200435e85e70b662b52547c85b202d096e0bb837720ce0ed471581bf145205cc84f829121de30a412d42a5854a2ba45788639153d0a9635e83cb108a1e0c152827915562ac431c8a8e84b70f4c0b1806507221a2c877803d047e38f405e80b704b601d480888bd11aa22dc13c86bd0796482a0bbd06708da0a448b18bbf09fe142c0bb817b0446401c70d80170d5243bc2e481c3226b38f471a50f780460b7271ec25f212602e2615c6bd10b7216c89c4bbfa13e0a4471e90ee976f2edc2da85b717752ede5db85b9177d060e87b8c2b1a82060c69350f79ada34740c28d36985706740c88d1082e705cc833846d1ca60a441e990ef02c600ec615807502fa48d48778e671e4628a43ca80bd04b600a4665c5010a0e177a615d0ef07a6058c01d817d246a399c79180b70f2905ce0be906708da427c1488227185605cc0bb8023199530ae0be923521de1e54510c03d185518360be8a210c192d365a685b916a53c8e27c8f22a0cf0f4c833509f87a611ac833d24b0ce20e42808c3d3005243bc01d816294530f4c5144a33843a)))) (q (q (q (ReplayFast.packedGroup 6 0x397a1d7c3af2529112e4268e48875f1784506437d85ee112a1b6c5af245d0cee5f98449185d01e6332866300f1030e1888523018501e662c86590676186430f862300f20eb41d082c906da00f417e91ce86db1a5c2968bf31b861cbc39d8c3917ae20e46024079852a0afc0408079109630e46028c2f23062fca03cc081247a0eb41d583230cf21a1c0408ebf0ad60dec1bc837d05ba142403c858a8677196461c8c59067602041b680dd1c990db61b683af180a001e28d88190faa49e4411878f0e760c441608dab067e449422d800700921b2c77e43af86da4a541d78bf31b861cdc397878d10563014203c51b24f21cec18882c11b560cfc89286c508b6012477e43af810203a4726433b98b230e419d8659075e2f5c017829d080e20bc85784db1f921f642fb873b10721172203c29d080e4c648b787db0fb2385439d9293107217dc22ecbe5139a2ffa203c29d00ce30146d583110e7a1d0c70a882b25264a5492c869521760f962f688130fe217f21d7cc5918720cec32c83af14e62f5a1d7cbd7075e273401e85f714124ca462843af9e621a5a19dcc390cb21a0433c837718b202040fb83af07ca0fd419d823f080e0c240da86f71432117450d86e50e0a08641c28b371662213c57b445d9432289c5a4440786f20ddc5908b1f07ee100c5138b22867705f4040840708ba2fcc1fa86810cf206d437b8a1906761e1c70a8e9f0c7a30d42fb89cc88bb0fd4340867907420dec1bc830b0622421c16a850517e606d417e80ab0dee30d45ff80d114321b949098b48880f029439b85e10f1a18fc50a834087cb02041bd837907ca0c2c62181b3094e101c22e82d505f62fb222ec17d06f20ddc05287370bc218fc36d844b05f630ba203c08118862d7c28d823f010206a40d986790d0e31845f992b5182215ac2c980990bea42fc719872f0b6623dc81f43e598860f94040837906ee2d7c0d981a9094e101c17d8c61182223a4473844b0b26146c36d8ff4880f30d49938bec87cb310c6da817d01022d7c0d981a9094e2fe45f3851b013a164c04081f7067a1e1c3c28e150f363bcc31f88f1200a24121d7c3af06f20ddc5178401144e0f94201840714f50f961bc8377165a105453e43af86f20ddc1d783e516722cb453e87050e0e2d145a08b43167a1b143498fa30b6e44fa1f2c3af0cb21b343d38a29146a117422f846106761e1c70a875b0c7e0f945a3870516b10f963648fa3107e1fe41f28f1f26a528a63838a28946b0ebc36687a7146a37445a44a358e0a31346e88b5a8f4f1e943d3884110b23e8c5a3870715122d5c9a985b716a11b361bb8b2f14f61c143838b3716662cd459886cd08c21a342db83e120a21b9a1d7c08103ee0de41bb83af165a115459983c7089b122c3da88410d810ebe04081f7077a0ebc22a848b0f6a1ec442087a11c1a3e8c2268701146911366e88b56875f11f404081f7075a0eac1d083af06f20ddc5908a7d14ea2d0c2268a831502312a541c47d06f202040fb8a7506f20ddc2268b41104a08fc73b851306112a061bc85b7167929d61de8701168a2d046a2900a946b44e45ac4a33a016383c89c4a2f86f20ddc51783fb15fd28be1bc837714f60fdc53e4a2d8096148418880c2945716dc3734a29968e1c043498c2b1695289e1bc83770e0a1c1c5ad8b43166a2d5c42d8fa294370de41bb8b2f08062ce23bac4150ee928661bc837718fa28561bc837707fa10345964a0197a60ffc62149cd807a482234bcbd717e6316462884db005a3f22131c5391ffa285c86987d904f20f2439d82a301821df40b3c463025a1e5a03ac07507a628640b1407582ba28041e981670d2e01d44e684a5086a108413185f724d213c467183771bd218ac33181031d3a2fdc6118c3d18ba0bac0c9939a94030f4c0b38497086e10841bb801d00a23b04519923e939b01d41e98dd902ce10d421b8039017a13fc2108e8e8fcf12f427d85cf0ad51a5e1e98dd900e916e68ab83cb1be1124e34886bc880b2b4c56e85b315dd0a965009339199109ae13582a5198605fc667421d997a062c675407582ce0f4c2498167086a01d420286ab0b060872155c03b0555124e2538162887300f405a440580ea41740b383d3044e424c0b1807d1c6d0e4e0cb8df882ef05dc5644075880a27340b38435086e0f4c03a8a1902c6020c6758075142a059a152c1971bbd099e0c58cb882ef05dc2dc85b5176905de5d885b7175d020e01c80b480eb0f4c113816300ea01f40329093010627340b38435086e108421c83f50c5218b46f483610e0a0e4c1338177176e27b431c824b054a1a3c8cd8a26854b2f142da8bbc82ef0a943f3849317722eac5e4869702ed124e3468493167e1af489e8cc689271a341e586bf107e1fe42498863171d1f9e5dd8bc716aa2e6c3488492854b18e41528b57173a0c9c6b042a58d1e0a945a18b5b0d7a4e4441e42a58d1e092c1e5919b0d7e19b45ca42678fce099c31c8a8b04960a923f3ca8515d22bac555868d092709e41938df2872718b438286290d7210d421b842108720fd41bb89e3092e460469083930d162a4c2498a1b16da2e245c586c910c611843f34a1b8d1e1af441f87f90d1e286c5be886316d1286e41e87a10d1e286c5b78b8d202605fc6a04a1b907e1fe4431900f0d8a2dc2249cb8716f62dac5c28b290d2e) (ReplayFast.packedGroup 6 0x245422089409773130c4d24bb7888e009c5b64bb58d52180a5bcc02700361a845bc4bb189d64e3a5d7c633123d2eae27d801b016e0d6405e4ba79a6205fc68b4ba18a1245ea5cdc4fb00362e6a5ced29f22111e563ca887287db267431c89ae843b0fb410e442188420b6a5cdc0bd044a02e25ccc6a30ad52e5625f84bb1af92e3e98282490496251a5c6c01b0042375a21ecd59193a0a746a64427884e10f416d4b8b80421404067821f01a52e2635b86cf1aed2e1e2d988ca970b240c126894897072e0c65342158a0e009410a92fa970712ec6ba84db1ae52d6619d8bd2967b07b42838b3c91c3006c0108501019227d246ecb5911c2082c46e48c9919e130c4644b7d8b2648ba5bdc65f238d0a2e145860e96f31a941394b7181a6051c7de4b6f89e2041a5b6c43305b52dae19b833312f218844814b698d560e525afc6a910fd2d6e1fc83f7121d2d6610081ff12c92d5e877887e96ab13ec00d80b9087602da56bc5e515ad2d4e7638d76969f0cd448a4b4d9106226c206887e82cf059c3be82a29697003c12943db9fc60f6a5a4c15d09e240da5a2c295028e02325a1c05725c92d06660818b19dd2cfe9c582da967b00940ba842f02f52cee1d2839121851fde3fb85be967337f47af46698cd21bea59bd0f702f12b5632e82eb01860c440008db285032b542c5427d850209f438c426787da099c66f4a2b8d1a1b145154b3588da08642584b339bde2bba598c33b183d2cbe235834f16590e6e19c82a30736123a596c2270f5127a623e8659067227a2594c19f1991001e32e800725292c8e11c82fb224d2c8636a86f6963f1a3480186bf073a37b258ac05324192bfe073911095f3169c297932095ef04b422c879694e710dc6f34349869229ca57ad1591079215642a935295e7171c6e0484d82de11cc42644438886453a111c2230f512bc61ea835309612bbe22b848895db0f3c21a84b095d70f1c2478def23510c9e193915495d3419405249cd8d922732573cead09e2410a572cf7301a5233645b88bf049a2332571c187199205fc65e4ae18d660a0c0b3485590aa21047d149cd8b6e2732147c6b9051e0ee256fce1123a92b6e01a82ed01452b667ca8e88851b0ee41548dc7051a09b256bc51d1a1e14ea56ac5890aee15c475686890d4e18a2569c8390622148c7c94ad1890a06646d74acf8d761622564c50309fa1512562cf471bc12b0e0728bdc9583078c1144abd894e1c4a1bec51d2049061e0c3837d190e0fb40c981871a22067c0be815d09e2162468e86f3094e47e46ff4abba14237d481e4ab3830e345a555c73b0f3200346d5437d8326061c68883ed15560df48188cf086fb0df40c38d2495570df40c38aab1a491bb682c91d10ace1bb2555caa115552abe39e8daa955713ac0c381931a220fb42878d1701f641ea554c6bb0b092a9636d903a954300cc02190a11b2e36aa1f6c1870342349a1bec1a1030e349c0c3819f1a3a064c0c38d1106fa136426d8c111826348c2cd8c8a86fb0df40c38d1705d64c621bec193030e3444019832506fa0bdc37984a30e26128c227865907da4cb42cd831d1a2a4994678830b208d0fb626c84db1826348c92785690ace0fb4344860b21d52a661ec858894530bf411c8a291c692a5e1e783d504e52a562b5860127392a4e27d85011c091f8e28c84db1fa519ae28980bc8acb1f8c3fc866b0ac92a3613c832d05452a2e22b90029513378440a852b20350a4615b829125a60ad404a4a8585d6368440c88230e761ce4541cdab00024282540c2e51ab129f61728a7b853a284253ac4db1d6929ce1ea82870591291613a82bd1e7528d61f88e90946300ec9374a2f8c620fb47474a2d8d4a0e42514cf3504e9289e17e8532943716bc81d4a19a442368250ac0fd2135284e32f8a2c942319748854a0d8cc2001a504c2b91c6928061788e4893eb40cc06649cd879a1a348a041fb83f6402234dc69b020d241610485b71c12402a47bc3c7041240045bb413b88ee04ea478c47723f5050e0a1906291cf04dc03a484d88663eea34bc55902e20462335c66b0dcd1a1e06c8db88d030b1487443ff87fe0154029923a87ff023c04882b31b290df6605833b91ce30e419d8bf314022134077837d070a30ba19dc44917ae0ffc602804311ce316428e833b13ba304461c8bcd237a4d74397873b1eca3b4a1ffc33b07fe2d7c62143ff9872038c1be83850d0e30ba1bec8e718b201e41bb865b14210cee61c837906ee1a04251837d11ce31642248c390d020ffc5f98c61203e1cc43ed87370bc21b6c19d80e31e7e4d748b7433b97e6239c62c8c390d2e0cea340cc610d0219e462186f70dca239c62c844917ae068c4788bf31dce0bcc9a748f198720ddc42680ef142630ba473cc3901f601e4737484f8a461f5a426ca451871112661c9361089219e461c807909de0b149414449987201e4340867906ee2f4c62c865b08922fcc81780391c9e28041ff8c2f18c21b9437b83851741112662c865b18722f4c07a80df00f21a1433c8377013e112419d86031462284412682c513e9204e2af937c8f4f181492c46cd838a3c4a34bc2f125291a4e37292948d0f0c6c5e740798cca30e4343807905ca30ba343c07905d601e416f837b06ee1a4c30f868704e91a4e03c82df06f60ddc1368687807a2fca22ec52f03c6)) (q (ReplayFast.packedGroup 6 0x21dc0a0802700360084012889907961b0441e883f109238343fc88310a6a278489882610e0a22744e78875045a44e4440422d91360504382889d0686099c6ac8a2b0459099e11f813f07ea099c1f684150cfa0fca133c3cf07190986013802500360084898823f027e21dc44c83cb11360d0c441870d1b0e21d46a2888104ce2d34207826110f5099e6ac848d15de082443e8873059610ac43d824910fd098627d801b0dae10a41f980b7061105060a0871284b709a45da422386e2235a0a0c223028210d46ef889a8283088c13083cf02820e341c8825b047e1a2c43e8acd1131098611183cf0282088c09f84bf097621dc44d870911322ffc6c289e10c4e08fc6e9425b827e21da0a0c13f10ee226c111813f02820f3c44a833510f610d47d585e68447088c44d8699027e0504283802510ee225444c887f22be0cd441f887b0ff2096c5aa84a70876108c4398179110209ac2d5935284b7088c12d88950cc249ec6b5425b844604fc43b8895066a21ec12d887f1136100c1658880844704fc1a18261175e08fc43b889b113221fc34c8249092221bc13383f5082a2d34201822308d22202133c261175e08fc44c889b0d3204fc43b887f049212444379157109220c443d8daf07960d0c25f84bb1ab2128431582670e16220c6c28aef10f9099e28384fb004a2d5421d842310e605e489d8266894304fc43b889b1132455c41e8dcb0e261284253854e892304fc43b889b22ae20f429a85b9109220c443d83cb06861b4c4428613112235645fc814d0922220a448c89110fe0dbc44d83f5082a100c440867d07e60b2c43a8ae110f92ebe09f88771136226429a89e096bf09ec9844415913621fc20a887287db21dc43f824d111d09862f3889a828321dc44a8339110504fe0a0889b027e09841f64b5796ae18cc4cf8825128d2d5e4a4882513590fb644d81411bbd098613085e6827f226c5ab84fb00360fb41a48db3027e2ebc05c413f8282226c1a1813f16bd0fb609f889b02820d0c1f68b5f8612377a1f6c89b16ae0d0c27d801b004202e41658de90c4236cc047845708d60fb23d9c4550f660f8209fc89b028212fc09f86790c06179a09fcde116ae0d245aa84a708d6141c27d84bf003600840128de90c0618843538671027e172473d81bd16bd37a644d81410bcd37866f0889b1b66115a6f0cb570282226c1658ddf912a18dc43d4371804e006c010802506e218cc4694bb5897e2ed26ebc4bf097a0ddc99a4dcf922a1034487445788ae220a5e2c6b70e152ebe44182cb08ad2d7e135887296af050443e889516be2a3e25f84bb051527d688081be911b141c28081db0bbd1e861e686be8d331a64346894a8d9327d406743ed89f6006c05b8b55044508b62128872828308b40a087051139050611683ed08d218641a18141273e2244326887c828308b41ea80790042140406780cd0282141c28087050bb10fb6116861f0e0a22741f689b313422a3c4af43ed8c3e08b4382889d0d8a2264447888108c2365480b422d868613ec00d83ed045a02e45ce887a845b0fb40108501110608b406782cb113636cc22b43e18d9211541fe83e088af226444083c70d7e11541fe8af4845b220c1f6861f0c4618641a1802700360084012888d113622444428899111e36cc1e386bf107a20443d08baf10fa0a0c22b90b90622130c445913123f221d4101900319ea0fd42068b5704592ebe1438bc5064611c444e8baf110131364d991a913412236311888506863134441861911220fb4261889b1132222c6d983c723f21afc43a88491062361c4464c4d897635725d7c3fd18990fb61f6825f1106226c43f823f241e22621f6c61f1136223c31c887a86af0d144948baf12490d161f686370c6a26821a1c345064a12fc44d8357112a0ae444c868d0d7a212441885e70c6e180c43d86a906a60d0c43f888310fa0ef42068aee8bcf373c44a43578a12009c1ab4535897e12ec13c827b10fa35f444843459136199444a88990d1a1c2429a886f0bce22141a286131b9f18cc447434591361994389870911321a34192887717fe3fcc1a2887d112a2d7e3238890868b08fc3328877097e12ec1a28d8510f6189c1248b5f0c052ffe25f84bb04f209ec43e8d851121179e44c8877064a13643698bff04f221f229ac89b0cca1c4c25784ab094a009c012801b004244c443b88951132455c41e8dcb09f614048568daf0a9e221429a9157108e20042f3454f8b061604444888b0a9e4af443a45e79ad61b942f34db3897e1a2c34a868d0c06267a6d7c01b0042373a6ccc6471355365e32289369b2b450c41e4d4588aa0ff4244453783ee14da546c3c31519288e18f8a229a43144c81a4d0f86963db266cc06122352f462248bd0978b0d345e24c098d6e302266bc65b23bd333e163923280f701ec8d5459986ea16624eec65b23cd14de05f85368deb277437a4cc389fe3e7a65cd2d51d45322e017919298fb00d49964c4b83ee3bb261ac2f51dad307e0188e6a98234d648eb47d3896a1f4a605c35905ad2ffe25f84bb13d52fe643f887b087604744394251971e23fc476825111d52fb6090898697cf141c2808be583be45925eec5ab0ad52f3e1ad80ab0d352f360c38ce1031232f25e4c2dd05fe09925e3c17d09f6006c882821c978b11e49cf4bbd849a25025ddc639049a) (ReplayFast.packedGroup 6 0x2f22a7c0b70a0e140492985de8a6b18b45478624827f12fc25e813e8923021487d444d889a26b223dc37f0826373a22bc34b05ad113631b8926881b141c2064427965e047c4534417874a0f4465c44158d1a0f1c59986be881b1a9c3f343f984064022149c2931f0904d609a858887e747e42bf88a087db1a845c443cf97ce0ed67568b8c865725f44b0897b078e02dc28480270036008401281f70412080c19588df08f604d43608849106235144a986d702de0fcc0fa842f01920b5a1d4c96112e625ec1e3802700360084012870d07520824101820b0656237c4579007109a250c20b89531bde1f421d4c97f08b625ec1e3848f0f6238343da884112f619a435f42698b162584380897d097e12f4134840d07fa250c4a986ab1ba909a64b9897b12c21c044be868d115e1e844248831108a1e0c10583c7016e12fc25e90051516122c46f893108aa254c6878dd505961a9c134439b92c225cc4bf845b12f61c341e3839b075222bc105844c875325cc4bf85070a020ea44b8857f0bb10ea61e3845b004e006c010802516ee23dc41e8849065620c4805820311be21349c88952873701e4283850107360ea41e7900712860fdc1da8952879f0fd428384fb004e006c01080250656172c20583fb1286254c3528b2087530fd4013801b004200941f091630656102c4a1439b897e009c00d84bd004200942c586a3159e1a2436a895307f60eac1954337869e302a134c97b11ea25d448b8dcd12622e543144215878e1a3435f883d1c1a469a09fc3770d4a1a2205bc269110602dc09f839b0b8e222425f84bd0dde1ba410a887f077a0cdc1fb888106f2213434488750d76222c72c8898866f04fc05b86e90dde1bcc19b439b816e04fc28384fb10e6172c35186f30dd2085443f840b066f310c1e74215827e02dc37486ef0de612fc25e83770d120ea451640b7827e006c27d8215016e141c28083370e02105410a8337027e13ec00d80b701721c0444e82691106111c44c86a5200e0eac37b886f11121b0c213915c866f009c012801b004244c4134813f24f60cdc43f837706871a945c48710866f09a44418895066e04fc00d84fb017202dc22383f907ee19846b54215842a009c012801b004244c41348325027e0cdc43f83770d4a2e2476c433784d2220c44c83c7027e3e8c42488311b0e1f4443a8881109a21cc104840b091908561348883042a49ec1a1813f066e111c1cd8d591ad6198444a439b86860cdc10a83ed03ee0e6c1fc813f088e220436a884d1d6221d4447845915d622621fcc881112a0b2c198887c87cf0b2c4ad439b87ee0f9c10a813f06860cdc22386f70d9e225409f8343066e111c184823f07ee0fb40fb889d10fe44e4803844310c2219443788770f0220c41e2839a866f09a410a92a3027e12fc25e8337187238e422b86a516420fe222bc21507da07dc1a18337097a09a4951813f097e30e471c8d5916b61c445c486a108ae14d448f849108b22baa29ac4091292128631a89468923244442688da88af252c2048926882f0f847d186bf0d22251220ac415076b21342ef42158686085409f83b5004e14245b643b586860fb409f8701111a070210ac13f07da0d0c22383b50d422c8430e82150756162a1dac13f0686111c18483b50e02105c5bc86f70d860eac44c83c708ae46a4213889c88af268c47f89832022109e22d8d94882f04fc2218343088e0c2411f83b50e020fb420b86d507e6332a20bc1f7084e0f1c20b894712ae268c1fb900b1bb64542213c94b136a25741de83f71465105e1e381f7235220f44248e0d1062105c49f83e1042a255408f88aa882f115424583f72272253a19bc87b066e22521fccd5910f60fe444043ed868604fc0e18509176d0f9e09f86a510fd0ed6134888286870d0c2838873076a01e461c91c3112a49ec330818716810ed601380250036008489883e704d2220c43983f5027e2e2444e889908b623dc1da888887cf1bc409f4343827e141c0128795238616a4439834310fe0f3c351812111110f3e28384bf097a140422b4343827e141c25f84bd0a021a9422b4269827e37dc01380250036008409f834311121a8c13483b5226216ac43f81f707ce0f3a1dac4bd0ad509a609f834311121a8c1f68873092213ec00d80b70a12009c21384bf097a105c1da8689074209a21dac3a9076a12c2248c4fb00360fb405b8343027e141c25f84bd0a020c9438384af094a49ec5ac888910e61a8c20b84579c8a1a2220bc507004a1b543748179196d105644e887f1102216c1e7440f8d462e221f6c13f068622241f0c6a307550f3e7d18898875712f42e3856a86e3252c126899e868704fc25f84bd0e0e1c0c44a889d11321a443248c2b10fa22041bc86d5059621ec1a186890d4218d444743438a0e1404722426b84d636644d8426b8c9219344d24269875612c2116c3f5061105061e5827b1bd504fe09f8877045a050444d826910fa09ac441833310f60b2c44c868d08ad09ae44c889b0d1a04fc43b83cb0d7e20f470681410686009c00d8021004a1c1444e9131139e21d489c8881059621ec135841707ea104c4398b35079e21fa135c6c50d1a0f2c35f883f0ff237946c58a2b10fe2224899887284d30cb44418705113a226423283cb0d1a30a435f426785960f8447742618b5e1e6a116c89b027e))) (q (q (ReplayFast.packedGroup 6 0x22c410188ac8a6b23f447989010406130c46c85d711f50f3e27d87691ef50ed610880790a6a0ed428385011c8a44ac1e743b5876a1f9c28385010a6a084405b80210976153c2da86650202104c92381e3061621fc17588811946392428d873119ad220617585070a0214646fd8cd690ff12ec673887d89b631ea2dac2110a9e14d43f380b70a0e13ec012866502023cdc0f187050e0209a411088c502ea39dc10e454f8a6a1f9c1da82110a0e140472280790cb2009443e86910a9e1be438287010bae16d443f81a702e916d628d80b701de141c28084bb19ae195470a882b0fbe14e42098b831d3e2ac40d982290afe16d243fc509004e0c2c42acbc905ad153e43e80b70a0e1404722821100f2177c2a7821f0b9647e21dac7e70a0e140429a8e452256084403c8659016e12cc25d8d710cca357c28f8be7076a329442a804501ae1a446828d75013620ec188873d21be1e6c37c8593111a349243ec0b70a0e14048524855994a12ec6b8851f1abe02dc283802119d204047718f37248e1cdc37c90dc8fcf198c1084691836a19a628384fb0b9e172c65d453589661a443ed82110cc634fc25d8d3d0a3e14d40e287d90e763ebc67a86690f3607b468885931a821ef4611869b0b5232342b684db23891a4629a81c5097634f410886631a7e308c32c80b7105e323434d8d410d221cf47d78cf503da03546888cc90b26381a34dc21100f2141c27d85a90bae1a6c2e487698dd21bbc6bb469b842201e42848507097e006c0108dfd0afe172c36c809323f211a466745a9842201e425f85850b5237f2348c75b1c2a1cc410886590a6a07143328d311a823a7c69b901f1e3e3324338cd1f1a2114d610884bb1a7a147c3318d3f0cca34c461180790cb202dc28384fb097e0084280853519ea034c1858b950ce21cc42ef85db1fda1be437e87010caa20ac3ef882f191a03541408cc90afe0bac2e482a5014919c62808021042219643328d310cc634fc29a8cf501a60c2c25d8d3d0a3e141c66b46699a7e12ec69e80b70132219c66484db0c6703546464535897634f4283850100960c448ee90de882712ec64b8d5f09b635721f0c66910fa25aa1dfc4bb07c23152149cefb09990a3605b8027004202141494211842213ec55485010a860efc14680b70b0a162c389813907ae089c0b1821109f614042a18aa9077e0a3438484bb0b0a1bfc2c587130bae02dc25f808513d6140405b822707ae14240138413094a1a6c23d82dc882702dc2848027181612c21dfc3bf042222244fe8bd2851b08441468d770d4216142c581391b5a141c28087110bbe0f5c23689d6851b12f425f8e390ce61b3c146440d84d624e41358d9712790a3610880b7003600842c2858b0e2204e466583d7044e01d4597846d09620d741ac828d25050efe10884fb0a0225c44bc8881077e25ec348854310fe35dc2068b890daa25fc6158952881b25cc4bc8671042225c428384fb12fa17242d98534877f25ec34586bd12f222041088971077e19cc33c80b7097e12f437786a11c7204fc4ba89430242047c46288af1b0218d448b43bf842225c405b850709f625f42e483bf07ea10344a18121023e104c46288af1b02245a206c97d12f21aa420643bf842225f441f868b12e215942d98972842308444bc83bf0d461a9c4be840d8c6625d21dfc21112f219c443f83bf097a35dc5ee840c8d6f0f34360467189f614042a1440d842225e427d85010a86103429ac65b1ae91036374821112fa141c3f384bf097a25ec389870914e637544a1885512a5084633884bb0d6e13ec2808e051ae231441df855f0a0e12fc25e8d77081a34f437e85df0e121c440e286db1c721ba423e8d691ae606742f287690421103625d86b718a20efc29a85cb08191ade27d8501110a150c35b888b17a62e34444488b8c5a1a9c2bf83bf0b5235da35bc4fb0a0222142a1857f0a6a12fc35386030c2a0ae428b86b6910b19c427d85010a86221444483bf0b960efc27d85010a8622246bb86fd0e11222625d935d18b1221625f80211af219c430185348ce31a9c29a440d816e34ec20643bf897a19c41df856a8d6f2ee44c643e197b6136c62e43bf910212ec62a86b70d721aec05b92a30e122b3c1f086f3044e2324623819518450ef61de83bf11e5220e139870b1aa122064bc86b90d6e25dc322897e90ff31645e98661067521f6196893890f710444824207840e082c461487792062d7c4d24875931216cc4d94873816e13ec2808e0516dd21be05b822500360d6421d80ab15e2421242dc3f50961213621d93448fa3009c84145b58fa2262c46b85b5132d1f464c08b87118d0ece1d383b288f713ec00d847a87f725ac1fd895a8f6b25a41fd895889432524250890e840b232c458820512c91ec64b68333120d1e8625f925c8f2b2504476832d12591d5605b801b088e02ac8424753816e1d4c082440b881622fc1fd893e8817102c1fb88c08ea70be407f470b970a26720a9c3c50eaa04b4176815323222bdc3a945a98a0e140437e85d888f7108c2d4424992de25b44798941122a092423d88248de305bc16d46d386722d3a361c63712111a666be83648cd30cbc19c892e8c9323e44b1832d1265179e0648ade889b11344d945cb8d4612fc25e90f88b7326d44d1894f2602242a08ec8a9125a047445e45a9884a) (ReplayFast.packedGroup 6 0x8426c82a3064e0c945b58335219e24e44b58b9b08d639c2121c11b042209ec25f87a10c062ed4345832b22be21143c1824305d20bbc984424386560a34121432b85be1132146cde50c6e2532121c9ad1bca252210ac4bf003619e496e86028423046c010862104221b0c481421185be008400d861d0f42188496e890307da1914485411b8c3a00861088665042a046c01083b50422142427d8663194a357c1218295053a354c146830721fe46c42158e90851b0844331811b1abe008465283b5042a090c14e8d53052a07dc27d801b1ad6121417482fd017a24548d89133076601d42c5426998ba01e42848b791aee1b547484243897635c465280450a3e1964284802704d235ac1218d5300620b940a6806b0e561e3419e830b272509a6652848505d20d043c48727029a12ec6b88ca5008a00bc0354243897635c402284fb096644847a28d751a4a00bc0a6809d0b263ecc035421580420ed40fb82110cc6085405b411b80420ed40fb8211016e14c408d82158cca041a08dc28d0a620084108811b0cca104a08dc531076a08444b9811b07521c0410a411b842202dc1b08c3d0486046a10ac973076a084410a832b04d10a3628d83b504221964259828d10ce14e43ed87df0f361e344b985e5073625f41db897a87370844380870707350ede1da82110cb21b1c34686bd107a20fc70687f90dce121474a8961061e1c148a3897e851b14c410883250a3600841da80790cb212fc25984bd09760efc1218b83220617947dc89dd0fb621a4558879b1c72265c2d888cb035a348c124cc0f190d090e0fb821100f202dc2848507097e009c2808c110b520f3c334857f0b9606e405583f30e1a177c2f382d6845b0494094820b266e0d020c1c1b9227500861da802104221994331818312e6046c05b85070a0212ec1168d731aea45bc3ed87d90e6240ac68380d519d60bac962422d84221994331818312e6046c43385070a02391403c8659097e12cc25e84bb0bca35c428f822d1a0a40ac188883b0f0a3a5439e8d6b04c238e44be422d92e6179410886650cc6060c08d81f70cb202dc06a8ce905d6066c7188917118a35ac59e81bc8237357c2f28d6080430ed40c182110cc619940fb865909660084280822d0a3e046c6af8d61220627743ef87d91a2e20ac39d824315f207b49114243816e14242838027004a040c67d8d9b1f5e0c2c0e28fa68307141c2808e45042201e434d85a9079e177c2bf83f2823708b428385011c8a084433283b500f202dc284802702360b7c17582e905ae060c06a88e1063e33845ce91652381060e28385011fda19949cf8323076e0b7c28385011c8a198c33281f7172a3fb48ff81830bbe1c1437e87010a6a375c1998248830702dc28484fb004e006c064810303ea1bc405e411b845a147c28385011c8a01941da80b708e6046c42287cb09be060c1858b9523fe17dc949881b103238542f2873b19ae20ec34d80c91a0d060e0c18211004211cc00d80930a3e141c2808e450cc607dc03c8659016e13ec146860504861be438287010c9e3a6c413882d10561cc43a287df1076440c23680d3179e39dc683446d8a0e140472280b70d36341c6e180d519d5090e10885070a02391403c801b004211cc0498183051a18440b0851f0cca07dc32c80b7097e12f42ef86ad0d361b6c3838e39252a3a6c51690851032178406a873b0fbe20ec8818d068307006c01084730126058428385011c8a084403c8659097e12ec1d886ff1fda183c2ef854f23fe1a6c6d285e50bee317c2eb8d068237006c01083b508e6024c0b085070a02391410886630cca07dc03c80b7097e12f408d824307621bfc7f685df0bb21a6c6d281ef08da15fc081870d1d36192471c80ab0926060c46a42438036008404981590a0e140472282110cc619941da81f700f202dc28486d9172a47fc3008d770dfa177c0648103146a07d208dc01b00420ed4239809302c208b428385011c8a08443318079097e12cc23b86d906162e542da91ff1bb2180c3d0868b0d4e1af41e7898910da265448389a7129621d42628d751aaa4a4c01b811b04861c6a36cc0210036024c28385011c8a0ed40fb821100f202dc25f84bd051a184436c85df0bb21ab434d857f0e0e38e43248e9b1b02124c46a8995041225b236cc0790e0a1bf46bb868b0d7a241c49d832d12d91ab60ac85070a023914108866500f202dc28485df0bb21c3434d857f165a01d43568d770db211ec2118425054a22ea23bc507097e140425d83b10dfe183c2ef91ff08da1e8438644738a0e1404722821100f202dc284802700360214163904f0aee0fcc57385df08e611dc16e422d8a0e140472282110cc619940328659016e12ec6278d711aba13743e387cd0ff2211c11680d51a060c443f38d5105ca175c80b85b512763fb49cf47e7897619946ae83110cc635c46278659004e006c15f85b50bae0b7c836827104da1da65178dd68baf283431e45b58bee405c2da91fe845b084425d86631ae2146c3328d5d0a0e140472283b50cb213ec0108ce705d608b46a88d791d0e4c8c7198d730db63dec2bf85a8845b0bac04c851b096608fc2fa80350e5e38cc55d903f1b66179436386bd0dce08b449345b5972a24ea10ac97f12fa25ec10a89608a9f26644c7864d12690fce10887050e02175c2c588dd07e6)) (q (ReplayFast.packedGroup 6 0xa341348021016e081c108862300f207ec08e80bd066a05b43ed87311d9a0ebc1d9834501ae0ea462f80071a0d0ece11f830918f60a7447543af987a35843488cda851b008405b8541040e09a40fb82110c4607ec08e80bd051a0e6c37286e3075e0cd601080b70a8201e428384fb097e31746ba90590b9208942b48dfd0e1a1b5c19a43af82da1f6c70a80bd252617b42fe880d0fe2200441f86bd0bd226521d4c16d0fbe20ac3c687d9017a047401080b70a820844103826907361b9431181fb068a035c62f84071a0d0e6e01084d9016e31046ac8d6b193a05b498c87df0fb233843c6882b01ae101c6804269804202dc2a082070422188c0fd811d017a041c1348345073638d41d4428d93662684484868f05190ea625d841b075235346a98fb91a590ea605b810709760ea46b58c9d087a00c48698d68875302dc3728929121202ac14e88d7033a32321cdc0b7020e008426c84bb1aea329c0b687dd0e4e38d46aa8da71ae50d1605e80b70a0e13ec013801b0b92173c2b480ab124e247c47582710d1e457c2f68395108a2e3c9954269897635741b08c97181e34c2103c4f1004107ee10381fb042302f430280b70cca084449241fb840e1b6c08e80bd004202dc0fd85410c461c1c1a583611ad609a46a98345123e23ac48a824f053a12147198ca51a7e03a46744269804202dc2a08c5d0c4601e45bc8d770dd235d4718826919d10d166b580b7061202ac9838d53068a0b2c1c287948697008426c83ae868b102c4b38bbd080107ee103811d017a18144d6899d124a17b4313868f016e1424221894907823e8c4228849101220c42fe823f1afe234c0fd840d210e103c5f641fb804202dc04483490596343c1fd896b03f62392121ce050a2d08461aa8626840f181432c80bd016e189c549851706aa0d2c323890c823b04741028207040a13ec25f84bd0a02197410884a5254638e47028b58842312fc25e8c3d187238e2103c6f3017a141c0128925088e10c44698179178d081628384bf097a140403c8e451c7104761a280210c0a084411f82430c460fd405e811d06160814493891512523a6c20a42058616008426c820518fa0bfc0b687d90a12141c27d84b3004e0b741f5842f197a48542e78cea840b0c2c0108623016e1504284850709f6009c17f82dd07d633a4214842f1a4a23340c785cf1ae9047601080b70c0a084411f82430a820dc41a286230cb20fd405e839b0df2047432a8583040e08121b8c4bb0a36099e28f8d70840f008426c882710561cc43ef8ecd22de0bfc6744205847e23ac493891f1252247448c83cb075217ec2d98565107d04760108623047e0fd408e88eb124e2454494891d114e0f2c1d4820b10922c7c418829d091904760108623016e0d6c1028429085e0b2c08e420587ea02dc2848027040a110405582dd040e0dc447f8907121223cc13385fb1b0627543d2437187ea0dc41d9896f1776259a103c02103ee21ca102c3b7077a0ed410282070412227a1dec907121223bc45b88fd139a228a1dbc96f12da254446188ad139a25921dac3c30766267c4ca89b311aa25742fd85b708aa1ee443143b3878608fc1d488491062122c2468d8d08aa0a744af88ab1b661c721d4cc4d1b661afa1cdc3450e190d8601080b70a8219946af434580421814108823f0486188c05b85410cb202f426c8509004e0d8438283450752357c63e839b19b50ea623e802109b21424013864d067e1e1c3c687310fbe3b348b78ce907370bfc23d82da868b0fd449584350b7105b60b6802084870d5c12184230e25090e05b86270042022428480270e260d2416e421187ea181401080b70a12009c1088357068a189c1aa808904860f4421482c9050e0b721a2c21106ae0fd4302862704be090e5ab89b3104a2532108c6650042188c05b85410cb20fd405e84d90a12009c25d8211048635446a98d470a3214e43ed86071c2a4a4c94a82d705ba1a5421184290bfa1e5440783bd1f39090e0108623003638da108c0210c4602f4013801b061608441388273086a0e2c21480210cb2136419a851b04863ed219ac021016e150403c85090a0e31747cb8d76848719643ef882b24ce1952108c021016e150432c84d9097635446a98d470a3214e430387db0fbe38543c6882b25264a5419f86550d2a1b1422d85fd2286201a05ec021016e142427d84b3004e006c25d82df0422090c1a285410c4609c416b82db06a22e7405e833316ce06cc0d6842b04a235446a98d551a5a345428c89dc86670af46a3832b85d2353215ec2ef1501090e10886050486189c16f8509004e0af4195833306f20b6a199c0b705be1424013845706690cae15e82df0a12009c00d8275057230f409fcec7027d0af616f802700360ba4172832704ea0af4352832b07210c9e25f84bd185e35346198e388487084416f8021004e006c03c86230e021c1c332827104860cd43d88333064e259a19ac4bf097a30f46a38e3905de3562193c68f04960a368b085ed20fe17f2121c21111fe241c48588f30d1e17b41e3845b0d7e21144248809106217f417782e509110846108829505be046c12191b1064e0a34195876905be1424013842117890cae16f8509004e10b2193c2df04220a5410a811b135a11341f6864513690a3616f8211052a090c8d8823f04f60f2c90082df0236) (ReplayFast.packedGroup 6 0x30746108211042a34f428c84db209a3f243ec87dd0e761c9c41b816d19e908961128513042a0c9469e8d2d060600f46dc911f01b2344404e8cf5005e042c32d804509b612d441787c121a6285c3ed827b0792004c15185f10e2e1dfa112cd3d042a196c26d8519105e1f643de901d0e76011425a85311a821ddc90a8cf501363ff47d78799062a04c40e9858f043f1d8c3f4856e842b34c43308d3d043e08541118224842b136c1088215199108962d5851909b6308460e8d2d1ffe44843e087db0fb234dc3038e150f7a0ba431e901d26621a5436f85fd100e20343f88721100220fc2a986bd0bd2264c3e9421f9a7a087c1128cc51a6a196c0d08832844b3ffc3ed87311dc6332210fc21f1a79088e0188c0c843f34c43308d41096a20bc3ed87d91c2a485474f8d111a3e34da10ac2eb1f9108460168cc8840f0bac5bd42058b16049c2c441fb8b2634420b6c53102831ddc69e413f83520fac8e540cb81ba032a095c37306ea1c52093c6a71d1904862c98834823b197456940038256000c093411b9cc2040a05ec4db1b4d02de04c8a1b207d009e00d850f0a4e14347408e45198500961f581a923760b72010c0fd2151006e01080bd0c2e02f401080b70a82196401284d90976046c490835b003635746af85190f8214e464b87d90f7a174c2658cfb000203547e48cda803700944d3811d13521a3405e811b0042188c48083cb0d5e02dc2a0865909b2141c27d84bb024211f4382898f1356006c46785cf0b6e35cc6ba8c5f0a3214e43ef87d90f1a1ef419f84cb0d7e09e4232804d1f61006e38289ab13521a3405b811b12420d6c010862312020f2c013801b015610ec18486bf107a38344e788e32426187454b4121804a269c08e89a90d1a02f408d89210042188c4808969065a24dc165895907fa115457a915e823b02dc05e8025023624841ad89a70042188c48083cb10d6196425984bb0db618743808707133626ac4b4898f0d1e4584102845b109220c408e88cf01561d5480383090d4a22cc11f83ab04162614247866d083616b47fa411d92d2116c104900b091e1ed419682cb126d046e0108623120201e405b8509097e009c00d84bd05be046c138899b049618e416b8c3313520d4471c8332817b009401080bd023a188430d89a5124218d44cd411d817a009401080b709f6140408e8613134a2e84090834f0485048605e811d004a00843098921134a18dc0a089a8823b02f41ab80bd235e009c284813f017a46bc00d802704e214241288c2f16a602f400d802704e2094419383f50942189c25f84bb0d46047434c80bd016e14243e8411d816e351c199892511d6246419786d3084e243205eca93023a02f416f81210042136432d8371069631f44d68949245a2ba2090c4bb040e047405e8025016e05b467381fb0cc204846ae41fb8042009c00d84bb134a186c309888282db0084103811d017a009426c80b7004e006c0b687d90f7a46342e98c7b1906036464b8661134a186c30982730e1632420b6c16d0239048607780d90ea5047e06f8d5c823b0094103811d1a7e12ec6b8802109b232940228f29097635c401084d921b5047625d8d7105be008426c80b7023a33a407480ef01ae32946af8d05008a174c3e1872d03f5047625d8d710042136405b811d01ba34142e98dfb0f7d047608e8ca4817b02f425d8d7105be009401084d9040e329408e8ce90242429c3e1872d023e02dc05584bb1ae2011401084d91756357c0fdd36b05fa354a090c4bb04cd047625d8d7100421364724872f0f7a436a05ec0b70242008427880bd04b602dc25f84bb0202041c08f84a717160c2418f825f1ee902f612d8025004212ec05e811d1aba19844d2861b120613c4651829d05fa354208ec121016d02f601280b7040e02f408e812186b2047e1bb83430e25047664b85170f8102f628c80250042136405b83250cc226b44ce89a50f8214e435790170c362f543ec883d12061ef41e585d30996320c027804d01ae1e5c646845309022bb44b54089844a2132012c021004a187401280bd004202dc28384fb097e0224492825b129204743d086030d4e261c08f8121116a234c9038221109a1c4a08ec605004a02244d680bd124a096c08e890312923e8c42287830bee08fc300882510ee07ec36d864310461e3c108896b07c20fdc1f342118c0a11f4381826b067d07ee4a484bf097a26bc201895b1baa1c2208ec6210041022601280210c4213ec2808243004a022405b811d069e0d1c0a0c21507da1c4208ec02501121e842848edc8113022405b8509004e0cdc38940899526145a012c605023a07ec0a086590c4e19641ab8021016e02241aa8025272a0c2410880f115e21c4a108c65906ae02dc1aa8516804b19641ab80b706aa097c28b8357016e141c01287090e2611bc4378af101e2087c0ba8bcd044505060a089ad133a1a3c2f682110bfa1fc49874211828218143138141016e07ec1ab811d047e084419283090156234c4d780bd0042136428384fb052a022438989910b9e11f42db8d6d194e1dd41a0421183f605044d78357023a181405b850709f608443138d591afe1b942e78d60828307ec08e80bd004202dc25d85410c4608441038269051a0cd41cd89b3134224241a2868f02823574998836087371b941cd434592120a741a58ca4866b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13fc1628c1301024b5c32d82d909b24e22193cd47009620a468a82c501d630cc01c80811f160be427f865b064e0b621e1d0ed00dd083e10783c1078617947cc83e119f50446075811087c303ac1df82ef079f0be44ff43c38786146425a89dd19e10f0e28c84b501be277468b43c199f2037c6a3420f8a323ee410783bf9f320ef668f8d00841f0ef417285e50a3240f43f0876f0fbe1e343ec8661096a065c90a8cf10a5e00e406a80511cf2397418581c5067a2d1410743bd8bca146481e85191f720ef468a8f991a3e33da1dec7d9096a4852088c305035a020a045c35700de022c088865b007202046328d6101d60b147c582f909fe0b6426c8da30122025416b805506323e1216cc2c5009602047fe830b05b20b5c1b18469003e08ec8c041119aaa317c63182e50cc2012c04d8519096a20ec506839b0bae030c39e879b0c7e35b42fc85fb049e09143638d1f0026044469343b78bee096a1c6c49b24e5022e1ab806f0116355212ac00f04a9022e01c808118ca341c06a80df00a2358417286611446022c17f8d6d076e41e426c838c876f19843ef878d221a0a54901408b80a2035401c8533140613e488e8e5d1cf21b2404588f10c3a279c1e98a52871b14bc364435780de0e341ab83b7192201bc02588290bca321c85a87db1a3e38541da8c9c876f012c9b443ab8786367c546435780de0e341ab83aa876b0bbc34943b38dca396a1d7c6b30d6a131a1d5c519096a01bc2988c830eee277464b8c871f720ea668f8c9c873f136c02580310136146425a87d90fba1cec3de812b0e4e366c87290b7231a407482586b305060a7c3cf87ef0ade154c917439b949a20ea1c6c06f06ef3a9c65343738e4e48720b3c04b22de196c3ec8ffd0e76059c7d74371802e3f021b0cc791ab202f4668435b806205347f3435789b6011490c87e286ab3ddc82940bd8fc63f4405e4351890a0e144ed8a0e869f02747e3411b890a06546b7406f80de34f2066c52f00a202042988295058e0acc19e8da50616046c066421f843e1cba0e9c65b0096026c28c84b522de09ac7fe87db0fb20c543e9873b0f7a163c7d784c90262074a00dc01b16290d2e00d8ad88277006c09d43478036239a0a1c01b02850a1600d8284826f006c09b407b803601ea12ec01b04b90d1600d8d128687006c713433780361b4219ac01b1f29096600d8258856b006c2864029803600a2146c65b013200d41788ecd1c661cbc3989357245d079e33080990a322aec8508e3306da1cba0b6c29505660b1c19e81e71dfd02de66b830b1e7101be0b6806f051a0ad405b8c8d0036037c67a8c2301020cd4696803b047243645178b23231618042ff86891d8200a408b81150ab607d41dc83171c3a431219ac65b009630746108099096a00d41788ecd06fa38cc39b872f0e66178439d922f0e964a4c7d785af0d8e17ec2fc81c51a8238fc6888ae3021616543f28eb8816f01bc0b6828d056a32341fa80b71a5a00cc15f803b1a620bac85087370bc24a9c94940b79a62198417580990a3212d401a85f5157638cc39b872f0bc248bc94980b70d8e17ec37383e310ad0b3633082eb0a3200cc8e342b5991a0ad426c8d37059a0b14179833510461ce46e1433585e60cce9859292859b34dc6988333057e198417985191c622ca4052939b00661cdc2fb8abb1c6620ac8ff86df0c0a0b32199c2b50612006c6988d2d0bea1cdc3bd878d0bc200d43308d3705e6308c0408e9f20764a4c36d86df0bee0e141998605098647fc14a90cb0682094c4fc8b6108fa08c403f81430e1a2d7423a8eac866717d439b882b0a3200d455d8661059b496432785e9061e415c37d42b5856a34dc17982cd01be33d48588e1526b64362166cc7d1a590ad628c8d371a620bcc3308b2915d10a360b68cc884cf0adc01d926904ce007c15a8e8a84cf0b147d64263882e0e32128c30501060adc510842b1b7d092e16282cc837f0afc8ff416d837e05b403785131f1632320b6cd3d037e144c0b682671d7a06e41318d30837f05b4133824b04a234f404d8d41037e0c1404181ad1a22164c3e9873d1b360b1496741bf807235040258081184634dc37282c505f245e47c581bf051a0c9e26c82cd9b46024404a83ef270d0a3627f865b1f6a3ff43ed830b1c2a34a494a82ef1a5909ae997916e84d348ac7c5416d82da03ac133c06f191905b6698824b02da14c40828039224634f40b68531020a098e69b825105d2307441d8311142628349498743052a17dc415925904b718148ff424b9a62096c125425f8b26090a12dcd4104a234f412185930ce1090e04d824284a305b467a424b9a6235040b68cf51a6e198460e8e9f05d22832121c83b0fa61cf210ac59323e905b672b853102da146c0378d3d1a62145c64682151a82089600d85130a6614bc2cd82cd1cf1085601c84b51846020410a8f831a21085601c809d242a164c40c87d71d3e1d7c69b82ff017213e49c28e5c82db18cc037c06f1a7a05b426d8c7d199101be0b68d3d042a136c8b7806f19e9087e39d92d080df026c01880450a32136c25a87d90fba1cec3de812b0e4e366c7d7918d203a01bc141846302621acc14f839f0fda1e642a9856e842b395c10a4211805a011428c84db0cb6098a0b3c7c10506136c8698a170792059a0e9c21f03a505b632d82251992) (ReplayFast.packedGroup 6 0x30c01e80810cb60ddc63281431ac20c0c0758db909fe094416c84d90521050e63282bf0cb6012c01e883b07360c4439e87431ada3ff486f8e151056136437c92590c0a47fc2fb863b0db608e46df8b230e1a0d1c24b90428187146425a8d0713ba050c0f8830301d6030c67841f18a3212d44ee8cf119f63ee41de41438bca42d43ee872721fa320a061c11104cd006e01d82391646412400d8e9c811f0ea4643408b80de023c03e808b0bca14bc28c84b5010214c432d8c4b13ba42d45fb8cdb197a1f7c7dc81ed0b4e20ac6708c0f18f600ec79c830b0caa1be42f1823905f62c8c18f81432229023e03e8ceb011701bc06184ff011e022c72b85e50a3214c428b91030fb639a40f88fb90766325c7cc85931a2d07c628c852f096a27740f890ab0102321c6098fa883e332747cc8d1c8117023c29780810115023e03785310eee023a061c0c300dd046e372863a81871a1c29780810186022c08d80d526fe3e644fa411b8a3212d464b89dd1f72321c7a28c9c81871a1c047c5310a2e303a045cca718ca3ea203ec08f011601bc32d8cd300fa0d6c32d85ab0186146463d8cdb09e20b1433292c3049e0aec384936d0bee338437c860505de193c8e9929280fb334c32d85ab010214c46588bf71896336c172822318f613c41a8859b0a5e4ad403e88190f0a1d1c31e9295019a17dc8ff860502363ce48b2830b1d3a0cfc19e81610412082c99b858b0abe000a08dc6db0bf617e429785311896336c1728bf117ea196c28c81c503da32f4571810b03e2013c0268281104e4964327830f0df2451c386886108fa046c3b84281813a1d6c3e981690b2e16548ba866f24520f7c14d879e83e3196c28c81f10f7e209c266912f0c9d07c604e85fb0bf212d43e980130b2e1654122922922e901f65fb85311896336c172822318f60dd495a8519096a02041df8605098a0b1c8ff85f70cfa4a4c70a80b703da07146c98bf7197a2b8c04e810b0e2a08c47be807c816f14bc05b407d89e201440f881f30c1a00a403e8e9d0192058404a407d8a5e13c402880cf1cc601f414042c78a5e0b1c1598da51e72459474e43bf8faa1ef46c9852f0a62312c66d822318f60b945f88bf50cb6146492c864f06160c3418786f91e722be42ec81c5197a2b8c2b68f110b2e133437d804d10c21dc4243829b029e0d043c5820c86eb14bc32d851922de1f6c3ef87d91c2a1e3441587bd0c7a03342fb91ff0c0a193c89784c686a314c46258cdb044631ec5fb851905ca42d43ed8e15252a1b6c3f0876f0fbe20ac3c6881b0bee14c4625865b019a47fc30292590c9e0c2c37c8f3915f21c340e28ae321c1098e1e08c90849f13c4162928483070b7c5b382bc82370a6c1a0408f811601bc2d5808f0306030c04d865b06b6144c08d8f0f0e7a1cec03987d30fb216348b784d9049e00e47c58165174e00dc08591231ab20e149818eab0251093e64b82f9269219941318c9d05de2d8a08dc5ab0306030c32d835b0a26093c01c8f8b0b56030c32d85131a2e166c89181af1fde356415e85cf0ad20e140ca86db072a046c94a8ab704063f0c40c424f992e321c17c81af1fde347c2b48c9d044b0e541778385032a2a42061c65b0096026c25a82e5062220ec1cd80c326aa437c39e824f0bf217ec12286b11c2a1f4c00992950d960dd42aa41838cb6144c6078c9103063e2c6a341838cb6166c289839b0306353208dc513035e3fbc2e78569072a2ae43838ab4811f01bc753808f0a2614c408d82251f1633ea112c0810a621ddc61e92048237325c3bb8c82811f01bc1f38ea70102023c085817f006e196c1128c83007213c408d855f06a220743a58129070a448c68043518cb6046c2b485670abe301c01b82e50a264a5494986db0bee39dc0dc8d011cfe0e1424281290e9e1e343d592291d2a106414a830b07ba18a473192e90c1d046e1728513055a3dec08d8d00844b089432d8bdb06c20d441728513055a3dec64e811b8db60e1424287ac811f196c04783ed0236320a1a8c56706a1046e2d081af05ca144c2e786db0c7e207c716811b077d0fb60d7851326fe2f6c0d783611f9a3efc2b883518ad239fa047c51319e2321c60980d526fe00e402884f1011e06e40ac90ef1a3a0d4469c43e7810233e46198ea7240a32421f0c2ff13b10f3e0398c1e8787197c14e910c86c3144c2cd83578a5e0ad205ec77719f1022e05e806f06ae022c1b0804b1052179465e90ed216a336c3ed87d90b4e385439d83b51f5e366c67081c506160e7e17b83eb21a10d860458cd286b70e7c41740bd811632c403783570bca146404580bd01be336c81e87df0f1a334c7dc8ce105ca198425a89dd197a0fac5fb80df19b6169c0f6933d041d02f603783570bca022c05e8c7106b632b205ec06f06ae022c2988777017a3a9c63b40bd8a62041c28c8fb906c2146433084b5078602f44ee8c7307d63a821e1cc0f18e90d5e0458cea82db01440b6420f80a2037c10743278c1a3a740148f3904763692107c081019a07b48fe8f38811701bc0458357041e0f0c19383e11a3e0f9c28c82ef23c217941e785310a2d0f9e10785e51ab203ac62380391f160be427f865b216a1f6439d82d91b3613641858f8087c301bc107804b1052179468b83e11a3a0bbc1e7c0eb079d0f86037804b105200e407583050172)) (q (ReplayFast.packedGroup 6 0x20ec94a873d0db64b243e94013810602ec08c808d00261304163806f09e633ea08cc083002606bc08c8ebf0a2638bc1bb41198106004c0d785131c5e004c04f84c1023213cc03e4119811a0fb467c408d8106004c0d785131c5e020c1d9808c8177144c8f78012811b020c2898013035e38bc51c8c970982027c03e8083002606bc2d085130b9e1b6c7f080170cd60b7c12040838106046405d40838106027c260808d0296022c10ac0ef034e3c9a0a5c09f0982022c04684f30232341c04681a701060a0408c8249194d046604f84c1011604649b880828233052c041809f0982022c26080ef1e4e069c08c414b813e1304045814b0106146429884b50982136c64b8215190e09a40a180d705b2431c5584269896a012c1a78aae842b13cc13481428297020c1f981a709e638bc68f824f09fe3a44238939f064636fc71a83a5246d020e041814b0177130426c809f0116136c65380e918c231945a4805302ba393414480390579020e04f84c10296022c04180ef09b612d410a90cd060a06cc00c8039017613fc1958c87013a164c72b82db02860f74427875f1de10cae26d90cd00720fd41d442159d9203bc26d853109823244558838505de1b9417c84008107020c04f84c10296022c26c832b01d200e4701815d169239346028c0704290af615e83fe8657136c28c84b51922325c0a182e501ae13cc1f3818b05b232740d982ff13910b662c9809d23ea325a10ac2d907fd020e04f84c10296022c26d84d9010600e4074821517a230f45a48e4d07fe057416cc28900a60af60f284f4842b027c260808b010603a401c90c9010609fc04f84c1011603a410a427f857a0caa10ace4d052a284a041c09f0982052c04584db192e08540d98082842b052c04d84c10a3214c425a8ab104d208541f34269813e130404584db034e020a0a5c013013e130404584f304d2052c683426984d209fc0a5809f0982022c00984f301de069c1de82ef0346439a13fc14b04d2004c04f84c1011613cc67d8013013e130404584f30a32198429c87db1c2a347c1da8d0084d3004c04f84c1011613cc67c814b813e1304045814b0026074e0d380ef1fb9052e0fb814b03a609220a5c34705b1004e0a5803d011a144c2608013048b36e4727826882970914009c0130296345a122c08d0a26027c260807d036a2fa2009c2451d4e004a122c245002607dc0468513058e36e4075827e848b09140a5808d0a260d4417e83750a6633ea1bad1e919010d4600982c783ee0dda122c0131e1e1cec3ec916e8027023428984c100de06d45f48013011a1304037814b1cca33ea120c65b2661004e025810b013a052c28c8531096a0b1c0178c3b0a2e30dc29c90d302ce1f6c0098241048a4ca2163c08d098201bc75f814b192d09a607581f082970234134814b04fe0b1c04682690a26289c20a42c7811a052c28c86610a721f6439d826904fe448404084c100de3c3c16383510a5e311c7d44351a2423402163c5190cc214e4260814b00de1f6c70a87df0f1a09a4914829505d2286213fc4c103e109a62608375029702340da8ebf0a26052c71783e6829709a4111814a84d3023475f8a391cca320a0a5c02f008a042c04e8519096a052a046c09f0982022c1f984c104d209fc01c90cd1ada03a417c81191f16355427f838505de27e487790cb072a0234339801f1e5909fe1f98269058e212c683426987e6329c13f80450982395c17c81191a0e09a486681b300323fec27f83c125f909a66aa8d6d05de09a213fc3f3194e00bc0228d27013a042c28c84b51ac20d440a5cfff0cc21f6c3ec87dd0f82004c3de8727203a01b40a5809d04fe1fac3e985950add0fce04f84c101160fec1f98412881b103468e44139cae0d1c678411981de36e427f90c7060600f472b82391dba3cb418b867f0ce628a415c8dbf1c360e441d391c902321874014919d00c5103617786e5070a10064fc9307140d0fee1fd809f0982022c200840d0a32198429c87db1c2a104c20aca3919e1104e06b90c71d3e3472207c0d7218d103628c84b5069e1f6c83b440b9fc64272203c5e500dd0fee1fd8400880700bc0b34401896a09ac68b43fb813e13040458a3907e60f9c91e8cf087e712d413543ed8446320a1f3cc87044634521f1c6651fb10f7e1f1881687830c2c8b443bf9d7e394464143b39d7e0dde2608375813e01f21adc1a71cd90d461118ca68107026c32d8519096a20ec39e873b1c2a0d3c3ec8e9f207a098494a808f05be03a4041434783ee074a16cc2c71a0e212c65342c7a2de1f6439d883b1ac10a060748f0c84d3027c260808b0cb64d8c998424fa45638ba124c4db22de1f6439d88391ac108262978f0a83e307c42898687007a0c0c88f82b9224208e476d8dbf0c0246fc1c883a7074a018c014813d023215642c341f1807a144c298921f020a41ba0a1c4db1905030e2789388811701f4037808b018632c467582090bca42d43ec873b1f5e07146cd830b01361f6c3e9858d009620a40f882bf197a0e7c01d82090bca42d432d87db1c2a050a104d0ed19b507c67538c7a82873384952811a818701bc061804b02861794414865b21da42d43ed87d91c2a1cec6cd830b03e20afc1348d171c6a347c2fb811b1ab107c632d81f10572092471a8dbf1a3e18046f3866524fd07c66078c968287) (ReplayFast.packedGroup 6 0x1f600780130286003c009807d1e4a31ea03ed16f0fb21ef403e851924c2407203ec00f002601f40a1c4d909b645dc63d407d8026196c00784b522de1f6c70a8ceb19b609ac74f8cbd03ae3382015c04100963bac638400f80fa004c108800f17d62fbc0a184db00560c9420141df82160624094414582ae077c0a2421180fa050c007809b0062011426d80130a3212d45fa8bf10cb645bc7fe91e521aa285c3ec831506260a7c39d87bd1f5e407409685531ecd01f601584c1001e01f4009832506760c74658414380561304007807d002602f67648c7a801f00ac007814303ee14c410885370179084670f8c9109e20c94131804b048d050e007802b098201bc0a1800f186230b4015832504d2084464842699d9200aa0a1ccf9064a2cc4260831d00dd013e35a84cc801f013c0a182f1001d08b62d3839e801f00ac027800f045a0a3401a80a30e5e1cec7ad81f71f5e07146cd830b0e621f6c05f80130a6209a407f8c890b4e199485a865b03fa274c1cf81c284d31994162803501461cdc2f092e3252508b6027802b001e0a34260806f1d92012c25a8be3006a028c399874b01321cbc09587370bc208b46508153a53a061a0a1c4db02a5013e007802b009e07dc2988777051a341a027c00f005613040378ec9009e09a2007c2f1001e1304037802b02860a0463e42478e5e1ef428c82468503136401a80a30e5e026425a804b025614dc399874b0f7a1cdc2f085ab0a3214c42608665048e0aec5ec8ab1033208b2123c2c50cca46849b692830c0a1a9c78284cc8287003c260806f005631f401a80a30e6e1784009853109b2091c6258142848f0b141994233870a067c001400f8056091c0078c7c82a70bc401a92ea801f136c26c8ecd0e6e1cbc399877b0f561cec3a58faf1d920bc45ec81f7006a19949bc80bb0db632749428385033e0a5420f8253001e08cc0a98122848f31f426d802b10a63b2464140cd896a1e62026c19300dd00ae015804d192e004c66d8d47009f136c63e404d802600ac66d8d47009a0a346b0404d8026336c6a384c1019a01bc178801319b6196c2d58035013230ec61b8519096a028c8e387370e5e1ccc2f0882b0e9640fc9499295032617e42fd86c7045a166414484c5009e013409492590c9e0e042329136819b004c66d8d4705e2004c66d8d47109633ec02585ab006a026461d8c37096a028c39b872f0e6617843a580cd045b40fc94992950d8e17e42fd82890b323ae2066cab3033e020e94e8d588057020c0158247045a16ac2fa87310fb63d5c17185190cbe1cbc39d883b0e6e20ac3c685e10132004c25a84c1207e4a4c94a92790b1a17e42fd828100de0b1c2978e45019a0b8c2fa87370bc24a5436d92930bf617dc25a872f013240fc363858d0cbe146441592790f7a1eac3c691ff0c0a4964327830f061a1be437d85d90e1a217c432856d08fa1fe426683410dce013414d918f0f3d0b1e17185f50e6e178494985fb0bf24a5436385ab18060b1a140c2e31096300c0fb86c70b5617a43ff87fd10821ebc3fc90170b2a1b9c67883f5033e06ac1848a9e845b0b8c32f85f50e5e1cec41d87371056178404c8519096a1304146903f25264a5493c8c5f1a0e1b1c2fc85fb0512212c116806e848f020c01585f505c61cdc2f0872f14ea026425a84c117aa2f6414085ab048e01bc81f9293252a1b1c2fc85fb058f0a24116c2e30bea1cdc2f092930bf617e494a86c70e621f6c7ab87330e961e3401a81930b3208b2144c5510fc908b632f822c848f16ac53a8bd905c6146401a8b7b0bea1cbc39d883b02861364398865f0e661d2c39b882b0bc2026425a903f25264a542c686c70bf217ec2cc852f03c6117466b86f90616193c92384c5003a1c647f08247030e465a140ca7504d30a34653425b82be055c3f94249867e4494107c3fd0f6507c60b0815900a2020410783268057020c0098519098204641118c9119f213c40158d5503e2166c0378cf9253e197c61992b5214238cc0c987370e5e1cc436d939b0f1a20ac6c980b70bee03340e281f303da47fc68a86052232496432783dd08c244e418586f91cc6217c386860f0f460e9442d8dd083e3212c67c402ba53e146426081f103ce01bc0158e02848b17940cd91b684470bac32f80990a32012c41d831126aa1cf43a190df14821cc470a87d30f1a40f405292950d960cfc892869510f5020e260807d0446004c04182e518f6212c120c65f00262fc428c8cb11076175c1888a130e8617dc14a882b04b6194a065c32103c2032a111c01319a507c694f866122fd052e989806e8233146426d802d040d02ee3798abc811b0cbc79e40838026334c1118cda8027130404185130026023401e8244811b027c260808d0106027c26081b500f9023603e80131d86020a009c013011a136426d8c970982027c0418ebf00fa0afc73a91210296023400984c1013e020c26d8c971d7e02ea046c0830982027c0468ebf00fa448428991f1144e04620a5c1af023308e417e8039057e09c46df860107222cec1d18323249a3a6467140bba11a01f2046c01309b6020c2608bd5017600f40f883bf036a19ac16f808c8177004c26d80830982027c03e81b50a62324432f8bd50a26146425a82e5011a320c06b84f307ce02747fb85691a420e5483e8ab0811b020c289809b141a))) (q (q (ReplayFast.packedGroup 6 0x146425a8bd717b6004c0368075193a0bcc32d823905ea167c045873d1b360c2c76e924d09fe18bc6fe8ff70b9205f436d935081170bcc6fd4075809a01b45ed8bd700aa003c517807506163b7456584ff0a1618bc6fe86ed0866172203ac013001e00ac01984c11b361cf43988e1f014201bc944818680db004c026802b0446325a009c04d001e14c464180130eee202c007804d1906004c57f92d88027013432d8c8317b62f5c02a802b0132003c0098519096a130464b82eb00da32746e187370e5e1cc42f0878d105640fc3ed8da10c7e16348b785f70db613640458074811b09dc314408b9c421174297912b0aee1be413b925480eb45bc26c8c970cb62f6c298806f020e42cc74a8295061618a42978fb701a2033c30281f300b63da4327924b24cd01b6026865b192e00ac1758c8317b62f5c02a800f0026146417d8a2f00da209c3798075094e41a43868dfd0df218bc6e4865480eb0bec11c83f517b62f5c11f8531020e2814412852f1f6e27e41c491b280db0bac6fd40558056003c11f805500ea136c016806d18be318c08c816680db00ac02a80750342136c0158ee7106601b40468f7880eb0134653804d0056003c28c84b50982196c7188c9d203e4c8c397806f242a4a246434055801e015403a8d07028601d468385310eee015203ac02b00ea015419281a100db00ac016804509b60264007823f0a323b9c39787330f7a1c9c80e90a71c8201b413d83c9025e0a8c3be8dcb0ade163c06640758a6201541928b59009a320c18e935e80ab01340158075034200ac026805500eb358408c8ca680ab00ac29880550a2e20ca02ac04d0056079c64b404d80aa013400784c105ea13c415b803b21b232fc3328601082e0e4202ac04d0982090402a800f009a0c0401582b7043e387a02ac00f009a0c04192844901be0adc01d8c07258208e486c918b145e2c8c65f83170bfe180476083b90d12045412e404d8056003c2608055009a30e461e81a1030e067c0c980751ac1013604580550056003c28c84c105d6013415f80330342061c0cf8dc3040e1cbc26c873b1f5e07149228d6d02ba0dc475d408b80aa00ac260808b19f606840c3819f032635842d08d59027e01ba045c0550056003c0818161017a13648bb8c07180a061c0cf808b1a01058602a802b09820132081c02b001e004c15280bd09b245dc0d08d06817b0b34015407583b2356202ac00f007600ac04c823f0026146425a84c1057e01d4025826309b207c461c8c3b187a00cc0508f590e6e1cbc39981c50bc21cec6cd82111ac2040c0ae83711d76345c085871504fa40fc2ca859700aa35641799293252a17bc34a87ce80ab057405e80548207071461e8c39017e14c403781031faa4bcc9c481611a2d0846015803301421cbc00785190a6212d42608517264642f490a806f1ab24a2468b41f180ea088c01540bd836e125411440b7a18a099203ac00f057e00ec01580990a3212d40f8826309b201d461c8cfb00a200cc04980a102b21cbc398903f0b1a02f405b823703da1834014407584c6136400782bf0056146417580a50e6e1cbc2f087bd00ea05746bc80411b4217dc2c48f0123fd01d628c802b05d6029439b85e104c6003c15f803b002614c4260806f01020844603810326de030c0ac86ff1b4240ec2fb86db20c201d4386421180660bac05287310fb640f4399874b0e6e1e342f0866109b20afc01d80511c4636842fb8f7f042107c6015800f04c613640f8917719f6341c0f3c03305d6079a0f8c2630056003c00985190a62130403781f11ac2145c99141f189b200ec33082eb014a45fc39b8c651a0e1e3402881f11af1098e01585310a2e4252123c66105d62ba2120cec900dd0766045806e83af061c0eb806e82c316847b8408b83b2015615f803b09e205746bc904300aa127c1c483da80570584025800f002600ac43e808b0cb645bc7fe87d906161cec3de8faf20e607142b682408117004c015887d048e0582015c08b001e130413182b709e200ac39e8e150cca468465c82bb0bee180494982df167500ae01581610026098c0078bf703ee02046cd8faf0616071486c8edd0c024bbc73f42638056058432d800f007602fc04581f70102004c298810324d20afc00e8bf719b60e6c6708e37145e18042ff8b390d11091e0258a1d19b5084611c802882c3004c658802b03ee004c32d808b0b3614bc7228081001e303c63d803b057e13c4028809302b2058405e83b1046e00a430681ed0fe502f602884f1012605842cd852f1c8a36947219180811700ac0fb84c1011501f62c9923880571304037801300fa084401584db017900ae32d851922de1f643de873b001e3b240158045203a15b41318ffd048e3eba131c013196100ae8b787d90f7a1cec32d800f002614640158c7109923ff47d7856d048f0c2c0e282419c3a3b72108c00f02870ae495c407d898201bc009807d0422196c0a18cdb001e0afc0098cb117e62fdc41d815d04821cf46bc82df219e385400f805500a63a2c89383b90bee12541f4863b0db6113a0a1c01310fa336c0098143008a2874658421180fa003c0098519096a084426c84db18f632c46758cdb057e20ec0ae82410e7a0dc4867834f231232f2108c01300fa084466f8347195d08468b787d90e76004c41d8cb08287004c6388a3918ed) (ReplayFast.packedGroup 6 0x4c34875838d250a1854963415b9aa205561788f0281bb00b469682f10cb64c44719407b838a3dba002c07b0b5614c40028ce1034603740aa81f70bca070c07f89d082ab33240078ce709ca0ae42d585310a2a14ac98692c3066e180437b40dd8a6203740a1cc4b199103760078edf19cd001603d80dd1ab6001464e80e98066032a002c1a1001e3b9c397873b000a01bc6818bcb095e199415c9280800b068477387310fb61cdc415851b005a196c8b790b5217a13640028d37252e347206ec07b0a62312c00780dd191a3b7c65140dd805a0ae495c8d370197196c85e407b8a622d6406581f7189601ea065c00f0472462c517830101962fdc6648ce70572167496084e5062e4b0c7f182048197003c18080cb01ba328c641901f0e5e1cec15c92c106163c5483540dd819614c403d82b9001e0c0480f872f0e764a7406e80e91a05037632d901f0e621f6c397873b0e6e20ac0d082b90a360264180853909b20374074d2cf1795037628d8cf10cca164c789814311a240fa065c51b001e08e418085ab262e0c6c10e8ce307ba032c77a872f2379032e6918edf1a2101ee07f92d880af19747fc831110461e3c74a40538cba0e6a009c15d1a150006000832b1abd000600080cb01ba06a4028815b002601e4074800f064e45dc8be82bf0c2e055403d8e9d1b8d00060298ebf0002003c0d482bf0076097c02b8ce684bf004c02981a90002003c15f803b04be015c681425f85d6003c15f803b0cb2097c17d8e37057617dc62785d684bf0afc01d805705d6003c6278c531ad20c440eb80a504be36ea000c0531d7e06a46828c5b18ae33a415f803b05d6075c54290a1014a17dc0008e371b56097c6b542bb89d206dc1999069094e1bcc5a190d70aae113c228860b20bd06a642581a882470e140cf81228353014c75f82bb1f0e003c6738d031aa2313c62981a88577014c75f8d5318ae316c6748d050353075c2fa405380a606a2159c00f1ae506a642581a919d6341c62f8c63050106a607481a90527003c7c38ce6835306a4074800f1f0e340a0d4c0e9001e3e1c6278c5303ae407a0aed0a10e5e1cec39b882b0f1a31b415d40a385d6075c05140e98352014e00980791692014c0748e4d056613c40ae8039159e0af20d4c0130cb2212c6748d050622148c5428ad50bee0a548ff86050ca6209c41687310e8a2a0a03ecd0100fa33c205dc1b70b420fac0d490ab0c5e330a009c0bb002501260248daa80270a4c009832b801e3e1c6ae42bb98de011a149cf870026003c6738013001e3e1c4258c4f18a6340c140cee103af1cdc195872e823314747ac4013802602ee0ae8ebf007213c47848159159e0a0433c86a309e21c4c15d8ead03ad004e6af8ce90026212c14981190176343208cca8502322b52149c84b1f0e35ac32e841b1a0a1974173829302fa029439b872f0f1a20ac39d92791076319c023429386221974173819f006601d45568a9d1c4a1cdc165878d24a22afa12fc3110cba0b9c39e87431c2a1e3481d8411067d004e7c3884b04be33746b18cfd096a004c94e8d190b26461c0f840139f0e358c4258cfd0096147c0ae8d6b00261b9403a87370e5e17843de84f1209e19042b685f70525097e7c3884b06a24a742538371196633b412f8cc086e3407c39b882b0bc21cbc04c903b0db61c3c37c82c11a122df4679436b896a147c7d7834f0e790d466b58f8710960d441a3c2e7068e3bda1a8ccb319da385c7fc43478e6e17847fc433b806a459a19cc65b236d0cce27c850322950cbe6a88a7b1a050cae3c6882b0e76011a193d1cd18a90c8e17282eb19a50b667dc8ad7027f04fc6b442cd84720bf4717824f09fe3a447a78471225a18aa062c73d01890b1e27f8f4e85771c4c2378708854f003c67342a5832a28f2151cf490e250a1614282c885171894145862c82af13940ab85790b110a7e12a930285370c4492c427b88761c4a08cc5f70231011e175865d0622148c5428ad51b560b0441d8843224a194c13d90bb008e119c3b942918a463e32146c00f1ab908ce7a682328503162c9438de2835306a4978427f8ae6133a13ec32504fd009e2cd802684d3146c5bd421789ca085a131c52b1c7505660ac925e824f1aec093425181d60942120c379181108de28d8cd68447026c555421f85ce2b4210cc03b0521085e7a38a888423146c4ee4207807a28a20f8c09b109d079e1e482a683b301bc6a141d7893a12b40ae904280af015c273875682cf155c78c4161802e47da0a5c14b158e2a1c1968aac8297052c198832f14fd052e53c8339154d022e0458d6a8287085c10c836a811734ac0458cee827f347c691412f852a01aa066c385033e033208cc2952341040e17682e31ab103365a58128817b08842c4408b8322330203ac033251d01b6756918080ab13647e7404d86fe107a015c44724c5004e17982eb1ab1003e00984db0056003c036916e8057004c26d87312649003e00984db06e600ac0098e4905e63b9c0078075009a01544058d0080ab0134007802b00263b9c72484db008a390414a807505be015425192b9180e1bd40c3404d80560134009407585e6046402284db098233ec6ac8f5103ad01b60158e49005a011426d8099001e08fc28c84b50fb21f7439d87bd02561c9c1d78836809b13040a5401380aa01340158099001e)) (q (ReplayFast.packedGroup 6 0x10c28d80c1038a00b41be8ed304010466332811914050806016806f042a08042fb806b052a4b0a0aacc7d04fd02ee0078d411ae635b40cc825f228901f62988b59000a09ac132800f005a01f46038d030cb6055467c82bd1a021394517859d045101f6135826500fa02ea114c1b70aba37f492740bb84c2136432d80430a36003c01685310552046c62a82bd156206dc25180bb1a46061c8de810b1eb21cbc39981c50e761d2c1148bcb028e0c2c0928edd0abe3efa15ec2f326cd046e08d8ee88553032c6198ee884c3146c32d826104ff146c016926d22de0bcc3ec87dd188a3104956426b801e35cc10ecc65043909966758cb10a36003c67380430cb613942ba8ed321d6422c0e286050df203047c8864e846739240a6823283f307e482a401d803a4062130c4a321c508be32d80430a3a280439b872f10561cec9c64215a682392208cc665005a38cc7e586db0bee1c4c1a992c2800b001464b8119000a0a320bcc18502f1084e06b924281d303a432d939b1c661a5436e835482333cc40028cfb0a3a14c408c8d31020a179410981c51b3a3b92109c5e51ede345c0e489de8233001467d80430a3a4adc68b8119038a3c6a08cc00502324adc2ba8cfb008614c470e85dd0df2145c86f830b102a007c42a4119800a33ec66d81191a62066c8a281c9038a3dbc68b411999b600b40218c3d0a622d6495b85751a2e063c08c81c50bba139440a85890dfe057c7b14207989601ba0c8c041189105e68f181cb02e1046e35c90ea80fb00b40aa4005800a01f42988b59023605e40b282f90a36196c1098c9d03221b941038c9105de0ed440c92150cca248a109c11b05f203bc5ed84a3219a06cc00c8ffb231613fc16b83171d9d05e617c80ef190e023c10a81a719223fec05a84fd002e1b941da82ef02f2207c1ee81a3070a38b420e411b9cae3234641811b0cb62b5a08dcc87011e0be40078ca30bca2f6c28d865b216a47843ed82ef1c2a324408d803d047217dc1f783011c6901f6002853116b201f472b8212840f0be40778db90472288427f83dd1e5a3bd433988192676081a109c21303a608bc13082f901de09ac2068265001e311c10e8d6884d7003c6198d51043b199410e42618086026c32d80ef0a3616ac01e83031b7213fc11c8edd1e5a0c2c33f867320d62a54103873d0e7617dc70a87d90c7642d413085b3110d08be00780ef19e2340468182f9045e33e4132c2ef076a21e4958422f81de36e451084fd04c9084e0e980ef219a0c1486381b3002a00647fd84f909fe196c251851b001e084c0ad804323160b5c185831720d63ff43a184d91056194c30284d3045e31547f142138cb621c44e982130086462c16b830b062e0d347fe89c709b201a433d8fe3136d084e0078cf11a0646e4135415b831633c203ec0051cae14c45ac800500fa056c109806f19ea09fc15e8d2d061634a4565850b04cb09941314213860a33d415e830b184601bc33292c109ca49d4161929a82e3164c28d90b526ca1f6c3ec84b9096e39a477a85bd1ba21b84109407d8a622d64002815b0bca42d43ed8e691c2a0aa403e89b91a3a0ed40b842a987ea179485a87d90e76003c28d85ab07260aa44dc8ee504be348a154c51b0cb6179485a87df105649e43ed8e690fb2300c67885930422478c77a85bb0b7a12e425b81cb1ba2158c109c6dd1eed05c628d865b0bca42d43ef882b24f21f843b787dd0e4e1f6439d87db00e60e4c0b882bd216e4394189821282e3146c32d800f0b56340c678825f23c5056e72b865b0a3616ac0078d1f02e208fc13f91030fb638541da8c4702b635a213fc51b0cb609b402185ab00de34dc1da88190e76030412fc665038a097a136ccf5262a34020b8cd1f0cb6146c18d82bd06160ccc17c82a91a5a01bc611803d04720ae469481710b3a493413685050c0229cc34484e524fe184413f42a982fa0c54189865b0a36179488187db0fbe1f643ee87e100e620ac39d87270ede49e4872821282e30be401e823919c60fbc0b8802900be0aa471a4213808600bc0a6919500d60eac1094333857a0c2c32d851b049e032c69691030fb21cec2d38ee5038a05d400e8814857b010c15e431b801e33e46038cf51a06340401e830322061f6c70a811b047217dc1f78edb06030aa40f48113026e3cba15ec65b0a363ff483584d90e861cec41587d924b2440c30290eb00dd056e40a805f00c21394332825f1b7a07bc99f871281bb0f4c2c440cb801e3542002c53116b2001463d80cb196203743ec800f19ce146c021873b018207142d5866504bd00961cf850b004903760078ce717ee199410e84f71991032e0078f3119cd001600280dd02b63274648803501950aee295830b062e41ac02084d10af64b8210ec4e5102a15d410e415b81ba00140ad425fa47e0e3427285751da24a6c2c285a309562e64389421d80c216241c68fe282b700b410e80e90a36056c69b421d805a4bfc78141a9801e03a46b440dd800a037464880350352320c28e821d02b6323210ec03502a906a60078ca302bb14c46258edf19190376002853116b200b428d80dd02b717940cd833881bb00b400780dd02b6146c01680990cb6057463e82f11d9a38cc39787310fb614ec2db85af207e0bdc491887911720d7c11088e900d222920aecd2f186645bc26c866502ae) (ReplayFast.packedGroup 6 0x4060c2851b013a46640b881cb1de503a642c8cc681970c2c30292ba80e300bc3a48070817b1b6c31f4067836643fa00ec29d02010046008801d000a019c27290eb1e62085c08d8605023a3012033c01d0196019c00283250a6213942ba90eb01d2043c08280bd0599043e17e803d144202e427f8d2908e244b2074c4e51006007c8758575007a184430c8f9b0b1209cc138830722c5032e033801d000a032c272857510064adc02081991a0e33e46788031053a056c08585891f36051c2af87492731032e033801d000a19841928531020a139428d81991a0e33d467c85e505ca09b417f89fe80cf3cc400ec01100ce0014007801d1a0603a419782e5019503a6002800f189e1984192803d224241b42eb910b05fa08e476a401d80ce00140078661064a340c6b98c4f008620e41888007003a1cf486f8d691c2a1be40d984a70e1a1b6c94a863b05be0b942fb8d51047238d41638e2e80cf00442978005001e14c4033859b0a2639940ec808118aa487c6a882e51d020cd46fe82ad1ef635a436d83c323b24a52033c52f000a003c6b98c5518a2019c6a882e50426146c00780050a6207642038fb91ad2347c17f8d2312360842033c51b000a003c192806701ae13cc8638d231ad241b404e859323ea0bf443c40678a3600140078c53189e198429881d9080e3ee46b48d1f1a4602740bc401d9a061474002853103b220a47dc813e8023001400780e918a6313c6738ee30022075c6814011800a003c0748ce7002208fc771873710561e342f0873305d600b404c800f189e314c330851b263208540b5903b061a0c3c36d8695003a193c37c914715f2217c4308d230fe21c342fe847d097217bc1a082a100ce1dc4087871881d3001479880e91962010c50e84d9033103a67988011047e00140748ee30e5e1cec39b882b0bc20bac016800f0cc2146c10a903b107205ac34a8cf5061a007412285750c9e45b468340e9800a3cc40088ee30e5e1cec39b882b0bc20bac11f800f0cc2146c10a903b10721b6c34a8c05180e055c0b5830b061a336400e80e882d70bac10a8ee30e6e178481d869510561e34007866124b20cf4080c299003903a63278e2b24cd00761f290b880230014191800f0cc20c94298851b0022041c00e8ce7065e3544037802d1dc62aec505829d0e6e1ccc185878d0e4e14bc88980cf041601049cc401d8a360c8c33080e9045e00c414e8a11196233d498c821f048a1364680801d1a0d03a61918661201a0c2c100916f09b214b43029259104e20b4398878f03f100460fb851b000a0c8c0078661002216ac0748ce71aa200b47718abb1c66085450587370db60c343c6882b222611f438686f90c9e0f7c85c40e9802200141918f31045e0a745088c05180e3ba2008c1f70a360014191800f0cc204047988c53189e339c6a88d73013200b47718abb1c6608540d4872f0b6e16bc2fc8d93207e4a7400884b71a463ccc074816a820300141918661064a14c4080822f053a28446588d071c620892117ccd319f230c4616822983ae3b8a112c51b0cc200c414e8a11196202647718abb1c66282c39b872f0b5e0c3c3c6903f2226400c44b421d81ae1d62103c5a7056908063ef878d0fb61cc40fcce49067a0a7466941e1821247ca0ccc80321d601043028dab1f220a6a003c2e90dca001a0c8c28715c905760f6885c82ab35ec1f141439fc6161a05dc55f211d01f63a58c8a800b01f464b80bb00fa00146b0828d0a622d6461e81199dd2085a05dc0bb00fa3cc414640bb80fa0a340028d6119f6336c2728c3d0a622d647748ed3003a34c40e291450332356203ec07d000a329c05d8ec5001e085c65140bb80fa02ec06ec00f194502ee03e853116b20014653815d18f6320c5ed853101ba324417a82b90176323407f8e1f0e5e1cc439d87db22de199425484d906ce126c15d40dd98f6196c0198c830a3614c41788ecd1c661cbc36d930d01fe19942ba88150a56224c0c840bb97b63ba203ac2f300e901f603e8e5700fa001405d80dd001e340a06ec00f0a3a0acc2898ec500de037469181af1fde2ff42b48d5105f2347c1128d6881bb05340e48f8d1f1e05fc085873d0e82157c039875b0eda0ab46458169041a0fdc6b440bb80fa00142988b5901763b1410b40bb9a0e08746a085750a561474272881505f243ac00f860501763b947c681c51ede349a05dc65b0e8620ac32786530df20c2c6db82d680fb00142988b5900fa037408c853101763cc410340bb9dbe003c016865b01c60c9c0a184a3036e02ea0a1c2bd1ad104660078f311ae50376298831d028502ee115929903c235ec950407d800a14c45ac807d01760374683800f1a06139400e40dd817614c407f826501ba055498d84d90232007496c80ca8233136408c401d902a0074562411985e204620aac4d9001e31946b982f7102a08bc00a801f00c2017c6aa910f23160ee206ecc7d0cb6146c016926d22de07e43ec87dd1842307495640bb8a6203fc132800f005a02ec6818d0109ca196c17982151c6617dc36d86652586280c1a98712817714c405d815509b208a41008d4d1562311c15c823905ea3b4c40a8ac50aea07a400a806107de32fc06e83b88403196c1798e490e5e1ccc39d8727040108a60aa84d90a6208a41178ab084530bb456d872f0e661cec393865b0403)))) (q (q (q (ReplayFast.packedGroup 6 0x17dc05d8183096a48bc266814b0e32154c098856f0abe17bc3f58eb9046902ee272823d2515009604f80f500ca020c11481d70a46010c01985ab0342407c78e872f0e66071439d87bd0e4e3adc185930d0cca12bc38886cf0176054c01282190dee370485e86a10c8e052c0c184e50b160a34961414b80863c1c79540bb813e03d403280830452075c80f872f261a1b6c04d8593245e094405d8182825f426c331937d0442089c0a3812f0295020e93e82b30a46149c51b84eb01ea010c019809b0546358418586630342407c9c78f1d0e5e1ccc27e84ff038a364c3de85250bb635742b684b5099a0aa43238d171c62020a159c32506220a8a154c10b1de239cc38c42a7838a2b2429242a3946e03d42918eb70e7a1cc480f82a31ac10a9629186cd1e3902f628791851ef6196405e42a3954203d2128c1a10fed03d6128803301ea0a7e76481a884a34d2c93e825085373a043764299852a0a8a07ac00101e90a3e53782750c721114538427d81ba0b9414e8a3b092229da026c21904fa0674174804c84fb08640d4827d01ba0a741474293835203740c1829d008a4e620d2c17901ba075c37281a5006a1974712404d9ff21b94242828f103e0a54716804d1b7d0a3e32e8ff9090a4082146c147025d07a60f49164850f0a3c3154283817e2852140c56d1df109fe085817f20e909ce04d859303923c82138c1b107d62cda136c6771e2d091e019824684d708040ab820b04220a02103c2cf0569045e2938206804f06c480c8117004d09a6179821884cf347c10c42658a4e0cd2130c34f0e7a3f5212fc0010351094601982508453011c0c28199045206a212acff90dca4aca066c2ed0199006e1a2801a847708ec7a54205959e0812066c0330199087e6298c4f05010406522827081eb040407a821f014507666cd81d884a3325c5ea8bd90145091e6108c1d014634c2122c10902163aec0a9412384aa00d40914237835e08641528513072a1a9435591da845f323453e8d2c811738bc06e4005800a022a112c0051681088e00292ae843f00145ef4219800a35aa10ac00518d1084e0028c6684230014612420b800a309a100c005199907f60028cc083f300142f541ef800a137a0ebc0051abd072e0028d66837f001461f41b3800a33ba0d4c005194906660028c56830b001462d4183800a35c20bcc0051ae905c60028d3e82d70014682415d800a31620adc00518b9055e0028d3282a70014692413f800a346209dc0051ac5047e0028c6a82370014655410f800a323a080c005193103d60028be081bb00146a9408f800a352a037c00519a9011e0028ce88023001466e400f800a3432003c1c91eb1001600380470022003c00282bf1c3e1cdc2f082eb000a4a4c1db806e801f00147c38011000e011c0078d51001e1984002806518fa4d0c26e85f90f8a2044037860921760c346da406f8a36003c1758661000a01940198e1f04d238cc39b882b09ba496432787c5061e2efa023c0051f0e011c0078005023e340a023c007000a00cc7c38047000e42840078c4f18a6075a023c0051f0e0a3400280dd0892001c0078c55000a00ec05f82f521b208e42fb86010bfe196c047806f008e0bcc6b48b23145e462c76086890052045c09e811503ea0ee470e8f4a81bb003c6ae8007000a0b140078d5118fa4ccc9a140c3807608e418f8b23027502461418770810303ac1818218800f001c0488531000a00040408f8700de0acc0618661001e339c62a9205001e340c08082d881870cac0024091800a03d40758091060609441334091800a03d40758039064a112406f82c50d020404087800f1aa231546818ec909e2030c037809125e601044148d230222169c0f780dd02f60bbc238846906d24782087c00501ea03ac01c8681000e0aca080c5190a3a340a047cec90009004604780051f0e01ba003c08f000e03d40028f87001e00448908005010201bc8368c551aba04049028d028203003c627865b000a04042eb86050bee06fa008c0050072448c0028f870021040632d851b06220a6c416882b0f1e1d143ef833f1086080c81e4011801e196c28d8513000a00e4040806f002235a46ae8c55189e121427891eb1a060c445068fc5252a072436d8d23035e39da07ac2930009001e00380f48197032c2c540f5800a1d7415340dd801e35a2065c147053d025e2b49224811f0014298800101ea001429880970001011e31e851d1046178439c87df204602940fe853a8023060c6a482e91a9d001e7c38005802203740028011008e320c18880070cc23b4c0cc81c509b23f5a023c0070b3614ac008851b000a0c94298804718f643c4175830b021e023c0f18dfb046d023e63d8c8d020e06040ae8c86808f001c84b8216800f00440238c830a3a001465380070bca323495b8c870b26088c0cc87d92349011e0088ca7000e15d429585e5191a0014330805d1e8e491c26b84d90195001e0088ca70202320c002851d207a1f643ef878d10561cec28e801117aa2f640028047000e088c63d8593011d040602e8011194e04040028661043a31ec7188c9d00ba08742988005064a43c4185801118f6146c0a9810e820300140088c8d0cc2040463d82eb0a3645fa080c005002232345ec851b216a3ee43ed87d90eb60404047410f800a0bac12380a509b21cdc296882b0f4d) (ReplayFast.packedGroup 6 0x1f67fc881900fa1cec18880571f0e076203ecff910321cec41c8057021d015601280551a3e054a02ac1d70622148c0b8807d00a90206139807d801a4d32025c13f0b26042c973875f03e20034025407b804a05c403d8f6f00c501ee01382f9017213fc05a802502e205bc16d801f1006018a03acd1f144238d46df816f0d5246fc6f38b21138a287c0ff89e480c300e415780eb2711017e03a807b004e0be4040821900ae2d6429185a71006018400f804100be0fbc1dc8f6f038a03043a1882b21d618142ba82630df2195c327858915320c2c32c83d706c901ee35c90eb023d01d626080638102086402b8027017e01d40eb82f900f60ae471a85f70432067437282b90c0236fc1bf8391074e0e9420b80630cb2097431d8109035201f440e407b84321b942d581a901ba05341c282ef0136395492e807a813729848778b6480f739543329397258501d65ac807b03ae01d4162867a80f701ec0eb40838cca0e32040cd1f004d01ee088808080eb13c401c82f901d6092a033c06503ae0534149405583920d3c062404ba69a04fa013c007008d00960128027053e097a013c043004a009c003804709f213f45f28e470096176c2ef8ed10df201540e981d70a2e0c4486f4055830612d42b6804300ca001c0238523013602fc0a98593069e1e7439e87bf00ea13348e280ef0c0a136409e802f02161c64118805507621264031822b016200a202ac15d1af61994315404b804a009c0ae8e47038a07940ed815306d6060c2ba84e509a9009601380072696144463d804324fa336c188865d004a437c2c986f9197a076c7914027804e13ac003804b004e4d2c63d80430a4e15149c780fb0cb2336c188802521be16342c986f90bbe076c65e404b9c32009e01381d704be01d439e8e15000e011c7fc8a7d0432019c06e4027800e011c077805502a6012c0138039035101560d3902d06b5009e0038047004e060c7d0804b81de3e22013c5930316042c0218007008e03bc6dc80dd006e148c0ae815b013612d43eb879d0e321d7c11882f91dde02e41ee814505aa0c640aa4025800e0474121860519ce13848754021814a364481d4013856208ec1ac9290800f008470f872f0e76001c00984e1100601046c98e0b004e064c01280330a463d6403d8c86804f001c0108e1f0e6e20ac00984e10326148c1528f1d0cb207149c784fd0a4900967c380128043148c0098007004a027c05f8f870096009c27180208097004c40a8041000e3e1c27080250066027c05f81a1009603f41538f588097068400988150082001c0198667176213f497a8f58804f00946a04013802601540128d41203e1cbc0098025013634f491781fb0096407c397809b004a001c00980830cce00cc0d080430a463d640e2873b1d6e34f4917858d06161cdc2f084eb064a2cc4611822d0a4e07a41c68d37258e17dc01340838096019405140558096001c0328025013e02fc50a8007009f199c27591848097004c0128c8d0026020c0128246804f0bcc6d440138026001c9768033009e3d6c009800700aa321c5ed8bd70096143c2d085271c3e1cdc397802704ca3a042f092a9193a37f426c82f30179012e0198f5b190e012c2908193000e009404f8ca71fd2149c2d38f590e5e07a481581c50e761ef426c85db0bbe366c2b6830b099a08b430291070cce090202ac04f0026001c3338055029a012c29081930066149c9c784fd1c3e3c743978733038a1ef439385db00d615b414a8ef8809f004c00392ed1946010c0278d730026001c7a884d90a4e45aa027c5230026001c0198fe926e61cdc39787331a46178439d872725da328c021814d1d6e3b947a8806b0616071426c8295045a35a437282f32491004e009821f1ab9004e00980bb0146012c25a85230326001c019809b00ca032c7f48f590e5e07140e681cf0e761ef40958d9b009e0c4c29385a70bb640ac2b684cd0c0e07bc3cc87c50b1e16443cb8721029e158c1c181728197032c6b040a3800e009404f8282802700cc0098fe926e61cbc39d8d17006620ec60a8c170145004e05d80330026306c68d8c190145004e05d8033017e3d6c0098d6481970c4495f40bb81760c4495f821e817730e4003850f006635747ad85270b36391404b8d1704ca3a041a58dfd263d020e9768006809f1acc0274007804a05c47ae8007006620ec05d8213042a028a003c007004a05c2003c007006606a40eb8e1f0e5e1cec05d81831eb6366c7d781530616071411682190196037415b808281970bcc70f87330e961cdc3bd823f058a13c433292c3250617dc35380ca8177001c7c381a88107436461a85f724fe196490d4007800e075c0038025013e09ac7ae883880eb20e40eb400780ea037401281710086148c0038153029a064c0198f5105e2280478e84d908961cdc39981c506161dec393874b045a01ac10c82952616048a03ac02502e2010c291800702a605340c9809f017e019407f82b91c3e1cdc39785e10e76169c75b830b209209a417a836319c601d421289c880eb0bd476e89c906ce26ec1b184ff038619641eb80970c7a17dc8d14007832600cc0034025810600940bc809f01ea019411481d702b6057429180430066026c98e930d0dde1ba410c86db033e0bcc03a8f1d089638cc39b872f0e66071418986470bc21ef43a582450c82)) (q (ReplayFast.packedGroup 6 0x33ea00dc0071a05000601c801b004e008406f8001038600e4023801b02fa018c029802704320b9c01980a70e6a1db439b878d090a00e401080df000206ec2d080510a2e003c74a86db0616172427884f916e2162a029c02101be00040b840278036018c0138053006601cc39790a080e700cc0d8815302b6008406f815d0b560fd40be805121421cdc399851705d620843c6874b0bee019406e803b05f608e459182ab04ea00a488a838b0856045473f8e8e80cb008406f851705d6208400786951b26042c0198185033202642fc8065049a0cf41858f39038a495c7a14065830a06640948f87030648bc363828880a7006c01c802101be00040de802102b6057402884f100a647b410440538042014418f8208804f00e4023401b8072011c031801b04320b9c01080df0002088c0328171090a00cc05387370bc21e3402980dd00763fe4006802706fe1974037c2e706820a548b88e8280a7008406f801b00c60864173823f070a0694013c01b0432018c01080df000205c424282e7044600cc05387370f56489c20f401b80c6008406f800100ca009c0ae817102b6054c0c9800f0db6006c00690190b42174400b811300a609c200dc0630042037c00081710326009c0a9815b00360374171800f0db60cec399874b0e6e17840c2819900ca368437086dd0bf213c412b858b02ee051c04281ef13da1f1412687210ac2000a013c02101be000401c8165004e0264031803321421cbc00786db0b9a01b6032800d1f0e164c917818280c7008406f81d6807300840ad805100720d0c9024061804203540ad805100720d0c88084f91cba030c73c405380a20c8418f806c80870b9c0374027804e061c1004027830e05fc0fe4013805e004a010c00702d5003e1758020801b0034013800f000e33fc0e580e12135003e003802701be4bb40074027800e046c0068c9b25963212006c027001a05e402192710091010e0bc8043009235542a6830b09de19746758db50bea0a5439b85e124ee3682024c0071a0d010e0218007001e03b4277854b000e198c007404382f214a43318546804f001c0218c850236012463f865d004d012629480db0a221522021c6630235009e0068ee10e6e178481d86db1b4217dc3c6811b0cc60a64838400d800e0b7c0068027001e363c1758cb4804f0bac16f81791b1e27ec1a2854d1cfa2fec17480c319c90036003811b190a0b7c17582e518fe355c6494007800e327c0064007800e01d2006c00d000f001c0138a37008d009e013805300c643d4024807d00c6009c021859b00c6149c72290f500a6144c64e8bd700c1018e02980270432448406e8a7d07c206a2029c027064a018c039825f00e6018c01381a902e23e1c029818280e7018c01390f50092323410b80531945018e289937b004e197418888390e861e3474a8171004e29f428981b5011501860dc829a809f13ac0124027809e075c0ad802716b201840398063035101ce3328083004e0204289859b012e01ea031c1710cca009c040859b2692018c1818027010200f488f80730431018e01380810b364d2410c8513012e0e54031807380e6054a031c081004e3fbc0d78219013613040ca814d01ba0e1411b89cb0b063714031409b804e026c05180f30305018604184f102b2018203dce4f01de00f40a2807b1af64a0a039c1890216053414880b10e7a01cc3ad8c8b07ee09fa058c1c91d2e0a42051c0810b36009c2958e4501e62d6408c409b8102009c61c804f037e046409d404f8a4e020401385131c09009e0038027010228dc0084027809e009a047c2810b09013e027808181020036006800719d5020664f807480fb34dc890822e80f706d47ed8583202901d6006817880c7058c8498057874a32e2025c6630e21012628880f120f630040da93771cee160c8794043808620e408e873f0c0a1c9c0a6802f25f201ac26c8295004b198c3154013829a0492006c013193e0032009c00d00264bb40248007017e2fcc5fb8cdb0a46198c188805719c23e1c0ac927525563ab46d580250e861814415919e80930034009934b000e3322012c66326d9004e0248007004a2fcc00685ab0a46004c02a804b1031004e012800d0cce13ac9c78e47000e2fcc041852709fa017c6bd862b258e17cc27f8e6f24fa02fc0fa8525038e176c65c86fd0ae21a24300801280bf15dc09a916480ab020c33384eb271e391c27e852724fa07a46bd92c70bee01540b183d7074a1c4c3888cb90db64a1435086fd1006190437b8015003e0b7c88740559d66059c9be404b8106199c275938f1c8e13f4293927d0e763b940e28525038e459437e8d7b258e18ac65c85f3074a058c1024049800e31ea012c00d09d602fc01280fd21310036013802502e200340a9804b0352012401c80eb09e201ea025c1711a3e086437280490096136427292f903061c943918e011c2a18fc31d82ef0bee282406e404b8092017c031400d80960034291934c8097164c291826103e200243af92e68093009402a82190096075c7fc82e51032207c71687d50e761b9402b82c10422082c0d18385083e1074241847f22720124430404b804a015410c852300fa055c025807500aa0864012807d02ae3e1c278806280eb015410c802500fa1b9404781570a4616ac05f8105010204fc01e82fd04723c3405c82c700e9) (ReplayFast.packedGroup 6 0x5c40058193013e008406780d3020e07141fa8021003a08240a9401d85c600d405387330e961cdc3c6872f0242019200cc1d702e20b8c0058193006a029c399874b0e4e1cbc6c987370f1a027c1fa823f0002056c0ae8021003a00dc97482dd0046006428b80410116024c281858d01a60714788815303d605b48c0409386ae0082045c09f0a2a17142d58fe500ca054a020c171004206a4083900d00cd00de0eb817105c6002c0c98035014e1cbc6c9802107ba0fac0a9852f01a6071488c401d8042017402880670351002e010800b03ae037c0d482190002157c0b8801d008e0bb4119401d8042026c005c21905c205c424280010abe056c0ae8021006e06541c2800b0352014400e81470082011c05387370e661dec3d5874b083203340ef812907ba0a540a9810909e202540498019010e05e42d085670ad205ec0648e92810f00842d581c31d950106010855f00163abc0d4401d8432002c0d48385032a00dc001874d0e961cd43b5802100a20b8424280a7041a011c0e280d52181002e1c28195006e0b8414e814d003a000c129874d00161ca4035401d829a1de43bd874d0e564c0c0049398802f011c72b802080030074023801700020104042c26700b30ba40eb4041802e02ac0eb40178042007472b8046800305c400081a9029a010400b80b1014626ea00bc171002e08640ca800103520534020801d008e075c02c8085147606bc04340178082008400e8047002e028c72b808b03ad02ae02080590115005e0b8800103520534020801d008e00840f685a7210206b406c817503ae005c02c911f1476065c0bc40418082028e00e80470042016404d404180420074023809b02e200040d4814d003a011c0518041010a02ac0dc8447138a26fc0bc85b31381028e010852f003a02bc0234059804214bc00e804700b2028c057c1ed0b4e02cc3dd8e67015e081a059c5a70a5e02cc05582b5059e3a82051c05900020c940b8801d008e06a40108153008202140bf80ab03720c1c223817901ba028c14e89f113ee16cc4f94059828e0c940b8801d008e00040d4802100b207b42d380b50f7605d400b8113223e058c8498179074a0f4c0b0819704f902d602c800102e2007402381af035a021e026817880b3010404380588163008406c80a9803a011a04dce5703ad021e000801d008e021c06e82e50135021e01e8086813700040d48171003a011c2428219037205e40d681530b260274192802101ba0a740518b27164a16cc474809a81473dac1ec8fb702c5022e0b88059003a011c0208085037205e400081a902a6164c04e83250042022c798818300ce48bc391408b807a06e40bc80010352053411c865d014629a45358a5d051e16cc10185f70c7632a478f405982e200040d4801d008e0104042814d0042022c02c82e501ba00f411c865d010e028c4e1828f14ca109421b8ce3197e031c12c813d0b0d028e918858a810f08e409b808702c60f6465f408b82e206a40a68021060e10ec05580dd1f6e26f414e816307b227ba02cc171000206a400e8047008202140a68153037205e42c9809d05fe022c02c80a316e616cc5ba40a385fe244c04dc0211fea147c04bcf310305016617f8325004206a41eb92bd02c601647db85770266197405480290472177406e82850e0a0a74595408b94b2295c21f8a610b66296a042c17102a6007402380010352008410c804d0cba0ba40bc808523d20372042c485053a025a020c153008202140b88219090a007402380010352022c06e829d05c2025e1a083cf0f0d022e01e82fd009a19ac0bc4085864a145a020c65d02e2054c0bf8041003a011c04290ff09fa0c1c21c803d004214bc1278239018e0324014813d0bb502160bc81530b26027400e804701ba0b9400081a9053a05e417f89e3153a22e453b86db0e023fd430c8aa30c962a6a020c01d055a011a00ec0210002027c04281d7003a05c4083804102fa06043dd8152803b02140eb8001035200b4045801d0431022e8348179010a407c3978d930e6e1e340d081f70116075c94e81530b263bbc17585170492003a00ec097003a1cda04bc2e7251d0076415878d0bc202140eb82e7011600040d480210e5e1ef404b8153031a026c22e86f90a2e36840078655067a194434a851f0039026e04281d71ff205e204bc0211f9a15b429785a72256078c00081a902b6057495b825b0306162c02284d92111022e04281d7000206a477187370bc21cbc04f8021061643c40c1802d01321974917903b0b1a1b6c0458179217a16c42c982190082054c94e8170811702140eb80210b9a17240be84ff008205c4923845d036e06ac00f8ea4810b027c0108085189605c2042c8530041020e04f8c4b00410106175800103523d4c399872703ee027c1928107005a00840a68083201a060c022806b052a02144f4832d0081021601087350eda08340e2885081070c2c041830b0cba010600081a9053a037415082951ea61cdc3c6809f0bc207dc192810700423a547db808500823d4426c858b02c636841e985f71ed102160a68f530e661d2c3978d93005a008496d90c102a607140858f6102d20484645869f070e389438f80e8810719746d84007800e0742040c00703a901f60038c0480f7001c6784075800e33d2039c0071961018e0038d0080a7001c6414027800e))) (q (q (ReplayFast.packedGroup 6 0x48fc425852f213a035c071800d03ae011c0c1851f01320bac77180450e6e1cbc2f087bd245e36848e284cd0b1a17dc00c4011893a004200cc60509b24594895808c802b15d40024011895a1fca007c00f00ba214c0548e6509e6103c10c818303ae05e40a980590dca12d428f9240801f0874054400583c648fc29785db0bba13f437f8005001e004410e875901ca02a2008c05b0285003e03c8ac302b9001600881e31fe2214c00a875901ca212c923830b043a14bc2ed85a30b1a40a4002800f008e3c642b5865d05d61aac6d88295222d00162af8219000a006412a81b28033157c0d4800502f200b410c82e7014e1cd43fa90268023078c7f88853002a1d64072884b035208742af852f0bb61634814823f03ee00440e5813f005a063c05087330e6a1d2c3fa8fdf0b7e07e43ff879300321b9410c401987ea042c092812902a2454a00ac1e30a5e176c27e85dd0dfe006400f85a50b1a38747f89029247e005405b82dc802b016c00f8015018e008c16d8f2d06f2443c0ee402385f6008c5618705038208aa011c55f043200140eb825502f1006600a80d720dd003e0c38224801b00bc006800f0352014c00c8c7b01b6008c6438593013a009464b8ff9006a206200cc02f001a003c0128347192d003e017800d004a325c0d48053193a00c407280db191a31ec0cd80330032197400782eb16fe1b6c13d8adc803306a4029803101b631ec0128c9705d6014c0d4803101ca3234017800d26ea328c06d8c7b0336009464b912900321cba01ad22f26ea328a018c0310352152c019c663035100c627581a8805f06a42878c9500a500960d492cb00a5008e288852903da3a8408b82d301a1007603c8bb100f239bc01784eb09fe00741d683a106f60de40119045004900be073807c804701e473784eb0a2213f434283ad0c1e41042ba90a30a49007603c8527075a392c7c384ed0a8632e403f80771c51006e64f802080271a0c33a400b8a1e144402480730342002c03a80f700a6144403980fb004e3b8c39b85e10a1e012429f800980e600242538ff900c5002e005807d0a2201cc28780490a7e07dc009805301fa3fac39b87350bc21fd400d937d0abe16fc2c9805500f5006e36d86e525be018a009c51100e603e401382eb014a1cbc287804900263e1c00d801981320db400740138a2201cc28780490a7e004c36d86e500c6006407c802705d61c4c32e921715b900660fb92df01f9004e005851100e6143c024853d0026014c7f587350fea3aa42e0401381f2009c17580a50e6a1fd440985c08017002c28880730a1e0124009801908fa01d40cd8147038a3774106401980261444039850f0092002c03a819b0a7e14f427f84fd09f23b440e385db00361bfc381857f003203e401387a90cba101404481bd084a2cfa00cc51f00ea01cc02980fd1fd601141ae872f0f7a023a009c00b00ea144403980990a1e012429f84fd0026009c07c80531fd61cdc39785e1071a006403d914d0b263b44917801a803301f402a40138a2201cc2878049001601d40cd853f05d6029439b85e10011002e0a3807d0a2201cc28780490a7e14f427e84f901f603dc5f2821b02be009c0298ed10bb600b477181a1003615fc39980450e4e01ac14a912b050e04ba004caa50e25000e1fa810305c20042000c02102e200042af800b01ba000c023800902f2004c03081a900323d1400e4019801603740018047002601840d4817100320c1c00481790002157c0108023015a00c40c184b50a3e053401781970066054c0428fcd0afe28ea019c09d0b261d447b040319e620082011c1a9060e008421c81ad003b053401781531ec202742c98747245e025a00cc003002d004e00180470042026c00580dd0006011c004817102f2013490880208013002c06e8003008e0bf40b88003008e002c06e912104320084289868703ae121401e80010abe0574335911f0a6605f42e181530352053401791730a5e0d843a58e810c6208e43b58101041a049c0e28e1c8007000c0b8809f05d60072001c171032600640d4802d013e00042af80211ea61ccc3a5801322e604240a9800302f2021c2d39090800700640d4802d02e2064c7a987330e4e0534000855f0e96004c004806b052a000c1bf917302a6042439a876d013e002c06e815b02ba00842d09019043200c41f88023003a0c940838dfd0bfe09bc7b4926a803b007401040238432008c0104031804205ec011c1c51896083424281d6803b312c0eb401982e2064c01080df03ae002c06e80010abe145c1758ee110421cdc39985f70bc21e343a580190432002c51880dc803300cc0c9802101be075c01d8051090a08e403781e10051002e010800b02e2395c625400b801608fc000855f02e200840eb8019008e347c0a98039035200c414e817f029a042c7b080710e9a13643948f4700cd00660eb800b0002157c0b88185033200d41718193014e1cdc39985e10f1a1d2c00c830b003a145c0078da1067a0cfc89286950bf2093414b84810046054c001812902920424086879f203219bc36e817880470b8c0c98035014e1cdc3c687330e961cbc04c83f500da16ac032401d80320c2c0eb817105c6064c01a80a70e6e1e340d4829d0cba0cf200cc1d702e20b8c0c98035014e1ccc393809f047e008400c80510081006600c850503ae) (ReplayFast.packedGroup 5 0x78c00181f70a5e212c91f80050aee214c2be8007001e1b04423880103f229245888849106221143e581ef00d22bec9ca801f004712b41a48ae4803f078c0fb8ac1161a1c4438986fd15e60fd4219801189161154584400f8a5e078c425923f000a00542bb8853003215fc2be8003000e427406b81f71632293c0fc87ff100a1e4c3e48831005a38ac5608b0f001e0b241e88b0700221c4438986fd0d46171c37b83f50866122c22a8b0a802307dc30f8b1b0d3a2c0c184802b085e2c741078b0a801f2c4c57e806903dd001e0fb83bb000e07e43ff8841001e293c01683c9078a38ac1648b46801f0f2c7d190170d7a0f341e38a4b0d1a28fc5218a47071e2942003ca49079a2c62001c1e3247e14bc00a80190afe15dc0fb800307760e5c1cc80810ece20140fc8007093a1fca003c007175a0f345314007878a0f1c5364003803e078c91f852f002a00642bf909d01ae15dc429800f000a212c0fb80250d8220f442388490ec2200441881f90022001c53184592012123c1fa80230006010a003c5770afa04b4040800708be11640b28b91174618340638028804b007c0f1923f0a5e005400c857f0aee00140fb8025172e00bc0088bac805f29b4096845901021d943db900907ea2da45cf83f708122ea41658b80804b078c91f852f002a15dc0168e2b004900b61d283b10fe5009600a80190afe2b040fb81f90ff61d8400f81e3247e14bc84e80d70aee001442580250102117c22c8b93174a031c34b802985a200fc0144025802a00642bf81f703f2201441881e3247e14bc84e80d710a600141ce812d14ce0fe424783f505d200b200fc1e3247e14bc00a80190afe427406b85770afa214c002884b03ee0c2c231924700b638ac00f8399025a00943608a6d14ce07e4402883107f2123c1fa8329005b0c2452f402588c6211c4248801106207e45319009091e0fd419480238612296a00fc463003e1d8c3b3876510821e0440287b703f20094011915b04f229b45d68bb3065a079a012c841272a4e0416483bb0d822e7c5d6836f004a123c5e083310c322f0a012c6b30121008e5a886b714a9007e23180808033005400781e3247e14bc00f85810032427200fc0150b16057c2bb800f03c648fc74e91b50033035c05440159e62078c91f852f002a427406b800f109606a442980050b1213640eb804703063ad406e401583c6177437f852f247e096a007c1e3247e14bc07291b5213a003c7f6847900321772007c0e503c648fc2ea852f081500160f1923f0a5e001400780e5003a427400c912b002900662c08ac8802b03940f185d51fc5003e0ae800f000a00542bf856d03c6)) (q (ReplayFast.packedGroup 4 0x9b400b8025000a004a000c00b000100360068000801300240004007800e0002013c04f0001006600c8204802f005c78c4025a6fa0002011d09b000100868388000803f006413b401d8cc6000200dc4eb0001006600e80008027015c512400b802e13ac00e800b00260a2a00bc0150a1e000200ad37b0003000c000400d802a0032008c01100bd002e2c5862d07b218942c281391b1100260088e0509fa001c27586630032000c37e870900961bac0048016800f002c0034005800a3daa00cd375000d005e00284b0802b038400340118a5e001a002c003000e3cc400380050282020c0084005800e001433380008023005c0088005000d00463338016801f3cc4003c0210cc613ac003854a8017149c0f986ff0bbd00261d283d5197100160738e6e800700440018005004d001e005938e800b000c00a800f00e63b8c39b85e1000e0014001866300110056003934b0019004693e8006801f000c00d4005800a28dc003c003004100160248003800a0074001400582ba000e00a800503c648fc425852f03ee15dc42980190afe15f484e80d70006001c00786c1108a20fc42388490f961e44400883103f22c44524801f03de01a457d93950c3e2c5c0118ac1161a00941e88b050d3a2c0418483f5085e0042012c1910771007e00a80190afe) (ReplayFast.packedGroup 1 0x8c0068003001e006c00e801509fa391c0048011000e000400f8027004232e42f983a5144a0062000c01509fa001c00d801100460074001800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29966 : (runProg 6 (evenMask 217) (s29966,get4 s29966 0) p29966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  intro h8 h10 h34 h38 h47 h54 h55 h74 h85 h98 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s29966 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z784,(R Z4807 u8 8),Z784,Z784⟩,⟨Z1506,Z6126,Z1506,Z1506⟩,(R u116 Z2582 116)⟩,⟨⟨Z181,(R Z4004 u8 8),Z181,Z181⟩,⟨(R u27 Z953 27),Z5079,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1614,Z6736,Z1614,Z1614⟩,(R u121 Z2941 121)⟩,⟨⟨Z402,Z4296,Z402,Z402⟩,⟨Z1132,(R Z5215 u112 112),Z1132,Z1132⟩,⟨(R u101 Z1894 101),(R (R Z7118 u34 34) u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u128 Z3292 128)⟩,⟨⟨Z673,(R Z4596 u112 112),Z673,Z673⟩,⟨(R u10 Z1321 10),(R (R Z5491 u112 112) u124 124),(R u10 Z1321 10),(R u10 Z1321 10)⟩,(R u108 Z2258 108),Z3510⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z814,(R Z4859 u8 8),Z814,Z814⟩,⟨Z1527,(R (R Z6311 u34 34) u98 98),Z1527,Z1527⟩,(R u116 Z2689 116)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4056,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1006,Z5100,Z1006,Z1006⟩,⟨(R u128 Z1645 128),Z6833,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z478 10),Z4352,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1188 85),Z5315,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1971 37),Z7347,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3341⟩,⟨⟨(R u10 Z689 10),Z4688,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1378 91),Z5648,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u101 Z2311 101),Z3589⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨Z884,Z4922,Z884,Z884⟩,⟨Z1543,(R (R Z6493 u34 34) u98 98),Z1543,Z1543⟩,(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩,⟨⟨(R Z322 u8 8),Z4144,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1032,(R Z5135 u124 124),Z1032,Z1032⟩,⟨Z1765,Z6924,Z1765,Z1765⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z557 91),Z4428,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1227 u8 8),(R Z5360 u124 124),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2056,(R (R Z7447 u34 34) u98 98),Z2056,Z2056⟩,Z3386⟩,⟨⟨(R Z722 u74 74),(R (R Z4744 u8 8) u112 112),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1398 27),(R (R Z5844 u112 112) u124 124),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2355 u38 38),Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z922,Z4964,Z922,Z922⟩,⟨(R u27 Z1566 27),(R (R Z6546 u34 34) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u54 Z2875 54)⟩,⟨⟨Z386,(R Z4228 u112 112),Z386,Z386⟩,⟨Z1106,(R Z5176 u112 112),Z1106,Z1106⟩,⟨(R u108 Z1849 108),(R (R Z6982 u34 34) u98 98),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u54 Z3175 54)⟩,⟨⟨(R u108 Z611 108),Z4516,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1247,Z5435,Z1247,Z1247⟩,⟨(R u10 Z2124 10),(R (R Z7646 u34 34) u98 98),(R u10 Z2124 10),(R u10 Z2124 10)⟩,Z3460⟩,⟨⟨Z758,(R Z4780 u8 8),Z758,Z758⟩,⟨(R Z1469 u21 21),Z5999,(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R (R u111 Z2433 111) u112 112),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z793,(R Z4813 u8 8),Z793,Z793⟩,⟨Z1511,Z6146,Z1511,Z1511⟩,(R Z2618 u52 52)⟩,⟨⟨Z186,(R Z4016 u8 8),Z186,Z186⟩,⟨(R u91 Z970 91),(R Z5085 u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1628 u64 64),Z6773,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u121 Z2945 121)⟩,⟨⟨Z406,Z4308,Z406,Z406⟩,⟨(R Z1147 u118 118),(R Z5251 u112 112),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1899 101),Z7137,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨(R u10 Z677 10),(R Z4612 u124 124),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1344,(R Z5506 u124 124),Z1344,Z1344⟩,(R (R (R u108 Z2274 108) u112 112) u124 124),Z3547⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z826 u112 112),(R Z4872 u8 8),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1531,Z6326,Z1531,Z1531⟩,(R (R u116 Z2697 116) u124 124)⟩,⟨⟨Z284,Z4068,Z284,Z284⟩,⟨Z1016,Z5106,Z1016,Z1016⟩,⟨Z1649,Z6848,Z1649,Z1649⟩,(R u121 Z2981 121)⟩,⟨⟨(R u10 Z484 10),Z4364,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1203,Z5321,Z1203,Z1203⟩,⟨(R u101 Z1988 101),Z7362,(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z3355⟩,⟨⟨Z700,Z4704,Z700,Z700⟩,⟨(R u91 Z1382 91),(R (R Z5690 u112 112) u124 124),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2322 101),Z3602⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z894,(R Z4930 u112 112),Z894,Z894⟩,⟨Z1547,Z6499,Z1547,Z1547⟩,(R u55 Z2815 55)⟩,⟨⟨Z334,Z4160,Z334,Z334⟩,⟨Z1036,Z5148,Z1036,Z1036⟩,⟨Z1787,(R (R Z6936 u34 34) u98 98),Z1787,Z1787⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z566 10),Z4456,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1232,Z5371,Z1232,Z1232⟩,⟨(R Z2061 u112 112),Z7503,(R Z2061 u112 112),(R Z2061 u112 112)⟩,Z3413⟩,⟨⟨Z726,(R Z4753 u8 8),Z726,Z726⟩,⟨(R u27 Z1402 27),(R Z5861 u124 124),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2376 u112 112),Z3654⟩⟩,⟨⟨⟨Z161,(R Z3946 u112 112),Z161,Z161⟩,⟨Z927,Z5025,Z927,Z927⟩,⟨(R u91 Z1580 91),Z6571,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z2915 57)⟩,⟨⟨Z390,Z4255,Z390,Z390⟩,⟨(R u54 Z1110 54),(R Z5180 u124 124),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u116 Z1854 116),(R (R Z6993 u34 34) u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u128 Z3187 128)⟩,⟨⟨Z639,Z4536,Z639,Z639⟩,⟨Z1252,Z5445,Z1252,Z1252⟩,⟨(R u108 Z2155 108),(R (R Z7688 u34 34) u98 98),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3470⟩,⟨⟨(R u111 Z763 111),(R Z4785 u8 8),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u85 Z1475 85),Z6042,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z801 u8 8),(R Z4834 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1516,(R (R Z6254 u34 34) u98 98),Z1516,Z1516⟩,(R u116 Z2674 116)⟩,⟨⟨Z190,(R Z4032 u8 8),Z190,Z190⟩,⟨(R u91 Z982 91),Z5089,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1632 u64 64),(R (R Z6796 u34 34) u98 98),(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u1 Z424 1),Z4324,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u55 Z1158 55),(R Z5270 u112 112),(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1935 101),(R (R Z7297 u34 34) u98 98),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨Z681,(R Z4660 u112 112),Z681,Z681⟩,⟨(R Z1356 u74 74),(R Z5535 u112 112),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u37 Z2284 37),Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z830,(R Z4890 u8 8),Z830,Z830⟩,⟨Z1535,(R (R Z6363 u34 34) u98 98),Z1535,Z1535⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z291,(R Z4096 u112 112),Z291,Z291⟩,⟨(R u116 Z1022 116),Z5113,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1653,(R (R Z6891 u34 34) u98 98),Z1653,Z1653⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z531 27),Z4384,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1210,(R Z5345 u112 112),Z1210,Z1210⟩,⟨Z2011,(R (R Z7424 u34 34) u98 98),Z2011,Z2011⟩,Z3373⟩,⟨⟨Z707,Z4720,Z707,Z707⟩,⟨(R u91 Z1387 91),Z5759,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2339,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z901,Z4935,Z901,Z901⟩,⟨Z1552,(R (R Z6534 u34 34) u98 98),Z1552,Z1552⟩,(R u55 (R Z2828 u53 53) 55)⟩,⟨⟨(R Z350 u69 69),Z4175,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1079 85),Z5159,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1813,Z6948,Z1813,Z1813⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z579 10),Z4472,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1237,(R (R Z5400 u112 112) u124 124),Z1237,Z1237⟩,⟨(R u57 Z2070 57),(R (R Z7522 u34 34) u98 98),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3420⟩,⟨⟨(R Z746 u47 47),(R (R Z4761 u8 8) u112 112),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u91 Z1422 91),Z5982,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2380,Z3663⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z3979 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z932,Z5052,Z932,Z932⟩,⟨(R u91 Z1590 91),Z6713,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2930 121)⟩,⟨⟨Z394,Z4271,Z394,Z394⟩,⟨(R u54 Z1114 54),(R Z5190 u124 124),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z7058 u34 34) u98 98),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u128 Z3197 128)⟩,⟨⟨Z650,Z4556,Z650,Z650⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5453,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u111 (R u108 Z2197 108) 111),(R (R Z7733 u34 34) u98 98),(R u111 (R u108 Z2197 108) 111),(R u111 (R u108 Z2197 108) 111)⟩,Z3479⟩,⟨⟨(R u111 Z768 111),(R Z4790 u8 8),(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u85 Z1493 85),(R (R Z6061 u34 34) u98 98),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u57 Z2503 57),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z806,(R (R Z4846 u8 8) u124 124),Z806,Z806⟩,⟨Z1521,Z6269,Z1521,Z1521⟩,(R u116 Z2680 116)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4040 u8 8) u124 124),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z995,Z5096,Z995,Z995⟩,⟨Z1640,Z6821,Z1640,Z1640⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z455 u74 74),Z4336,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1176 85),(R (R Z5295 u112 112) u124 124),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1959 37),Z7335,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z3321⟩,⟨⟨Z685,(R Z4672 u112 112),Z685,Z685⟩,⟨(R u27 Z1365 27),(R Z5570 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2299 u47 47),Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4905,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1539,(R (R Z6454 u34 34) u98 98),Z1539,Z1539⟩,(R u54 Z2771 54)⟩,⟨⟨(R Z296 u69 69),Z4131,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u116 Z1028 116),Z5123,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6920,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z548 91),Z4408,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1219,Z5352,Z1219,Z1219⟩,⟨(R (R Z2034 u8 8) u38 38),Z7435,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3380⟩,⟨⟨Z717,(R Z4734 u8 8),Z717,Z717⟩,⟨(R u91 Z1393 91),(R Z5804 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2348,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z913,Z4957,Z913,Z913⟩,⟨(R u27 Z1559 27),(R (R Z6538 u34 34) u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2859⟩,⟨⟨Z382,Z4192,Z382,Z382⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5164,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1818,Z6971,Z1818,Z1818⟩,Z3155⟩,⟨⟨(R u108 Z600 108),Z4496,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1241,(R Z5416 u124 124),Z1241,Z1241⟩,⟨(R u121 Z2100 121),(R (R Z7633 u34 34) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3441⟩,⟨⟨Z753,(R Z4767 u8 8),Z753,Z753⟩,⟨(R u91 Z1428 91),(R (R Z5991 u34 34) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R u111 Z2429 111) u112 112),Z3689⟩⟩,⟨⟨⟨Z175,(R Z3991 u8 8),Z175,Z175⟩,⟨(R u27 Z941 27),Z5074,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1597 91),Z6720,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2934 121)⟩,⟨⟨Z398,Z4280,Z398,Z398⟩,⟨(R u85 Z1124 85),Z5199,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1889 101),(R (R Z7085 u34 34) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z3211⟩,⟨⟨(R Z669 u69 69),Z4576,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5474 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2205 108),Z3493⟩,⟨⟨Z778,(R Z4800 u8 8),Z778,Z778⟩,⟨Z1502,Z6078,Z1502,Z1502⟩,(R u54 Z2548 54),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z787,(R Z4809 u8 8),Z787,Z787⟩,⟨Z1507,(R (R Z6129 u34 34) u98 98),Z1507,Z1507⟩,(R (R Z2592 u98 98) u118 118)⟩,⟨⟨Z182,(R Z4008 u8 8),Z182,Z182⟩,⟨(R u27 Z954 27),(R Z5081 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1617,(R (R Z6738 u34 34) u98 98),Z1617,Z1617⟩,(R u121 Z2942 121)⟩,⟨⟨Z403,Z4300,Z403,Z403⟩,⟨Z1133,(R Z5219 u124 124),Z1133,Z1133⟩,⟨(R u101 Z1895 101),(R (R Z7128 u34 34) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u128 Z3294 128)⟩,⟨⟨Z674,Z4600,Z674,Z674⟩,⟨(R u10 Z1323 10),(R Z5492 u112 112),(R u10 Z1323 10),(R u10 Z1323 10)⟩,(R u108 Z2264 108),Z3512⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z815,(R (R Z4861 u8 8) u112 112),Z815,Z815⟩,⟨Z1528,(R (R Z6312 u34 34) u98 98),Z1528,Z1528⟩,(R u116 Z2692 116)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4060,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1011 u52 52),Z5101,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1646,(R (R Z6839 u34 34) u98 98),Z1646,Z1646⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z480 10),Z4355,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1199 u119 119),Z5316,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 (R u37 Z1974 37) 55),(R (R Z7353 u34 34) u98 98),(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,Z3351⟩,⟨⟨(R u10 Z690 10),Z4692,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1379 91),(R Z5656 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u111 (R u101 Z2313 101) 111),Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z885,Z4924,Z885,Z885⟩,⟨Z1544,(R (R Z6494 u34 34) u98 98),Z1544,Z1544⟩,(R u54 (R Z2779 u38 38) 54)⟩,⟨⟨(R Z323 u8 8),Z4148,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u116 Z1033 116),Z5136,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1773,Z6926,Z1773,Z1773⟩,Z3105⟩,⟨⟨(R u91 Z558 91),Z4432,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1228,Z5361,Z1228,Z1228⟩,⟨(R Z2058 u112 112),Z7453,(R Z2058 u112 112),(R Z2058 u112 112)⟩,Z3388⟩,⟨⟨(R Z723 u74 74),(R Z4747 u8 8),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1399 27),(R (R Z5847 u112 112) u124 124),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2362,Z3651⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨Z924,(R Z5005 u112 112),Z924,Z924⟩,⟨(R u27 Z1570 27),(R (R Z6547 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z387,Z4236,Z387,Z387⟩,⟨Z1107,(R Z5177 u112 112),Z1107,Z1107⟩,⟨(R u116 Z1850 116),Z6983,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u54 Z3176 54)⟩,⟨⟨(R Z612 u74 74),Z4520,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1248,Z5439,Z1248,Z1248⟩,⟨(R u10 Z2136 10),Z7652,(R u10 Z2136 10),(R u10 Z2136 10)⟩,Z3463⟩,⟨⟨(R u111 Z759 111),(R (R Z4781 u8 8) u124 124),(R u111 Z759 111),(R u111 Z759 111)⟩,⟨Z1470,Z6007,Z1470,Z1470⟩,(R u111 Z2434 111),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3780,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z796,(R Z4814 u8 8),Z796,Z796⟩,⟨Z1512,Z6234,Z1512,Z1512⟩,(R u116 Z2623 116)⟩,⟨⟨Z187,(R Z4020 u8 8),Z187,Z187⟩,⟨(R u91 Z971 91),Z5086,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1629 u64 64),Z6782,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2946⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4312,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1148,(R Z5255 u124 124),Z1148,Z1148⟩,⟨(R u101 Z1901 101),Z7139,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R u10 Z678 10),Z4616,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1351,(R Z5507 u124 124),Z1351,Z1351⟩,(R (R (R u108 Z2275 108) u112 112) u124 124),Z3548⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨(R Z827 u112 112),(R Z4874 u8 8),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1532,Z6358,Z1532,Z1532⟩,(R (R u116 Z2698 116) u124 124)⟩,⟨⟨Z287,Z4076,Z287,Z287⟩,⟨Z1018,Z5109,Z1018,Z1018⟩,⟨(R u128 Z1650 128),Z6857,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z485 10),Z4368,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1205,Z5323,Z1205,Z1205⟩,⟨(R u111 (R u101 Z1995 101) 111),Z7371,(R u111 (R u101 Z1995 101) 111),(R u111 (R u101 Z1995 101) 111)⟩,Z3357⟩,⟨⟨Z701,Z4708,Z701,Z701⟩,⟨(R u91 Z1383 91),(R Z5695 u124 124),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2329,Z3603⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z896,Z4931,Z896,Z896⟩,⟨Z1548,Z6510,Z1548,Z1548⟩,(R u55 Z2823 55)⟩,⟨⟨(R Z347 u69 69),(R Z4164 u112 112),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1070 85),(R Z5150 u112 112),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1788,Z6937,Z1788,Z1788⟩,(R u57 Z3117 57)⟩,⟨⟨(R u10 Z567 10),(R Z4460 u124 124),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1233,Z5372,Z1233,Z1233⟩,⟨(R Z2062 u112 112),Z7504,(R Z2062 u112 112),(R Z2062 u112 112)⟩,Z3415⟩,⟨⟨Z727,(R Z4755 u8 8),Z727,Z727⟩,⟨(R u27 Z1403 27),Z5966,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2377 u112 112),Z3656⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3954,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z929,(R Z5038 u112 112),Z929,Z929⟩,⟨(R u91 Z1584 91),Z6572,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2924 57)⟩,⟨⟨Z391,Z4256,Z391,Z391⟩,⟨(R u54 Z1111 54),Z5181,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6995 u34 34) u98 98),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u128 Z3188 128)⟩,⟨⟨Z640,Z4540,Z640,Z640⟩,⟨Z1253,Z5448,Z1253,Z1253⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z7689 u34 34) u98 98),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,Z3471⟩,⟨⟨Z764,(R Z4786 u8 8),Z764,Z764⟩,⟨(R u85 Z1481 85),Z6045,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z803 u8 8),(R Z4836 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1518,(R (R Z6256 u34 34) u98 98),Z1518,Z1518⟩,(R u116 Z2676 116)⟩,⟨⟨Z191,(R Z4035 u8 8),Z191,Z191⟩,⟨Z985,Z5090,Z985,Z985⟩,⟨Z1634,Z6800,Z1634,Z1634⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z443 65),Z4327,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u55 Z1167 55),(R Z5274 u124 124),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1940 101),Z7301,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨(R u10 Z682 10),(R (R Z4661 u112 112) u124 124),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1357 u74 74),(R Z5539 u124 124),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R u37 Z2285 37),Z3566⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3837,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u1 Z833 1),(R (R Z4898 u8 8) u124 124),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1536,(R (R Z6364 u34 34) u98 98),Z1536,Z1536⟩,(R u54 Z2764 54)⟩,⟨⟨Z293,Z4104,Z293,Z293⟩,⟨(R u116 Z1025 116),Z5114,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1659,Z6893,Z1659,Z1659⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z541 91),Z4388,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1212,(R Z5349 u124 124),Z1212,Z1212⟩,⟨Z2016,Z7426,Z2016,Z2016⟩,Z3375⟩,⟨⟨Z711,(R Z4724 u124 124),Z711,Z711⟩,⟨(R u91 Z1388 91),(R (R Z5771 u112 112) u124 124),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2341,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z904,Z4937,Z904,Z904⟩,⟨Z1553,(R (R Z6535 u34 34) u98 98),Z1553,Z1553⟩,(R u55 (R Z2829 u53 53) 55)⟩,⟨⟨(R Z352 u69 69),Z4176,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1083 85),Z5161,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1814,(R (R Z6949 u34 34) u98 98),Z1814,Z1814⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z590 u44 44),Z4476,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1238,(R Z5401 u112 112),Z1238,Z1238⟩,⟨(R u57 Z2076 57),(R (R Z7523 u34 34) u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3432⟩,⟨⟨(R Z747 u47 47),(R Z4764 u8 8),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1423 91),Z5986,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2381 u112 112),Z3665⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z3980 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z933,Z5060,Z933,Z933⟩,⟨(R u91 Z1591 91),Z6715,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2931 121)⟩,⟨⟨Z395,Z4272,Z395,Z395⟩,⟨(R u54 Z1115 54),(R Z5191 u124 124),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u37 Z1879 37),Z7060,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u128 Z3200 128)⟩,⟨⟨(R Z665 u69 69),(R Z4564 u112 112),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5455,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2198 108),(R (R Z7735 u34 34) u98 98),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3483⟩,⟨⟨(R u111 Z770 111),(R (R Z4792 u8 8) u112 112),(R u111 Z770 111),(R u111 Z770 111)⟩,⟨Z1496,(R (R Z6062 u34 34) u98 98),Z1496,Z1496⟩,(R u121 Z2516 121),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,(R Z4847 u8 8),Z808,Z808⟩,⟨Z1524,Z6271,Z1524,Z1524⟩,(R u116 Z2683 116)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4044 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1000,Z5097,Z1000,Z1000⟩,⟨(R u128 Z1641 128),Z6823,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u10 Z469 10),(R Z4343 u112 112),(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u85 Z1177 85),(R Z5300 u124 124),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z7337,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,Z3325⟩,⟨⟨Z686,Z4676,Z686,Z686⟩,⟨(R u27 Z1371 27),Z5575,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u111 (R u101 Z2304 101) 111),Z3577⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4906,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1540,(R (R Z6455 u34 34) u98 98),Z1540,Z1540⟩,(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩,⟨⟨(R Z297 u69 69),Z4132,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1029,Z5129,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6921,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z550 91),(R Z4412 u124 124),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1223,Z5354,Z1223,Z1223⟩,⟨(R (R Z2035 u8 8) u38 38),Z7438,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3382⟩,⟨⟨(R Z718 u74 74),(R Z4736 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1394,Z5805,Z1394,Z1394⟩,(R Z2351 u38 38),Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z914,(R Z4959 u112 112),Z914,Z914⟩,⟨(R u27 Z1560 27),(R (R Z6539 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u55 (R u54 Z2862 54) 55)⟩,⟨⟨Z383,Z4196,Z383,Z383⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5173 u112 112),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1825,(R (R Z6972 u34 34) u98 98),Z1825,Z1825⟩,Z3158⟩,⟨⟨Z608,Z4500,Z608,Z608⟩,⟨Z1243,Z5417,Z1243,Z1243⟩,⟨(R u121 Z2106 121),Z7634,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3443⟩,⟨⟨(R u111 Z754 111),(R Z4768 u8 8),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R Z1446 u124 124),(R (R Z5992 u34 34) u98 98),(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R (R u111 Z2430 111) u112 112),Z3690⟩⟩,⟨⟨⟨Z176,(R Z3992 u8 8),Z176,Z176⟩,⟨(R u27 Z945 27),Z5075,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1598 91),(R (R Z6721 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2936 121)⟩,⟨⟨Z399,Z4284,Z399,Z399⟩,⟨(R u85 Z1126 85),(R Z5201 u112 112),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1890 101),(R (R Z7108 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z670 u69 69),(R Z4580 u124 124),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5475,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u111 Z2214 111),Z3495⟩,⟨⟨Z780,(R Z4801 u8 8),Z780,Z780⟩,⟨Z1503,Z6080,Z1503,Z1503⟩,(R u54 Z2559 54),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z789,(R (R Z4810 u8 8) u124 124),Z789,Z789⟩,⟨Z1509,(R (R Z6130 u34 34) u98 98),Z1509,Z1509⟩,Z2594⟩,⟨⟨Z184,(R Z4012 u8 8),Z184,Z184⟩,⟨(R u91 Z964 91),Z5082,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1620,Z6742,Z1620,Z1620⟩,(R u121 Z2943 121)⟩,⟨⟨Z404,(R Z4303 u124 124),Z404,Z404⟩,⟨Z1135,(R Z5240 u112 112),Z1135,Z1135⟩,⟨(R u101 Z1896 101),(R (R Z7129 u34 34) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u128 Z3299 128)⟩,⟨⟨Z675,Z4604,Z675,Z675⟩,⟨(R u10 Z1324 10),(R Z5496 u124 124),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R (R (R u108 Z2270 108) u112 112) u124 124),Z3545⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z817,(R Z4866 u8 8),Z817,Z817⟩,⟨Z1529,Z6317,Z1529,Z1529⟩,(R (R u116 Z2694 116) u124 124)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4063,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1013 u52 52),Z5103,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u128 Z1647 128),(R (R Z6840 u34 34) u98 98),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 Z481 10),Z4356,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1201,Z5318,Z1201,Z1201⟩,⟨(R u101 Z1985 101),(R (R Z7354 u34 34) u98 98),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z3352⟩,⟨⟨Z691,Z4696,Z691,Z691⟩,⟨(R u91 Z1380 91),(R Z5660 u124 124),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u111 (R u101 Z2316 101) 111),Z3593⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z887,Z4925,Z887,Z887⟩,⟨Z1545,(R (R Z6495 u34 34) u98 98),Z1545,Z1545⟩,(R u55 Z2811 55)⟩,⟨⟨(R Z324 u8 8),Z4152,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u116 Z1034 116),Z5137,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1775,Z6934,Z1775,Z1775⟩,(R u57 Z3106 57)⟩,⟨⟨Z560,Z4436,Z560,Z560⟩,⟨Z1229,Z5362,Z1229,Z1229⟩,⟨(R Z2059 u112 112),Z7501,(R Z2059 u112 112),(R Z2059 u112 112)⟩,Z3390⟩,⟨⟨Z724,(R Z4749 u8 8),Z724,Z724⟩,⟨(R u27 Z1400 27),(R (R Z5850 u112 112) u124 124),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2373,Z3652⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z925,Z5008,Z925,Z925⟩,⟨(R u27 Z1571 27),(R (R Z6548 u34 34) u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z388,Z4240,Z388,Z388⟩,⟨(R u54 Z1108 54),Z5178,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6986,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u54 Z3178 54)⟩,⟨⟨Z618,(R Z4528 u112 112),Z618,Z618⟩,⟨Z1249,Z5441,Z1249,Z1249⟩,⟨(R (R Z2138 u34 34) u44 44),Z7654,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,Z3465⟩,⟨⟨(R u111 Z760 111),(R Z4782 u8 8),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨(R Z1472 u21 21),Z6030,(R Z1472 u21 21),(R Z1472 u21 21)⟩,Z2450,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3782,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z798 u8 8),(R (R Z4823 u8 8) u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1513,Z6238,Z1513,Z1513⟩,(R u116 Z2630 116)⟩,⟨⟨Z188,(R (R Z4024 u8 8) u112 112),Z188,Z188⟩,⟨(R u91 Z977 91),Z5087,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1630 u64 64),(R (R Z6783 u34 34) u98 98),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4316,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u55 Z1155 55),(R Z5261 u112 112),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7146,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨Z679,Z4636,Z679,Z679⟩,⟨(R Z1354 u74 74),Z5508,(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2276,Z3550⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z828 u112 112),(R Z4879 u8 8),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1533,(R (R Z6361 u34 34) u98 98),Z1533,Z1533⟩,(R (R u116 Z2699 116) u124 124)⟩,⟨⟨Z288,Z4080,Z288,Z288⟩,⟨(R u116 Z1019 116),Z5111,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u128 Z1651 128),Z6887,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u27 Z518 27),Z4372,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1206,Z5340,Z1206,Z1206⟩,⟨(R u101 Z1997 101),(R (R Z7401 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3359⟩,⟨⟨Z705,(R Z4712 u124 124),Z705,Z705⟩,⟨(R u91 Z1384 91),(R (R Z5735 u112 112) u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2330,Z3604⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z898,Z4933,Z898,Z898⟩,⟨Z1549,Z6512,Z1549,Z1549⟩,(R u55 Z2824 55)⟩,⟨⟨(R Z348 u69 69),Z4168,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1072 85),Z5155,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1791,Z6938,Z1791,Z1791⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z576 10),Z4464,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1234,(R Z5383 u112 112),Z1234,Z1234⟩,⟨(R Z2063 u112 112),(R (R Z7512 u34 34) u98 98),(R Z2063 u112 112),(R Z2063 u112 112)⟩,Z3417⟩,⟨⟨Z729,(R Z4756 u8 8),Z729,Z729⟩,⟨(R u27 Z1404 27),Z5970,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2378 u112 112),Z3658⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3962 u124 124),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z930,(R (R Z5039 u112 112) u124 124),Z930,Z930⟩,⟨(R u91 Z1585 91),Z6577,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2926 57)⟩,⟨⟨Z392,Z4264,Z392,Z392⟩,⟨Z1112,Z5182,Z1112,Z1112⟩,⟨(R u108 Z1862 108),Z7001,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3194⟩,⟨⟨Z643,(R Z4544 u124 124),Z643,Z643⟩,⟨Z1254,(R Z5451 u124 124),Z1254,Z1254⟩,⟨Z2170,(R (R Z7691 u34 34) u98 98),Z2170,Z2170⟩,Z3472⟩,⟨⟨(R u111 Z765 111),(R Z4787 u8 8),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u85 Z1482 85),Z6046,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u57 Z2490 57),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z804,(R Z4840 u8 8),Z804,Z804⟩,⟨Z1519,Z6257,Z1519,Z1519⟩,(R u116 Z2677 116)⟩,⟨⟨Z192,(R Z4036 u8 8),Z192,Z192⟩,⟨Z989,Z5093,Z989,Z989⟩,⟨Z1635,Z6818,Z1635,Z1635⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z447 65),Z4328,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u55 Z1168 55),(R Z5282 u124 124),(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R (R Z1957 u98 98) u118 118),(R (R Z7310 u34 34) u98 98),(R (R Z1957 u98 98) u118 118),(R (R Z1957 u98 98) u118 118)⟩,Z3317⟩,⟨⟨(R u10 Z683 10),(R (R Z4664 u112 112) u124 124),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1358 u74 74),Z5557,(R Z1358 u74 74),(R Z1358 u74 74)⟩,(R u37 Z2294 37),Z3570⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3839,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z852 u21 21),(R (R Z4901 u8 8) u124 124),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1537,Z6378,Z1537,Z1537⟩,(R u54 Z2766 54)⟩,⟨⟨(R Z294 u69 69),Z4108,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1026,Z5116,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6895,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z544 91),(R Z4396 u112 112),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1214,Z5350,Z1214,Z1214⟩,⟨Z2028,Z7428,Z2028,Z2028⟩,Z3376⟩,⟨⟨Z712,(R Z4728 u124 124),Z712,Z712⟩,⟨(R u91 Z1389 91),(R Z5772 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2342,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z908,(R Z4945 u112 112),Z908,Z908⟩,⟨(R u27 Z1554 27),(R (R Z6536 u34 34) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u55 (R Z2830 u53 53) 55)⟩,⟨⟨Z380,(R Z4180 u124 124),Z380,Z380⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5162 u124 124),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1815,Z6951,Z1815,Z1815⟩,(R u121 Z3138 121)⟩,⟨⟨Z596,Z4480,Z596,Z596⟩,⟨Z1239,Z5406,Z1239,Z1239⟩,⟨(R u57 Z2083 57),(R (R Z7525 u34 34) u98 98),(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z3434⟩,⟨⟨(R Z749 u47 47),(R (R Z4765 u8 8) u124 124),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u91 Z1425 91),(R (R Z5989 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u111 Z2425 111),Z3666⟩⟩,⟨⟨⟨Z172,(R Z3984 u8 8),Z172,Z172⟩,⟨Z934,Z5072,Z934,Z934⟩,⟨(R u91 Z1592 91),Z6717,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2932 121)⟩,⟨⟨Z396,Z4276,Z396,Z396⟩,⟨(R u85 Z1122 85),Z5192,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1881 37),(R (R Z7072 u34 34) u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z3203⟩,⟨⟨(R Z666 u69 69),Z4568,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5457 u112 112),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u111 (R u108 Z2201 108) 111),(R (R Z7742 u34 34) u98 98),(R u111 (R u108 Z2201 108) 111),(R u111 (R u108 Z2201 108) 111)⟩,Z3489⟩,⟨⟨Z771,(R Z4795 u8 8),Z771,Z771⟩,⟨Z1500,(R (R Z6063 u34 34) u98 98),Z1500,Z1500⟩,Z2537,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z809,(R Z4853 u8 8),Z809,Z809⟩,⟨Z1525,(R (R Z6309 u34 34) u98 98),Z1525,Z1525⟩,(R u116 Z2685 116)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4048 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1001,Z5098,Z1001,Z1001⟩,⟨(R u128 Z1642 128),(R (R Z6829 u34 34) u98 98),(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u10 Z471 10),(R Z4344 u112 112),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1182,(R Z5310 u124 124),Z1182,Z1182⟩,⟨(R u37 Z1962 37),(R (R Z7343 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z3337⟩,⟨⟨Z687,Z4680,Z687,Z687⟩,⟨(R u27 Z1372 27),(R Z5584 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u101 Z2307 101),Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4908,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1541,(R (R Z6456 u34 34) u98 98),Z1541,Z1541⟩,(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩,⟨⟨(R Z298 u69 69),Z4136,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u116 Z1030 116),Z5132,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6922 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z554 91),Z4420,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1224 u8 8),(R Z5356 u112 112),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2050,(R (R Z7444 u34 34) u98 98),Z2050,Z2050⟩,Z3384⟩,⟨⟨(R Z719 u74 74),(R Z4740 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1395 27),(R Z5814 u124 124),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2353 u38 38),Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z918,Z4962,Z918,Z918⟩,⟨(R u27 Z1564 27),(R (R Z6540 u34 34) u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u55 (R u54 Z2863 54) 55)⟩,⟨⟨Z384,Z4212,Z384,Z384⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5174 u112 112),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),Z6974,(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,(R u54 Z3166 54)⟩,⟨⟨(R u108 Z609 108),(R Z4504 u124 124),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1244,Z5431,Z1244,Z1244⟩,⟨Z2112,(R (R Z7643 u34 34) u98 98),Z2112,Z2112⟩,Z3446⟩,⟨⟨Z755,(R Z4770 u8 8),Z755,Z755⟩,⟨Z1447,Z5994,Z1447,Z1447⟩,(R (R u111 Z2431 111) u112 112),Z3691⟩⟩,⟨⟨⟨Z178,(R Z3996 u8 8),Z178,Z178⟩,⟨(R u27 Z947 27),Z5076,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1606,Z6722,Z1606,Z1606⟩,(R u121 Z2939 121)⟩,⟨⟨Z400,(R Z4288 u112 112),Z400,Z400⟩,⟨(R u85 Z1127 85),(R Z5205 u124 124),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1891 101),Z7110,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u128 (R u111 Z3240 111) 128)⟩,⟨⟨Z671,Z4584,Z671,Z671⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5479,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2251 108),Z3508⟩,⟨⟨Z781,(R Z4802 u8 8),Z781,Z781⟩,⟨Z1504,Z6110,Z1504,Z1504⟩,(R (R Z2565 u34 34) u52 52),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3775,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z790,(R Z4811 u8 8),Z790,Z790⟩,⟨Z1510,(R (R Z6132 u34 34) u98 98),Z1510,Z1510⟩,(R u55 Z2606 55)⟩,⟨⟨Z185,(R Z4015 u8 8),Z185,Z185⟩,⟨(R u91 Z967 91),Z5084,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1623,(R (R Z6769 u34 34) u98 98),Z1623,Z1623⟩,(R u121 Z2944 121)⟩,⟨⟨Z405,(R Z4304 u124 124),Z405,Z405⟩,⟨Z1138,(R Z5244 u124 124),Z1138,Z1138⟩,⟨(R u101 Z1898 101),(R (R Z7131 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u10 Z676 10),Z4608,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1329,Z5497,Z1329,Z1329⟩,(R (R (R u108 Z2272 108) u112 112) u124 124),Z3546⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z820,(R (R Z4869 u8 8) u112 112),Z820,Z820⟩,⟨Z1530,Z6319,Z1530,Z1530⟩,(R (R u116 Z2695 116) u124 124)⟩,⟨⟨(R Z272 u38 38),Z4064,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1014 u52 52),Z5104,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1648 128),(R (R Z6842 u34 34) u98 98),(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u10 Z482 10),(R Z4360 u124 124),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1202,(R Z5320 u112 112),Z1202,Z1202⟩,⟨(R u111 (R u101 Z1986 101) 111),(R (R Z7356 u34 34) u98 98),(R u111 (R u101 Z1986 101) 111),(R u111 (R u101 Z1986 101) 111)⟩,Z3353⟩,⟨⟨Z699,(R Z4700 u124 124),Z699,Z699⟩,⟨(R u91 Z1381 91),(R Z5677 u124 124),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u111 (R u101 Z2317 101) 111),Z3596⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3863,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z892,Z4926,Z892,Z892⟩,⟨Z1546,(R (R Z6496 u34 34) u98 98),Z1546,Z1546⟩,(R u55 Z2813 55)⟩,⟨⟨Z332,Z4156,Z332,Z332⟩,⟨(R u116 Z1035 116),Z5144,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1786,Z6935,Z1786,Z1786⟩,(R u57 Z3111 57)⟩,⟨⟨Z565,Z4448,Z565,Z565⟩,⟨Z1230,(R Z5370 u124 124),Z1230,Z1230⟩,⟨Z2060,(R (R Z7502 u34 34) u98 98),Z2060,Z2060⟩,Z3412⟩,⟨⟨Z725,(R Z4752 u8 8),Z725,Z725⟩,⟨(R u27 Z1401 27),(R Z5860 u124 124),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2374,Z3653⟩⟩,⟨⟨⟨Z151,Z3934,Z151,Z151⟩,⟨Z926,(R Z5009 u124 124),Z926,Z926⟩,⟨(R u27 Z1572 27),Z6569,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u116 Z2904 116)⟩,⟨⟨Z389,Z4253,Z389,Z389⟩,⟨Z1109,Z5179,Z1109,Z1109⟩,⟨(R u108 Z1853 108),(R (R Z6992 u34 34) u98 98),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z3181 u64 64)⟩,⟨⟨Z621,Z4532,Z621,Z621⟩,⟨Z1250,Z5443,Z1250,Z1250⟩,⟨(R u108 Z2144 108),Z7661,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3467⟩,⟨⟨Z761,(R Z4784 u8 8),Z761,Z761⟩,⟨(R Z1473 u21 21),Z6038,(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z799 u8 8),(R Z4827 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1515,Z6250,Z1515,Z1515⟩,(R Z2646 u119 119)⟩,⟨⟨Z189,(R Z4028 u8 8),Z189,Z189⟩,⟨(R u91 Z980 91),Z5088,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1631 u64 64),Z6785,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z417 1),Z4320,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u55 Z1157 55),(R Z5265 u124 124),(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1933 101),Z7296,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u128 (R Z3314 u112 112) 128)⟩,⟨⟨Z680,(R Z4656 u112 112),Z680,Z680⟩,⟨Z1355,Z5526,Z1355,Z1355⟩,(R u37 Z2281 37),Z3551⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3830,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z829 u112 112),(R (R Z4887 u8 8) u112 112),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1534,(R (R Z6362 u34 34) u98 98),Z1534,Z1534⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z289,Z4084,Z289,Z289⟩,⟨Z1021,(R Z5112 u124 124),Z1021,Z1021⟩,⟨(R u128 Z1652 128),Z6889,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z522 27),Z4380,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1208,Z5341,Z1208,Z1208⟩,⟨(R u111 (R u101 Z1999 101) 111),Z7423,(R u111 (R u101 Z1999 101) 111),(R u111 (R u101 Z1999 101) 111)⟩,Z3372⟩,⟨⟨Z706,Z4716,Z706,Z706⟩,⟨(R u91 Z1385 91),(R Z5754 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2332,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z899,(R Z4934 u124 124),Z899,Z899⟩,⟨Z1550,(R (R Z6533 u34 34) u98 98),Z1550,Z1550⟩,(R u55 (R Z2827 u53 53) 55)⟩,⟨⟨(R Z349 u69 69),Z4172,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1077 85),(R Z5158 u112 112),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1812,Z6940,Z1812,Z1812⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z577 10),Z4468,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1235,Z5388,Z1235,Z1235⟩,⟨(R u57 Z2067 57),Z7513,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3418⟩,⟨⟨Z732,(R Z4759 u8 8),Z732,Z732⟩,⟨(R u91 Z1421 91),Z5974,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2379 u112 112),Z3661⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3976 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z931,Z5043,Z931,Z931⟩,⟨(R u91 Z1586 91),Z6579,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2929 57)⟩,⟨⟨Z393,Z4268,Z393,Z393⟩,⟨(R u54 Z1113 54),Z5188,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u116 Z1863 116),Z7010,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u128 Z3196 128)⟩,⟨⟨Z647,Z4548,Z647,Z647⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5452,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2193 u44 44) u47 47),Z7697,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3475⟩,⟨⟨(R u111 Z766 111),(R Z4788 u8 8),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u85 Z1487 85),Z6047,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u57 Z2497 57),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z805,(R (R Z4842 u8 8) u112 112),Z805,Z805⟩,⟨Z1520,Z6259,Z1520,Z1520⟩,(R u116 Z2679 116)⟩,⟨⟨Z193,(R (R Z4039 u8 8) u124 124),Z193,Z193⟩,⟨Z990,(R Z5095 u112 112),Z990,Z990⟩,⟨(R u128 Z1636 128),(R (R Z6819 u34 34) u98 98),(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z450 65),Z4332,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1175 85),(R Z5292 u112 112),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1958,(R (R Z7333 u34 34) u98 98),Z1958,Z1958⟩,Z3319⟩,⟨⟨(R u10 Z684 10),(R Z4668 u112 112),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1363 27),(R (R Z5569 u112 112) u124 124),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u37 Z2296 37),Z3572⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3840,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u65 Z859 65),Z4904,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1538,(R (R Z6453 u34 34) u98 98),Z1538,Z1538⟩,(R u54 Z2768 54)⟩,⟨⟨(R Z295 u69 69),Z4128,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1027,(R Z5120 u112 112),Z1027,Z1027⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6917,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z546 91),Z4404,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1216,Z5351,Z1216,Z1216⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7434 u34 34) u98 98),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3378⟩,⟨⟨Z713,(R Z4733 u8 8),Z713,Z713⟩,⟨(R u91 Z1390 91),(R Z5796 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2345,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z911,Z4955,Z911,Z911⟩,⟨(R u27 Z1558 27),(R (R Z6537 u34 34) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u55 (R Z2832 u53 53) 55)⟩,⟨⟨Z381,Z4184,Z381,Z381⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5163,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1817,Z6953,Z1817,Z1817⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z598 108),Z4492,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1240,(R Z5415 u124 124),Z1240,Z1240⟩,⟨(R u121 Z2093 121),Z7531,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3437⟩,⟨⟨Z752,(R Z4766 u8 8),Z752,Z752⟩,⟨(R u91 Z1426 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u111 Z2427 111),Z3670⟩⟩,⟨⟨⟨Z173,(R Z3988 u8 8),Z173,Z173⟩,⟨Z935,Z5073,Z935,Z935⟩,⟨(R u91 Z1596 91),Z6719,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2933 121)⟩,⟨⟨Z397,Z4279,Z397,Z397⟩,⟨(R u85 Z1123 85),Z5195,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u53 53),Z7084,(R (R (R u37 Z1888 37) u38 38) u53 53),(R (R (R u37 Z1888 37) u38 38) u53 53)⟩,(R Z3209 u118 118)⟩,⟨⟨(R Z668 u69 69),Z4572,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5462,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u111 (R u108 Z2203 108) 111),Z7770,(R u111 (R u108 Z2203 108) 111),(R u111 (R u108 Z2203 108) 111)⟩,Z3491⟩,⟨⟨Z777,(R Z4797 u8 8),Z777,Z777⟩,⟨Z1501,(R (R Z6064 u34 34) u98 98),Z1501,Z1501⟩,Z2541,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3814,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z4857 u8 8),Z811,Z811⟩,⟨Z1526,(R (R Z6310 u34 34) u98 98),Z1526,Z1526⟩,(R u116 Z2686 116)⟩,⟨⟨Z247,Z4052,Z247,Z247⟩,⟨Z1003,(R Z5099 u124 124),Z1003,Z1003⟩,⟨Z1644,Z6830,Z1644,Z1644⟩,(R u57 Z2956 57)⟩,⟨⟨(R u10 Z475 10),Z4348,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u85 Z1186 85),Z5314,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u55 (R u37 Z1970 37) 55),Z7344,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,Z3339⟩,⟨⟨(R u10 Z688 10),(R Z4684 u124 124),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1377 27),(R (R Z5635 u112 112) u124 124),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u101 Z2310 101),Z3579⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3859,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z883,Z4921,Z883,Z883⟩,⟨Z1542,Z6464,Z1542,Z1542⟩,(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩,⟨⟨Z300,Z4140,Z300,Z300⟩,⟨(R u116 Z1031 116),Z5134,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6923,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u91 Z555 91),Z4424,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1225 u8 8),Z5357,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2053,(R (R Z7445 u34 34) u98 98),Z2053,Z2053⟩,Z3385⟩,⟨⟨(R Z720 u74 74),(R Z4742 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1396 27),(R Z5841 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R Z2354 u38 38),Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z920,(R Z4963 u124 124),Z920,Z920⟩,⟨(R u27 Z1565 27),(R (R Z6545 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u55 Z2869 55)⟩,⟨⟨Z385,Z4216,Z385,Z385⟩,⟨Z1095,(R (R Z5175 u112 112) u124 124),Z1095,Z1095⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),Z6976,(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,(R u54 Z3167 54)⟩,⟨⟨(R u108 Z610 108),Z4508,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1246,Z5432,Z1246,Z1246⟩,⟨Z2117,(R (R Z7644 u34 34) u98 98),Z2117,Z2117⟩,Z3449⟩,⟨⟨(R u111 Z757 111),(R (R Z4777 u8 8) u112 112),(R u111 Z757 111),(R u111 Z757 111)⟩,⟨Z1450,Z5997,Z1450,Z1450⟩,(R (R u111 Z2432 111) u112 112),Z3694⟩⟩,⟨⟨⟨Z179,(R Z4000 u8 8),Z179,Z179⟩,⟨(R u27 Z951 27),Z5077,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1608,Z6725,Z1608,Z1608⟩,(R u121 Z2940 121)⟩,⟨⟨Z401,Z4292,Z401,Z401⟩,⟨(R u85 Z1129 85),Z5209,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1892 101),Z7112,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨(R u10 Z672 10),Z4588,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1307,(R Z5490 u112 112),Z1307,Z1307⟩,(R u108 Z2253 108),Z3509⟩,⟨⟨Z783,(R (R Z4806 u8 8) u112 112),Z783,Z783⟩,⟨Z1505,Z6114,Z1505,Z1505⟩,(R u116 Z2571 116),Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29966 ok29966)
